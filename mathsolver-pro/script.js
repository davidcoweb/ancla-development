/* =========================================================================
   MathSolver Pro - Lógica de la aplicación (JavaScript puro)
   -------------------------------------------------------------------------
   Contenido:
     1. Utilidades de interfaz (navegación, tema, menú móvil, toast).
     2. Parser de expresiones matemáticas (tokenizador + AST + evaluador).
     3. Derivación e integración simbólica.
     4. Análisis de funciones (dominio, rango, raíces, extremos, etc.).
     5. Graficador con Canvas.
     6. Módulo de matrices (algoritmos implementados manualmente).
     7. Sistemas de ecuaciones (Gauss, Gauss-Jordan, Cramer, inversa).
     8. Historial (localStorage) y exportación (PDF, TXT, portapapeles).
   ========================================================================= */

"use strict";

/* =========================================================================
   1. UTILIDADES DE INTERFAZ
   ========================================================================= */

// Atajo para seleccionar elementos del DOM.
const $ = (sel) => document.querySelector(sel);
const $$ = (sel) => Array.from(document.querySelectorAll(sel));

// Redondeo "amigable" para evitar errores de coma flotante en la salida.
function fmt(n) {
  if (typeof n !== "number" || !isFinite(n)) return String(n);
  if (Math.abs(n) < 1e-12) return "0";
  const r = Math.round(n * 1e6) / 1e6;          // 6 decimales
  return Number.isInteger(r) ? String(r) : String(r);
}

// Muestra una notificación temporal (toast).
function toast(message, isError = false) {
  const t = $("#toast");
  t.textContent = message;
  t.className = "toast show" + (isError ? " error" : "");
  setTimeout(() => (t.className = "toast"), 2600);
}

// ---------- Navegación entre vistas ----------
function showView(name) {
  $$(".view").forEach((v) => v.classList.remove("active"));
  $("#view-" + name).classList.add("active");
  $$(".nav-link").forEach((l) => l.classList.toggle("active", l.dataset.view === name));
  closeSidebar();
}

$$(".nav-link").forEach((link) =>
  link.addEventListener("click", () => showView(link.dataset.view))
);
// Las tarjetas de inicio también navegan.
$$(".card").forEach((c) =>
  c.addEventListener("click", () => showView(c.dataset.goto))
);

// ---------- Menú lateral en móvil ----------
function openSidebar()  { $("#sidebar").classList.add("open");  $("#overlay").classList.add("show"); }
function closeSidebar() { $("#sidebar").classList.remove("open"); $("#overlay").classList.remove("show"); }
$("#menuToggle").addEventListener("click", openSidebar);
$("#overlay").addEventListener("click", closeSidebar);

// ---------- Cambio de tema (oscuro / claro) ----------
const themeBtn = $("#themeToggle");
function applyTheme(theme) {
  document.body.setAttribute("data-theme", theme);
  themeBtn.textContent = theme === "dark" ? "🌙" : "☀️";
  localStorage.setItem("msp-theme", theme);
}
themeBtn.addEventListener("click", () => {
  const next = document.body.getAttribute("data-theme") === "dark" ? "light" : "dark";
  applyTheme(next);
  // Redibujar la gráfica para que use los nuevos colores.
  if (lastFunctionAST) drawGraph();
});
// Restaurar tema guardado.
applyTheme(localStorage.getItem("msp-theme") || "dark");


/* =========================================================================
   2. PARSER DE EXPRESIONES MATEMÁTICAS
   -------------------------------------------------------------------------
   Convierte una cadena como "x^2-5x+6" en un árbol de sintaxis (AST).
   Soporta: + - * / ^, paréntesis, multiplicación implícita (2x, 3(x+1)),
   constantes (pi, e) y funciones (sin, cos, tan, log, ln, sqrt, ...).
   ========================================================================= */

// Funciones reconocidas y su implementación numérica.
const FUNCTIONS = {
  sin: Math.sin, cos: Math.cos, tan: Math.tan,
  asin: Math.asin, acos: Math.acos, atan: Math.atan,
  sinh: Math.sinh, cosh: Math.cosh, tanh: Math.tanh,
  ln: Math.log,                       // logaritmo natural
  log: (x) => Math.log10(x),          // logaritmo base 10
  sqrt: Math.sqrt, abs: Math.abs, exp: Math.exp
};

// Constantes reconocidas.
const CONSTANTS = { pi: Math.PI, e: Math.E };

// Normaliza la entrada: símbolos unicode -> sintaxis estándar.
function normalizeInput(str) {
  return str
    .replace(/\s+/g, "")
    .replace(/²/g, "^2")
    .replace(/³/g, "^3")
    .replace(/√/g, "sqrt")
    .replace(/π/g, "pi")
    .replace(/sen/gi, "sin")   // español -> inglés
    .replace(/,/g, ".");       // coma decimal -> punto
}

// --- Tokenizador: divide la cadena en tokens. ---
function tokenize(input) {
  const s = normalizeInput(input);
  const tokens = [];
  let i = 0;
  while (i < s.length) {
    const ch = s[i];
    if (/[0-9.]/.test(ch)) {                       // número
      let num = "";
      while (i < s.length && /[0-9.]/.test(s[i])) num += s[i++];
      tokens.push({ type: "num", value: parseFloat(num) });
    } else if (/[a-zA-Z]/.test(ch)) {              // identificador (var/func/const)
      let id = "";
      while (i < s.length && /[a-zA-Z]/.test(s[i])) id += s[i++];
      tokens.push({ type: "id", value: id });
    } else if ("+-*/^()".includes(ch)) {           // operador o paréntesis
      tokens.push({ type: "op", value: ch });
      i++;
    } else {
      throw new Error("Carácter no válido: '" + ch + "'");
    }
  }
  return tokens;
}

// --- Parser de descenso recursivo que devuelve un AST. ---
function parse(input) {
  const tokens = tokenize(input);
  let pos = 0;
  const peek = () => tokens[pos];
  const next = () => tokens[pos++];

  // expr := term (('+'|'-') term)*
  function parseExpr() {
    let node = parseTerm();
    while (peek() && peek().type === "op" && (peek().value === "+" || peek().value === "-")) {
      const op = next().value;
      node = { type: "binary", op, left: node, right: parseTerm() };
    }
    return node;
  }

  // term := factor (('*'|'/') factor | factor_implícito)*
  function parseTerm() {
    let node = parseFactor();
    while (peek()) {
      const t = peek();
      if (t.type === "op" && (t.value === "*" || t.value === "/")) {
        const op = next().value;
        node = { type: "binary", op, left: node, right: parseFactor() };
      } else if (
        // Multiplicación implícita: 2x, 3(x+1), x sin(x), )( ...
        (t.type === "num" || t.type === "id" || (t.type === "op" && t.value === "("))
      ) {
        node = { type: "binary", op: "*", left: node, right: parseFactor() };
      } else break;
    }
    return node;
  }

  // factor := base ('^' factor)?
  function parseFactor() {
    let base = parseBase();
    if (peek() && peek().type === "op" && peek().value === "^") {
      next();
      // El exponente asocia a la derecha.
      base = { type: "binary", op: "^", left: base, right: parseFactor() };
    }
    return base;
  }

  // base := number | const | var | func(expr) | (expr) | (+|-) base
  function parseBase() {
    const t = peek();
    if (!t) throw new Error("Expresión incompleta.");

    // Signo unario.
    if (t.type === "op" && (t.value === "+" || t.value === "-")) {
      next();
      const operand = parseBase();
      return t.value === "-" ? { type: "neg", operand } : operand;
    }
    if (t.type === "num") { next(); return { type: "num", value: t.value }; }
    if (t.type === "op" && t.value === "(") {
      next();
      const e = parseExpr();
      if (!peek() || peek().value !== ")") throw new Error("Falta cerrar paréntesis ')'.");
      next();
      return e;
    }
    if (t.type === "id") {
      next();
      const name = t.value.toLowerCase();
      if (FUNCTIONS[name]) {                         // función
        if (!peek() || peek().value !== "(") throw new Error("Falta '(' tras " + name + ".");
        next();
        const arg = parseExpr();
        if (!peek() || peek().value !== ")") throw new Error("Falta ')' en " + name + ".");
        next();
        return { type: "func", name, arg };
      }
      if (CONSTANTS[name] !== undefined) return { type: "num", value: CONSTANTS[name] };
      if (name === "x") return { type: "var" };
      throw new Error("Símbolo desconocido: '" + name + "'.");
    }
    throw new Error("Token inesperado: '" + t.value + "'.");
  }

  const ast = parseExpr();
  if (pos < tokens.length) throw new Error("Sobran símbolos en la expresión.");
  return ast;
}

// --- Evaluador del AST para un valor concreto de x. ---
function evalAST(node, x) {
  switch (node.type) {
    case "num": return node.value;
    case "var": return x;
    case "neg": return -evalAST(node.operand, x);
    case "func": return FUNCTIONS[node.name](evalAST(node.arg, x));
    case "binary": {
      const a = evalAST(node.left, x), b = evalAST(node.right, x);
      switch (node.op) {
        case "+": return a + b;
        case "-": return a - b;
        case "*": return a * b;
        case "/": return a / b;
        case "^": return Math.pow(a, b);
      }
    }
  }
  return NaN;
}

// --- Convierte un AST de nuevo a texto legible. ---
function astToString(node) {
  switch (node.type) {
    case "num": return fmt(node.value);
    case "var": return "x";
    case "neg": return "-" + wrap(node.operand);
    case "func": return node.name + "(" + astToString(node.arg) + ")";
    case "binary": {
      const l = astToString(node.left), r = astToString(node.right);
      if (node.op === "^") return wrap(node.left) + "^" + wrap(node.right);
      if (node.op === "*") return wrap(node.left) + "·" + wrap(node.right);
      if (node.op === "/") return wrap(node.left) + "/" + wrap(node.right);
      return l + " " + node.op + " " + r;
    }
  }
  return "";
}
// Añade paréntesis cuando es necesario para no perder precedencia.
function wrap(node) {
  if (node.type === "binary" && (node.op === "+" || node.op === "-"))
    return "(" + astToString(node) + ")";
  if (node.type === "neg") return "(" + astToString(node) + ")";
  return astToString(node);
}


/* =========================================================================
   3. DERIVACIÓN E INTEGRACIÓN SIMBÓLICA
   ========================================================================= */

// Constructores rápidos de nodos.
const num = (v) => ({ type: "num", value: v });
const VAR = { type: "var" };
const add = (a, b) => ({ type: "binary", op: "+", left: a, right: b });
const sub = (a, b) => ({ type: "binary", op: "-", left: a, right: b });
const mul = (a, b) => ({ type: "binary", op: "*", left: a, right: b });
const div = (a, b) => ({ type: "binary", op: "/", left: a, right: b });
const pow = (a, b) => ({ type: "binary", op: "^", left: a, right: b });
const fn  = (name, arg) => ({ type: "func", name, arg });

// Derivada simbólica de un AST respecto de x.
function derivative(node) {
  switch (node.type) {
    case "num": return num(0);
    case "var": return num(1);
    case "neg": return { type: "neg", operand: derivative(node.operand) };
    case "binary": {
      const u = node.left, v = node.right;
      const du = derivative(u), dv = derivative(v);
      switch (node.op) {
        case "+": return add(du, dv);
        case "-": return sub(du, dv);
        case "*": return add(mul(du, v), mul(u, dv));         // regla del producto
        case "/": return div(sub(mul(du, v), mul(u, dv)), pow(v, num(2))); // cociente
        case "^": {
          // Si el exponente es constante: n·u^(n-1)·u'  (regla de la potencia)
          if (v.type === "num")
            return mul(mul(num(v.value), pow(u, num(v.value - 1))), du);
          // Caso general a^b -> a^b · (b'·ln a + b·a'/a)
          return mul(node, add(mul(dv, fn("ln", u)), div(mul(v, du), u)));
        }
      }
      break;
    }
    case "func": {
      const u = node.arg, du = derivative(u);
      const chain = (d) => mul(d, du);                         // regla de la cadena
      switch (node.name) {
        case "sin": return chain(fn("cos", u));
        case "cos": return chain({ type: "neg", operand: fn("sin", u) });
        case "tan": return chain(div(num(1), pow(fn("cos", u), num(2))));
        case "exp": return chain(fn("exp", u));
        case "ln":  return div(du, u);
        case "log": return div(du, mul(u, num(Math.LN10)));
        case "sqrt":return div(du, mul(num(2), fn("sqrt", u)));
        case "asin":return div(du, fn("sqrt", sub(num(1), pow(u, num(2)))));
        case "acos":return { type: "neg", operand: div(du, fn("sqrt", sub(num(1), pow(u, num(2))))) };
        case "atan":return div(du, add(num(1), pow(u, num(2))));
        default: throw new Error("Derivada no soportada para " + node.name);
      }
    }
  }
  return num(0);
}

// Simplificación básica del AST (elimina *1, +0, etc.).
function simplify(node) {
  if (!node || node.type === "num" || node.type === "var") return node;
  if (node.type === "neg") {
    const o = simplify(node.operand);
    if (o.type === "num") return num(-o.value);
    return { type: "neg", operand: o };
  }
  if (node.type === "func") return fn(node.name, simplify(node.arg));
  if (node.type === "binary") {
    const l = simplify(node.left), r = simplify(node.right);
    const isNum = (n) => n.type === "num";
    if (isNum(l) && isNum(r)) {                       // plegado de constantes
      const v = evalAST({ type: "binary", op: node.op, left: l, right: r }, 0);
      if (isFinite(v)) return num(v);
    }
    switch (node.op) {
      case "+":
        if (isNum(l) && l.value === 0) return r;
        if (isNum(r) && r.value === 0) return l;
        break;
      case "-":
        if (isNum(r) && r.value === 0) return l;
        break;
      case "*":
        if ((isNum(l) && l.value === 0) || (isNum(r) && r.value === 0)) return num(0);
        if (isNum(l) && l.value === 1) return r;
        if (isNum(r) && r.value === 1) return l;
        break;
      case "/":
        if (isNum(r) && r.value === 1) return l;
        if (isNum(l) && l.value === 0) return num(0);
        break;
      case "^":
        if (isNum(r) && r.value === 1) return l;
        if (isNum(r) && r.value === 0) return num(1);
        break;
    }
    return { type: "binary", op: node.op, left: l, right: r };
  }
  return node;
}

// Integral indefinida simbólica (cobertura para formas comunes).
// Devuelve el AST de la primitiva o lanza error si no es soportada.
function integrate(node) {
  switch (node.type) {
    case "num": return mul(num(node.value), VAR);                 // ∫c dx = c·x
    case "var": return div(pow(VAR, num(2)), num(2));             // ∫x dx = x²/2
    case "neg": return { type: "neg", operand: integrate(node.operand) };
    case "binary": {
      // Suma/resta: integrar término a término.
      if (node.op === "+") return add(integrate(node.left), integrate(node.right));
      if (node.op === "-") return sub(integrate(node.left), integrate(node.right));
      // Constante · f(x)
      if (node.op === "*") {
        if (node.left.type === "num")  return mul(node.left, integrate(node.right));
        if (node.right.type === "num") return mul(node.right, integrate(node.left));
      }
      // Potencia x^n con n constante (n ≠ -1): x^(n+1)/(n+1)
      if (node.op === "^" && node.left.type === "var" && node.right.type === "num") {
        const n = node.right.value;
        if (n === -1) return fn("ln", { type: "func", name: "abs", arg: VAR });
        return div(pow(VAR, num(n + 1)), num(n + 1));
      }
      // 1/x
      if (node.op === "/" && node.left.type === "num" && node.left.value === 1 && node.right.type === "var")
        return fn("ln", { type: "func", name: "abs", arg: VAR });
      break;
    }
    case "func": {
      // Solo formas directas f(x) (argumento = x).
      if (node.arg.type === "var") {
        switch (node.name) {
          case "sin": return { type: "neg", operand: fn("cos", VAR) }; // ∫sin = -cos
          case "cos": return fn("sin", VAR);                           // ∫cos =  sin
          case "exp": return fn("exp", VAR);                           // ∫eˣ  =  eˣ
        }
      }
      // Función lineal: f(ax+b) -> primitiva / a (caso a constante).
      break;
    }
  }
  throw new Error("Integral simbólica no disponible para esta forma.");
}


/* =========================================================================
   4. ANÁLISIS DE FUNCIONES
   ========================================================================= */

let lastFunctionAST = null;     // AST de la última función analizada (para graficar)
let lastFunctionStr = "";       // texto de la última función

// Busca raíces numéricamente en [a,b] detectando cambios de signo + bisección.
function findRoots(ast, a, b, steps = 2000) {
  const roots = [];
  const h = (b - a) / steps;
  let prevX = a, prevY = safeEval(ast, a);
  for (let i = 1; i <= steps; i++) {
    const x = a + i * h;
    const y = safeEval(ast, x);
    if (isFinite(prevY) && isFinite(y)) {
      if (prevY === 0) pushRoot(roots, prevX);
      else if (prevY * y < 0) pushRoot(roots, bisection(ast, prevX, x)); // cruce
    }
    prevX = x; prevY = y;
  }
  return roots;
}
function pushRoot(arr, r) {
  if (r === null) return;
  if (!arr.some((v) => Math.abs(v - r) < 1e-4)) arr.push(Math.round(r * 1e6) / 1e6);
}
function bisection(ast, a, b) {
  let fa = safeEval(ast, a);
  for (let i = 0; i < 80; i++) {
    const m = (a + b) / 2, fm = safeEval(ast, m);
    if (Math.abs(fm) < 1e-10) return m;
    if (fa * fm < 0) b = m; else { a = m; fa = fm; }
  }
  return (a + b) / 2;
}
// Evaluación protegida (devuelve NaN ante errores).
function safeEval(ast, x) {
  try { const v = evalAST(ast, x); return typeof v === "number" ? v : NaN; }
  catch { return NaN; }
}

// Determina restricciones de dominio inspeccionando el AST.
function domainNotes(ast) {
  const notes = [];
  (function walk(n) {
    if (!n || typeof n !== "object") return;
    if (n.type === "binary" && n.op === "/") notes.push("denominador " + astToString(n.right) + " ≠ 0");
    if (n.type === "func") {
      if (n.name === "sqrt") notes.push("argumento de raíz " + astToString(n.arg) + " ≥ 0");
      if (n.name === "ln" || n.name === "log") notes.push("argumento de log " + astToString(n.arg) + " > 0");
      if (n.name === "tan") notes.push("cos(" + astToString(n.arg) + ") ≠ 0");
      if (n.name === "asin" || n.name === "acos") notes.push("-1 ≤ " + astToString(n.arg) + " ≤ 1");
    }
    ["left", "right", "operand", "arg"].forEach((k) => n[k] && walk(n[k]));
  })(ast);
  return notes;
}

// Análisis numérico del rango, extremos y monotonía sobre [a,b].
function analyzeShape(ast, a, b, steps = 1000) {
  const h = (b - a) / steps;
  let minY = Infinity, maxY = -Infinity, minX = NaN, maxX = NaN;
  const samples = [];
  for (let i = 0; i <= steps; i++) {
    const x = a + i * h, y = safeEval(ast, x);
    if (isFinite(y)) {
      samples.push({ x, y });
      if (y < minY) { minY = y; minX = x; }
      if (y > maxY) { maxY = y; maxX = x; }
    }
  }
  // Detección de extremos locales y de cambios de monotonía con la derivada.
  let dAst;
  try { dAst = simplify(derivative(ast)); } catch { dAst = null; }
  const extrema = [], intervals = [];
  if (dAst) {
    let prevSign = 0, intervalStart = a;
    for (let i = 0; i <= steps; i++) {
      const x = a + i * h, d = safeEval(dAst, x);
      const sign = d > 1e-7 ? 1 : d < -1e-7 ? -1 : 0;
      if (sign !== 0 && prevSign !== 0 && sign !== prevSign) {
        const y = safeEval(ast, x);
        extrema.push({ x: Math.round(x * 1e4) / 1e4, y, kind: prevSign === 1 ? "máximo" : "mínimo" });
        intervals.push({ from: intervalStart, to: x, trend: prevSign === 1 ? "creciente" : "decreciente" });
        intervalStart = x;
      }
      if (sign !== 0) prevSign = sign;
    }
    intervals.push({ from: intervalStart, to: b, trend: prevSign === 1 ? "creciente" : "decreciente" });
  }
  return { minY, maxY, minX, maxX, extrema, intervals, samples };
}

// Acción principal del módulo de funciones.
function analyzeFunction() {
  const raw = $("#funcInput").value.trim();
  const out = $("#funcResult");
  const actions = $("#funcActions");
  out.innerHTML = ""; actions.innerHTML = "";
  if (!raw) { out.innerHTML = errBox("Ingresa una función primero."); return; }

  let ast;
  try { ast = parse(raw); }
  catch (e) { out.innerHTML = errBox("Error de sintaxis: " + e.message); return; }

  lastFunctionAST = ast;
  lastFunctionStr = raw;

  const a = parseFloat($("#xMin").value) || -10;
  const b = parseFloat($("#xMax").value) || 10;
  const xVal = parseFloat($("#xValue").value);

  // --- Evaluación en x ---
  let evalText = "—";
  if (!isNaN(xVal)) {
    const y = safeEval(ast, xVal);
    evalText = isFinite(y) ? `f(${fmt(xVal)}) = ${fmt(y)}` : `f(${fmt(xVal)}) = no definido`;
  }

  // --- Dominio ---
  const dNotes = domainNotes(ast);
  const domainText = dNotes.length ? "ℝ con: " + dNotes.join("; ") : "ℝ (todos los reales)";

  // --- Forma: rango, extremos, monotonía ---
  const shape = analyzeShape(ast, a, b);
  const rangeText = isFinite(shape.minY)
    ? `aprox. [${fmt(shape.minY)}, ${fmt(shape.maxY)}] en [${a}, ${b}]`
    : "no determinable";

  // --- Raíces e intersecciones ---
  const roots = findRoots(ast, a, b);
  const yInter = safeEval(ast, 0);

  // --- Derivadas ---
  let derStr = "no disponible", der2Str = "no disponible", dAst = null, d2Ast = null;
  try { dAst = simplify(derivative(ast)); derStr = astToString(dAst); } catch (e) { derStr = e.message; }
  try { if (dAst) { d2Ast = simplify(derivative(dAst)); der2Str = astToString(d2Ast); } } catch (e) { der2Str = e.message; }

  // --- Integral ---
  let intStr = "no disponible";
  try { intStr = astToString(simplify(integrate(ast))) + " + C"; }
  catch (e) { intStr = e.message; }

  // ---------- Construcción de la salida con pasos ----------
  const steps = [];
  steps.push(`1) Función ingresada:  f(x) = ${astToString(ast)}`);
  steps.push(`2) Dominio:  ${domainText}`);
  steps.push(`3) Intersección eje Y:  f(0) = ${isFinite(yInter) ? fmt(yInter) : "no definido"}  ⇒  punto (0, ${isFinite(yInter) ? fmt(yInter) : "—"})`);
  steps.push(`4) Raíces / intersección eje X:  ${roots.length ? roots.map((r) => `(${fmt(r)}, 0)`).join(", ") : "no se hallaron en el intervalo"}`);
  steps.push(`5) Rango (numérico):  ${rangeText}`);
  if (shape.extrema.length)
    steps.push(`6) Extremos locales:  ${shape.extrema.map((e) => `${e.kind} en (${fmt(e.x)}, ${fmt(e.y)})`).join("; ")}`);
  else
    steps.push(`6) Extremos locales:  ninguno en el intervalo`);
  steps.push(`7) Monotonía:  ${shape.intervals.map((i) => `${i.trend} en (${fmt(i.from)}, ${fmt(i.to)})`).join("; ")}`);
  steps.push(`8) Primera derivada:  f'(x) = ${derStr}`);
  steps.push(`9) Segunda derivada:  f''(x) = ${der2Str}`);
  steps.push(`10) Integral indefinida:  ∫f(x)dx = ${intStr}`);
  if (!isNaN(xVal)) steps.push(`11) Evaluación:  ${evalText}`);

  out.innerHTML = `
    <div class="result-card">
      <h3>Resultados de f(x) = ${escapeHtml(astToString(ast))}</h3>
      <dl class="kv">
        <dt>Evaluación</dt><dd>${escapeHtml(evalText)}</dd>
        <dt>Dominio</dt><dd>${escapeHtml(domainText)}</dd>
        <dt>Rango</dt><dd>${escapeHtml(rangeText)}</dd>
        <dt>Raíces</dt><dd>${roots.length ? roots.map(fmt).join(", ") : "—"}</dd>
        <dt>Intersección Y</dt><dd>(0, ${isFinite(yInter) ? fmt(yInter) : "—"})</dd>
        <dt>f'(x)</dt><dd>${escapeHtml(derStr)}</dd>
        <dt>f''(x)</dt><dd>${escapeHtml(der2Str)}</dd>
        <dt>∫f(x)dx</dt><dd>${escapeHtml(intStr)}</dd>
      </dl>
      <h4>Procedimiento paso a paso</h4>
      <ul class="steps">${steps.map((s) => `<li>${escapeHtml(s)}</li>`).join("")}</ul>
    </div>`;

  // Botones de exportación.
  buildResultActions(actions, "Función: f(x) = " + astToString(ast), steps.join("\n"));

  // Dibujar la gráfica.
  drawGraph();

  // Guardar en historial.
  addHistory("Funciones", "f(x) = " + astToString(ast), steps.join("\n"));
}

// Escapa HTML para evitar inyección al insertar texto del usuario.
function escapeHtml(s) {
  return String(s).replace(/[&<>"']/g, (c) =>
    ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
}
function errBox(msg) { return `<div class="error-msg">⚠️ ${escapeHtml(msg)}</div>`; }


/* =========================================================================
   5. GRAFICADOR CON CANVAS
   ========================================================================= */
function drawGraph() {
  const canvas = $("#graphCanvas");
  const ctx = canvas.getContext("2d");
  const W = canvas.width, H = canvas.height;
  ctx.clearRect(0, 0, W, H);
  if (!lastFunctionAST) return;

  const xMin = parseFloat($("#xMin").value) || -10;
  const xMax = parseFloat($("#xMax").value) || 10;

  // Calcular rango Y muestreando la función.
  let yMin = Infinity, yMax = -Infinity;
  const N = 1000;
  for (let i = 0; i <= N; i++) {
    const x = xMin + (xMax - xMin) * i / N;
    const y = safeEval(lastFunctionAST, x);
    if (isFinite(y)) { if (y < yMin) yMin = y; if (y > yMax) yMax = y; }
  }
  if (!isFinite(yMin) || !isFinite(yMax)) { yMin = -10; yMax = 10; }
  if (yMin === yMax) { yMin -= 1; yMax += 1; }
  // Margen del 10%.
  const padY = (yMax - yMin) * 0.1; yMin -= padY; yMax += padY;

  // Colores según el tema actual.
  const css = getComputedStyle(document.body);
  const cGrid = css.getPropertyValue("--grid").trim();
  const cAxis = css.getPropertyValue("--axis").trim();
  const cCurve = css.getPropertyValue("--curve").trim();
  const cText = css.getPropertyValue("--text-dim").trim();

  // Funciones de transformación matemático -> píxel.
  const px = (x) => ((x - xMin) / (xMax - xMin)) * W;
  const py = (y) => H - ((y - yMin) / (yMax - yMin)) * H;

  // --- Rejilla ---
  ctx.strokeStyle = cGrid; ctx.lineWidth = 1; ctx.fillStyle = cText; ctx.font = "11px Consolas";
  const stepX = niceStep((xMax - xMin) / 10);
  const stepY = niceStep((yMax - yMin) / 10);
  for (let x = Math.ceil(xMin / stepX) * stepX; x <= xMax; x += stepX) {
    ctx.beginPath(); ctx.moveTo(px(x), 0); ctx.lineTo(px(x), H); ctx.stroke();
    ctx.fillText(fmt(x), px(x) + 2, py(0) - 4);
  }
  for (let y = Math.ceil(yMin / stepY) * stepY; y <= yMax; y += stepY) {
    ctx.beginPath(); ctx.moveTo(0, py(y)); ctx.lineTo(W, py(y)); ctx.stroke();
    ctx.fillText(fmt(y), px(0) + 4, py(y) - 2);
  }

  // --- Ejes ---
  ctx.strokeStyle = cAxis; ctx.lineWidth = 2;
  ctx.beginPath(); ctx.moveTo(0, py(0)); ctx.lineTo(W, py(0)); ctx.stroke();   // eje X
  ctx.beginPath(); ctx.moveTo(px(0), 0); ctx.lineTo(px(0), H); ctx.stroke();   // eje Y

  // --- Curva de la función ---
  ctx.strokeStyle = cCurve; ctx.lineWidth = 2.5; ctx.beginPath();
  let started = false;
  for (let i = 0; i <= W; i++) {
    const x = xMin + (xMax - xMin) * i / W;
    const y = safeEval(lastFunctionAST, x);
    if (isFinite(y) && y >= yMin - 1e6 && y <= yMax + 1e6) {
      const Y = py(y);
      if (!started) { ctx.moveTo(px(x), Y); started = true; }
      else ctx.lineTo(px(x), Y);
    } else { started = false; }   // discontinuidad: levantar el lápiz
  }
  ctx.stroke();
}
// Calcula un "paso bonito" para la rejilla (1, 2, 5, 10...).
function niceStep(raw) {
  const exp = Math.floor(Math.log10(raw));
  const base = raw / Math.pow(10, exp);
  const mult = base < 1.5 ? 1 : base < 3 ? 2 : base < 7 ? 5 : 10;
  return mult * Math.pow(10, exp);
}


/* =========================================================================
   6. MÓDULO DE MATRICES (algoritmos manuales)
   ========================================================================= */

// ---------- Construcción dinámica de las cuadrículas de entrada ----------
function buildMatrixGrid(containerId, rows, cols, prefix) {
  const cont = $("#" + containerId);
  cont.innerHTML = "";
  cont.style.gridTemplateColumns = `repeat(${cols}, auto)`;
  for (let r = 0; r < rows; r++) {
    for (let c = 0; c < cols; c++) {
      const inp = document.createElement("input");
      inp.type = "number"; inp.step = "any"; inp.value = "0";
      inp.id = `${prefix}-${r}-${c}`;
      cont.appendChild(inp);
    }
  }
}
// Lee una matriz desde su cuadrícula.
function readMatrix(prefix, rows, cols) {
  const m = [];
  for (let r = 0; r < rows; r++) {
    const row = [];
    for (let c = 0; c < cols; c++) {
      const el = $(`#${prefix}-${r}-${c}`);
      row.push(el ? parseFloat(el.value) || 0 : 0);
    }
    m.push(row);
  }
  return m;
}
// Lee el vector b.
function readVectorB(rows) {
  const v = [];
  for (let r = 0; r < rows; r++) {
    const el = $(`#vb-${r}-0`);
    v.push(el ? parseFloat(el.value) || 0 : 0);
  }
  return v;
}

// ---------- Operaciones matriciales básicas ----------
function matAdd(A, B) { return A.map((row, i) => row.map((v, j) => v + B[i][j])); }
function matSub(A, B) { return A.map((row, i) => row.map((v, j) => v - B[i][j])); }
function matScalar(A, k) { return A.map((row) => row.map((v) => v * k)); }
function matTranspose(A) { return A[0].map((_, j) => A.map((row) => row[j])); }
function matMul(A, B) {
  const res = [];
  for (let i = 0; i < A.length; i++) {
    res[i] = [];
    for (let j = 0; j < B[0].length; j++) {
      let s = 0;
      for (let k = 0; k < B.length; k++) s += A[i][k] * B[k][j];
      res[i][j] = s;
    }
  }
  return res;
}
function matTrace(A) { let s = 0; for (let i = 0; i < A.length; i++) s += A[i][i]; return s; }

// Determinante por expansión de cofactores (recursivo).
function determinant(A) {
  const n = A.length;
  if (n === 1) return A[0][0];
  if (n === 2) return A[0][0] * A[1][1] - A[0][1] * A[1][0];
  let det = 0;
  for (let j = 0; j < n; j++)
    det += ((j % 2 === 0 ? 1 : -1)) * A[0][j] * determinant(minorMatrix(A, 0, j));
  return det;
}
// Devuelve el menor (matriz sin fila r y columna c).
function minorMatrix(A, r, c) {
  return A.filter((_, i) => i !== r).map((row) => row.filter((_, j) => j !== c));
}
// Matriz de cofactores.
function cofactorMatrix(A) {
  const n = A.length;
  const C = [];
  for (let i = 0; i < n; i++) {
    C[i] = [];
    for (let j = 0; j < n; j++)
      C[i][j] = ((i + j) % 2 === 0 ? 1 : -1) * determinant(minorMatrix(A, i, j));
  }
  return C;
}
// Adjunta = transpuesta de la matriz de cofactores.
function adjugate(A) { return matTranspose(cofactorMatrix(A)); }
// Inversa por adjunta: A⁻¹ = adj(A)/det(A).
function inverseByAdjugate(A) {
  const det = determinant(A);
  if (Math.abs(det) < 1e-12) throw new Error("La matriz no tiene inversa (determinante = 0).");
  return matScalar(adjugate(A), 1 / det);
}
// Rango por eliminación gaussiana (cuenta pivotes no nulos).
function matrixRank(A) {
  const M = A.map((r) => r.slice());
  const rows = M.length, cols = M[0].length;
  let rank = 0;
  for (let col = 0, row = 0; col < cols && row < rows; col++) {
    let pivot = row;
    for (let i = row + 1; i < rows; i++) if (Math.abs(M[i][col]) > Math.abs(M[pivot][col])) pivot = i;
    if (Math.abs(M[pivot][col]) < 1e-10) continue;
    [M[row], M[pivot]] = [M[pivot], M[row]];
    for (let i = 0; i < rows; i++) {
      if (i !== row) {
        const f = M[i][col] / M[row][col];
        for (let j = col; j < cols; j++) M[i][j] -= f * M[row][j];
      }
    }
    row++; rank++;
  }
  return rank;
}

// ---------- Valores y vectores propios (cualquier tamaño) ----------
// Algoritmo de Faddeev–LeVerrier: coeficientes del polinomio característico.
function characteristicPoly(A) {
  const n = A.length;
  let M = identity(n);
  const coeffs = [1];               // coeficiente principal (λⁿ)
  let c = 1;
  for (let k = 1; k <= n; k++) {
    const AM = matMul(A, M);
    c = -matTrace(AM) / k;
    coeffs.push(c);
    M = matAdd(AM, matScalar(identity(n), c));
  }
  return coeffs;                     // [1, c1, c2, ..., cn] para λⁿ + c1 λⁿ⁻¹ + ...
}
function identity(n) {
  return Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => (i === j ? 1 : 0)));
}
// Durand–Kerner: halla todas las raíces (reales y complejas) de un polinomio.
function polyRoots(coeffs) {
  const n = coeffs.length - 1;
  if (n < 1) return [];
  // Normalizar (mónico).
  const a = coeffs.map((c) => c / coeffs[0]);
  let roots = [];
  for (let i = 0; i < n; i++) {
    const angle = (2 * Math.PI * i) / n;
    roots.push({ re: 0.4 * Math.cos(angle) + 0.9, im: 0.4 * Math.sin(angle) });
  }
  const cAdd = (x, y) => ({ re: x.re + y.re, im: x.im + y.im });
  const cSub = (x, y) => ({ re: x.re - y.re, im: x.im - y.im });
  const cMul = (x, y) => ({ re: x.re * y.re - x.im * y.im, im: x.re * y.im + x.im * y.re });
  const cDiv = (x, y) => { const d = y.re * y.re + y.im * y.im; return { re: (x.re * y.re + x.im * y.im) / d, im: (x.im * y.re - x.re * y.im) / d }; };
  const evalPoly = (z) => {
    let r = { re: a[0], im: 0 };
    for (let i = 1; i < a.length; i++) r = cAdd(cMul(r, z), { re: a[i], im: 0 });
    return r;
  };
  for (let iter = 0; iter < 200; iter++) {
    let maxDelta = 0;
    for (let i = 0; i < n; i++) {
      let denom = { re: 1, im: 0 };
      for (let j = 0; j < n; j++) if (j !== i) denom = cMul(denom, cSub(roots[i], roots[j]));
      const delta = cDiv(evalPoly(roots[i]), denom);
      roots[i] = cSub(roots[i], delta);
      maxDelta = Math.max(maxDelta, Math.hypot(delta.re, delta.im));
    }
    if (maxDelta < 1e-12) break;
  }
  // Redondear y limpiar partes minúsculas.
  return roots.map((r) => ({
    re: Math.round(r.re * 1e6) / 1e6,
    im: Math.abs(r.im) < 1e-6 ? 0 : Math.round(r.im * 1e6) / 1e6
  }));
}
// Vector propio para un valor propio real λ: núcleo de (A − λI).
function eigenvector(A, lambda) {
  const n = A.length;
  const M = A.map((row, i) => row.map((v, j) => v - (i === j ? lambda : 0)));
  // Eliminación gaussiana para hallar una solución no trivial.
  const m = M.map((r) => r.slice());
  const pivotCols = [];
  let row = 0;
  for (let col = 0; col < n && row < n; col++) {
    let p = row;
    for (let i = row + 1; i < n; i++) if (Math.abs(m[i][col]) > Math.abs(m[p][col])) p = i;
    if (Math.abs(m[p][col]) < 1e-8) continue;
    [m[row], m[p]] = [m[p], m[row]];
    const pv = m[row][col];
    for (let j = 0; j < n; j++) m[row][j] /= pv;
    for (let i = 0; i < n; i++) if (i !== row) { const f = m[i][col]; for (let j = 0; j < n; j++) m[i][j] -= f * m[row][j]; }
    pivotCols.push(col); row++;
  }
  // Variable libre = primera columna sin pivote.
  const freeCol = [...Array(n).keys()].find((c) => !pivotCols.includes(c));
  if (freeCol === undefined) return null;
  const vec = new Array(n).fill(0);
  vec[freeCol] = 1;
  for (let r = 0; r < pivotCols.length; r++) vec[pivotCols[r]] = -m[r][freeCol];
  // Normalizar.
  const norm = Math.hypot(...vec);
  return vec.map((v) => Math.round((v / norm) * 1e4) / 1e4);
}

// ---------- Render de una matriz a HTML ----------
function matrixToHtml(M) {
  const rows = M.map((row) => `<tr>${row.map((v) => `<td>${fmt(v)}</td>`).join("")}</tr>`).join("");
  return `<div class="matrix-out"><table>${rows}</table></div>`;
}
// Render de una matriz como texto plano (para historial/exportación).
function matrixToText(M) {
  return M.map((row) => row.map((v) => fmt(v).padStart(8)).join(" ")).join("\n");
}


/* =========================================================================
   7. SISTEMAS DE ECUACIONES
   ========================================================================= */

// Eliminación gaussiana (forma escalonada) + sustitución regresiva.
function solveGauss(A, b) {
  const n = A.length;
  const M = A.map((row, i) => [...row, b[i]]);   // matriz aumentada
  const steps = [];
  steps.push("Matriz aumentada [A | b]:\n" + matrixToText(M));

  for (let col = 0; col < n; col++) {
    // Pivoteo parcial.
    let p = col;
    for (let i = col + 1; i < n; i++) if (Math.abs(M[i][col]) > Math.abs(M[p][col])) p = i;
    if (Math.abs(M[p][col]) < 1e-12) throw new Error("El sistema no tiene solución única (pivote nulo).");
    if (p !== col) { [M[col], M[p]] = [M[p], M[col]]; steps.push(`Intercambio F${col + 1} ↔ F${p + 1}:\n` + matrixToText(M)); }
    // Hacer ceros debajo del pivote.
    for (let i = col + 1; i < n; i++) {
      const f = M[i][col] / M[col][col];
      if (f !== 0) {
        for (let j = col; j <= n; j++) M[i][j] -= f * M[col][j];
        steps.push(`F${i + 1} → F${i + 1} − (${fmt(f)})·F${col + 1}:\n` + matrixToText(M));
      }
    }
  }
  // Sustitución regresiva.
  const x = new Array(n).fill(0);
  for (let i = n - 1; i >= 0; i--) {
    let s = M[i][n];
    for (let j = i + 1; j < n; j++) s -= M[i][j] * x[j];
    x[i] = s / M[i][i];
  }
  steps.push("Sustitución regresiva ⇒ solución:");
  return { steps, solution: x };
}

// Gauss-Jordan (forma escalonada reducida).
function solveGaussJordan(A, b) {
  const n = A.length;
  const M = A.map((row, i) => [...row, b[i]]);
  const steps = [];
  steps.push("Matriz aumentada [A | b]:\n" + matrixToText(M));
  for (let col = 0; col < n; col++) {
    let p = col;
    for (let i = col + 1; i < n; i++) if (Math.abs(M[i][col]) > Math.abs(M[p][col])) p = i;
    if (Math.abs(M[p][col]) < 1e-12) throw new Error("El sistema no tiene solución única (pivote nulo).");
    if (p !== col) { [M[col], M[p]] = [M[p], M[col]]; steps.push(`Intercambio F${col + 1} ↔ F${p + 1}:\n` + matrixToText(M)); }
    // Normalizar la fila del pivote.
    const pv = M[col][col];
    for (let j = 0; j <= n; j++) M[col][j] /= pv;
    steps.push(`F${col + 1} → F${col + 1} / ${fmt(pv)}:\n` + matrixToText(M));
    // Anular el resto de la columna.
    for (let i = 0; i < n; i++) {
      if (i !== col && Math.abs(M[i][col]) > 1e-12) {
        const f = M[i][col];
        for (let j = 0; j <= n; j++) M[i][j] -= f * M[col][j];
        steps.push(`F${i + 1} → F${i + 1} − (${fmt(f)})·F${col + 1}:\n` + matrixToText(M));
      }
    }
  }
  const x = M.map((row) => row[n]);
  return { steps, solution: x };
}

// Regla de Cramer.
function solveCramer(A, b) {
  const n = A.length;
  const detA = determinant(A);
  const steps = [];
  steps.push("det(A) = " + fmt(detA));
  if (Math.abs(detA) < 1e-12) throw new Error("det(A) = 0 ⇒ Cramer no es aplicable.");
  const x = [];
  for (let i = 0; i < n; i++) {
    // Sustituir la columna i por el vector b.
    const Ai = A.map((row) => row.slice());
    for (let r = 0; r < n; r++) Ai[r][i] = b[r];
    const detAi = determinant(Ai);
    x[i] = detAi / detA;
    steps.push(`A${i + 1} (columna ${i + 1} ← b):\n${matrixToText(Ai)}\ndet(A${i + 1}) = ${fmt(detAi)}  ⇒  x${i + 1} = ${fmt(detAi)} / ${fmt(detA)} = ${fmt(x[i])}`);
  }
  return { steps, solution: x };
}

// Resolución por matriz inversa: x = A⁻¹ · b.
function solveByInverse(A, b) {
  const steps = [];
  const inv = inverseByAdjugate(A);
  steps.push("A⁻¹ =\n" + matrixToText(inv));
  const bCol = b.map((v) => [v]);
  const x = matMul(inv, bCol).map((row) => row[0]);
  steps.push("x = A⁻¹ · b");
  return { steps, solution: x };
}


/* =========================================================================
   MANEJO DE EVENTOS DEL MÓDULO DE MATRICES
   ========================================================================= */

// Crear cuadrículas iniciales.
function rebuildA() { buildMatrixGrid("matrixA", +$("#aRows").value, +$("#aCols").value, "a"); }
function rebuildB() { buildMatrixGrid("matrixB", +$("#bRows").value, +$("#bCols").value, "b"); }
function rebuildVecB() { buildMatrixGrid("vectorB", +$("#aRows").value, 1, "vb"); }

$("#btnBuildA").addEventListener("click", () => { rebuildA(); rebuildVecB(); });
$("#btnBuildB").addEventListener("click", rebuildB);
$("#btnBuildB2").addEventListener("click", rebuildVecB);

// Despacha la operación seleccionada.
$$(".op").forEach((btn) => btn.addEventListener("click", () => runMatrixOp(btn.dataset.op)));

function runMatrixOp(op) {
  const out = $("#matrixResult");
  const actions = $("#matrixActions");
  out.innerHTML = ""; actions.innerHTML = "";
  const aR = +$("#aRows").value, aC = +$("#aCols").value;
  const bR = +$("#bRows").value, bC = +$("#bCols").value;
  const k = parseFloat($("#scalarValue").value) || 0;

  try {
    const A = readMatrix("a", aR, aC);
    const B = readMatrix("b", bR, bC);
    let title = "", html = "", text = "";

    switch (op) {
      case "suma":
        if (aR !== bR || aC !== bC) throw new Error("Para sumar, A y B deben tener las mismas dimensiones.");
        { const R = matAdd(A, B); title = "A + B"; html = matrixToHtml(R); text = matrixToText(R); }
        break;
      case "resta":
        if (aR !== bR || aC !== bC) throw new Error("Para restar, A y B deben tener las mismas dimensiones.");
        { const R = matSub(A, B); title = "A − B"; html = matrixToHtml(R); text = matrixToText(R); }
        break;
      case "mult":
        if (aC !== bR) throw new Error(`No se pueden multiplicar: columnas de A (${aC}) ≠ filas de B (${bR}).`);
        { const R = matMul(A, B); title = "A × B"; html = matrixToHtml(R); text = matrixToText(R);
          html = `<p>Regla: (A×B)[i][j] = Σ A[i][k]·B[k][j]</p>` + html; }
        break;
      case "escalarA":
        { const R = matScalar(A, k); title = `${fmt(k)} · A`; html = matrixToHtml(R); text = matrixToText(R); }
        break;
      case "transA":
        { const R = matTranspose(A); title = "Aᵀ (transpuesta)"; html = matrixToHtml(R); text = matrixToText(R); }
        break;
      case "transB":
        { const R = matTranspose(B); title = "Bᵀ (transpuesta)"; html = matrixToHtml(R); text = matrixToText(R); }
        break;
      case "det":
        if (aR !== aC) throw new Error("El determinante requiere una matriz cuadrada.");
        { const d = determinant(A); title = "Determinante de A"; html = `<p>det(A) = <strong>${fmt(d)}</strong></p>`; text = "det(A) = " + fmt(d); }
        break;
      case "inv":
        if (aR !== aC) throw new Error("La inversa requiere una matriz cuadrada.");
        { const R = inverseByAdjugate(A); title = "Inversa de A (A⁻¹)";
          html = `<p>A⁻¹ = adj(A)/det(A), det(A) = ${fmt(determinant(A))}</p>` + matrixToHtml(R);
          text = matrixToText(R); }
        break;
      case "adj":
        if (aR !== aC) throw new Error("La adjunta requiere una matriz cuadrada.");
        { const R = adjugate(A); title = "Adjunta de A"; html = matrixToHtml(R); text = matrixToText(R); }
        break;
      case "cof":
        if (aR !== aC) throw new Error("Los cofactores requieren una matriz cuadrada.");
        { const R = cofactorMatrix(A); title = "Matriz de cofactores de A"; html = matrixToHtml(R); text = matrixToText(R); }
        break;
      case "rango":
        { const r = matrixRank(A); title = "Rango de A"; html = `<p>rango(A) = <strong>${r}</strong></p>`; text = "rango(A) = " + r; }
        break;
      case "traza":
        if (aR !== aC) throw new Error("La traza requiere una matriz cuadrada.");
        { const t = matTrace(A); title = "Traza de A"; html = `<p>tr(A) = <strong>${fmt(t)}</strong></p>`; text = "tr(A) = " + fmt(t); }
        break;
      case "eigen":
        if (aR !== aC) throw new Error("Los valores propios requieren una matriz cuadrada.");
        ({ title, html, text } = computeEigen(A));
        break;

      // ---------- Sistemas de ecuaciones ----------
      case "gauss": case "gaussjordan": case "cramer": case "sysinv":
        if (aR !== aC) throw new Error("El sistema requiere que A sea cuadrada (n×n).");
        { const b = readVectorB(aR);
          const solver = { gauss: solveGauss, gaussjordan: solveGaussJordan, cramer: solveCramer, sysinv: solveByInverse }[op];
          const labels = { gauss: "Método de Gauss", gaussjordan: "Método de Gauss-Jordan", cramer: "Regla de Cramer", sysinv: "Matriz inversa" };
          const { steps, solution } = solver(A, b);
          title = labels[op];
          const solText = solution.map((v, i) => `x${i + 1} = ${fmt(v)}`).join("\n");
          html = `<ul class="steps">${steps.map((s) => `<li>${escapeHtml(s)}</li>`).join("")}</ul>
                  <h4>Solución</h4><ul class="steps"><li>${escapeHtml(solText)}</li></ul>`;
          text = steps.join("\n\n") + "\n\nSolución:\n" + solText;
        }
        break;
    }

    out.innerHTML = `<div class="result-card"><h3>${escapeHtml(title)}</h3>${html}</div>`;
    buildResultActions(actions, "Matrices · " + title, text);
    addHistory("Matrices", title, text);

  } catch (e) {
    out.innerHTML = errBox(e.message);
  }
}

// Calcula valores y vectores propios y arma la salida.
function computeEigen(A) {
  const coeffs = characteristicPoly(A);
  const polyStr = coeffs.map((c, i) => {
    const power = coeffs.length - 1 - i;
    const term = power === 0 ? fmt(c) : power === 1 ? `${fmt(c)}λ` : `${fmt(c)}λ^${power}`;
    return (c >= 0 && i > 0 ? "+ " : "") + term;
  }).join(" ");
  const roots = polyRoots(coeffs);

  let valuesText = "", vectorsHtml = "";
  roots.forEach((r, idx) => {
    const lamStr = r.im === 0 ? fmt(r.re) : `${fmt(r.re)} ${r.im >= 0 ? "+" : "−"} ${fmt(Math.abs(r.im))}i`;
    valuesText += `λ${idx + 1} = ${lamStr}\n`;
    if (r.im === 0) {
      const vec = eigenvector(A, r.re);
      if (vec) vectorsHtml += `<p>λ${idx + 1} = ${lamStr} → v = (${vec.map(fmt).join(", ")})</p>`;
    } else {
      vectorsHtml += `<p>λ${idx + 1} = ${lamStr} → vector propio complejo (no mostrado)</p>`;
    }
  });

  const html = `
    <p>Polinomio característico:  det(A − λI) = ${escapeHtml(polyStr)} = 0</p>
    <h4>Valores propios</h4>
    <ul class="steps"><li>${escapeHtml(valuesText.trim())}</li></ul>
    <h4>Vectores propios (para λ reales)</h4>
    ${vectorsHtml || "<p>—</p>"}`;
  const text = "Polinomio característico: " + polyStr + " = 0\n\nValores propios:\n" + valuesText;
  return { title: "Valores y vectores propios de A", html, text };
}


/* =========================================================================
   8. HISTORIAL, EXPORTACIÓN Y EXTRAS
   ========================================================================= */

const HISTORY_KEY = "msp-history";

// Carga el historial desde localStorage.
function getHistory() {
  try { return JSON.parse(localStorage.getItem(HISTORY_KEY)) || []; }
  catch { return []; }
}
// Agrega una entrada al historial.
function addHistory(module, operation, result) {
  const list = getHistory();
  list.unshift({
    module, operation, result,
    date: new Date().toLocaleString("es-ES")
  });
  // Limitar a 100 entradas.
  localStorage.setItem(HISTORY_KEY, JSON.stringify(list.slice(0, 100)));
  renderHistory();
}
// Pinta el historial en su vista.
function renderHistory() {
  const cont = $("#historyList");
  const list = getHistory();
  if (!list.length) { cont.innerHTML = `<p class="empty">No hay operaciones guardadas todavía.</p>`; return; }
  cont.innerHTML = list.map((h) => `
    <div class="history-item">
      <div class="meta">${escapeHtml(h.date)} · ${escapeHtml(h.module)}</div>
      <div class="h-op">${escapeHtml(h.operation)}</div>
      <div class="h-res">${escapeHtml(h.result)}</div>
    </div>`).join("");
}
$("#btnClearHistory").addEventListener("click", () => {
  if (confirm("¿Borrar todo el historial?")) { localStorage.removeItem(HISTORY_KEY); renderHistory(); toast("Historial borrado"); }
});
$("#btnExportHistory").addEventListener("click", () => {
  const list = getHistory();
  if (!list.length) { toast("No hay historial para exportar", true); return; }
  const txt = list.map((h) => `[${h.date}] (${h.module})\n${h.operation}\n${h.result}\n${"-".repeat(40)}`).join("\n\n");
  downloadText("historial-mathsolver.txt", txt);
});

// ---------- Botones de exportación por resultado ----------
function buildResultActions(container, title, text) {
  container.innerHTML = "";
  const mk = (label, handler) => {
    const b = document.createElement("button");
    b.className = "btn"; b.textContent = label; b.addEventListener("click", handler);
    return b;
  };
  container.appendChild(mk("📋 Copiar", () => copyToClipboard(text)));
  container.appendChild(mk("📄 Descargar TXT", () => downloadText("resultado.txt", title + "\n\n" + text)));
  container.appendChild(mk("🖨️ Exportar PDF", () => exportPDF(title, text)));
}

// Copiar al portapapeles.
function copyToClipboard(text) {
  navigator.clipboard.writeText(text)
    .then(() => toast("Copiado al portapapeles"))
    .catch(() => {
      // Respaldo para navegadores antiguos.
      const ta = document.createElement("textarea");
      ta.value = text; document.body.appendChild(ta); ta.select();
      try { document.execCommand("copy"); toast("Copiado al portapapeles"); }
      catch { toast("No se pudo copiar", true); }
      document.body.removeChild(ta);
    });
}

// Descargar texto como archivo.
function downloadText(filename, text) {
  const blob = new Blob([text], { type: "text/plain;charset=utf-8" });
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url; a.download = filename; a.click();
  URL.revokeObjectURL(url);
  toast("Archivo descargado");
}

// Exportar a PDF usando la ventana de impresión del navegador (sin librerías).
function exportPDF(title, text) {
  const win = window.open("", "_blank");
  if (!win) { toast("Permite ventanas emergentes para exportar PDF", true); return; }
  win.document.write(`
    <html><head><title>${escapeHtml(title)}</title>
    <style>
      body{font-family:Arial,sans-serif;padding:40px;color:#111;}
      h1{color:#3a5bff;font-size:20px;}
      pre{background:#f4f6fb;border:1px solid #ddd;border-radius:8px;padding:16px;white-space:pre-wrap;font-size:13px;}
      .foot{margin-top:30px;color:#888;font-size:11px;}
    </style></head>
    <body>
      <h1>MathSolver Pro</h1>
      <h2>${escapeHtml(title)}</h2>
      <pre>${escapeHtml(text)}</pre>
      <div class="foot">Generado el ${new Date().toLocaleString("es-ES")}</div>
      <script>window.onload=function(){window.print();}<\/script>
    </body></html>`);
  win.document.close();
}

// ---------- Teclado matemático virtual ----------
const KEYS = ["7","8","9","/","x","(",
              "4","5","6","*",")","^",
              "1","2","3","-","x^2","√x",
              "0",".","+","pi","e","C",
              "sin(","cos(","tan(","log(","ln(","⌫"];
function buildKeyboard() {
  const kb = $("#mathKeyboard");
  kb.innerHTML = "";
  KEYS.forEach((key) => {
    const b = document.createElement("button");
    b.textContent = key;
    b.addEventListener("click", () => insertKey(key));
    kb.appendChild(b);
  });
}
// Inserta el texto de una tecla en el campo de función.
function insertKey(key) {
  const inp = $("#funcInput");
  if (key === "C") { inp.value = ""; inp.focus(); return; }
  if (key === "⌫") { inp.value = inp.value.slice(0, -1); inp.focus(); return; }
  const map = { "x^2": "^2", "√x": "sqrt(" };
  inp.value += map[key] || key;
  inp.focus();
}


/* =========================================================================
   9. RECONOCIMIENTO DE FUNCIONES DESDE IMAGEN (Tesseract.js OCR)
   -------------------------------------------------------------------------
   Sube una imagen, Tesseract.js (cargado por CDN) reconoce el texto en el
   navegador (sin cuenta ni API key) y se aproxima a la sintaxis del parser.
   El OCR de matemáticas es aproximado: el usuario puede corregir el campo.
   ========================================================================= */

let ocrImageData = null;              // imagen en base64 (data URL)

// Limpia el texto que devuelve el OCR y lo aproxima a la sintaxis del parser.
function cleanOcrText(raw) {
  let s = raw.replace(/\r?\n/g, " ").trim();
  // Símbolos comunes -> operadores estándar.
  s = s.replace(/[×∙·*]/g, "*").replace(/[÷]/g, "/")
       .replace(/[—–−]/g, "-")              // distintos guiones -> menos
       .replace(/,/g, ".");                  // coma decimal -> punto
  // Si viene como "f(x)=..." o "y=...", quedarse con el lado derecho.
  if (s.includes("=")) s = s.split("=").pop();
  // Quitar espacios (la multiplicación implícita la maneja el parser).
  return s.replace(/\s+/g, "").trim();
}

// Lee el archivo seleccionado y muestra una vista previa.
function handleOcrFile(file) {
  if (!file) return;
  const reader = new FileReader();
  reader.onload = (e) => {
    ocrImageData = e.target.result;            // data URL base64
    const img = $("#ocrPreview");
    img.src = ocrImageData;
    img.classList.remove("hidden");
    $("#ocrStatus").innerHTML = "";
  };
  reader.readAsDataURL(file);
}

// Flujo completo: reconocer (Tesseract) -> limpiar -> cargar -> analizar.
async function recognizeImage() {
  const status = $("#ocrStatus");
  if (!ocrImageData) { toast("Selecciona una imagen primero", true); return; }
  // Tesseract se carga por CDN; si no hay internet, no estará disponible.
  if (typeof Tesseract === "undefined") {
    status.innerHTML = errBox("No se pudo cargar Tesseract.js. Revisa tu conexión a internet.");
    return;
  }
  status.innerHTML = `<span class="spinner"></span> Iniciando reconocimiento...`;
  try {
    // Worker en inglés; el logger muestra el progreso de reconocimiento.
    const worker = await Tesseract.createWorker("eng", 1, {
      logger: (m) => {
        if (m.status === "recognizing text")
          status.innerHTML = `<span class="spinner"></span> Reconociendo... ${Math.round(m.progress * 100)}%`;
      }
    });
    const { data } = await worker.recognize(ocrImageData);
    await worker.terminate();

    const rawText = (data && data.text || "").trim();
    if (!rawText) throw new Error("No se reconoció texto en la imagen. Prueba con una foto más nítida.");
    const expr = cleanOcrText(rawText);

    status.innerHTML = `
      <div class="ocr-result">
        <div>Texto reconocido: <code>${escapeHtml(rawText.replace(/\s+/g, " "))}</code></div>
        <div>Expresión: <code>${escapeHtml(expr)}</code></div>
        <p class="hint">El OCR es aproximado. Revisa y corrige el campo f(x) si hace falta.</p>
      </div>`;

    // Cargar siempre la expresión para que el usuario pueda corregirla.
    $("#funcInput").value = expr;

    // Validar que el parser la entienda; si no, pedir corrección manual.
    try { parse(expr); }
    catch (e) {
      status.innerHTML += errBox("Ajusta la expresión manualmente: " + e.message);
      toast("Revisa la expresión en el campo f(x)", true);
      return;
    }

    toast("Texto reconocido ✓");
    analyzeFunction();                          // resuelve automáticamente
  } catch (err) {
    status.innerHTML = errBox(err.message);
  }
}


/* =========================================================================
   INICIALIZACIÓN
   ========================================================================= */
function init() {
  buildKeyboard();
  rebuildA(); rebuildB(); rebuildVecB();
  renderHistory();

  // Eventos del módulo de funciones.
  $("#btnAnalyze").addEventListener("click", analyzeFunction);
  $("#btnRedraw").addEventListener("click", () => { if (lastFunctionAST) drawGraph(); });
  $("#funcInput").addEventListener("keydown", (e) => { if (e.key === "Enter") analyzeFunction(); });
  $$(".chip").forEach((c) => c.addEventListener("click", () => {
    $("#funcInput").value = c.dataset.ex; analyzeFunction();
  }));

  // Eventos del reconocimiento por imagen (Tesseract.js OCR).
  $("#ocrFile").addEventListener("change", (e) => handleOcrFile(e.target.files[0]));
  $("#btnOcr").addEventListener("click", recognizeImage);
}
document.addEventListener("DOMContentLoaded", init);
