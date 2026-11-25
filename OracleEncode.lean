import Core
import Closure
import Relativization

/-!
# OracleEncode —— 相對化機器到字串的**满像編碼**（Level 3A 對角化的索引基礎）

## 為什麼用字串而不是 `ℕ` 作索引
對角化构造的「階段」本來就是依 oracle 的定義域（字串）增長的；用 `List Bool` 當索引
可完全**結構化遞迴**，不需要 `Nat` 配對編碼（避免整除/次進位算術）。
由本檔的 `decodeOProg` 满像性即可對每一台相對化機器取一個索引字串。

## 碼法（全部自我定界，串接可唯一重組）
* `Nat`：`natEnc 0 = [false]`、`natEnc (k+1) = true ⌢ natEnc k`（前綴碼，解析器 `decNat`）
* 有限欄位（`Option Sym`、`Bool`、`Move`）：固定長度碼 + 預設值解析器
* `Trans`：依固定欄位順序串接
* `Program`：`nil` 標記 `[false]`、`cons` 標記 `true ⌢ encTrans t ⌢ encProg l`
* `OracleProgram`：`encProg p ⌢ natEnc qQ ⌢ natEnc qT ⌢ natEnc qF`

本檔核心定理：`exists_decOProg : ∀ op, ∃ s, decodeOProg s = op`（满像性）。
-/

namespace PNPFrontier

-- ───────────────────────── 1. Nat 的前綴碼 ─────────────────────────

def natEnc : Nat → List Bool
  | 0 => [false]
  | k + 1 => true :: natEnc k

def decNat : List Bool → Nat × List Bool
  | [] => (0, [])
  | (false :: t) => (0, t)
  | (true :: t) => ((decNat t).1 + 1, (decNat t).2)

theorem decNat_enc (k : Nat) : ∀ s : List Bool, decNat (natEnc k ++ s) = (k, s) := by
  intro s
  induction k with
  | zero => simp [natEnc, decNat]
  | succ k ih =>
      show decNat (true :: (natEnc k ++ s)) = (k + 1, s)
      rw [show decNat (true :: (natEnc k ++ s)) =
            ((decNat (natEnc k ++ s)).1 + 1, (decNat (natEnc k ++ s)).2) from rfl, ih]

-- ───────────────────────── 2. 有限欄位的固定長度碼 ─────────────────────────

/-- `Option Sym`（轉換表的讀取欄位）共四個值，以兩碼元編碼 -/
def encOptSym : Option Sym → List Bool
  | none => [false, false]
  | (some none) => [false, true]
  | (some (some false)) => [true, false]
  | (some (some true)) => [true, true]

def decOptSym : List Bool → Option Sym × List Bool
  | (false :: false :: t) => (none, t)
  | (false :: true :: t) => ((some none), t)
  | (true :: false :: t) => ((some (some false)), t)
  | (true :: true :: t) => ((some (some true)), t)
  | _ => (none, [])

theorem decOptSym_enc : ∀ (v : Option Sym) (s : List Bool), decOptSym (encOptSym v ++ s) = (v, s) := by
  intro v s
  cases v with
  | none => simp [encOptSym, decOptSym]
  | some h =>
    cases h with
    | none => simp [encOptSym, decOptSym]
    | some b => cases b <;> simp [encOptSym, decOptSym]

def encBool : Bool → List Bool
  | false => [false, true]
  | true => [true, true]

def decBool : List Bool → Bool × List Bool
  | (false :: true :: t) => (false, t)
  | (true :: true :: t) => (true, t)
  | (_ :: _ :: t) => (false, t)
  | _ => (false, [])

theorem decBool_enc : ∀ (v : Bool) (s : List Bool), decBool (encBool v ++ s) = (v, s) := by
  intro v s
  cases v <;> simp [encBool, decBool]

def encMove : Move → List Bool
  | Move.R => [false, false]
  | Move.N => [false, true]
  | Move.L => [true, false]

def decMove : List Bool → Move × List Bool
  | (false :: false :: t) => (Move.R, t)
  | (false :: true :: t) => (Move.N, t)
  | (true :: false :: t) => (Move.L, t)
  | (_ :: _ :: t) => (Move.R, t)
  | _ => (Move.R, [])

theorem decMove_enc : ∀ (v : Move) (s : List Bool), decMove (encMove v ++ s) = (v, s) := by
  intro v s
  cases v <;> simp [encMove, decMove]

-- ───────────────────────── 3. `Trans` 的碼（固定欄位順序） ─────────────────────────

/-- 欄位順序：a, b, d, mx, my, mw, wd, q, q' -/
def encTrans : Trans → List Bool
  | tr => encOptSym tr.a ++ encOptSym tr.b ++ encOptSym tr.d ++ encBool tr.mx ++ encBool tr.my
      ++ encMove tr.mw ++ encOptSym tr.wd ++ natEnc tr.q ++ natEnc tr.q'

def decTrans (s : List Bool) : Trans × List Bool :=
  let a := decOptSym s
  let b := decOptSym a.2
  let d := decOptSym b.2
  let mx := decBool d.2
  let my := decBool mx.2
  let mw := decMove my.2
  let wd := decOptSym mw.2
  let q := decNat wd.2
  let q' := decNat q.2
  ({ q := q.1, a := a.1, b := b.1, d := d.1, q' := q'.1, mx := mx.1, my := my.1,
     mw := mw.1, wd := wd.1 },
    q'.2)

theorem decTrans_ok : ∀ (tr : Trans) (s : List Bool), decTrans (encTrans tr ++ s) = (tr, s) := by
  intro tr s
  cases tr
  simp [encTrans, decTrans, decOptSym_enc, decBool_enc, decMove_enc, decNat_enc]

-- ───────────────────────── 4. Program 的碼（筆數作 fuel，完全正則） ─────────────────────────

def encProgOf : List Trans → List Bool
  | [] => []
  | (tr :: l) => encTrans tr ++ encProgOf l

/-- 碼：轉換筆數（前綴碼）並接各轉換的碼 -/
def encProgFull (p : List Trans) : List Bool := natEnc p.length ++ encProgOf p

def decProgFuel : Nat → List Bool → Program × List Bool
  | 0, s => ([], s)
  | fuel + 1, s =>
      let r := decTrans s
      let r2 := decProgFuel fuel r.2
      (r.1 :: r2.1, r2.2)

def decProgOfOf (s : List Bool) : Program × List Bool :=
  (decProgFuel (decNat s).1 (decNat s).2)

theorem decNat_fst_enc (k : Nat) : (decNat (natEnc k)).1 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show natEnc (k + 1) = true :: natEnc k from rfl]
      show (decNat (natEnc k)).1 + 1 = k + 1
      rw [ih]

theorem decProgFuel_zero (s : List Bool) : decProgFuel 0 s = ([], s) := rfl

theorem decProgFuel_succ (k : Nat) (s : List Bool) :
    decProgFuel (k + 1) s =
      ((decTrans s).1 :: (decProgFuel k (decTrans s).2).1, (decProgFuel k (decTrans s).2).2) := rfl

theorem decProgFuel_enc : ∀ (p : List Trans) (s : List Bool),
      decProgFuel p.length (encProgOf p ++ s) = (p, s) := by
  intro p
  induction p with
  | nil => intro s; exact decProgFuel_zero s
  | cons tr l ih =>
      intro s
      have hE : (encProgOf (tr :: l) ++ s) = encTrans tr ++ (encProgOf l ++ s) := by
        simp [encProgOf]
      rw [hE]
      show decProgFuel (l.length + 1) (encTrans tr ++ (encProgOf l ++ s)) = (tr :: l, s)
      rw [decProgFuel_succ, decTrans_ok, ih]

theorem decProgOfOf_enc : ∀ (p : List Trans) (s : List Bool),
      decProgOfOf (encProgFull p ++ s) = (p, s) := by
  intro p s
  simp only [decProgOfOf, encProgFull, List.append_assoc, decNat_enc, decProgFuel_enc]

-- ───────────────────────── 5. OracleProgram 的碼与满像性 ─────────────────────────

def parseQ1 (s : List Bool) : Nat × List Bool := decNat (decProgOfOf s).2
def parseQ2 (s : List Bool) : Nat × List Bool := decNat (parseQ1 s).2
def parseQ3 (s : List Bool) : Nat × List Bool := decNat (parseQ2 s).2

def decodeOProg (s : List Bool) : OracleProgram :=
  { prog := (decProgOfOf s).1, qQ := (parseQ1 s).1,
    qT := (parseQ2 s).1, qF := (parseQ3 s).1 }

def encOProg : OracleProgram → List Bool
  | op => encProgFull op.prog ++ natEnc op.qQ ++ natEnc op.qT ++ natEnc op.qF

theorem decodeOProg_enc (p : List Trans) (qQ qT qF : Nat) :
    decodeOProg (encProgFull p ++ (natEnc qQ ++ (natEnc qT ++ natEnc qF)))
      = { prog := p, qQ := qQ, qT := qT, qF := qF } := by
  have hp := decProgOfOf_enc p (natEnc qQ ++ (natEnc qT ++ natEnc qF))
  have hq1 := decNat_enc qQ (natEnc qT ++ natEnc qF)
  have hq2 := decNat_enc qT (natEnc qF)
  have hq3 := decNat_enc qF []
  simp only [decodeOProg, parseQ1, parseQ2, parseQ3, hp, hq1, hq2, decNat_fst_enc]

/-- 满像性：每台相對化機器都有一個索引字串 -/
theorem exists_decOProg : ∀ (op : OracleProgram), ∃ s : List Bool, decodeOProg s = op := by
  intro op
  cases op with
  | mk p qQ qT qF =>
      exact ⟨encProgFull p ++ (natEnc qQ ++ (natEnc qT ++ natEnc qF)), decodeOProg_enc p qQ qT qF⟩

-- ───────────────────────── 6. 對角化索引：機器 + 多項式界的成對列舉 ─────────────────────────

theorem decProgOfOf_fst (p : List Trans) (s : List Bool) :
      (decProgOfOf (encProgFull p ++ s)).1 = p := by
  rw [decProgOfOf_enc]

theorem decProgOfOf_snd (p : List Trans) (s : List Bool) :
      (decProgOfOf (encProgFull p ++ s)).2 = s := by
  rw [decProgOfOf_enc]

theorem parseQ1_gen (p : List Trans) (qQ qT qF : Nat) (s : List Bool) :
      parseQ1 (encProgFull p ++ (natEnc qQ ++ (natEnc qT ++ (natEnc qF ++ s))))
      = (qQ, natEnc qT ++ (natEnc qF ++ s)) := by
  unfold parseQ1
  rw [decProgOfOf_snd, decNat_enc]

theorem parseQ2_gen (p : List Trans) (qQ qT qF : Nat) (s : List Bool) :
      parseQ2 (encProgFull p ++ (natEnc qQ ++ (natEnc qT ++ (natEnc qF ++ s))))
      = (qT, natEnc qF ++ s) := by
  unfold parseQ2
  rw [parseQ1_gen, decNat_enc]

theorem parseQ3_gen (p : List Trans) (qQ qT qF : Nat) (s : List Bool) :
      parseQ3 (encProgFull p ++ (natEnc qQ ++ (natEnc qT ++ (natEnc qF ++ s))))
      = (qF, s) := by
  unfold parseQ3
  rw [parseQ2_gen, decNat_enc]

/-- 含剩餘字串的解析器 -/
def decOProgTail (s : List Bool) : OracleProgram × List Bool :=
  ({ prog := (decProgOfOf s).1, qQ := (parseQ1 s).1,
     qT := (parseQ2 s).1, qF := (parseQ3 s).1 },
    (parseQ3 s).2)

theorem decOProgTail_gen (p : List Trans) (qQ qT qF : Nat) (s : List Bool) :
      decOProgTail (encProgFull p ++ (natEnc qQ ++ (natEnc qT ++ (natEnc qF ++ s))))
      = ({ prog := p, qQ := qQ, qT := qT, qF := qF }, s) := by
  simp [decOProgTail, decProgOfOf_fst, parseQ1_gen, parseQ2_gen, parseQ3_gen]

def encOPair : OracleProgram × Nat × Nat → List Bool
  | (op, c, k) => encOProg op ++ (natEnc c ++ natEnc k)

def decOPairOf (s : List Bool) : OracleProgram × Nat × Nat :=
  ((decOProgTail s).1, (decNat (decOProgTail s).2).1,
    (decNat (decNat (decOProgTail s).2).2).1)

theorem decOPairOf_enc (op : OracleProgram) (c k : Nat) :
      decOPairOf (encOPair (op, c, k)) = (op, c, k) := by
  cases op with
  | mk p qQ qT qF =>
      simp [encOPair, encOProg, decOPairOf, decOProgTail_gen, decNat_enc, decNat_fst_enc]

/-- 成對列舉的满像性：每台機器與每組多項式界參數都有一個索引字串 -/
theorem exists_decOPair : ∀ z : OracleProgram × Nat × Nat,
      ∃ s : List Bool, decOPairOf s = z := by
  intro z
  cases z with
  | mk op b =>
      cases b with
      | mk c k =>
          refine ⟨encOPair (op, c, k), ?_⟩
          exact decOPairOf_enc op c k

end PNPFrontier
