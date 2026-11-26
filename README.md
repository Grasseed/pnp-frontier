# pnp-frontier

**A zero-dependency Pure Lean 4 formalization of classical computational complexity theory culminating in the full Baker–Gill–Solovay (BGS) Relativization Theorem (`bgs_full : BGS_Theorem oracleWorld`) and an interface-free Polynomial Hierarchy Collapse Theorem (`ph_collapse_of_pvsNP`), with zero custom axioms and zero `sorryAx` across all proved theorems.**

> **繁體中文摘要**：這是一個**完全零外部依賴（0 Mathlib）**的純 Lean 4 計算複雜度理論形式化專案，包含 **13 個核心模組、15,338 行程式碼、747 個 `theorem`/`lemma` 宣告（其中 746 個經 Lean 4 Kernel 零 `sorryAx` 驗證，僅 `Frontier.lean:65` 保留 `P vs NP` 開放猜想佔位符）**。本專案從多帶圖靈機底層語義出發，完整驗證了 `P`/`NP`/`coNP` 閉包性、`P ⊊ EXP`、`SAT ↔ 3-SAT` 歸約、**無介面假設的多項式階層坍縮（`P = NP → PH ⊆ P`）**，以及完整的 **1975 年 Baker–Gill–Solovay（BGS）相對化障礙雙向定理（`BGS_separation` 與 `bgs_collapsing` 合併為 `bgs_full`）**。

---

## Key Verified Results

### 1. Full Baker–Gill–Solovay Relativization Theorem (`OracleDiag.lean`, `OracleCollapse.lean`)

```lean
PNPFrontier.BGS_separation :
  ∃ (B : Oracle) (L : Language), PNPFrontier.InNP_rel B L ∧ ¬ PNPFrontier.InP_rel B L

PNPFrontier.bgs_collapsing : BGS_collapsing

PNPFrontier.bgs_full : BGS_Theorem oracleWorld
```

Verified directly by the Lean 4 kernel (`#print axioms`):

```text
'PNPFrontier.BGS_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'PNPFrontier.searchReduce_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'PNPFrontier.bgs_collapsing' depends on axioms: [propext, Classical.choice, Quot.sound]
'PNPFrontier.bgs_full' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2. Interface-Free Polynomial Hierarchy Collapse (`PolyHierarchy.lean`, `TapeOps.lean`)

```lean
PNPFrontier.ph_collapse_of_pvsNP (h : PvsNP) :
  ∀ k R, InPHs k R → InP (fun x => R x [])
```

`TapeOps.lean` constructs concrete multi-tape Turing machines (`blankY_proof` and `existsClosed_of_pvsNP`) to instantiate `PHModel` directly from `PvsNP`, eliminating all abstract tape-interface assumptions:

```text
'PNPFrontier.blankY_proof' depends on axioms: [propext, Quot.sound]
'PNPFrontier.existsClosed_of_pvsNP' depends on axioms: [propext, Classical.choice, Quot.sound]
'PNPFrontier.ph_collapse_of_pvsNP' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Verification Guarantees

- **Zero external dependencies**: No Mathlib required (`lake build` compiles all 28 jobs cleanly from scratch).
- **Zero custom axioms**: Every proved theorem depends solely on Lean 4 standard axioms (`propext`, `Classical.choice`, `Quot.sound`) or a strict subset thereof.
- **Zero `sorry` across all proved theorems**: The sole `sorry` in the entire repository is the intentionally marked open Millennium Prize conjecture `p_eq_np_conjecture : PvsNP` in `Frontier.lean:65`.

---

## AI-Assisted Formalization Disclosure

In the spirit of full transparency, this repository was built through human-guided multi-model collaboration, with the **Lean 4 kernel (`lake build` & `#print axioms`)** serving as the sole ground-truth verifier:

- **`Qwen3.8 Flash Next IQ3_S`** (local 3-bit quantized open-weight model): Independently authored and iterated the L0–L1 complexity foundations (`Core` through `SatReductions`), the L2 hierarchy framework (`PolyHierarchy.lean`), L3A (`BGS_separation` in `Relativization`, `OracleEncode`, `FinCount`, `OracleDiag`), and the main body of L3B (`OracleCollapse.lean`, including `collapseA` and the lower-bound arithmetic lemmas).
- **`Inkling 2 Mini (SQ-20)`** (local open-weight model on Mac): Served as a parallel local subagent during L3B (`OracleCollapse.lean`), independently proving the 490-line polynomial upper-bound arithmetic suite (`machine_timeB` and 8 supporting upper-bound theorems, zero `sorryAx`).
- **`Gemini 4 Neon (Medium)`**: Executed the final-stage completion and polishing, including finishing the remaining L3B `bgs_full` proof gaps in `OracleCollapse.lean`, implementing the full 6,796-line interface-free Turing machine tape construction in `TapeOps.lean` (`ph_collapse_of_pvsNP`), performing full-project build/axiom verification, and updating `README.md` / `NEXT_STEPS.md`.
- **`Gemini 4 Neon (High)`**: Served as the planning, architectural decomposition, and verification-review model during the final completion phase.
- **Honest scope**: This repository does **not** claim to solve `P vs NP`. It formalizes classical complexity foundations, the Polynomial Hierarchy collapse theorem, and the 1975 Baker–Gill–Solovay relativization barrier (`∃ A, NP^A ⊆ P^A` and `∃ B, P^B ≠ NP^B`).

---

## Module Overview (13 Core Modules / 15,338 lines / 747 `theorem` & `lemma` declarations)

| Module | Lines | Theorems/Lemmas | Core Verified Contents (Zero `sorryAx` except `Frontier.lean:65`) |
|---|---:|---:|---|
| `Core.lean` | 314 | 20 | Multi-tape Turing machine over `Sym := Option Bool`, `Poly` (with `poly_comp`), `Exp`, `InP`, `InNP`, `InCoNP`, `InEXP`, `p_subset_np`, `p_subset_exp`, `inP_isEmpty` |
| `Closure.lean` | 392 | 43 | `inP_compl` (`P` closed under complement), `p_subset_coNP`, `p_subset_np_inter_coNP`, `np_eq_coNP_of_p_eq_np` (`P = NP → NP = coNP`) |
| `Reductions.lean` | 93 | 7 | `PolyMap`, `PolyReduces` (reflexivity & transitivity), `NPHard`, `NPComplete`, `p_eq_np_iff_npComplete_inP` |
| `Hierarchy.lean` | 50 | 2 | Diagonalization over abstract `DiagSimulator` interface → **`p_strict_subset_exp` (`P ⊊ EXP`)** |
| `Frontier.lean` | 77 | 3 | `CNF` / `SAT` structures, `OracleWorld`, `BGS_Theorem`, and the sole intentionally marked open conjecture `p_eq_np_conjecture : PvsNP := sorry` (line 65) |
| `SatReductions.lean` | 843 | 48 | Structural 3-CNF reduction `to3CNF`, `IsCNF3_to3CNF`, polynomial size bounds, and **`sat_to3CNF : Satisfiable f ↔ Satisfiable (to3CNF f)`** |
| `PolyHierarchy.lean` | 204 | 10 | Polynomial Hierarchy (`InP2R`, `PHRel`, `InPHs k`), `PHModel` interface, `propBool_true`, and **`ph_collapse`** |
| `TapeOps.lean` | 6,796 | 189 | Concrete multi-tape encodings & subprogram combinators (`simWorkProg_run`, `polyBuildProg_run`, `pairEmitROBitsProg_run`, `evalPadProg_halt_1_2`), **`blankY_proof`**, **`existsClosed_of_pvsNP`**, `phModelOfPvsNP`, and **`ph_collapse_of_pvsNP`** |
| `Relativization.lean` | 265 | 16 | Concrete oracle TM semantics (`Oracle`, `OracleProgram`, `runO`, `InP_rel`, `InNP_rel`), `p_subset_np_rel`, `oracleWorld`, and query-length bound **`queryLen_bound_init`** |
| `OracleEncode.lean` | 269 | 20 | Self-delimiting prefix encoding of `(OracleProgram × Nat × Nat)` and surjectivity **`exists_decOPair`** (enumerating all polynomial-time oracle machines) |
| `FinCount.lean` | 408 | 32 | Finite partial oracle tables (`FinOr`, `valOf`, `presents`, `addIfAbsent`, `addMany`, `lockAll`), binary enumeration `allStrs` (`length_allStrs = 2^n`), and **`exists_not_mem_of_len_lt`** |
| `OracleDiag.lean` | 1,724 | 113 | Online query-recording simulation `runOnline`, stage-by-stage diagonalization `diagOracle`, diagonal language `L_diagOracle`, and **`BGS_separation` (`∃ B L, InNP_rel B L ∧ ¬ InP_rel B L`)** |
| `OracleCollapse.lean` | 3,903 | 244 | Query-driven collapsing oracle machine & search-to-decision reduction (`searchReduce_proof`), **`bgs_collapsing`**, and full **`bgs_full : BGS_Theorem oracleWorld`** |

*(Note: 15,338 lines and 747 `theorem`/`lemma` declarations reflect the 13 library roots defined in `lakefile.lean`; 746 declarations are proved without `sorryAx`, and 1 declaration—`Frontier.lean:65`—holds the open conjecture.)*

---

## Quick Start & Verification

Requires Lean 4 (managed via `elan`):

```bash
git clone https://github.com/Grasseed/pnp-frontier.git
cd pnp-frontier
lake build
```

To independently inspect the types and axiom dependencies of the main theorems:

```bash
lake env lean --stdin <<'EOF'
import OracleCollapse
import TapeOps
#check @PNPFrontier.BGS_separation
#check @PNPFrontier.bgs_full
#check @PNPFrontier.ph_collapse_of_pvsNP
#print axioms PNPFrontier.BGS_separation
#print axioms PNPFrontier.bgs_full
#print axioms PNPFrontier.ph_collapse_of_pvsNP
EOF
```

Expected output:

```text
PNPFrontier.BGS_separation : ∃ B L, PNPFrontier.InNP_rel B L ∧ ¬PNPFrontier.InP_rel B L
PNPFrontier.bgs_full : PNPFrontier.BGS_Theorem PNPFrontier.oracleWorld
PNPFrontier.ph_collapse_of_pvsNP : PNPFrontier.PvsNP → ∀ (k : Nat) (R : PNPFrontier.Rel), PNPFrontier.InPHs k R → PNPFrontier.InP fun x => R x []
'PNPFrontier.BGS_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'PNPFrontier.bgs_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'PNPFrontier.ph_collapse_of_pvsNP' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## License

[MIT](./LICENSE)
