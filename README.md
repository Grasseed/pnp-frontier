# pnp-frontier

**A zero-dependency Pure Lean 4 formalization of classical computational complexity theory culminating in the Baker–Gill–Solovay (BGS) Relativization Separation Theorem (`∃ B L, InNP_rel B L ∧ ¬ InP_rel B L`), with zero custom axioms and zero `sorryAx`.**

> **繁體中文摘要**：這是一個**完全零外部依賴（0 Mathlib）**的純 Lean 4 計算複雜度理論形式化專案，共 **11 個核心模組、4,587 行程式碼、312 個經 Lean 4 Kernel 機器驗證的定理與引理**，從零建立多帶圖靈機、`P`/`NP`/`coNP` 閉包、Karp 歸約、`SAT → 3-SAT`、多項式階層（PH）坍縮、神諭圖靈機編碼枚舉，最終零 `sorry`、零自訂公理完整證明 **Baker–Gill–Solovay（BGS）相對化分離定理 `BGS_separation`**。

---

## Key Verified Result

```lean
PNPFrontier.BGS_separation :
  ∃ (B : Oracle) (L : Language), PNPFrontier.InNP_rel B L ∧ ¬ PNPFrontier.InP_rel B L
```

Verified directly by the Lean 4 kernel (`#print axioms PNPFrontier.BGS_separation`):

```text
'PNPFrontier.BGS_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Zero external dependencies** (no Mathlib required; builds from scratch in seconds).
- **Zero custom axioms** (only Lean 4 standard axioms: `propext`, `Classical.choice`, `Quot.sound`).
- **Zero `sorry` across all proved theorems** (the sole `sorry` in the entire repository is the intentionally marked open Millennium Prize conjecture `p_eq_np_conjecture : PvsNP` in `Frontier.lean:65`).

---

## AI-Assisted Formalization Disclosure

In the spirit of full transparency:
- All Lean 4 formalization and proofs in this repository (4,587 lines, 312 theorems/lemmas) were **independently written and iterated by the local open-weight model `Qwen3.8 Flash Next IQ3_S`** (3-bit quantization, running locally via agentic workflow), guided and audited by a software engineer using the **Lean 4 kernel (`lake build` & `#print axioms`)** as the sole ground-truth verifier.
- **Honest scope**: This repository does **not** claim to solve `P vs NP`. It formalizes classical complexity foundations and the 1975 Baker–Gill–Solovay separation barrier (`∃ B, P^B ≠ NP^B`).

---

## Module Overview (4,587 lines / 312 verified theorems & lemmas)

| Module | Lines | Core Verified Theorems (Zero `sorryAx`) |
|---|---:|---|
| `Core.lean` | 314 | Multi-tape Turing machine over `Sym := Option Bool`, `Poly` (with composition `poly_comp`), `Exp`, `InP`, `InNP`, `InCoNP`, `InEXP`, `p_subset_np`, `p_subset_exp`, `inP_isEmpty` |
| `Closure.lean` | 392 | `inP_compl` (`P` closed under complement), `p_subset_coNP`, `p_subset_np_inter_coNP`, `np_eq_coNP_of_p_eq_np` (`P = NP → NP = coNP`) |
| `Reductions.lean` | 93 | `PolyMap`, `PolyReduces` (reflexivity & transitivity), `NPHard`, `NPComplete`, `p_eq_np_iff_npComplete_inP` |
| `Hierarchy.lean` | 50 | Diagonalization over abstract `DiagSimulator` interface → **`p_strict_subset_exp` (`P ⊊ EXP`)** |
| `Frontier.lean` | 77 | `CNF` / `SAT` structures, `OracleWorld`, `BGS_Theorem`, and the sole intentionally marked open conjecture `p_eq_np_conjecture : PvsNP := sorry` |
| `SatReductions.lean` | 843 | Structural 3-CNF reduction `to3CNF`, `IsCNF3_to3CNF`, polynomial size bounds, and **`sat_to3CNF : Satisfiable f ↔ Satisfiable (to3CNF f)`** |
| `PolyHierarchy.lean` | 199 | Polynomial Hierarchy (`InP2R`, `PHRel`, `InPHs k`) and **`ph_collapse`** (relative to the explicit `PHModel` tape-manipulation interface) |
| `Relativization.lean` | 229 | Concrete oracle Turing machine semantics (`Oracle`, `OracleProgram`, `runO`, `InP_rel`, `InNP_rel`), **`p_subset_np_rel` (`P^O ⊆ NP^O`)**, and query-length bound **`queryLen_bound_init`** |
| `OracleEncode.lean` | 269 | Self-delimiting prefix encoding of `(OracleProgram × Nat × Nat)` and surjectivity **`exists_decOPair`** (enumerating all polynomial-time oracle machines) |
| `FinCount.lean` | 408 | Finite partial oracle tables (`FinOr`, `valOf`, `presents`, `addIfAbsent`, `addMany`, `lockAll`), exact binary string enumeration `allStrs` (`length_allStrs = 2^n`), and pigeonhole lemma **`exists_not_mem_of_len_lt`** |
| `OracleDiag.lean` | 1,704 | Online query-recording simulation `runOnline`, Oracle Agreement lemma, stage-by-stage diagonalization `stageOf'`, limit oracle `diagB`, diagonal language `L_len`, **`L_len ∉ P^diagB`**, **`L_len ∈ NP^diagB`**, and **`BGS_separation`** |

---

## Quick Start & Verification

Requires Lean 4 (managed via `elan`):

```bash
git clone https://github.com/Grasseed/pnp-frontier.git
cd pnp-frontier
lake build
```

To independently inspect the exact type and axiom dependencies of `BGS_separation`:

```bash
lake env lean --stdin <<'EOF'
import OracleDiag
#check @PNPFrontier.BGS_separation
#print axioms PNPFrontier.BGS_separation
EOF
```

Expected output:

```text
PNPFrontier.BGS_separation : ∃ B L, PNPFrontier.InNP_rel B L ∧ ¬PNPFrontier.InP_rel B L
'PNPFrontier.BGS_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## License

[MIT](./LICENSE)
