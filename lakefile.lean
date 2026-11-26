import Lake
open Lake DSL

package pnp_frontier

@[default_target]
lean_lib PnpFrontier where
  roots := #[`Core, `Closure, `Reductions, `Hierarchy, `Frontier, `SatReductions, `PolyHierarchy, `Relativization, `OracleEncode, `FinCount, `OracleDiag, `OracleCollapse, `TapeOps]
  leanOptions := #[⟨`linter.unusedSimpArgs, false⟩]
