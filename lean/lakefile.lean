import Lake
open Lake DSL

package «CliffordNMin7» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «CliffordNMin7» where
  roots := #[`CliffordNMin7]
