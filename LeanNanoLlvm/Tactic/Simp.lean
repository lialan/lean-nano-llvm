import Lean.Meta.Tactic.Simp.RegisterCommand

/-! ### Layered `simp` Attributes for LLVM Formalization

- `simp_llvm`     : Pure LLVM value, poison, bitvector, and integer-operation algebra.
- `simp_wellform` : AST, definition, and argument well-formedness predicates.
- `simp_step`     : Small-step machine, frame, register-map, and leaf-expression reductions
                    (intentionally excludes `initCallConfig` / `mkEntryFrame` so call-entry
                    rewrite lemmas apply cleanly).
-/

/-- Run `x` with the Lean v4.28 definitional-equality behavior: implicit arguments and the types of
    metavariable assignments are checked at `default` transparency. Lean v4.36 checks them at the
    current transparency (`backward.isDefEq.respectTransparency`). The goals of the LLVM tactics
    mix `IntW w` with `PoisonOr (BitVec w)` (`IntW` is a plain `def`), which only agree at
    `default` transparency. -/
def LeanNanoLlvm.withLegacyDefEq {m : Type → Type} [Lean.MonadWithOptions m] {α : Type}
    (x : m α) : m α :=
  Lean.withOptions (fun o => (o.setBool `backward.isDefEq.respectTransparency false).setBool
    `backward.isDefEq.respectTransparency.types false) x

register_simp_attr simp_llvm
register_simp_attr simp_wellform
register_simp_attr simp_step

/-! ### Convenience Tactics -/

/-- Simplify pure LLVM value, poison, and integer-operation expressions using `simp_llvm`. -/
syntax "llvm_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| llvm_simp) =>
    `(tactic| set_option backward.isDefEq.respectTransparency false in set_option backward.isDefEq.respectTransparency.types false in simp [simp_llvm])
  | `(tactic| llvm_simp [$ls,*]) =>
    `(tactic| set_option backward.isDefEq.respectTransparency false in set_option backward.isDefEq.respectTransparency.types false in simp [simp_llvm, $ls,*])
  | `(tactic| llvm_simp $loc:location) =>
    `(tactic| set_option backward.isDefEq.respectTransparency false in set_option backward.isDefEq.respectTransparency.types false in simp [simp_llvm] $loc:location)
  | `(tactic| llvm_simp [$ls,*] $loc:location) =>
    `(tactic| set_option backward.isDefEq.respectTransparency false in set_option backward.isDefEq.respectTransparency.types false in simp [simp_llvm, $ls,*] $loc:location)

/-- Simplify well-formedness obligations (`WellFormed`, `ArgValuesWellFormed`, etc.) using `simp_wellform`. -/
syntax "llvm_wf" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| llvm_wf) =>
    `(tactic| set_option backward.isDefEq.respectTransparency false in set_option backward.isDefEq.respectTransparency.types false in simp [simp_wellform])
  | `(tactic| llvm_wf [$ls,*]) =>
    `(tactic| set_option backward.isDefEq.respectTransparency false in set_option backward.isDefEq.respectTransparency.types false in simp [simp_wellform, $ls,*])
  | `(tactic| llvm_wf $loc:location) =>
    `(tactic| set_option backward.isDefEq.respectTransparency false in set_option backward.isDefEq.respectTransparency.types false in simp [simp_wellform] $loc:location)
  | `(tactic| llvm_wf [$ls,*] $loc:location) =>
    `(tactic| set_option backward.isDefEq.respectTransparency false in set_option backward.isDefEq.respectTransparency.types false in simp [simp_wellform, $ls,*] $loc:location)

/-- Simplify small-step machine, frame, register-map, and leaf-evaluation terms using `simp_step`. -/
syntax "llvm_step" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| llvm_step) =>
    `(tactic| set_option backward.isDefEq.respectTransparency false in set_option backward.isDefEq.respectTransparency.types false in simp [simp_step])
  | `(tactic| llvm_step [$ls,*]) =>
    `(tactic| set_option backward.isDefEq.respectTransparency false in set_option backward.isDefEq.respectTransparency.types false in simp [simp_step, $ls,*])
  | `(tactic| llvm_step $loc:location) =>
    `(tactic| set_option backward.isDefEq.respectTransparency false in set_option backward.isDefEq.respectTransparency.types false in simp [simp_step] $loc:location)
  | `(tactic| llvm_step [$ls,*] $loc:location) =>
    `(tactic| set_option backward.isDefEq.respectTransparency false in set_option backward.isDefEq.respectTransparency.types false in simp [simp_step, $ls,*] $loc:location)
