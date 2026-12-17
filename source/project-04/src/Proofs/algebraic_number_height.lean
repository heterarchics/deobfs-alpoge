import Proofs.empty_module_15
import Proofs.algebraic_height_dependence
import Proofs.iterated_power_vanishing
import Proofs.valuation_pullback_scaling
import Proofs.empty_module_3
import Proofs.transcendence_degree_ideal
import Proofs.derivation_quotient_integral
import Proofs.aeval_shift_derivatives
import Proofs.finite_place_norm_bounds
import Proofs.iterated_eval_vanishing
set_option autoImplicit false
open Polynomial Filter IntermediateField E291425
open scoped ENNReal
noncomputable section
namespace algebraic_height_dependence

def ht_power_le_one (a : algebraic_closure_Q_ideal_saturation_main_theorems) : ℝ := reduction_valuation_roth.abs_log_height ![1, a]

def valuation_compatibility_ideal_transform : Prop := ∀ (E L : Type) [Field E] [Algebra algebraic_closure_Q_ideal_saturation_main_theorems E] [transcendental_extension_class_derivation_conductor_valuation algebraic_closure_Q_ideal_saturation_main_theorems E] [Field L] [Algebra algebraic_closure_Q_ideal_saturation_main_theorems L] [transcendental_extension_class_derivation_conductor_valuation algebraic_closure_Q_ideal_saturation_main_theorems L]
  (φ : E →ₐ[algebraic_closure_Q_ideal_saturation_main_theorems] L) (w : surjective_valuation_structure algebraic_closure_Q_ideal_saturation_main_theorems L),
  (∀ s : Set L, φ.fieldRange ⊔ adjoin algebraic_closure_Q_ideal_saturation_main_theorems s = ⊤ → (∀ a ∈ s, ∀ n : ℤ, ∃ b, w.valuation_bound_by_exp (a - φ b) n) → top_index φ w = 1) ∧
  (top_index φ w = 1 → ∀ (a : L) (n : ℤ), ∃ b, w.valuation_bound_by_exp (a - φ b) n) ∧
  ∀ (F : algebraic_closure_Q_ideal_saturation_main_theorems[X]) (x x' : L), 1 ≤ F.natDegree → aeval x F = aeval x' F → adjoin algebraic_closure_Q_ideal_saturation_main_theorems {x, x'} = ⊤ → w.to_fin_conversion x < 0 → w.to_fin_conversion x = -1

end algebraic_height_dependence
