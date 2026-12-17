import Proofs.transcendence_valuation_subring
import Proofs.root_separation_lift

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding adelic_structure

variable (G G' : ℕ → ℕ)

def height_bound_property_lift_preservation_main_theorems (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g d : ℕ) (X : transcendence_basis_structure d), X.good_tuple_structure_truncated_gauge_approximation g X.y →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (d + 2) → F), Function.Injective y → zero_preserving_map X.y y →
    bounded_algebraic_dependence (e g (finrank ℚ F)) (y ∘ X.T) ∨ (1 - 2 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
      sum_log_abs_norm_places (minimal_difference_places y) / finrank ℚ F + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def height_bound_variant_one_lift_preservation_main_theorems : Prop := height_bound_property_lift_preservation_main_theorems (fun g r => G (g + r)) fun g r L => L / r + G (g + r)

def height_bound_variant_two_lift_preservation_main_theorems : Prop := height_bound_property_lift_preservation_main_theorems (fun g _ => G g) fun g r L => G g * (L / r + (1 + Real.log r) ^ G g)

def dual_extension_main_theorem : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (d + 2) → F), d + 2 ≤ g →
  Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ (s : ℕ) (X : transcendence_basis_structure d), g ≤ s ∧ G^[9] s ≤ G' g ∧ X.good_tuple_structure_truncated_gauge_approximation s X.y ∧
    zero_preserving_map X.y y ∧ ¬ bounded_algebraic_dependence (G^[9] s) (y ∘ X.T)

def logHeight_reduction : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (y : Fin d → F), Function.Injective y →
  pairwise_difference_log_height y = 0 ∨ ∃ (d' : ℕ) (y' : Fin (d' + 2) → F), d = d' + 2 ∧ Function.Injective y' ∧ y' 0 = 0 ∧ y' 1 = 1 ∧
    minimal_difference_places y' = minimal_difference_places y ∧ pairwise_difference_log_height y ≤ logHeight y' + finrank ℚ F

def linear_independence_from_norm_bound_implies_main_conjecture : Prop := existence_field_extension_field_extension_transfer → transfer_property_field_extension_transfer → derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 →
  ∀ G, good_function_structure_probabilistic_independence_bounds G → has_nat_size.entropy_admissibility G → dual_extension_main_theorem G (iterated_99_composition G)
def consequence_variant_one : Prop := conductor_properties_conjecture → logHeight_reduction → ∀ G G₁ G', good_function_structure_probabilistic_independence_bounds G → Lift G₁ G' → dual_extension_main_theorem G G₁ →
  height_bound_variant_one_lift_preservation_main_theorems G → bounded_model_framework transfinite_diameter_bound_number_field G'
def consequence_variant_two : Prop := conductor_properties_conjecture → logHeight_reduction → ∀ G G₁ G', good_function_structure_probabilistic_independence_bounds G → Lift G₁ G' → dual_extension_main_theorem G G₁ →
  height_bound_variant_two_lift_preservation_main_theorems G → bounded_model_framework (fun d _ => transfinite_diameter_bound_normalized d) G'

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
