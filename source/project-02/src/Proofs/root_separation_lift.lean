import Proofs.root_separation_bounds
import Proofs.dixon_abc_height_bounds
import Proofs.fast_growing_dependence_bounds

noncomputable section

open NumberField Height Module Polynomial bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open adelic_structure

def bounded_model_framework (P : ℕ → ℕ → ℝ → ℝ → Prop) (G : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → P d g (1 / (g + 1)) (G g)

def lift_implication (P Q : ℕ → ℕ → ℝ → ℝ → Prop) : Prop := ∀ G G', Lift G G' → bounded_model_framework P G → bounded_model_framework Q G'

def box_set (d : ℕ) : ℝ := 2 ^ (d + 2) ^ 3

def root_separation_bound_lift_preservation_main_theorems (d : ℕ) (ε B : ℝ) : Prop := ∀ (f : ℤ[X]) (N : ℕ) (q : ℚ), f.natDegree = d →
  f.discr ≠ 0 → 0 < N → q ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (α : Fin d → K) (w : FinitePlace K),
    splits_as_linear_factors f α → w (q : K) ≤ max_pairwise_difference w.1 α ^ N) → ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ,
      ‖α - β‖ ≤ B * max_distance (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹

def auxiliary_prop_6 : Prop := ∀ (d : ℕ) (f : ℤ[X]), f ≠ 0 → f.natDegree = d →
  |(f.discr : ℝ)| ≤ box_set d * size f ^ (2 * d - 2) ∧ (∀ α ∈ f.rootSet ℂ, ‖α‖ ≤ box_set d * size f) ∧
    (∀ α : Fin d → ℂ, splits_as_linear_factors f α → |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ ≤ box_set d * size f) ∧
    ∀ x y : ℤ, |(MvPolynomial.eval ![x, y] (f.homogenize d) : ℝ)| ≤ box_set d * size f * max |(x : ℝ)| |(y : ℝ)| ^ d

def root_pair_separation_inequality : Prop := ∀ d : ℕ, 2 ≤ d → ∀ (α : Fin d → ℂ) (x y : ℂ), (∀ i, x - α i * y ≠ 0) → ∃ a b,
  max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤ box_set d * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
    (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖

def squarefree_binary_form_decomposition_lift_preservation_main_theorems_2 : Prop := ∀ (d : ℕ) (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
    ∃ (f : ℤ[X]) (t : ℕ), t ≤ d ∧ f ≠ 0 ∧ f.natDegree = d ∧ f.discr ≠ 0 ∧ size f ≤ box_set d * L ∧
      ∀ x y : ℤ, MvPolynomial.eval ![x, y - t * x] (f.homogenize d) = MvPolynomial.eval ![x, y] G

def lift_implication_main : Prop := lift_implication transfinite_diameter_bound_number_field transfinite_diameter_bound_extension
def lift_implication_to_lift_preservation_main_theorems_2 : Prop := lift_implication transfinite_diameter_bound_number_field fun d _ => integer_pairwise_distance_bound d
def lift_implication_from : Prop := lift_implication transfinite_diameter_bound_extension fun d _ => root_separation_bound_lift_preservation_main_theorems d
def lift_implication_root_sep_to : Prop := lift_implication (fun d _ => root_separation_bound_lift_preservation_main_theorems d) fun d _ => root_separation_bound_general d
def lift_implication_to_lift_preservation_main_theorems_3 : Prop := lift_implication (fun d _ => root_separation_bound_general d) fun d _ => root_separation_bound_monic d
def lift_implication_conditional_on_height_bounds : Prop := auxiliary_prop_6 → lift_implication (fun d _ => root_separation_bound_general d) fun d _ ε B => root_rational_approximation_lower_bound d ε B⁻¹
def lift_implication_conditional_on_root_pair_lift_preservation_main_theorems_3 : Prop := auxiliary_prop_6 → root_pair_separation_inequality →
  lift_implication (fun d _ => root_separation_bound_general d) fun d _ ε B => 3 ≤ d → homogenized_polynomial_coprime_bound d ε B
def lift_implication_conditional_on_binary_form : Prop := auxiliary_prop_6 → squarefree_binary_form_decomposition_lift_preservation_main_theorems_2 →
  lift_implication (fun d _ ε B => 3 ≤ d → homogenized_polynomial_coprime_bound d ε B) fun d _ ε B => 3 ≤ d → homogeneous_squarefree_coprime_bound d ε B
def lift_implication_divisor_condition : Prop := composite_algebraic_properties_structure.dixon_lower_bound_dixon_abc_height_bounds_3 → composite_algebraic_properties_structure.exceptional_set_bound_dixon_abc_height_bounds →
  lift_implication transfinite_diameter_bound_extension fun d r ε B => ∀ m, m ∣ d → d < m * (d - 2) → transfinite_diameter_bound_extension_refined d m r ε B
def conjecture_statement_d3 : Prop :=
  lift_implication (fun d _ ε B => 3 ≤ d → homogeneous_squarefree_coprime_bound d ε B) fun d _ ε B => 3 ≤ d → ∀ m, 0 < m → homogeneous_power_coprime_bound d m ε B

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
