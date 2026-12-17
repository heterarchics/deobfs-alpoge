import Proofs.iterated_power_tower
import Proofs.analytic_path_lifting
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def uniform_pair_reduction : Prop := ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → ∃ C : ℕ, C ≤ approximation_growth_bounds.E 1 R₀ ∧
  ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → well_separated_set P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ perturbed_point P ρ → C * Y ^ 2 ≤ k → relation_path_of_length (close_to_complement P) k t 0
def bounded_height_multivariate_solution : Prop := ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → ∃ C : ℕ, C ≤ approximation_growth_bounds.E 2 R₀ ∧
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)) (b o : d → ℂ) (ρ Y : ℝ), good_set_conditions h S Γ → all_second_components_in_X S → (weight_ker_subgroup h b o).Finite →
  (weight_ker_subgroup h b o).Nonempty → well_separated_set (weight_ker_subgroup h b o) ρ → 1 ≤ Y → ((weight_ker_subgroup h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  finite_covering_number Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (matrix_compatibility_under_map S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : bounded_by_iterated g) (k : ℕ), a.integral_at_top ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | relation_path_of_length weight_split_data k a (a.map (extend_action γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', relation_path_of_length weight_split_data k a a' ∧ a'.β a'.c = extend_action γ q.1

end matrix_quadratic_form_bounds.number_theoretic_transfer
