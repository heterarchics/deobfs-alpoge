import Proofs.weighted_homogenization_polynomials
import Proofs.witt_vector_frobenius_4

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 zero_label sum_lo_sq_times real_weight_function_witt_vector_weight_filtration nat_weight_function def_witt_frobenius_twist_scaled def_witt_algebra_eval_map support_exact_submodule prop_witt_twist_properties prop_witt_eval_map_properties)

def teichmuller_ev_scaling_diophantine_approximation_main_9 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n)), F ∈ support_exact_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ N →
  ∀ (x : index_type_v1 ι Unit s → witt_vector_over_Zp p) (c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => WittVector.teichmuller p (c ^ nat_weight_function n k τ l) * x l) F =
        c ^ N * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x F

def teichmuller_unit_coeff_zero_ev_identity : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime] (E : ℕ)
  (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n)) (x : index_type_v1 ι Unit s → witt_vector_over_Zp p),
      (x zero_label).coeff 0 = 1 →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (def_witt_frobenius_twist_scaled p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ E F) = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x F

def teichmuller_weighted_eval_identity : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)) (x : index_type_v1 ι Unit s → witt_vector_over_Zp p) (v : witt_vector_over_Zp p), 0 < n →
    (x zero_label).coeff 0 = 1 → v * x zero_label = 1 →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P) =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => v ^ sum_lo_sq_times n k τ l * x (Sum.inl l)) P

def teichmuller_ev_vanishing_implication : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)),
  def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (real_weight_function_witt_vector_weight_filtration n k τ) E →
  ∀ (m : witt_vector_over_Zp p) (z' : index_type_v1 ι Unit s → witt_vector_over_Zp p), m * z' zero_label = 1 →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ z' (def_witt_frobenius_twist_scaled p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ E
        (def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P)) = 0 →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => m ^ sum_lo_sq_times n k τ l * z' (Sum.inl l)) P = 0

def weight_exponent_support_bounds : Prop := prop_witt_twist_properties → prop_witt_eval_map_properties → teichmuller_ev_scaling_diophantine_approximation_main_9 → teichmuller_unit_coeff_zero_ev_identity → teichmuller_weighted_eval_identity → teichmuller_ev_vanishing_implication

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio real_weight_function_witt_vector_weight_filtration def_witt_frobenius_twist_scaled def_witt_algebra_eval_map support_exact_submodule prop_witt_twist_properties prop_witt_eval_map_properties prop_witt_binomial_coeff_bound
  prop_witt_mul_support degree_bound_with_growth
  degree_bound_coefficient_witt_vector_weight_filtration def_witt_binomial_series modified_weight_function_witt_vector_weight_filtration specialized_aeval variable_power_element)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def eval_witt_polynomial_diophantine_approximation_main_9 (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) : tree_lift_data p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ i)
def monomial_power_witt (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n :=
  fun j _ => map_stab p _ _ (X (u j)) ^ g j
end

def bounded_degree_and_weight_condition {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R)
    (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (sum_lo_sq_times n k τ) a ≤ E i) ∧ E i ≤
      (n + 1) * k ^ 3

def main_inductive_membership_and_nullity : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤
    k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    bounded_degree_and_weight_condition n k τ ρ E →
  ∀ i < s, ∀ P ∈ hilbert_nullstellensatz_core.filtration_submodule_def p n k (eval_witt_polynomial_diophantine_approximation_main_9 p n ρ) τ γ (monomial_power_witt p n u g) i,
    def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (real_weight_function_witt_vector_weight_filtration n k τ)
        (degree_bound_with_growth n k γ i) ∧
    def_witt_frobenius_twist_scaled p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (degree_bound_with_growth n k γ i)
        (def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P) ∈
      null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p n (generator_assignment n k τ E ρ u)) (evaluation_with_poly_map n k τ u) (shifted_ratio k γ)
        (monomial_power_witt p n (index_injection s) g) (i + 1)

def witt_vector_eval_scaling : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (sum_lo_sq_times n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ).toRingHom
      (eval_witt_polynomial_diophantine_approximation_main_9 p n ρ i)).coeff j =
    (def_witt_binomial_series (ι := ι) (φ := Unit) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (E i) *
      eval₂ (WittVector.map C) (modified_weight_function_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n)
          (weighted_homogenization_diophantine_approximation_main_9 (s := s) (sum_lo_sq_times n k τ) (E i) (ρ i))).coeff j ∧
  specialized_aeval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn ((eval_witt_polynomial_diophantine_approximation_main_9 p n (generator_assignment (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (modified_weight_function_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n)
        (weighted_homogenization_diophantine_approximation_main_9 (s := s) (sum_lo_sq_times n k τ) (E i) (ρ i))).coeff j

def Witt_coefficient_divisibility_bound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (sum_lo_sq_times n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (eval_witt_polynomial_diophantine_approximation_main_9 p n (generator_assignment (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ support_exact_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ
      (E i * p ^ j)

def product_ideal_membership_and_transform_bound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → bounded_degree_and_weight_condition n k τ ρ E →
  ∀ c ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (eval_witt_polynomial_diophantine_approximation_main_9 p n ρ), ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
    def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (c * A) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (real_weight_function_witt_vector_weight_filtration n k τ) (degree_bound_coefficient_witt_vector_weight_filtration n k) ∧
    def_witt_frobenius_twist_scaled p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (degree_bound_coefficient_witt_vector_weight_filtration n k)
        (def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (c * A)) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p n (generator_assignment n k τ E ρ u)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
          (2 * (degree_bound_coefficient_witt_vector_weight_filtration n k : ℝ))

def main_proposition_implication_chain_diophantine_approximation_main_9_2 : Prop := prop_witt_twist_properties → prop_witt_eval_map_properties → prop_witt_binomial_coeff_bound → prop_witt_mul_support → witt_vector_eval_scaling → Witt_coefficient_divisibility_bound →
    product_ideal_membership_and_transform_bound

def finsupp_rename_embedding : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p))
      (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
    def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (monomial_power_witt p n u g j () * A) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (real_weight_function_witt_vector_weight_filtration n k τ) (degree_bound_coefficient_witt_vector_weight_filtration n k) ∧
    def_witt_frobenius_twist_scaled p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (degree_bound_coefficient_witt_vector_weight_filtration n k)
        (def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (monomial_power_witt p n u g j () * A)) ∈
      (Submodule.span _ {monomial_power_witt p n (index_injection (ι := ι) s) g j ()} ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p n (generator_assignment n k τ E ρ u))) * weight_le_submodule_graded_ideal_witt_constructions_2 p _
            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration n k : ℝ))

def Bezout_identity_for_coefficient_powers : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (E : κ → ℕ)
      (j : Fin s),
  ((eval_witt_polynomial_diophantine_approximation_main_9 p n (generator_assignment n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p n (generator_assignment n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n),
    α ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧ β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧ γ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧
    1 = variable_power_element p _ n hn ^ a * α + map_stab p _ _ (X (nonzero_label j () 0)) ^ G * β +
      ((eval_witt_polynomial_diophantine_approximation_main_9 p n (generator_assignment n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def parameter_inequality_constraints : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ),
    0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (sum_lo_sq_times n k τ l : ℝ) ≤ count_bound_formula n k * τ l + 1 ∧ sum_lo_sq_times n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (count_bound_formula n k : ℝ) * γ i + n * k ≤ degree_bound_with_growth n k γ i ∧ n * k + degree_bound_with_growth n k γ i ≤ degree_bound_coefficient_witt_vector_weight_filtration n k ∧
      node_scale_map n k * degree_bound_with_growth n k γ i ≤ shifted_ratio k γ i) ∧
  4 * degree_bound_coefficient_witt_vector_weight_filtration n k + 2 * k ≤ scaled_k_pow8 k

def main_theorem_from_components : Prop := prop_witt_twist_properties → prop_witt_eval_map_properties → product_ideal_membership_and_transform_bound → finsupp_rename_embedding → Bezout_identity_for_coefficient_powers → parameter_inequality_constraints → main_inductive_membership_and_nullity

def nullity_monotonicity : Prop := main_inductive_membership_and_nullity → teichmuller_ev_vanishing_implication → transfer_property_mod_p_diophantine_approximation_main_9_2

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open bounded_height_framework.E.diophantine_approximation_main_5 (prop_witt_twist_properties prop_witt_eval_map_properties prop_witt_binomial_coeff_bound prop_witt_mul_support)

theorem main_theorem_conclusion_diophantine_approximation_main_9 (hH : prop_witt_twist_properties) (hΦ : prop_witt_eval_map_properties) (hB : prop_witt_binomial_coeff_bound) (hW : prop_witt_mul_support) (algebra_map_injective : witt_vector_eval_scaling)
    (h_poly_identity : Witt_coefficient_divisibility_bound)
    (hRT : main_proposition_implication_chain_diophantine_approximation_main_9_2) (wronskian_vanishing_membership : finsupp_rename_embedding) (bezout_witt_decomp : Bezout_identity_for_coefficient_powers) (hN : parameter_inequality_constraints) (hC : main_theorem_from_components)
    (hSc : teichmuller_ev_scaling_diophantine_approximation_main_9)
    (h_identity_fixes_period : teichmuller_unit_coeff_zero_ev_identity) (scaled_bound : teichmuller_weighted_eval_identity) (hE : weight_exponent_support_bounds) (h_k_prop : nullity_monotonicity) : transfer_property_mod_p_diophantine_approximation_main_9_2 :=
  h_k_prop (hC hH hΦ (hRT hH hΦ hB hW algebra_map_injective h_poly_identity) wronskian_vanishing_membership bezout_witt_decomp hN) (hE hH hΦ hSc h_identity_fixes_period scaled_bound)

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant

theorem coprime_implies_unit_mod_p_diophantine_approximation_main_9_2 : coprime_implies_unit_mod_p_diophantine_approximation_main_9_3 := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 nat_weight_function indicator_at_offset support_exact_submodule)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem teichmuller_coefficient_multiplication (k : ℕ) (τ : ι → ℝ) (x : index_type_v1 ι Unit s → witt_vector_over_Zp p)
    (c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l : index_type_v1 ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ nat_weight_function n k τ l) * x l).coeff j =
        c ^ (nat_weight_function n k τ l * p ^ j) * (x l).coeff j := by
  rw [valuation_weight_filtration.teichmuller_times_witt_coeff, ← pow_mul]

private theorem teichmuller_ev_monomial_scaling (k : ℕ) (τ : ι → ℝ) (x : index_type_v1 ι Unit s → witt_vector_over_Zp p)
    (c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (a : grid_index_type (fun _ : index_type_v1 ι Unit s => n)) (r : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ nat_weight_function n k τ l) * x l) (monomial a r) =
      c ^ indicator_at_offset p n k τ a * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, teichmuller_coefficient_multiplication, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (nat_weight_function n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ indicator_at_offset p n k τ a := by
    simp only [bounded_height_framework.E.diophantine_approximation_main_5.indicator_at_offset, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem teichmuller_scalar_property_conclusion : teichmuller_ev_scaling_diophantine_approximation_main_9 := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, indicator_at_offset p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [teichmuller_ev_monomial_scaling, hsupp a ha]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 zero_label constant_degree_element)

private theorem prod_coefficient_invariance_under_single_addition {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : index_type_v1 ι Unit s → witt_vector_over_Zp p) (hx : (x zero_label).coeff 0 = 1) (b : grid_index_type (fun _ : index_type_v1 ι Unit s => n))
    (e : ℕ) :
    ((b + Finsupp.single (constant_degree_element n hn) e).prod fun (i : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι Unit s => n)) (k : ℕ) =>
        (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := constant_degree_element n hn) (b := e) (pow_zero ((x zero_label).coeff 0))
    (h := fun (i : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (constant_degree_element (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff
      (constant_degree_element (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem unit_coeff_one_frobenius_eval_invariance : teichmuller_unit_coeff_zero_ev_identity := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (constant_degree_element n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact prod_coefficient_invariance_under_single_addition hn x hx a _

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 zero_label sum_lo_sq_times def_witt_binomial_series def_witt_algebra_eval_map witt_ev_composition theorem_witt_truncate_eval_congruence wit_truncate_unit_factorization)

theorem teichmuller_weighted_eval_identity_holds : teichmuller_weighted_eval_identity := by
  intro ι s n k τ p _ P x v _ hx boolean_component_weight
  rw [show def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)
          (fun l => teichm_ller_lift p (fun _ : index_type_v1 ι Unit s => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inl l) *
        def_witt_binomial_series (ι := ι) (φ := Unit) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (sum_lo_sq_times n k τ l)) P from rfl, witt_ev_composition]
  refine theorem_witt_truncate_eval_congruence (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := wit_truncate_unit_factorization (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ sum_lo_sq_times n k τ l * WittVector.truncate n
      (x zero_label) ^ sum_lo_sq_times n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, boolean_component_weight, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ sum_lo_sq_times n k τ l := by
    calc b = (WittVector.truncate n v ^ sum_lo_sq_times n k τ l * WittVector.truncate n
          (x zero_label) ^ sum_lo_sq_times n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ sum_lo_sq_times n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 zero_label sum_lo_sq_times real_weight_function_witt_vector_weight_filtration nat_weight_function def_witt_frobenius_twist_scaled matrix_step_filtration_foundations def_witt_algebra_eval_map support_exact_submodule constant_degree_element)

namespace weight_exponent_support_bounds

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem weight_bound_by_prime_power_weight_exponent_support_bounds (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : grid_index_type (fun _ : index_type_v1 ι Unit s => n))
    (h : degree_2 p (real_weight_function_witt_vector_weight_filtration n k τ) a ≤ E) : bounded_height_framework.E.diophantine_approximation_main_5.indicator_at_offset p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : index_type_v1 ι Unit s, real_weight_function_witt_vector_weight_filtration n k τ t = (nat_weight_function n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [real_weight_function_witt_vector_weight_filtration, nat_weight_function]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (bounded_height_framework.E.diophantine_approximation_main_5.indicator_at_offset p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * degree_2 p (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) a := by
    simp only [bounded_height_framework.E.diophantine_approximation_main_5.indicator_at_offset, degree_2, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, monomial_weight]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (bounded_height_framework.E.diophantine_approximation_main_5.indicator_at_offset p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : bounded_height_framework.E.diophantine_approximation_main_5.indicator_at_offset p (m + 1) k τ a ≤ p ^ m * E)

theorem weighted_degree_range (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n))
    (hF : ∀ a ∈ F.support, bounded_height_framework.E.diophantine_approximation_main_5.indicator_at_offset p n k τ a ≤ N) :
    matrix_step_filtration_foundations p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ N F ∈ support_exact_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show bounded_height_framework.E.diophantine_approximation_main_5.indicator_at_offset p n k τ _ = N
  have h1 : bounded_height_framework.E.diophantine_approximation_main_5.indicator_at_offset p n k τ (Finsupp.single (constant_degree_element (ι := ι) (φ := Unit) (s := s) n hn)
      (N - bounded_height_framework.E.diophantine_approximation_main_5.indicator_at_offset p n k τ a)) =
      N - bounded_height_framework.E.diophantine_approximation_main_5.indicator_at_offset p n k τ a := by
    show Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι Unit s => n) => nat_weight_function n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show bounded_height_framework.E.diophantine_approximation_main_5.indicator_at_offset p n k τ (a + _) =
      bounded_height_framework.E.diophantine_approximation_main_5.indicator_at_offset p n k τ a + bounded_height_framework.E.diophantine_approximation_main_5.indicator_at_offset p n k τ _ from map_add _ _ _, h1]
  omega

end weight_exponent_support_bounds

open weight_exponent_support_bounds in
theorem main_witt_vector_theorem_hypotheses_holds : weight_exponent_support_bounds := by
  intro _ _ h_left_kernel_2 h_intro_33 scaled_bound ι s n k hn τ p _ E P hP m z' h_convolution_2 house_zero_eq_zero_house_function_and_theta_polynomials
  set c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := (z' zero_label).coeff 0 with h_c_def_4
  have unitary_inverse_product : m.coeff 0 * c = 1 := by
    rw [h_c_def_4, ← WittVector.mul_coeff_zero, h_convolution_2, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at unitary_inverse_product
    exact zero_ne_one unitary_inverse_product
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : index_type_v1 ι Unit s → witt_vector_over_Zp p := fun l =>
      WittVector.teichmuller p (c⁻¹ ^ nat_weight_function n k τ l) * z' l with hx
  have hxt : (x zero_label).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show nat_weight_function n k τ (zero_label : index_type_v1 ι Unit s) = 1 from rfl, pow_one, ← h_c_def_4, inv_mul_cancel₀ hc]
  have hW := weighted_degree_range (k := k) hn τ (p ^ (n - 1) * E)
    (def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P)
    fun a ha => weight_bound_by_prime_power_weight_exponent_support_bounds hn τ E a (((Finsupp.mem_supported (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _).mp hP) ha)
  have h1 := h_left_kernel_2 ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ z' (matrix_step_filtration_foundations p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (p ^ (n - 1) * E)
      (def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P)) = 0 := house_zero_eq_zero_house_function_and_theta_polynomials
  rw [h0, mul_zero] at h1
  have h2 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (def_witt_algebra_eval_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P) = 0 := by
    rw [← h_intro_33 ι s n k hn τ p E _ x hxt]
    exact h1
  have boolean_component_weight : (WittVector.teichmuller p c * m) * x zero_label = 1 := by
    simp only [hx]
    rw [show nat_weight_function n k τ (zero_label : index_type_v1 ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' zero_label) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' zero_label) by
          ring, hcc, h_convolution_2, one_mul]
  rw [scaled_bound ι s n k τ p P x _ hn hxt boolean_component_weight] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show nat_weight_function n k τ (Sum.inl l : index_type_v1 ι Unit s) = sum_lo_sq_times n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ sum_lo_sq_times n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ sum_lo_sq_times n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ sum_lo_sq_times n k τ l *
        (m ^ sum_lo_sq_times n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end
