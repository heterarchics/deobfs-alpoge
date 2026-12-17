import Proofs.teichmuller_witt_eval

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_4 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio real_weight_function_witt_vector_weight_filtration specialized_shifted_monomial_map witt_algebra_map support_exact_submodule main_truncation_properties ghost_map_properties_witt_vector_weight_filtration_2 coeff_support_intersection witt_mul_support_property degree_bound_with_growth
  degree_bound_coefficient_witt_vector_weight_filtration witt_frobenius_correction_poly modified_weight_function_witt_vector_weight_filtration specialized_aeval variable_power_element)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def eval_witt_polynomial_diophantine_approximation_main_9 (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) : tree_truncation_data p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ i)
def monomial_power_witt (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n :=
  fun j _ => map_stab p _ _ (X (u j)) ^ g j
end

def bounded_degree_weight_condition {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R) (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (sum_lo_sq_times n k τ) a ≤ E i) ∧ E i ≤ (n + 1) * k ^ 3

def main_witt_approximation_theorem : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    bounded_degree_weight_condition n k τ ρ E →
  ∀ i < s, ∀ P ∈ hilbert_nullstellensatz_core.submodule_intersection_condition p n k (eval_witt_polynomial_diophantine_approximation_main_9 p n ρ) τ γ (monomial_power_witt p n u g) i,
    witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (real_weight_function_witt_vector_weight_filtration n k τ) (degree_bound_with_growth n k γ i) ∧
    specialized_shifted_monomial_map p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (degree_bound_with_growth n k γ i) (witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ P) ∈
      null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions n k τ E ρ u)) (evaluation_with_poly_map n k τ u) (shifted_ratio k γ)
        (monomial_power_witt p n (index_injection s) g) (i + 1)

def witt_vector_eval_scaling : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (sum_lo_sq_times n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ).toRingHom (eval_witt_polynomial_diophantine_approximation_main_9 p n ρ i)).coeff j =
    (witt_frobenius_correction_poly (ι := ι) (φ := Unit) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (E i) *
      eval₂ (WittVector.map C) (modified_weight_function_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n) (weighted_degree_shift_diophantine_approximation_main_9 (s := s) (sum_lo_sq_times n k τ) (E i) (ρ i))).coeff j ∧
  specialized_aeval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn ((eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (modified_weight_function_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n) (weighted_degree_shift_diophantine_approximation_main_9 (s := s) (sum_lo_sq_times n k τ) (E i) (ρ i))).coeff j

def coeff_weight_membership : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (sum_lo_sq_times n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ support_exact_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (E i * p ^ j)

def product_module_containment : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → bounded_degree_weight_condition n k τ ρ E →
  ∀ c ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (eval_witt_polynomial_diophantine_approximation_main_9 p n ρ), ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
    witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (c * A) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (real_weight_function_witt_vector_weight_filtration n k τ) (degree_bound_coefficient_witt_vector_weight_filtration n k) ∧
    specialized_shifted_monomial_map p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (degree_bound_coefficient_witt_vector_weight_filtration n k) (witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (c * A)) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions n k τ E ρ u)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration n k : ℝ))

def witt_main_implication_chain : Prop := main_truncation_properties → ghost_map_properties_witt_vector_weight_filtration_2 → coeff_support_intersection → witt_mul_support_property → witt_vector_eval_scaling → coeff_weight_membership → product_module_containment

def finsupp_rename_embedding : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
    witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (monomial_power_witt p n u g j () * A) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (real_weight_function_witt_vector_weight_filtration n k τ) (degree_bound_coefficient_witt_vector_weight_filtration n k) ∧
    specialized_shifted_monomial_map p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (degree_bound_coefficient_witt_vector_weight_filtration n k) (witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (monomial_power_witt p n u g j () * A)) ∈
      (Submodule.span _ {monomial_power_witt p n (index_injection (ι := ι) s) g j ()} ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions n k τ E ρ u))) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration n k : ℝ))

def bezout_decomposition_witt : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (E : κ → ℕ) (j : Fin s),
  ((eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι Unit s => n),
    α ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧ β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧ γ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧
    1 = variable_power_element p _ n hn ^ a * α + map_stab p _ _ (X (nonzero_label j () 0)) ^ G * β +
      ((eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def parameter_inequality_bounds_diophantine_approximation_main_9 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (sum_lo_sq_times n k τ l : ℝ) ≤ count_bound_formula n k * τ l + 1 ∧ sum_lo_sq_times n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (count_bound_formula n k : ℝ) * γ i + n * k ≤ degree_bound_with_growth n k γ i ∧ n * k + degree_bound_with_growth n k γ i ≤ degree_bound_coefficient_witt_vector_weight_filtration n k ∧ node_scale_map n k * degree_bound_with_growth n k γ i ≤ shifted_ratio k γ i) ∧
  4 * degree_bound_coefficient_witt_vector_weight_filtration n k + 2 * k ≤ scaled_k_pow8 k

def main_theorem_from_components : Prop := main_truncation_properties → ghost_map_properties_witt_vector_weight_filtration_2 → product_module_containment → finsupp_rename_embedding → bezout_decomposition_witt → parameter_inequality_bounds_diophantine_approximation_main_9 → main_witt_approximation_theorem

def nullity_monotonicity : Prop := main_witt_approximation_theorem → vanishing_weighted_eval_transfer → auxiliary_prop_for_degree_bound

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
