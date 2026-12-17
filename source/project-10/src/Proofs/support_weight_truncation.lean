import Proofs.witt_vector_weight_filtration_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def support_bounded_submodule (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :=
  restrictSupport K {a | indicator_nonneg_real p n k τ a ≤ N}
def support_exact_submodule (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) :=
  restrictSupport K {a | indicator_nonneg_real p n k τ a = N}
open Classical in
def specialized_aeval (n : ℕ) (hn : 0 < n) : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) →ₐ[K] computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) :=
  aeval fun v => if v = constant_degree_element n hn then 1 else X v
def right_component_weight : index_type_v1 ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def variable_power_element (n : ℕ) (hn : 0 < n) : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n) := X (constant_degree_element n hn) ^ p ^ (n - 1)
def modified_weight_function_witt_vector_weight_filtration (n : ℕ) : tree_truncation_data p (index_type_v1 ι φ s) (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + witt_vector_indeterminate p K n
  | l => teichm_ller_lift p (fun _ : index_type_v1 ι φ s => n) K l
end

def degree_bound_coefficient_witt_vector_weight_filtration (n k : ℕ) : ℕ := 3 * count_bound_formula n k * k ^ 3

def main_truncation_properties : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)),
  (F ∈ support_bounded_submodule p K n k τ N → G ∈ support_bounded_submodule p K n k τ N' → matrix_step_filtration_foundations p K n k hn τ (N + N') (F * G) = matrix_step_filtration_foundations p K n k hn τ N F * matrix_step_filtration_foundations p K n k hn τ N' G) ∧
  matrix_step_filtration_foundations (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (constant_degree_element n hn) ^ N' ∧
  matrix_step_filtration_foundations p K n k hn τ N (F + G) = matrix_step_filtration_foundations p K n k hn τ N F + matrix_step_filtration_foundations p K n k hn τ N G ∧
  (∀ c : K, matrix_step_filtration_foundations p K n k hn τ N (c • F) = c • matrix_step_filtration_foundations p K n k hn τ N F) ∧
  (F ∈ support_bounded_submodule p K n k τ N → matrix_step_filtration_foundations p K n k hn τ N F ∈ support_exact_submodule p K n k τ N) ∧
  (∀ d : ℝ, F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d → matrix_step_filtration_foundations p K n k hn τ N F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (right_component_weight (ι := ι) (φ := φ) (s := s)) d → matrix_step_filtration_foundations p K n k hn τ N F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K right_component_weight d) ∧
  (∀ E : ℕ, F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (real_weight_function_witt_vector_weight_filtration n k τ) E ↔ F ∈ support_bounded_submodule p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ support_exact_submodule p K n k τ N → matrix_step_filtration_foundations p K n k hn τ N (specialized_aeval K n hn G) = G)

def ghost_map_properties_witt_vector_weight_filtration_2 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : computable_with_exp_bound K (fun _ : ι => n)),
  witt_algebra_map (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (constant_degree_element n hn) = 0} ∧
  witt_algebra_map (s := s) (φ := φ) p K n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K right_component_weight 0 ∧
  (∀ d e : ℝ, P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun l => (sum_lo_sq_times n k τ l : ℝ)) e →
    witt_algebra_map (s := s) (φ := φ) p K n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (real_weight_function_witt_vector_weight_filtration n k τ) (e + (n - 1) * d) ∧
    witt_algebra_map (s := s) (φ := φ) p K n k τ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, witt_algebra_map (s := s) (φ := φ) p K n k τ (map_stab p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    map_stab p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → index_type_v1 ι φ s) U))

def wit_poly_coefficient_identity : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (WittVector.map (witt_algebra_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ).toRingHom (aeval_witt_hom p n ρ i)).coeff j =
    (witt_frobenius_correction_poly p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (max_poly_weight (sum_lo_sq_times n k τ) (ρ i)) *
      aeval (modified_weight_function_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n) (hom (s := s) (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (ρ i)) (ρ i))).coeff j ∧
  specialized_aeval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n hn ((combined_aeval_witt (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
    (aeval (modified_weight_function_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n) (hom (s := s) (sum_lo_sq_times n k τ) (max_poly_weight (sum_lo_sq_times n k τ) (ρ i)) (ρ i))).coeff j

def wit_poly_support_bound_witt_vector_weight_filtration_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (combined_aeval_witt (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈ support_exact_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (max_poly_weight (sum_lo_sq_times n k τ) (ρ i) * p ^ j)

def ghost_map_degree_estimate : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ c ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (aeval_witt_hom p n ρ), ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
    witt_algebra_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (c * A) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (real_weight_function_witt_vector_weight_filtration n k τ) (degree_bound_coefficient_witt_vector_weight_filtration n k) ∧
    specialized_shifted_monomial_map p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (degree_bound_coefficient_witt_vector_weight_filtration n k) (witt_algebra_map (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (c * A)) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (combined_aeval_witt (s := s) p n k τ ρ u) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration n k : ℝ))

def coeff_support_intersection : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (ceil_t_pow : ℕ), ∀ j < n,
  (witt_frobenius_correction_poly (ι := ι) (φ := φ) (s := s) p K n ceil_t_pow).coeff j ∈ support_bounded_submodule p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : grid_index_type (fun _ : index_type_v1 ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = zero_label ∧ 0 < v.1.2}

def witt_mul_support_property : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support, ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def main_theorem_hypotheses_witt_vector_weight_filtration : Prop := main_truncation_properties → ghost_map_properties_witt_vector_weight_filtration_2 → coeff_support_intersection → witt_mul_support_property → wit_poly_coefficient_identity → wit_poly_support_bound_witt_vector_weight_filtration_2 → ghost_map_degree_estimate

def ghost_map_span_estimate : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k,
    witt_algebra_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (witt_power_of_mapped_poly p n u g j f * A) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (real_weight_function_witt_vector_weight_filtration n k τ) (degree_bound_coefficient_witt_vector_weight_filtration n k) ∧
    specialized_shifted_monomial_map p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (degree_bound_coefficient_witt_vector_weight_filtration n k) (witt_algebra_map (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (witt_power_of_mapped_poly p n u g j f * A)) ∈
      (Submodule.span _ {witt_power_of_variable (s := s) p n g j f} ⊔ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (combined_aeval_witt (s := s) p n k τ ρ u)) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration n k : ℝ))

def existence_of_coefficient_decomposition_witt_vector_weight_filtration : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_v1 ι φ s => n),
    α ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧ β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧ γ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (a + G)) ∧
    1 = variable_power_element p _ n hn ^ a * α + map_stab p _ _ (X (nonzero_label j f 0)) ^ G * β +
      ((combined_aeval_witt (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def coefficient_power_membership : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), 0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : index_type_v2 κ φ s),
  ((combined_aeval_witt (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.map (Int.castRingHom _) (system_polynomials_witt_vector_weight_filtration n k τ ρ u i)) ∧
    ((combined_aeval_witt (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (scaled_k_pow8 k) (combined_aeval_witt (s := s) p n k τ ρ u)

def nonarchimedean_root_bounds : Prop := main_truncation_properties → ghost_map_properties_witt_vector_weight_filtration_2 → coefficient_power_membership → ghost_map_span_estimate

def bounded_coefficients_inequalities_statement : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card φ ≤ k → 0 < n → n ≤ k →
  ∀ (diophantine_condition : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → hilbert_nullstellensatz_core.diophantine_approximation_conditions s k diophantine_condition J z ρ u g τ γ →
  (∀ l, 0 ≤ τ l ∧ (sum_lo_sq_times n k τ l : ℝ) ≤ count_bound_formula n k * τ l + 1 ∧ sum_lo_sq_times n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (count_bound_formula n k : ℝ) * γ i + n * k ≤ degree_bound_with_growth n k γ i ∧
    n * k + degree_bound_with_growth n k γ i ≤ degree_bound_coefficient_witt_vector_weight_filtration n k ∧ node_scale_map n k * degree_bound_with_growth n k γ i ≤ shifted_ratio k γ i) ∧
  4 * degree_bound_coefficient_witt_vector_weight_filtration n k + 2 * k ≤ scaled_k_pow8 k

def truncation_ghost_implication_chain_two : Prop := main_truncation_properties → ghost_map_properties_witt_vector_weight_filtration_2 → ghost_map_degree_estimate → ghost_map_span_estimate → existence_of_coefficient_decomposition_witt_vector_weight_filtration → coefficient_power_membership → bounded_coefficients_inequalities_statement → main_approximation_property_witt_vector_weight_filtration

end bounded_height_framework.E.diophantine_approximation_main_5
