import Proofs.weight_bound_inductive_step
import Proofs.recursive_sequence_weight_bounds

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

section alg
variable {K : Type} [Field K] {d r : ℕ}

def conditional_polynomial_factor (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) : MvPolynomial (index_type_convenience r × Fin d) K :=
  if j ≤ (i : ℕ) then substitute_two_var_weight_bound_inductive_estimates K d r h i else monomial_product_weight_bound_inductive_estimates K d r κ δ i

theorem product_decomposition_weight_bound_inductive_estimates (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    factored_polynomial K d r h κ δ j = ∏ i, conditional_polynomial_factor (r := r) h κ δ j i := by
  unfold factored_polynomial conditional_polynomial_factor
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]

theorem factor_split_at_index_j (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ} (hj : j < d) :
    factored_polynomial K d r h κ δ j = substitute_two_var_weight_bound_inductive_estimates K d r h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, conditional_polynomial_factor (r := r) h κ δ j i ∧
    factored_polynomial K d r h κ δ (j + 1) = monomial_product_weight_bound_inductive_estimates K d r κ δ ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, conditional_polynomial_factor (r := r) h κ δ j i := by
  constructor
  · rw [product_decomposition_weight_bound_inductive_estimates, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    simp [conditional_polynomial_factor]
  · rw [product_decomposition_weight_bound_inductive_estimates, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [conditional_polynomial_factor]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have kernel_nonzero : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [conditional_polynomial_factor]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

theorem total_degree_bound_of_variable_product (s : Finset (Fin d)) (y : index_type_convenience r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (index_type_convenience r × Fin d) K)).totalDegree ≤ s.card := by
  refine (totalDegree_finset_prod _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem total_degree_bound_of_homogeneous (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ) (i : Fin d) :
    (substitute_two_var_weight_bound_inductive_estimates K d r h i).totalDegree ≤ δ := by
  have H : (substitute_two_var_weight_bound_inductive_estimates K d r h i).IsHomogeneous (1 * δ) := by
    unfold substitute_two_var_weight_bound_inductive_estimates
    rw [aeval_def]
    refine hh.eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

theorem total_degree_bound_of (κ δ : ℕ) (i : Fin d) :
    (monomial_product_weight_bound_inductive_estimates K d r κ δ i).totalDegree ≤ δ + monodromy_exponent_at_index d κ i + monodromy_exponent_at_index d κ i * d := by
  unfold monomial_product_weight_bound_inductive_estimates
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((total_degree_bound_of_variable_product _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)

end alg

theorem frobenius_image_in {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    map_stab p dep K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (N : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  rw [mem_valuation_set_iff_val_eq.1 (algebra_map_homogeneous_degree_bound (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem arithmetic_inequality_bound_weight_bound_inductive_estimates {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ) {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * exists_renaming_subgroup d κ j) + exists_renaming_subgroup d κ (j + 1) * d + 3 * exists_renaming_subgroup d κ (j + 1) + κ ≤ threshold_k d r s l m κ / 2 := by
  have hG : exists_renaming_subgroup d κ (j + 1) = 8 * d * exists_renaming_subgroup d κ j := by unfold exists_renaming_subgroup; ring
  have independent_on_Z := recursive_sequence_lower_bound hd κ j
  have hmono := recursive_sequence_monotonicity_height_bound_monomial_system hd κ (show j + 1 ≤ d + 1 by omega)
  have h1r : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h_mul_le_mul_19 : 50 * d * exists_renaming_subgroup d κ (d + 1) ≤ threshold_k d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have e1 := Nat.mul_le_mul_right (exists_renaming_subgroup d κ (d + 1)) (Nat.mul_le_mul_left (100 * d) h1r)
    have e2 : 100 * d * r ^ 4 * exists_renaming_subgroup d κ (d + 1) ≤ threshold_k d r s l m κ := by
      unfold threshold_k
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    calc 50 * d * exists_renaming_subgroup d κ (d + 1) * 2 = 100 * d * 1 * exists_renaming_subgroup d κ (d + 1) := by ring
      _ ≤ _ := e1.trans e2
  have ha : (d + 1) * exists_renaming_subgroup d κ j ≤ exists_renaming_subgroup d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : exists_renaming_subgroup d κ (j + 1) ≤ d * exists_renaming_subgroup d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  have d_hyp := Nat.mul_le_mul_left (50 * d) hmono
  nlinarith

theorem is_weight_bound_inductive_estimates : inductive_step_hypothesis_weight_bound_inductive_estimates := by
  intro polynomial_evaluation_main_result witt_vector_rename l_pos s l m κ d r k hd hr hl hk p _ hkp h δ height_bound_with_discriminant_height_and_lattice_definitions hh hδ j hj
  have hB := arithmetic_inequality_bound_weight_bound_inductive_estimates hd hr s l m κ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    l_pos (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h δ (exists_renaming_subgroup d κ (j + 1)) ⟨j, hj⟩ height_bound_with_discriminant_height_and_lattice_definitions hh
  obtain ⟨h_scaled_product_cont, h_f_succ_eq⟩ := factor_split_at_index_j (K := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (r := r) h κ δ hj
  set i0 : Fin d := ⟨j, hj⟩ with kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  set G := exists_renaming_subgroup d κ (j + 1) with h_zero
  set R := ∏ i ∈ Finset.univ.erase i0, conditional_polynomial_factor (K := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (r := r) h κ δ j i with hR
  set C' := (∏ i' ∈ Finset.univ.erase i0,
    (X (index_type_convenience.c, i') : MvPolynomial (index_type_convenience r × Fin d) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) ^ G with hC'
  have hmi : monomial_product_weight_bound_inductive_estimates (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r κ δ i0 = X (index_type_convenience.c, i0) ^ δ * X (index_type_convenience.m, i0) ^ G * C' := rfl
  have power_series_homogenized_eval : (X (index_type_convenience.c, i0) : MvPolynomial (index_type_convenience r × Fin d) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ G * C' =
      (∏ i, X (index_type_convenience.c, i)) ^ G := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (index_type_convenience.c, i) : MvPolynomial (index_type_convenience r × Fin d) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (Finset.mem_univ i0))
  have key : factored_polynomial (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ (j + 1) =
      factored_polynomial (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ j * (C' * Q₁) + (∏ i, X (index_type_convenience.c, i)) ^ G * (R * Q₂) +
      rename_relation (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r 4 i0 * (R * C' * Q₃) + rename_relation (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r 5 i0 * (R * C' * Q₄) := by
    rw [h_f_succ_eq, h_scaled_product_cont, hmi, hE, ← power_series_homogenized_eval]; ring
  have from_membership : 1 ≤ k := by
    have := (threshold_quantity_triple_lower_bound s l m κ hd hr).2.1
    omega
  have hrel : ∀ t : Fin 7, map_stab p (constant_ring_dimension_map d r m) _ (rename_relation (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r t i0) ∈
      submodule_product_weight_bound_inductive_estimates p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k := by
    intro t
    have a1 := polynomial_evaluation_main_result p r m k t from_membership
    obtain ⟨exponential_size_bound, product_le_exponential, -⟩ := witt_vector_rename p d r m k i0
    have a2 := exponential_size_bound (Submodule.mem_map_of_mem a1)
    rw [AlgHom.toLinearMap_apply, product_le_exponential] at a2
    exact a2
  have h_total_degree_bound : ∀ i : Fin d, (conditional_polynomial_factor (K := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * exists_renaming_subgroup d κ j := by
    intro i
    unfold conditional_polynomial_factor
    split_ifs with hji
    · exact (total_degree_bound_of_homogeneous h hh i).trans (by omega)
    · refine (total_degree_bound_of κ δ i).trans ?_
      have : monodromy_exponent_at_index d κ i ≤ exists_renaming_subgroup d κ j := recursive_sequence_monotonicity_height_bound_monomial_system hd κ (by omega)
      have := Nat.mul_le_mul_right d this
      unfold monodromy_exponent_at_index at *
      nlinarith
  have h_has_fderiv : R.totalDegree ≤ d * (κ + (d + 1) * exists_renaming_subgroup d κ j) := by
    refine (totalDegree_finset_prod _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h_total_degree_bound i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have h_finrank_bound_3 : C'.totalDegree ≤ G * d := by
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((total_degree_bound_of_variable_product _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)
  have h0 : ∀ l : index_type_convenience r × Fin d, 1 ≤ constant_ring_dimension_map d r m l := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (index_type_convenience r × Fin d) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      y.totalDegree ≤ threshold_k d r s l m κ / 2 →
      map_stab p (constant_ring_dimension_map d r m) _ y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) _ 1 ((threshold_k d r s l m κ / 2 : ℕ) : ℝ) :=
    fun y hy => frobenius_image_in h0 y hy
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · exact (totalDegree_mul _ _).trans (by omega)
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · have e1 := totalDegree_mul (R * C') Q₃
    have e2 := totalDegree_mul R C'
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))
  · have e1 := totalDegree_mul (R * C') Q₄
    have e2 := totalDegree_mul R C'
    omega

end bounded_height_framework.A
