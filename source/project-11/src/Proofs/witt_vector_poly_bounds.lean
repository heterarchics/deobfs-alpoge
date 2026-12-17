import Proofs.witt_vector_rename_frobenius
import Proofs.shifted_eval_bezout
import Proofs.polynomial_complexity_bounds

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial multivariate_polynomial_homogeneous.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section Factors

variable {K : Type} [Field K] {d r : ℕ}

private def conditional_polynomial_def (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) :
    MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d) K :=
  if j ≤ (i : ℕ) then substitute_two_var_witt_vector_polynomial_bounds_2 K d r h i else monomial_product_term K d r κ δ i

private theorem product_decomposition_witt_vector_polynomial_bounds_2 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    split_product_polynomial K d r h κ δ j = ∏ i, conditional_polynomial_def (r := r) h κ δ j i := by
  simp only [split_product_polynomial, conditional_polynomial_def, Finset.prod_ite, not_le]

private theorem product_split_at_index_j (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ}
    (hj : j < d) :
    split_product_polynomial K d r h κ δ j = substitute_two_var_witt_vector_polynomial_bounds_2 K d r h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, conditional_polynomial_def (r := r) h κ δ j i ∧
      split_product_polynomial K d r h κ δ (j + 1) = monomial_product_term K d r κ δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, conditional_polynomial_def (r := r) h κ δ j i := by
  simp only [product_decomposition_witt_vector_polynomial_bounds_2]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  refine ⟨by simp [conditional_polynomial_def], ?_⟩
  congr 1
  · simp [conditional_polynomial_def]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have kernel_nonzero : (i : ℕ) ≠ j := fun e ↦ (Finset.mem_erase.1 hi).1 (Fin.ext e)
  simp only [conditional_polynomial_def]
  split_ifs <;> first | rfl | omega

private theorem product_variables_degree_bound (s : Finset (Fin d)) (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ (totalDegree_X _).le).trans ?_
  simpa using s.card_le_univ

private theorem homogeneous_component_degree_bound_witt_vector_polynomial_bounds_2 (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) : (substitute_two_var_witt_vector_polynomial_bounds_2 K d r h i).totalDegree ≤ δ := by
  have H : (substitute_two_var_witt_vector_polynomial_bounds_2 K d r h i).IsHomogeneous (1 * δ) := by
    rw [substitute_two_var_witt_vector_polynomial_bounds_2, aeval_def]
    refine hh.eval₂ _ _ (fun c ↦ isHomogeneous_C _ c) fun k ↦ ?_
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

private theorem degree_bound_witt_vector_polynomial_bounds_2 (κ δ : ℕ) (i : Fin d) :
    (monomial_product_term K d r κ δ i).totalDegree ≤
      δ + shifted_index_function d κ i + shifted_index_function d κ i * d := by
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
    (add_le_add ?_ ?_)) ?_) <;> refine (totalDegree_pow _ _).trans ?_
  · simp
  · simp
  · exact Nat.mul_le_mul_left _ (product_variables_degree_bound _ _)

end Factors

private theorem bounded_degree_in_module {ι : Type} {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K]
    (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) : map_stab p dep K f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha ↦
    ball_monotonicity (homogeneous_poly_in_degree_filtration h0 (isHomogeneous_monomial _ rfl)) ?_
  exact_mod_cast (le_totalDegree ha).trans hf

private theorem monotone_witt_vector_polynomial_bounds_2 {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ i ≤
    bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

private theorem linear_bound_by_half {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ)
    {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ j) + bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j + 1) * d + 3 * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j +
        1) + κ ≤
      bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ / 2 := by
  have hG : bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j + 1) = 8 * d * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ j := by unfold bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup; ring
  have hκ : κ + 1 ≤ bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ j := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have independent_on_Z : 8 * d * (κ + 1) ≤ bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j + 1) := hG ▸ Nat.mul_le_mul_left _ hκ
  have d_hyp := Nat.mul_le_mul_left (50 * d) (monotone_witt_vector_polynomial_bounds_2 hd κ (show j + 1 ≤ d + 1 by omega))
  have h_mul_le_mul_14 : 50 * d * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1) ≤ bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num), bounded_height_framework.height_bound_monomial_system.threshold_k]
    calc 50 * d * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1) * 2 = 100 * d * 1 * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1) := by ring
      _ ≤ 100 * d * r ^ 4 * (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s + 1) + bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))) (Nat.le_add_left                      _ _)
  have ha : (d + 1) * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ j ≤ bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j + 1) ≤ d * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  nlinarith

theorem main_submodule_membership (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (j : ℕ) (hj : j < d) :
    map_stab p (constant_dim_product_value d r m) _ (split_product_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ (j + 1)) ∈
      (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          {(∏ i, map_stab p (constant_dim_product_value d r m) _ (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i))) ^ bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j +
              1)} ⊔
              submodule_from_eval_product_at_k p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k ⊔
        Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          {map_stab p (constant_dim_product_value d r m) _ (split_product_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ j)}) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 ((bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ / 2 : ℕ) : ℝ) := by
  have hB := linear_bound_by_half hd hr s l m κ hj
  obtain ⟨h_scaled_product_cont, h_f_succ_eq⟩ := product_split_at_index_j (r := r) h κ δ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    degree_bounded_polynomial_identity (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h δ (bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j + 1)) ⟨j, hj⟩ h0 hh
  set i₀ : Fin d := ⟨j, hj⟩
  set G := bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ (j + 1)
  set R := ∏ i ∈ Finset.univ.erase i₀, conditional_polynomial_def (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (r := r) h κ δ j i
  set C := (∏ i ∈ Finset.univ.erase i₀, (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i) : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r ×
      Fin d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) ^ G
  have power_series_homogenized_eval :
      (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i₀) : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ G * C = (∏ i, X
          (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i)) ^ G := by
    rw [← mul_pow, Finset.mul_prod_erase Finset.univ
        (fun i ↦ X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i)) (Finset.mem_univ i₀)]
  have key : split_product_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ (j + 1) =
      split_product_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ j * (C * Q₁) + (∏ i, X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i)) ^ G * (R * Q₂) +
        rename_relation_at_index_i (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r 4 i₀ * (R * C * Q₃) + rename_relation_at_index_i (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r 5 i₀ * (R * C * Q₄) := by
    have hm : monomial_product_term (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r κ δ i₀ = X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i₀) ^ δ * X
        (bounded_height_framework.height_bound_monomial_system.index_type_convenience.m, i₀) ^ G * C := rfl
    rw [h_f_succ_eq, h_scaled_product_cont, hm, hE, ← power_series_homogenized_eval]
    ring
  have from_membership : 1 ≤ k := by have := (bound_triple_inequality_witt_vector_polynomial_bounds_2 s l m κ d r hd hr).1; omega
  have hrel (t : Fin 7) : map_stab p (constant_dim_product_value d r m) _ (rename_relation_at_index_i (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r t i₀) ∈
      submodule_from_eval_product_at_k p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k := by
    have := witt_map_ideal_bound p d r m k i₀
      (Submodule.mem_map_of_mem (frobenius_image_in_ideal p r m k t from_membership))
    rwa [AlgHom.toLinearMap_apply, witt_map_frobenius_compat] at this
  have h_total_degree_bound (i : Fin d) :
      (conditional_polynomial_def (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ j :=
          by
    unfold conditional_polynomial_def
    split_ifs with hji
    · exact (homogeneous_component_degree_bound_witt_vector_polynomial_bounds_2 h hh i).trans (by omega)
    · refine (degree_bound_witt_vector_polynomial_bounds_2 κ δ i).trans ?_
      have := monotone_witt_vector_polynomial_bounds_2 hd κ (show (i : ℕ) + 1 ≤ j by omega)
      have := Nat.mul_le_mul_right d this
      unfold shifted_index_function
      nlinarith
  have hR : R.totalDegree ≤ d * (κ + (d + 1) * bounded_height_framework.height_bound_monomial_system.exists_renaming_subgroup d κ j) := by
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ h_total_degree_bound i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hC : C.totalDegree ≤ G * d := (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (product_variables_degree_bound _ _))
  have hD (y : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r × Fin d) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (hy : y.totalDegree ≤ bounded_height_framework.height_bound_monomial_system.threshold_k d
      r s l m κ / 2) :
      map_stab p (constant_dim_product_value d r m) _ y ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 ((bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ / 2 : ℕ) : ℝ) :=
    bounded_degree_in_module (fun _ ↦ Nat.succ_pos m) y hy
  have main_result_ref := totalDegree_mul R C
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;>
    refine Submodule.mul_mem_mul ?_ (hD _ ((totalDegree_mul _ _).trans (by omega)))
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · rw [map_pow, map_prod]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))

end multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds
