import Proofs.directional_derivative_aeval

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.field_jacobian_criterion_main.directional_derivations
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : system_data (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem pderiv_aeval_identity {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem substitution_inr_variable {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x w : ι → k) (n : ι) :
    directional_derivative_eval_directional_derivative_aeval c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [directional_derivative_eval_directional_derivative_aeval, pderiv_X, Pi.single_apply]

theorem lift_substitution_chain_rule (c : 𝓛.γ → k) (w : represents 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    directional_derivative_eval_directional_derivative_aeval c (lift_to_away_den 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, eval_split_vars_hom c a (pderiv (.inr m) P) * ∑ l,
          aeval (lift_to_away_den 𝓛 a ξ) (pderiv l (single_entry_row 𝓛 a ξ m)) * w l := by
  classical
  have boolean_component_weight : (fun n => eval_split_vars_hom c (lift_to_away_den 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (single_entry_row 𝓛 a ξ l)) n :
          MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [aeval_split_sum_elim]
    exact ghost_eval_sum_elim_compat 𝓛 a ξ c
  rw [lift, aeval_expansion_directional_derivative_aeval, boolean_component_weight, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, directional_derivative_gamma_variable, mul_zero, Finset.sum_const_zero,
      zero_add,
    rename_inr, aeval_split_sum_elim]

theorem jacobian_matrix_identity {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (boolean_component_weight : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (lift_to_away_den 𝓛 a ξ) (pderiv l (single_entry_row 𝓛 a ξ m)) * transformed_matrix 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [substitution_poly_at_embedding, pderiv_aeval_identity, boolean_component_weight]
    rfl
  · rw [ghost_component_shift_decomp 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, new_var_X, pderiv_aeval_identity, transformed_matrix, Sum.elim_inr,
      Equiv.apply_symm_apply, matrix_row_map]

theorem partial_derivative_rename_inr (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    eval_split_vars_hom c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) =
        aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, aeval_split_sum_elim, aeval_rename]
  rfl

theorem substitution_orthogonality (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (boolean_component_weight : matrix_identity_and_orthogonality 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : diophantine_approximation_bounds 𝓛 a ξ) : directional_derivative_eval_directional_derivative_aeval c (lift_to_away_den 𝓛 a ξ) (transformed_matrix 𝓛 a ξ v i)
        (jacobian_like_matrix 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [jacobian_like_matrix, lift_substitution_chain_rule]
    simp only [jacobian_matrix_identity ξ boolean_component_weight.1]
    exact boolean_component_weight.2 i u.1 u.2
  · rw [jacobian_like_matrix, directional_derivative_sub_directional_derivative_aeval, directional_derivative_one, new_var_X, rename_X, substitution_inr_variable]
    simp [transformed_matrix, matrix_row_map]
  · rw [jacobian_like_matrix, directional_derivative_sub_directional_derivative_aeval, lift_substitution_chain_rule, new_var_X, rename_X, substitution_inr_variable]
    simp only [jacobian_matrix_identity ξ boolean_component_weight.1, partial_derivative_rename_inr]
    simp [transformed_matrix, matrix_row_map]

end bounded_height_framework.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.field_jacobian_criterion_main.directional_derivations
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : system_data (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def jacobian_matrix_def_lifted_polynomial_coefficient_bounds (c : 𝓛.γ → k) : Matrix (diophantine_approximation_bounds 𝓛 a ξ) (diophantine_approximation_bounds 𝓛 a ξ) k :=
  fun δ δ' => eval_split_vars_hom c (lift_to_away_den 𝓛 a ξ) (pderiv (.inr (.inr ((combined_index_equiv_fin 𝓛 a ξ).symm δ'))) (jacobian_like_matrix 𝓛 a ξ δ))

omit [Field k] in
theorem aeval_partial_derivative_delta {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k)
    (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem substitution_delta_equals_partial_derivative {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : directional_derivative_eval_directional_derivative_aeval c x (fun l => if l = n then 1 else 0) P =
        eval_split_vars_hom c x (pderiv (.inr n) P) := by
  simp [directional_derivative_eval_directional_derivative_aeval]

theorem partial_derivative_lift_identity (m : Fin d) (u : non_exceptional_indices 𝓛) :
    aeval (lift_to_away_den 𝓛 a ξ) (pderiv (.inr ((combined_index_equiv_fin 𝓛 a ξ).symm (.inl u))) (single_entry_row 𝓛 a ξ m)) = if m =
        u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have kernel_nonzero : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ embedding_in_univ_map 𝓛 j)
    rw [substitution_poly_at_embedding, pderiv_X, if_neg kernel_nonzero]
    simp [Pi.single_apply]
  · rw [ghost_component_shift_decomp 𝓛 a ξ ⟨m, h⟩, new_var_X]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq,
        Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all

theorem pderiv_lift_inr_zero (m : Fin d) (ε : Unit ⊕ nonvanishing_indices a ξ) :
    aeval (lift_to_away_den 𝓛 a ξ) (pderiv (.inr ((combined_index_equiv_fin 𝓛 a ξ).symm (.inr ε))) (single_entry_row 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [substitution_poly_at_embedding, pderiv_X]
    simp [Pi.single_apply]
  · rw [ghost_component_shift_decomp 𝓛 a ξ ⟨m, h⟩, new_var_X]
    simp [pderiv_X, Pi.single_apply]

theorem pderiv_lift_expansion (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : diophantine_approximation_bounds 𝓛 a ξ) :
    eval_split_vars_hom c (lift_to_away_den 𝓛 a ξ) (pderiv (.inr (.inr ((combined_index_equiv_fin 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, eval_split_vars_hom c a (pderiv (.inr m) P) *
        aeval (lift_to_away_den 𝓛 a ξ) (pderiv (.inr ((combined_index_equiv_fin 𝓛 a ξ).symm δ)) (single_entry_row 𝓛 a ξ m)) := by
  classical
  rw [← substitution_delta_equals_partial_derivative, lift_substitution_chain_rule]
  simp only [aeval_partial_derivative_delta]

theorem bilinear_form_inl_inl_lifted_polynomial_coefficient_bounds_3 (c : 𝓛.γ → k) (u u' : non_exceptional_indices 𝓛) :
    jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c (.inl u) (.inl u') = eval_split_vars_hom c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [jacobian_matrix_def_lifted_polynomial_coefficient_bounds, jacobian_like_matrix, pderiv_lift_expansion]
  simp only [partial_derivative_lift_identity, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

theorem bilinear_form_inl_inr_zero (c : 𝓛.γ → k) (u : non_exceptional_indices 𝓛) (ε : Unit ⊕ nonvanishing_indices a ξ) :
    jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [jacobian_matrix_def_lifted_polynomial_coefficient_bounds, jacobian_like_matrix, pderiv_lift_expansion]
  simp [pderiv_lift_inr_zero]

theorem bilinear_form_inr_inr_lifted_polynomial_coefficient_bounds_3 (c : 𝓛.γ → k) (ε ε' : Unit ⊕ nonvanishing_indices a ξ) :
    jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [jacobian_matrix_def_lifted_polynomial_coefficient_bounds, jacobian_like_matrix, new_var_X, rename_X, map_sub, pderiv_X, Pi.single_apply,
        Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [jacobian_matrix_def_lifted_polynomial_coefficient_bounds, jacobian_like_matrix, map_sub, map_sub, pderiv_lift_expansion]
    simp only [pderiv_lift_inr_zero, mul_zero, Finset.sum_const_zero, sub_zero, new_var_X,
        rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem partial_derivative_matrix_nonsingular (c : 𝓛.γ → k) (hS : nonvanishing_jacobian_on_embedding 𝓛 c a) :
    (Matrix.of fun u u' : non_exceptional_indices 𝓛 => eval_split_vars_hom c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, h_sup_w_pos⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩)
      (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun h_sup_w_pos ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pderiv_subst_commute_jacobian_degree_bounds, aeval_subst_composition, dif_neg u.2, mul_comm]

theorem bilinear_form_nonsingular (c : 𝓛.γ → k) (hS : nonvanishing_jacobian_on_embedding 𝓛 c a) :
    (jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact bilinear_form_inl_inr_zero ξ c u ε
  have blocks_eq : (jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, bilinear_form_inr_inr_lifted_polynomial_coefficient_bounds_3, Matrix.one_apply]
  have hd_one_one : (jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : non_exceptional_indices 𝓛 =>
      eval_split_vars_hom c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact bilinear_form_inl_inl_lifted_polynomial_coefficient_bounds_3 ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂,
      blocks_eq, Matrix.det_one, mul_one,
    hd_one_one]
  exact partial_derivative_matrix_nonsingular c hS

theorem partial_derivative_subst_rename (c : 𝓛.γ → k) (i j : Fin (objective_function 𝓛 a ξ)) :
    aeval (lift_to_away_den 𝓛 a ξ) (pderiv (Sum.inr j : represents 𝓛 a ξ)
        (subst c (jacobian_like_matrix 𝓛 a ξ (combined_index_equiv_fin 𝓛 a ξ i)))) =
      eval_split_vars_hom c (lift_to_away_den 𝓛 a ξ) (pderiv (.inr (.inr j)) (jacobian_like_matrix 𝓛 a ξ (combined_index_equiv_fin 𝓛 a ξ i))) := by
  classical
  rw [pderiv_subst_commute_jacobian_degree_bounds, aeval_subst_composition]

theorem aeval_subst_nonzero (c : 𝓛.γ → k) (hS : nonvanishing_jacobian_on_embedding 𝓛 c a) :
    aeval (lift_to_away_den 𝓛 a ξ) (bounded_height_framework.V.four_distinct_indices.jacobian_matrix_outside_set fun j => subst c ((new_structure_instance 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [bounded_height_framework.V.four_distinct_indices.jacobian_matrix_outside_set, AlgHom.map_det]
  have hE : (aeval (lift_to_away_den 𝓛 a ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (subst c ((new_structure_instance 𝓛 a ξ).ρ i))) =
      (jacobian_matrix_def_lifted_polynomial_coefficient_bounds (a := a) ξ c).submatrix (combined_index_equiv_fin 𝓛 a ξ) (combined_index_equiv_fin 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
        jacobian_matrix_def_lifted_polynomial_coefficient_bounds,
      Equiv.symm_apply_apply]
    exact partial_derivative_subst_rename ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact bilinear_form_nonsingular ξ c hS

end bounded_height_framework.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

theorem rename_injective_lifted_polynomial_coefficient_bounds {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    mv_polynomial_coefficient_sum_abs (rename f P) = mv_polynomial_coefficient_sum_abs P := by
  classical
  unfold mv_polynomial_coefficient_sum_abs
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem sub_le_add_x {σ : Type} (P Q : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (P - Q) ≤
    mv_polynomial_coefficient_sum_abs P + mv_polynomial_coefficient_sum_abs Q := by
  rw [sub_eq_add_neg]
  exact (subadditivity_of_complexity _ _).trans (by rw [mv_polynomial_l1_norm_neg])

theorem X_two_one {σ : Type} (n : σ) : choice_admissibility 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, mv_polynomial_l1_norm_monomial]
  norm_num

theorem linear_binomial_lifted_polynomial_coefficient_bounds {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) :
    choice_admissibility 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (sub_le_add_x _ _).trans ?_⟩
  rw [X, C_apply, mv_polynomial_l1_norm_monomial, mv_polynomial_l1_norm_monomial]
  norm_num
  omega

theorem height_aeval {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, choice_admissibility 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent b P) :
    (aeval Φ P).totalDegree ≤ b ∧ mv_polynomial_coefficient_sum_abs (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (total_degree_bound_for_monomial_eval Φ hΦ m _).1.trans (hm m hm'))
  · refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, mv_polynomial_coefficient_sum_abs (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (total_degree_bound_for_monomial_eval Φ hΦ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : system_data (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem chart_map_coeff_bound (l : Fin d) : choice_admissibility 2 1 (single_entry_row 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [substitution_poly_at_embedding]
    exact X_two_one _
  · rw [ghost_component_shift_decomp 𝓛 a ξ ⟨l, h⟩, new_var_X]
    exact linear_binomial_lifted_polynomial_coefficient_bounds _ (shift_natAbs_le_one_lifted_polynomial_coefficient_bounds a l)

theorem sum_elim_lifted_polynomial_coefficient_bounds (m : 𝓛.γ ⊕ Fin d) :
    choice_admissibility 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (single_entry_row 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ represents 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact X_two_one _
  · have h := chart_map_coeff_bound 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans
        h.1, by rw [Sum.elim_inr, rename_injective_lifted_polynomial_coefficient_bounds Sum.inr_injective]; exact h.2⟩

theorem lift_degree_and_coeff_bound_lifted_polynomial_coefficient_bounds {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : main_estimates_and_descent b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ mv_polynomial_coefficient_sum_abs (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  height_aeval _ (sum_elim_lifted_polynomial_coefficient_bounds 𝓛 a ξ) hP

theorem height_rename_preserves {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent b P) : main_estimates_and_descent b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (rename_injective_lifted_polynomial_coefficient_bounds hf P).trans_le hP.2⟩

theorem eval_pair_satisfies_target {g e : ℕ} (hg : 𝓛.size_parameter_class g) (h_surjective_family : e ≤ g) (hξ : ∀ i, main_estimates_and_descent e (ξ i))
    (δ : diophantine_approximation_bounds 𝓛 a ξ) :
    main_estimates_and_descent (2 * g + 1) (jacobian_like_matrix 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := lift_degree_and_coeff_bound_lifted_polynomial_coefficient_bounds 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [jacobian_like_matrix, new_var_X, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (sub_le_add_x _ _).trans ?_⟩
    rw [X, mv_polynomial_l1_norm_monomial, max_coeff_one_polynomial_l1_norm_height]
    omega
  · have h := lift_degree_and_coeff_bound_lifted_polynomial_coefficient_bounds 𝓛 a ξ (height_rename_preserves Sum.inr_injective (hξ z.1))
    rw [jacobian_like_matrix, new_var_X, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        (h.1.trans (by omega))),
      (sub_le_add_x _ _).trans ?_⟩
    rw [X, mv_polynomial_l1_norm_monomial]
    have := (h.2.trans (h2 e h_surjective_family))
    simp only [Int.natAbs_one]
    omega

theorem degree_bound_lifted_polynomial_coefficient_bounds_3 {g e : ℕ} (hg : 𝓛.size_parameter_class g) (h_surjective_family : e ≤ g) (hξ : ∀ i, main_estimates_and_descent e (ξ i)) :
    (new_structure_instance 𝓛 a ξ).size_parameter_class (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [new_structure_instance], by simp [new_structure_instance]⟩,
    fun j => eval_pair_satisfies_target 𝓛 a ξ hg h_surjective_family hξ (combined_index_equiv_fin 𝓛 a ξ j)⟩

theorem exists_poly_representation {e : ℕ} (he : 0 < e) (hξ : ∀ i, main_estimates_and_descent e (ξ i)) (l : represents 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, main_estimates_and_descent e P ∧ lift_to_away_den 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [lift_to_away_den]⟩
    have := (X_two_one (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [lift_to_away_den, Sum.elim_inr]
    rcases combined_index_equiv_fin 𝓛 a ξ j with u | _ | z
    · have hs := linear_binomial_lifted_polynomial_coefficient_bounds u.1 (t := -shift a u.1) (by simpa using shift_natAbs_le_one_lifted_polynomial_coefficient_bounds a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [evaluation_map_lifted_polynomial_coefficient_bounds]
    · exact ⟨1, ⟨by simp, by rw [← mv_polynomial_coefficient_sum_abs, max_coeff_one_polynomial_l1_norm_height]; exact Nat.one_le_two_pow⟩, by
          simp [evaluation_map_lifted_polynomial_coefficient_bounds]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end bounded_height_framework.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds

end
