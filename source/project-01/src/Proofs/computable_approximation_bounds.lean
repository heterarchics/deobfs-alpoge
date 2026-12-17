import Proofs.bounded_height_properties

namespace number_field_discriminant_height_bounds

open Matrix

theorem exists_computable_monotone_approximation_bound : ∃ F, Computable F ∧ Monotone F ∧ ∀ (K : Type) [Field K] [CharZero K],
    X.step_function_structure_entropy_decomposition_determinant (fun n => {z : K | poly_bound_inductive n z}) F := by
  obtain ⟨Φ, c, h⟩ := exists_closure_under_ring_ops
  obtain ⟨F, a, b, d⟩ := X.exists_g_matching_F_H c.1
  exact ⟨F, a, b, fun K _ _ => d K _ (fun k z a => poly_bound_inductive.mono a k) (fun a k l => integer_height_bound_number_field_discriminant_height_bounds k l)
    fun n a b p q => ⟨(h K n a b p q).1, (h K n a b p q).2.2.1⟩⟩

theorem exists_polynomial_eval_approximation_bound : ∃ Φ, computable_monotone_unbounded_modular_forms_cones_isogenies Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (P : Polynomial K) (z : K),
    P.natDegree ≤ n → (∀ i, poly_bound_inductive n (P.coeff i)) → poly_bound_inductive n z → poly_bound_inductive (Φ n) (P.eval z) := by
  obtain ⟨F, cF, -, hF⟩ := exists_computable_monotone_approximation_bound
  obtain ⟨Φ, c, h⟩ := computable_function_dominated_by_monotone (Φ := fun n => F (F (F n))) (by fun_prop)
  exact ⟨Φ, c, fun K _ _ n P z d s k => poly_bound_inductive.mono ((hF K).eval ⟨d, s⟩ k) (h n n le_rfl)⟩

theorem matrix_product_approximation_bound {K : Type} [Field K] {F : ℕ → ℕ} (h : X.step_function_structure_entropy_decomposition_determinant (fun n => {z : K | poly_bound_inductive n z}) F) {n : ℕ} {ι κ μ : Type} [Fintype κ]
    {A : Matrix ι κ K} {B : Matrix κ μ K} (c : Fintype.card κ ≤ n) (a : ∀ i j, poly_bound_inductive n (A i j))
    (b : ∀ i j, poly_bound_inductive n (B i j)) (i j) : poly_bound_inductive (F (F n)) ((A * B) i j) :=
  h.sum Finset.univ (c.trans (by have := h.le n; omega)) fun k _ => h.mul (a i k) (b k j)

theorem ite_one_zero_approximation {K : Type} [Field K] [CharZero K] {n : ℕ} {p : Prop} [Decidable p] :
    poly_bound_inductive (n + 1) (if p then 1 else 0 : K) := by
  split_ifs
  · simpa using rational_height_bound_number_field_discriminant_height_bounds (K := K) (n := n + 1) (q := 1) (by simp) (by simp)
  · simpa using rational_height_bound_number_field_discriminant_height_bounds (K := K) (n := n + 1) (q := 0) (by simp) (by simp)

theorem exists_matrix_determinant_inverse_eigenvalue_bound : ∃ Φ, computable_monotone_unbounded_modular_forms_cones_isogenies Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K),
    Fintype.card ι ≤ n → (∀ i j, poly_bound_inductive n (A i j)) → poly_bound_inductive (Φ n) A.det ∧ (∀ i j, poly_bound_inductive (Φ n) (A⁻¹ i j)) ∧
      ∀ (x : K) (y : ι → K), y ≠ 0 → A *ᵥ y = x • y → poly_bound_inductive (Φ n) x := by
  obtain ⟨F, cF, mF, hF⟩ := exists_computable_monotone_approximation_bound
  obtain ⟨F', h_filtration_2, -, hF'⟩ := X.poly_filtration_lift cF
  obtain ⟨G, gb_result⟩ : ∃ G : ℕ → ℕ, G = fun n => F (F (F n) + n.factorial) := ⟨_, rfl⟩
  obtain ⟨G', g_def⟩ : ∃ G : ℕ → ℕ, G = fun n => F' (F' (F' n) + n.factorial) := ⟨_, rfl⟩
  have cG : Computable G := by rw [gb_result]; fun_prop
  have h_computable_9 : Computable G' := by rw [g_def]; fun_prop
  obtain ⟨R, nat_matrix_to_real, hR⟩ := exists_root_height_bound
  have nat_matrix_to_real_fwd := nat_matrix_to_real.1
  obtain ⟨Φ, c, h⟩ := computable_function_dominated_by_monotone (Φ := fun n => F (G (n + 1)) + R (G' (F' (F' (F' (n + 1))))))
    (by fun_prop)
  refine ⟨Φ, c, fun K _ _ n ι _ _ A k a => ?_⟩
  replace hF := hF K
  replace hF' := hF' K _ hF
  have hG (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (M : Matrix κ κ K) (hc : Fintype.card κ ≤ n)
      (hM : ∀ i j, poly_bound_inductive n (M i j)) : poly_bound_inductive (G n) M.det := by
    rw [gb_result]; exact hF.det n κ M hc hM
  have hG' (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (Polynomial K))
      (hc : Fintype.card κ ≤ n) (hM : ∀ i j, M i j ∈ X.hermitian_complex_structure (fun n => {z : K | poly_bound_inductive n z}) n) :
      M.det ∈ X.hermitian_complex_structure (fun n => {z : K | poly_bound_inductive n z}) (G' n) := by
    rw [g_def]; exact hF'.det n κ M hc hM
  have l := h n n le_rfl
  have a' : ∀ i j, poly_bound_inductive (n + 1) (A i j) := fun i j => (a i j).mono (by omega)
  have d : poly_bound_inductive (G (n + 1)) A.det := hG _ ι A (by omega) a'
  refine ⟨poly_bound_inductive.mono (hF.up d) (by omega), fun i j => ?_, fun x y residual_vector e => ?_⟩
  · rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
    refine poly_bound_inductive.mono (hF.mul d.inv_2.1 (hG _ ι _ (by omega) fun s t => ?_)) (by omega)
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; exact ite_one_zero_approximation
    · exact a' s t
  · have m := hG' (F' (F' (F' (n + 1)))) ι (charmatrix A) (by
      have := hF'.le (n + 1)
      have := hF'.le (F' (n + 1))
      have := hF'.le (F' (F' (n + 1)))
      omega) fun i j => by
        obtain ⟨p, q⟩ := hF.C (n := n + 1) (by omega) (a' i j)
        rw [charmatrix_apply]
        refine hF'.sub_2 ?_ p
        rw [diagonal_apply]
        split_ifs
        · exact q
        · simpa using hF'.int (n := n + 1) 0 (by omega) (by simp)
    refine poly_bound_inductive.mono (hR K _ A.charpoly x A.charpoly_monic.ne_zero m.1 m.2 ?_) (by omega)
    rw [Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    exact ⟨y, residual_vector, by simp [sub_mulVec, e]⟩

theorem exists_null_space_basis_bound : ∃ Φ, computable_monotone_unbounded_modular_forms_cones_isogenies Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (ι κ : Type) [Fintype ι]
    (A : κ → ι → K),
    Fintype.card ι ≤ n → (∀ k i, poly_bound_inductive n (A k i)) → ∃ y : Fin n → ι → K, (∀ j i, poly_bound_inductive (Φ n) (y j i)) ∧
      ∀ x, (∀ k, A k ⬝ᵥ x = 0) ↔ x ∈ Submodule.span K (Set.range y) := by
  classical
  obtain ⟨F, cF, mF, hF⟩ := exists_computable_monotone_approximation_bound
  obtain ⟨D, continuous_sum_fderiv_complex_part_sq, hD⟩ := exists_matrix_determinant_inverse_eigenvalue_bound
  have h_sigma_component := continuous_sum_fderiv_complex_part_sq.1
  obtain ⟨Φ, c, h⟩ := computable_function_dominated_by_monotone (Φ := fun n => F (F (F (F (F (F (F (D (F (F n)))))))))) (by fun_prop)
  refine ⟨Φ, c, fun K _ _ n ι κ _ A k a => ?_⟩
  replace hF := hF K
  rcases isEmpty_or_nonempty ι with z | z
  · exact ⟨0, fun _ i => z.elim i, fun x => iff_of_true (fun _ => by simp [dotProduct])
      (Subsingleton.elim 0 x ▸ zero_mem _)⟩
  obtain ⟨μ, s, -, sp, li⟩ := exists_linearIndependent' K A
  have := li.finite
  have := Fintype.ofFinite μ
  have m : Fintype.card μ ≤ n := by simpa using li.fintype_card_le_finrank.trans (by simpa using k)
  let B : Matrix μ ι K := Matrix.of (A ∘ s)
  have b : ∀ i j, poly_bound_inductive n (B i j) := fun i j => a _ _
  obtain ⟨S, b', u⟩ : ∃ S : Matrix ι μ K, (∀ i j, poly_bound_inductive n (S i j)) ∧ IsUnit (B * S).det := by
    obtain ⟨ν, t, -, prod_type_decidable, sc_inv_lam_pow_c⟩ := exists_linearIndependent' K B.col
    have := sc_inv_lam_pow_c.finite
    have := Fintype.ofFinite ν
    have e : Fintype.card μ = Fintype.card ν := by
      rw [← finrank_span_eq_card sc_inv_lam_pow_c, prod_type_decidable, ← rank_eq_finrank_span_cols]
      exact (LinearIndependent.rank_matrix (M := B) li).symm
    let g := Fintype.equivOfCardEq e
    obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by have := Fintype.card_pos (α := ι); omega⟩
    refine ⟨Matrix.of fun i j => if i = t (g j) then 1 else 0, fun _ _ => ite_one_zero_approximation, ?_⟩
    rw [← isUnit_iff_isUnit_det, ← linearIndependent_cols_iff_isUnit]
    convert sc_inv_lam_pow_c.comp g g.injective using 1
    ext j i
    simp [mul_apply]
  have ker : ∀ x, (∀ k, A k ⬝ᵥ x = 0) ↔ B *ᵥ x = 0 := fun x =>
    ⟨fun e => funext fun i => e _, fun e k => by
      have : A k ∈ Submodule.span K (Set.range (A ∘ s)) := sp ▸ Submodule.subset_span ⟨k, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 this
      rw [← hc, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by
        rw [smul_dotProduct, show (A ∘ s) i ⬝ᵥ x = 0 from congrFun e i, smul_zero]⟩
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using k)
  have sj := Function.invFun_surjective f.injective
  have l1 := hF.le n
  have sum_type_cardinality_bound := hF.le (F n)
  have H1_pi_plus_terms_le_exp_T := continuous_sum_fderiv_complex_part_sq.2.2 (F (F n))
  have cp_log_q_times_H1_pi_le_q_times := hF.le (D (F (F n)))
  have counting_function_upper_bound_choice_cardinality_bounds := hF.le (F (D (F (F n))))
  have height_plus_one_le_two_pow_bit := hF.le (F (F (D (F (F n)))))
  have bit_length_le_threshold := hF.le (F (F (F (D (F (F n))))))
  have choice_I2_lower_bound := (hD K _ μ (B * S) (by omega) (matrix_product_approximation_bound hF k b b')).2.1
  have choice_alpha_exponential_bound := matrix_product_approximation_bound hF (n := D (F (F n))) (by omega) choice_I2_lower_bound fun i j => (b i j).mono (by omega)
  have choice_lower_bound := matrix_product_approximation_bound hF (by omega) (fun i j => (b' i j).mono (by omega)) choice_alpha_exponential_bound
  refine ⟨(1 - S * ((B * S)⁻¹ * B)).col ∘ Function.invFun f, fun j i => ?_,
    fun x => ?_⟩
  · refine poly_bound_inductive.mono (hF.sub_2 (poly_bound_inductive.mono (m := 0 + 1) ?_ (by omega)) (choice_lower_bound _ _)) (h n n le_rfl)
    rw [one_apply]
    exact ite_one_zero_approximation
  · rw [ker, sj.range_comp, ← range_mulVecLin]
    constructor
    · intro e
      exact ⟨x, by rw [mulVecLin_apply, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e,
        mulVec_zero, mulVec_zero, sub_zero]⟩
    · rintro ⟨w, rfl⟩
      rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        mul_nonsing_inv_cancel_left _ _ u, sub_self, zero_mulVec]

theorem exists_linear_system_solution_bound : ∃ Φ, computable_monotone_unbounded_modular_forms_cones_isogenies Φ ∧ ∀ (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] (n : ℕ) (ι κ : Type) [Fintype ι]
    (A : κ → ι → 𝕜) (b : κ → 𝕜),
    Fintype.card ι ≤ n → (∀ k i, poly_bound_inductive n (A k i)) → (∀ k, poly_bound_inductive n (b k)) → (∃ x, ∀ k, A k ⬝ᵥ x = b k) →
      ∃ x, (∀ i, poly_bound_inductive (Φ n) (x i)) ∧ ∀ k, A k ⬝ᵥ x = b k := by
  obtain ⟨K, large_bound_formula, hK⟩ := exists_null_space_basis_bound
  obtain ⟨R, nat_matrix_to_real, hR⟩ := exists_closure_under_ring_ops
  have h_large_bound_formula := large_bound_formula.1
  have nat_matrix_to_real_fwd := nat_matrix_to_real.1
  obtain ⟨Φ, c, h⟩ := computable_function_dominated_by_monotone (Φ := fun n => R (K (n + 1))) (by fun_prop)
  refine ⟨Φ, c, fun 𝕜 _ _ n ι κ _ A b k a a' ⟨x, hx⟩ => ?_⟩
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := hK 𝕜 (n + 1) (Option ι) κ (fun k o => o.elim (-b k) (A k)) (by simpa using k)
    fun k o => by
      cases o
      exacts [(a' k).inv_2.2.mono (by omega), (a k _).mono (by omega)]
  have m := (y2 fun o => o.elim 1 x).1 fun k => by
    simp [dotProduct, Fintype.sum_option, ← hx k]
  obtain ⟨j, hj⟩ : ∃ j, y j none ≠ 0 := by
    by_contra! z
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 m
    simpa [z] using congrFun ht none
  refine ⟨fun i => y j (some i) / y j none,
    fun i => (hR 𝕜 _ _ _ (parameter_y_at_least_one j _) (parameter_y_at_least_one j _)).2.2.2.1.mono (h n n le_rfl), fun k => ?_⟩
  have := (y2 (y j)).2 (Submodule.subset_span ⟨j, rfl⟩) k
  simp only [dotProduct, Fintype.sum_option, Option.elim] at this
  simp only [dotProduct, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_eq_iff hj]
  linear_combination this

end number_field_discriminant_height_bounds
