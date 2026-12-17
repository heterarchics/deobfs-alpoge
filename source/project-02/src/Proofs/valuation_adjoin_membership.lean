import Proofs.valuation_wronskian_implications

namespace bounded_height_framework.schneider_transcendence_height.integral_element_derivations

open bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties MvPolynomial

section Aux

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aeval_homogeneous_scaling_integral_element_derivations {σ : Type} {φ : MvPolynomial σ k} {n : ℕ} (hφ : φ.IsHomogeneous n)
    (c : K) (y : σ → K) : aeval (fun i => c * y i) φ = c ^ n * aeval y φ := by
  classical
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree := hφ (mem_support_iff.mp hd)
  simp only [mul_pow, Finsupp.prod_mul]
  rw [← total_coeff_degree, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum, Pi.one_apply, smul_eq_mul, mul_one]
  ring

theorem aeval_fin_bot_in_adjoin {σ : Type} (O : ValuationSubring K) (hk : ∀ a : k, algebraMap k K a ∈ O) (y : σ → K)
    (hy : ∀ i, y i ∈ O) (φ : MvPolynomial σ k) : aeval y φ ∈ O := by
  induction φ using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy i)

theorem derivation_preserves_adjoin_integral_element_derivations {p : ℕ} (τ : Fin p → K) (D : Derivation k K K)
    (hD : ∀ i, D (τ i) ∈ IntermediateField.adjoin k (Set.range τ)) {y : K}
    (hy : y ∈ IntermediateField.adjoin k (Set.range τ)) : D y ∈ IntermediateField.adjoin k (Set.range τ) := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hD i
  | algebraMap x => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx h => rw [Derivation.leibniz_inv, smul_eq_mul]; exact mul_mem (neg_mem (pow_mem (inv_mem hx) _)) h
  | mul x y hx hy h h' =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; exact add_mem (mul_mem hx h') (mul_mem hy h)

end Aux

theorem valuation_membership_from_delta_condition {k K : Type} [Field k] [Field K] [Algebra k K] {Y : auxiliary_polynomial_system_height_bound_transcendence k K} (Δ : delta_structure Y)
    {p : ℕ} (τ : Fin p → K) (g : K) (O : ValuationSubring K) (hO : Δ.is_integral_over_adjoin O (omega_tprod k 0 τ g)) : g ∈ O := by
  obtain ⟨t, c, z, approximation_step_frobenius_approximation_convergence, -, hc, hω⟩ := hO
  have key := congrArg (PiTensorProduct.isEmptyEquiv (Fin 0)) hω
  simp only [omega_tprod, map_smul, map_sum, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul, mul_one,
    Finset.univ_eq_empty, Finset.prod_empty, div_one] at key
  rw [key]
  refine sum_mem fun a _ => ?_
  have ha := hc a
  simp only [Finset.univ_eq_empty, Finset.prod_empty] at ha
  exact (O.valuation_le_one_iff _).1 ((pow_le_one_iff Δ.system_positive_at_index.ne').1 ha)

theorem valuation_membership_algebraically_independent (h_val_bound_23 : ax_schneider_transcendence) (h_eval_eq_15 : weight_bounded_pointwise_existence) {k K : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] {Y : auxiliary_polynomial_system_height_bound_transcendence k K} (Δ : delta_structure Y) {p m : ℕ} (τ : Fin p → K) (hτ : AlgebraicIndependent k τ) (g : K)
    (O : ValuationSubring K) (hk : ∀ a : k, algebraMap k K a ∈ O)
    (hE : ∀ y ∈ IntermediateField.adjoin k (Set.range τ), y ∈ O) (hO : Δ.is_integral_over_adjoin O (omega_tprod k m τ g)) : g ∈ O := by
  classical
  obtain ⟨t, c, z, approximation_step_frobenius_approximation_convergence, hz, hc, hω⟩ := hO
  set E := IntermediateField.adjoin k (Set.range τ)
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hτ' : IsTranscendenceBasis k τ' := by
    have ind : AlgebraicIndependent k τ' := AlgebraicIndependent.of_comp E.val hτ
    refine ind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun y => ?_⟩
    obtain ⟨y, hy⟩ := y
    induction hy using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact isAlgebraic_algebraMap (⟨τ' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range τ'))
    | algebraMap x => exact isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k (Set.range τ')) x)
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ h => exact h.inv
    | mul x y _ _ hx hy => exact hx.mul hy
  let T : Finset K := Finset.univ.image fun q : Fin t × Fin m × Fin p => z q.1 q.2.1 q.2.2
  obtain ⟨u, D, u_exists_x, h_dual_deriv_2, -, hbound⟩ := h_val_bound_23 k K O E p τ' T hk hτ'
  have delta_kronecker : ∀ a i, D a (τ i) = if a = i then 1 else 0 := h_dual_deriv_2
  have hDE : ∀ a, ∀ y ∈ E, D a y ∈ E := fun a y hy => derivation_preserves_adjoin_integral_element_derivations τ (D a) (fun i => by
    rw [delta_kronecker]; split_ifs
    · exact one_mem _
    · exact zero_mem _) hy
  have h_support_ne_univ : O.valuation (wit_jacobian_determinant D u) ≤ 1 := by
    rw [O.valuation_le_one_iff]
    refine hE _ ?_
    rw [wit_jacobian_determinant, Matrix.det_apply]
    refine sum_mem fun σ _ => ?_
    rw [Units.smul_def]
    exact zsmul_mem (prod_mem fun i _ => div_mem (hDE _ _ (u_exists_x _)) (u_exists_x _)) _
  have coeff_bound_3 : ∀ a e i, O.valuation (z a e i) ^ (approximation_step_frobenius_approximation_convergence a e i).elim 0 Δ.weight ≤ 1 := by
    intro a e i
    have h := hz a e i
    cases hl : approximation_step_frobenius_approximation_convergence a e i with
    | none => simp
    | some j =>
      rw [hl] at h
      obtain ⟨b, l, hxb, frame_derivative_formula, -⟩ | ⟨hw, -⟩ := h
      swap
      · simp [hw]
      refine pow_le_one' ?_ _
      rw [frame_derivative_formula, O.valuation_le_one_iff, div_eq_inv_mul, ← inv_pow,
        ← aeval_homogeneous_scaling_integral_element_derivations (Δ.homogeneous j l)]
      exact aeval_fin_bot_in_adjoin O hk _ (fun i' => by rw [← div_eq_inv_mul]; exact hxb i') _
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ := (h_eval_eq_15 k K p).2 m D
  have hL : ev (omega_tprod k m τ g) = g := by
    have h1 : (Matrix.of fun a i => D a (τ i)) = 1 := by
      ext a i
      simp [delta_kronecker, Matrix.one_apply]
    simp only [omega_tprod, map_smul, homogeneous_form_eval_diophantine_approximation_main_2, smul_eq_mul, h1, Matrix.det_one, Finset.prod_const_one, mul_one]
  have key := congrArg ev hω
  rw [hL, map_sum] at key
  rw [key]
  refine sum_mem fun a _ => ?_
  rw [map_smul, homogeneous_form_eval_diophantine_approximation_main_2, smul_eq_mul]
  by_cases hP : ∏ e, ∏ i, z a e i = 0
  · rw [hP, div_zero, zero_mul]
    exact zero_mem _
  have norm_nonneg_z : ∀ e i, z a e i ≠ 0 := fun e i =>
    Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 hP e (Finset.mem_univ _)) i (Finset.mem_univ _)
  have det_bound_divisibility : ∀ e, (Matrix.of fun b i => D b (z a e i)).det = (∏ i, z a e i) * wit_jacobian_determinant D (z a e) := by
    intro e
    rw [wit_jacobian_determinant, ← Matrix.det_mul_row]
    congr 1
    ext b i
    simp [mul_div_cancel₀ _ (norm_nonneg_z e i)]
  simp_rw [det_bound_divisibility, Finset.prod_mul_distrib]
  rw [← mul_assoc, div_mul_cancel₀ _ hP, ← O.valuation_le_one_iff, map_mul, map_prod]
  have hca : O.valuation (c a) ≤ 1 :=
    (pow_le_one_iff Δ.system_positive_at_index.ne').1 ((hc a).trans
      (Finset.prod_le_one fun e _ => Finset.prod_le_one fun i _ => coeff_bound_3 a e i))
  have left_kernel_of_one_minus_eps : ∀ e, O.valuation (wit_jacobian_determinant D (z a e)) ≤ 1 := fun e =>
    ((hbound (z a e) fun i => Finset.mem_image.2 ⟨(a, e, i), Finset.mem_univ _, rfl⟩).1).trans h_support_ne_univ
  exact mul_le_one' hca (Finset.prod_le_one fun e _ => left_kernel_of_one_minus_eps e)

end bounded_height_framework.schneider_transcendence_height.integral_element_derivations
