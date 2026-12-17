module

public import Proofs.frame_integral_dependence

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

open MvPolynomial bounded_height_framework_2.gaussian_theta_transformations

private theorem aeval_homogeneous_scaling_extension {σ : Type*} {p : MvPolynomial σ ℚ} {m : ℕ}
    (hp : p.IsHomogeneous m) (κ : ℂ) (v : σ → ℂ) :
    aeval (κ • v) p = κ ^ m * aeval v p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : (d.sum fun _ e => e) = m := by
    simpa [Finsupp.weight_apply] using hp (mem_support_iff.mp hd)
  rw [Finsupp.sum] at total_coeff_degree
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul]
  have house_pow_le_pow_house : (d.prod fun _ e => κ ^ e) = κ ^ m := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  rw [house_pow_le_pow_house]
  ring

private theorem polynomial_map_aeval_expansion {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)} {k : ℕ}
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) (κ : ℂ) (v : σ → ℂ) (W : ℂ) :
    (q.map (aeval (R := ℚ) (κ • v)).toRingHom).eval W =
      ∑ i ∈ Finset.range (q.natDegree + 1),
        κ ^ (k * (q.natDegree - i)) * aeval v (q.coeff i) * W ^ i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_homogeneous_scaling_extension (hq i)]

private theorem monic_polynomial_zero_eval_implies_zero {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)}
    {k : ℕ} (hk : 0 < k) (h_nat_degree_bound_3 : q.Monic)
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) (v : σ → ℂ) {W : ℂ}
    (h : (q.map (aeval (R := ℚ) ((0 : ℂ) • v)).toRingHom).eval W = 0) : W = 0 := by
  rw [polynomial_map_aeval_expansion hq, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at h
  · simp only [Nat.sub_self, mul_zero, pow_zero, h_nat_degree_bound_3.coeff_natDegree, map_one, one_mul] at h
    exact eq_zero_of_pow_eq_zero h
  · intro i hi
    have : k * (q.natDegree - i) ≠ 0 :=
      (Nat.mul_pos hk (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))).ne'
    rw [zero_pow this, zero_mul, zero_mul]

private theorem polynomial_eval_scaling_rescale {σ : Type*} {q : Polynomial (MvPolynomial σ ℚ)} {k : ℕ}
    (hq : ∀ i, (q.coeff i).IsHomogeneous (k * (q.natDegree - i))) {κ : ℂ} (hκ : κ ≠ 0)
    (v : σ → ℂ) {W : ℂ} (h : (q.map (aeval (R := ℚ) (κ • v)).toRingHom).eval W = 0) :
    (q.map (aeval (R := ℚ) v).toRingHom).eval (W / κ ^ k) = 0 := by
  rw [polynomial_map_aeval_expansion hq] at h
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  have hmul : κ ^ (k * q.natDegree) *
      ∑ i ∈ Finset.range (q.natDegree + 1), aeval v (q.coeff i) * (W / κ ^ k) ^ i = 0 := by
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsplit : k * q.natDegree = k * (q.natDegree - i) + k * i := by
      rw [← mul_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [hsplit, pow_add, div_pow, ← pow_mul]
    field_simp
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hκ)

theorem frame_implies_main_property {g M : ℕ}
    (h : ∀ f : Frame g M, ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (dimension_formula_g g * (q.natDegree - i))) ∧
      ∀ τ, symmetric_positive_definite_complex_matrix τ →
        (q.map (aeval (R := ℚ) (theta_series_zero_linear_term M τ)).toRingHom).eval (extended_frame_determinant M τ f) = 0) :
    frame_lift_property g M := by
  intro τ hτ L _ _ i y ⟨κ, hκ⟩
  choose q h_nat_degree_bound_3 hhom bounded_integral_power_and_root using h
  have hk : 0 < dimension_formula_g g := by unfold dimension_formula_g; omega
  have h_aeval_zero_14 (f : Frame g M) :
      ((q f).map (aeval (R := ℚ) (κ • (i ∘ y))).toRingHom).eval (extended_frame_determinant M τ f) = 0 := by
    rw [← hκ]
    exact bounded_integral_power_and_root f τ hτ
  let := i.toAlgebra
  let α : Frame g M → ℂ := fun f => extended_frame_determinant M τ f / κ ^ dimension_formula_g g
  have hint (f : Frame g M) : IsIntegral L (α f) := by
    by_cases h_nonneg_expression : κ = 0
    · simp [α, h_nonneg_expression, zero_pow hk.ne', isIntegral_zero]
    refine ⟨(q f).map (aeval (R := ℚ) y).toRingHom, (h_nat_degree_bound_3 f).map _, ?_⟩
    have key := polynomial_eval_scaling_rescale (hhom f) h_nonneg_expression (i ∘ y) (h_aeval_zero_14 f)
    rw [Polynomial.eval_map] at key
    rw [Polynomial.eval₂_map]
    convert key using 2
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun c => ?_) <;>
      simp [RingHom.algebraMap_toAlgebra]
  let L' := IntermediateField.adjoin L (Set.range α)
  have : FiniteDimensional L L' :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨f, rfl⟩; exact hint f)
  have : NumberField L' := NumberField.of_module_finite L L'
  refine ⟨L', inferInstance, inferInstance, inferInstance, L'.val.toRingHom,
    fun f => ⟨α f, IntermediateField.subset_adjoin L _ ⟨f, rfl⟩⟩, RingHom.ext fun _ => rfl,
    κ ^ dimension_formula_g g, funext fun f => ?_⟩
  change extended_frame_determinant M τ f = κ ^ dimension_formula_g g * (extended_frame_determinant M τ f / κ ^ dimension_formula_g g)
  by_cases h_nonneg_expression : κ = 0
  · have hW := monic_polynomial_zero_eval_implies_zero hk (h_nat_degree_bound_3 f) (hhom f) (i ∘ y) (h_nonneg_expression ▸ h_aeval_zero_14 f)
    simp [hW]
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ h_nonneg_expression)]

theorem main_implication_result_integral_closure_weighted_homogeneous : frame_integral_dependence_implies_lifting := by
  intro H g hg
  obtain ⟨M₀, h_continuous_bound, hH⟩ := H g hg
  exact ⟨M₀, h_continuous_bound, fun M hM hdvd => frame_implies_main_property (hH M hM hdvd)⟩

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
