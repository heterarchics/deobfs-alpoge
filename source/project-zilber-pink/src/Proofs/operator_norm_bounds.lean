import Proofs.exp_submodule_coordinates

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds
open Matrix almost_complex_lattice_automorphic.L
open NormedSpace (exp)
variable {n : ℕ} {Q T : sq_matrix n ℝ} {L : structure_alt_jac n} {y b : vec_2 n ℝ}
theorem matrix_operator_norm_bound_adjoint_kernel_and_exponential_coordinate_bounds (A : sq_matrix n ℝ) : ∃ K, 0 < K ∧ ∀ x, ‖A *ᵥ x‖ ≤ K * ‖x‖ := A.mulVecLin.toContinuousLinearMap.bound
theorem positive_definite_quadratic_lower_bound (h : Q.PosDef) : ∃ R, 0 < R ∧ ∀ v, ‖v‖ ^ 2 ≤ R * (v ⬝ᵥ Q *ᵥ v) := by
  obtain ⟨R, pair_relation_def, hR⟩ := (annihilator_is_zero h 1 (S := {x | x ⬝ᵥ Q *ᵥ x ≤ 1}) (isClosed_le (by fun_prop) continuous_const)
    fun _ => id).isBounded.exists_pos_norm_le
  refine ⟨R ^ 2, by positivity, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | d
  · simp
  have p : 0 < v ⬝ᵥ Q *ᵥ v := h.dotProduct_mulVec_pos d
  have s := Real.sqrt_pos.2 p
  have := hR ((√(v ⬝ᵥ Q *ᵥ v))⁻¹ • v) (by
    rw [Set.mem_setOf_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt p.le,
      smul_eq_mul, inv_mul_cancel₀ p.ne'])
  rw [norm_smul, norm_inv, Real.norm_of_nonneg s.le, inv_mul_le_iff₀ s] at this
  have := pow_le_pow_left₀ (norm_nonneg v) this 2
  rwa [mul_pow, Real.sq_sqrt p.le, mul_comm] at this
theorem composition_quadratic_form_identity (c : idempotent_projection_properties Q T) (f : ℝ → ℝ) (y : vec_2 n ℝ) : (c.F f *ᵥ y) ⬝ᵥ Q *ᵥ c.F f *ᵥ y = y ⬝ᵥ Q *ᵥ c.F (f * f) *ᵥ y := by
  rw [map_mul, mulVec_mulVec y Q (_ * _), ← mul_assoc, ← c.sym, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y,
    vecMul_transpose]
theorem pointwise_inequality_implies_quadratic_form_inequality (c : idempotent_projection_properties Q T) {f g : ℝ → ℝ} {r s : ℝ} (h : ∀ a ∈ c.s, r * f a < s * g a) (y : vec_2 n ℝ) :
    r * y ⬝ᵥ Q *ᵥ c.F f *ᵥ y ≤ s * y ⬝ᵥ Q *ᵥ c.F g *ᵥ y := by
  have : 0 ≤ y ⬝ᵥ _ := (c.pos (s • g - r • f) fun a m => sub_pos.2 (h a m)).posSemidef.dotProduct_mulVec_nonneg y
  rwa [← mulVec_mulVec, map_sub, map_smul, map_smul, sub_mulVec, smul_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, mulVec_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, sub_nonneg] at this
theorem eigenvector_norm_lower_bound (L : structure_alt_jac n) (y : vec_2 n ℝ) : ∃ ε, 0 < ε ∧ ∀ e, e ≠ 0 → ad L ℝ (construct_H_from_e L y e) *ᵥ e = e → ε ≤ ‖e‖ := by
  have c : Continuous fun e => (1 - ad L ℝ (construct_H_from_e L y e)).det := by unfold construct_H_from_e; fun_prop
  obtain ⟨ε, e0, k⟩ := Metric.eventually_nhds_iff.1 ((c.continuousAt (x := 0)).eventually_ne (y := 0) (by simp [construct_H_from_e, ad_zero_simultaneous_diagonalization_lie]))
  exact ⟨ε, e0, fun e d s => not_lt.1 fun l => d (eq_zero_of_mulVec_eq_zero (k (by rwa [dist_zero_right])) (by
    rw [sub_mulVec, s, one_mulVec, sub_self]))⟩
theorem norm_bound_via_negative_inner_product (h : y ∈ special_mu_set L) : ∃ C, 0 < C ∧ ∀ x ∈ affine_set L y, ‖x‖ ≤ C * -(y ⬝ᵥ transpose_relation L ℝ *ᵥ x) := by
  obtain ⟨R, pair_relation_def, hR⟩ := positive_definite_quadratic_lower_bound (posDef_simultaneous_diagonalization_lie h)
  obtain ⟨ε, e0, he⟩ := eigenvector_norm_lower_bound L y
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ (y ≠ 0 → δ ≤ ‖y‖) := by
    rcases eq_or_ne y 0 with d | d
    exacts [⟨ε, e0, le_rfl, fun k => (k d).elim⟩, ⟨_, lt_min e0 (norm_pos_iff.2 d), min_le_left _ _, fun _ => min_le_right _ _⟩]
  refine ⟨2 * R / δ, by positivity, fun x m => ?_⟩
  rw [(complexify_cone_eq_image h).1] at m
  obtain ⟨b, m, rfl⟩ := m
  obtain ⟨Y, p, e, -⟩ := exp_map_from_set_membership h m
  rcases eq_or_ne y 0 with d | d
  · rw [e, d]; simp
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  obtain ⟨μ, m0, m1, double_poly_map⟩ : ∃ μ, 0 ≤ μ ∧ (∀ a : t, |a.1| ≤ μ) ∧ δ ≤ ‖c.E μ *ᵥ y‖ := by
    rcases t.eq_empty_or_nonempty with rfl | q
    · refine ⟨0, le_rfl, by simp, (d2 d).trans_eq (congrArg _ (c.spectral_idempotent_fixes_eigenvector ?_).symm)⟩
      rw [k.trans (Finset.sum_of_isEmpty _), ad_zero_simultaneous_diagonalization_lie, zero_mulVec, zero_smul]
    · have := t1 _ (t.max'_mem q)
      exact ⟨_, this.1.le, fun a => (abs_of_pos (t1 _ a.2).1).trans_le (t.le_max' _ a.2),
        d1.trans (he _ this.2 (o.main_result_step_two ⟨_, t.max'_mem q⟩))⟩
  have w := Real.exp_pos μ
  have h2 := pointwise_inequality_implies_quadratic_form_inequality c (f := Real.exp * Real.exp) (g := Real.exp) (r := 1) (s := 2 * Real.exp μ) (fun a q => by
    obtain ⟨v, d, s⟩ := c.span_covers_top a q
    have := Real.exp_le_exp.2 (o.le h Subtype.val m0 m1 ((congrArg (ad L ℝ · *ᵥ v) k).symm.trans s) d)
    have := Real.exp_pos a
    rw [Pi.mul_apply]
    nlinarith) y
  obtain ⟨g, g1, g2⟩ : ∃ g : ℝ → ℝ, c.E μ = c.F g ∧ ∀ a, Real.exp μ * (g * g) a < 2 * Real.exp a := ⟨_, rfl, fun a => by
    have := Real.exp_pos a
    by_cases q : a = μ <;> simp [q] <;> linarith⟩
  have h4 := pointwise_inequality_implies_quadratic_form_inequality c (fun a _ => g2 a) y
  rw [← composition_quadratic_form_identity] at h2 h4
  have h1 := hR (c.F Real.exp *ᵥ y)
  have h3 := (pow_le_pow_left₀ d0.le double_poly_map 2).trans (hR _)
  have : -(y ⬝ᵥ transpose_relation L ℝ *ᵥ c.F Real.exp *ᵥ y) = y ⬝ᵥ neg_j_times_tau L y *ᵥ c.F Real.exp *ᵥ y := by
    generalize c.F Real.exp *ᵥ y = x
    rw [neg_j_times_tau, ← commutes_simultaneous_diagonalization_lie h, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec y (_)ᵀ, vecMul_transpose, left_inverse_on_vector]
  rw [e, (ex_eq_ad_exp c).1, this, div_mul_eq_mul_div, le_div_iff₀ d0]
  rw [← g1] at h4
  generalize y ⬝ᵥ neg_j_times_tau L y *ᵥ c.F Real.exp *ᵥ y = P at h2 h4 ⊢
  have h5 : Real.exp μ * δ ^ 2 ≤ 2 * R * P := by
    linarith [mul_le_mul_of_nonneg_left h3 w.le, mul_le_mul_of_nonneg_left h4 pair_relation_def.le]
  have reduction_coordinate_height_dichotomy : 0 ≤ 2 * R * P := le_trans (by positivity) h5
  have h7 : ‖c.F Real.exp *ᵥ y‖ ^ 2 ≤ 2 * R * P * Real.exp μ := by linarith [mul_le_mul_of_nonneg_left h2 pair_relation_def.le]
  refine (sq_le_sq₀ (by positivity) reduction_coordinate_height_dichotomy).1 ?_
  linarith [mul_le_mul_of_nonneg_left h5 reduction_coordinate_height_dichotomy, mul_le_mul_of_nonneg_right h7 (sq_nonneg δ)]
theorem space_nonempty : exists_norm_bounding_vector := fun D => by
  obtain ⟨C, C0, h⟩ := norm_bound_via_negative_inner_product D.mem
  obtain ⟨K, K0, k⟩ := matrix_operator_norm_bound_adjoint_kernel_and_exponential_coordinate_bounds (transpose_relation D.L ℝ)
  obtain ⟨N, hN⟩ : ∃ N, N = (D.n * K + 1) * C := ⟨_, rfl⟩
  refine ⟨fun i => round (N * D.y₀ i), fun x m => ?_⟩
  have := Finset.sum_le_card_nsmul Finset.univ (fun i => (round (N * D.y₀ i) - N * D.y₀ i) *
      (transpose_relation D.L ℝ *ᵥ x) i) (K * ‖x‖) fun i _ => (le_abs_self _).trans (by
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
      ((norm_le_pi_norm (transpose_relation D.L ℝ *ᵥ x) i).trans (k x)))
  have h' := mul_le_mul_of_nonneg_left (h x m) (show 0 ≤ D.n * K + 1 by positivity)
  rw [← mul_assoc, ← hN] at h'
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, Finset.card_fin, nsmul_eq_mul] at this
  simp only [fixed_subfield_def, dotProduct, int_to_rat_coe, cast_vec_int_to_rat, Rat.cast_intCast] at h' ⊢
  linarith
theorem opaque_structural_consequence (h : y ∈ special_mu_set L) (p : eigenvector_equation L y b) {B : ℝ} (k : ∀ r : ℝ, ‖exp (ad L ℝ (r • b)) *ᵥ y‖ ≤ B) : b = 0 := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (p.sym h)
  obtain ⟨t, t1, -, e⟩ := spec h p c
  refine e.trans (Finset.sum_eq_zero fun a _ => False.elim ?_)
  obtain ⟨a0, d⟩ := t1 _ a.2
  obtain ⟨K, K0, hK⟩ := matrix_operator_norm_bound_adjoint_kernel_and_exponential_coordinate_bounds (c.E a)
  obtain ⟨u, hu⟩ : ∃ u, u = K * B / ‖c.E a *ᵥ y‖ := ⟨_, rfl⟩
  have := (hK _).trans (mul_le_mul_of_nonneg_left (k (u / a)) K0.le)
  rw [ad_smul_linear_bilinear_symplectic_bounds, show (u / a) • ad L ℝ b = c.F ((u / a) • id) by rw [map_smul, c.id], c.exp, mulVec_mulVec,
    show c.E a * c.F _ = c.F _ * c.E a from ((Commute.all _ _).map c.F).eq, ← mulVec_mulVec, c.primrec_fst_of_tuple (c.spectral_idempotent_eigenvector a y), norm_smul,
    ← le_div_iff₀ (norm_pos_iff.2 d), ← hu] at this
  simp only [Function.comp, Pi.smul_apply, id, smul_eq_mul, div_mul_cancel₀ _ a0.ne', Real.norm_eq_abs, Real.abs_exp] at this
  linarith [Real.add_one_le_exp u]
theorem sum_deriv_f_eval : analytic_diophantine_approximation := by
  intro D t U y N v ht h pj
  have perm_cond_apply := rational_orthogonality_lifts_to_real (pj.2 t).2
  rw [show int_to_rat_coe ((N : ℚ) • cast_vec_int_to_rat t - cast_vec_int_to_rat (v *ᵥ t)) = (N : ℝ) • int_to_rat_coe (cast_vec_int_to_rat t) - int_to_rat_coe (cast_vec_int_to_rat (v *ᵥ t)) from funext fun i => by simp [int_to_rat_coe]] at perm_cond_apply
  simp only [sub_dotProduct, smul_dotProduct, sub_eq_zero, smul_eq_mul] at perm_cond_apply
  generalize int_to_rat_coe (cast_vec_int_to_rat t) = T at ht perm_cond_apply
  obtain ⟨f, hf⟩ : ∃ f : vec_2 D.n ℝ →L[ℝ] ℝ, ∀ x, T ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = f x :=
    ⟨(toBilin' (transpose_relation D.L ℝ) T).toContinuousLinearMap, fun _ => (toBilin'_apply' _ _ _).symm⟩
  simp only [fixed_subfield_def, hf] at ht perm_cond_apply
  have cl : IsClosed (D.shifted_set U y) := (complexify_cone_eq_image D.mem).2.inter
    ((real_span_lie U).closed_of_finiteDimensional.preimage (continuous_sub_right y))
  have tail_2 : y ∈ Metric.closedBall 0 (-f y) ∩ D.shifted_set U y := ⟨mem_closedBall_zero_iff.2 (ht y h.1), h.1, by simp⟩
  obtain ⟨z, ⟨-, hz⟩, basis_product⟩ := ((isCompact_closedBall 0 (-f y)).inter_right cl).exists_isMaxOn ⟨y, tail_2⟩ f.continuous.continuousOn
  have nz := maximizer_neighborhood_membership h hz
  replace basis_product : ∀ x ∈ D.shifted_set U z, f x ≤ f z := fun x m => by
    by_cases b : ‖x‖ ≤ -f y
    · exact basis_product ⟨mem_closedBall_zero_iff.2 b, m.1, by simpa using add_mem m.2 hz.2⟩
    · exact (neg_le_neg_iff.1 ((not_le.1 b).le.trans (ht x m.1))).trans (basis_product tail_2)
  refine ⟨z, hz, (pj.2 t).1, fun a ha e => ?_⟩
  have sU := coe_mem_real_span (pj.2 t).1
  replace e := (ad_real_mulVec_coe (L := D.L) _ _).trans ((congrArg int_to_rat_coe e).trans (funext fun _ => Rat.cast_zero : int_to_rat_coe 0 = 0))
  generalize int_to_rat_coe (cast_vec_int_to_rat (v *ᵥ t)) = s at perm_cond_apply sU e
  have span_inclusion : ad D.L ℝ z *ᵥ s = 0 := nondegenerate_on_span nz _ (ad_real_span_closure nz.2.2 s sU) fun Y m => by
    obtain ⟨F, solve_linear_system, zmod_two⟩ := strict_fderiv_exp_composition_simultaneous_diagonalization_lie (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) 0 z
    have d1 : HasDerivAt (fun r : ℝ => r • Y) Y 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
    have d2 := (f.hasFDerivAt.comp _ zmod_two.hasFDerivAt).comp_hasDerivAt_of_eq 0 d1 (zero_smul ℝ Y).symm
    have := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun r => by
      simpa only [Function.comp, ← ad_eq_linear_map, zero_smul, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, add_zero, NormedSpace.exp_zero, one_mulVec] using
        basis_product _ (exp_ad_stays_in_coset nz ((real_span_lie U).smul_mem r m))) d2
    rw [ContinuousLinearMap.comp_apply, solve_linear_system, zero_mulVec, zero_add, ← ad_eq_linear_map] at this
    rw [ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, dotProduct_neg, neg_neg, ← perm_cond_apply _ (ad_apply_stays_in_module nz m), this, mul_zero]
  have bs : ad D.L ℝ (ad D.L ℝ z *ᵥ int_to_rat_coe a) *ᵥ s = 0 := by
    rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e, span_inclusion, mulVec_zero, mulVec_zero, sub_zero]
  refine opaque_structural_consequence (X_mem_domain_of_L hz.1) (ad_y_in_range (X_mem_domain_of_L hz.1) _) (B := -f z) fun r => ?_
  have m := exp_ad_stays_in_coset nz ((real_span_lie U).smul_mem r (nz.2.2 a ha))
  have k : ∀ w, ad D.L ℝ (r • ad D.L ℝ z *ᵥ int_to_rat_coe a) *ᵥ w ∈ LinearMap.ker (toBilin' (transpose_relation D.L ℝ) s) := fun w =>
    (toBilin'_apply' _ _ _).trans (by rw [← neg_eq_zero, ← ad_skew_orthogonality, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, bs, smul_zero, zero_dotProduct])
  have := (perm_cond_apply _ m.2).trans ((toBilin'_apply' _ _ _).symm.trans (ex_maps_to_ball (fun w _ => k w) (k z)))
  rw [mul_eq_zero, map_sub, sub_eq_zero] at this
  exact (ht _ m.1).trans_eq (congrArg _ (this.resolve_left (Nat.cast_ne_zero.2 pj.1.ne')))

end almost_complex_lattice_automorphic.transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds
