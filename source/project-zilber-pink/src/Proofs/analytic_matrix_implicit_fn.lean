import Proofs.galois_descent_twist_analytic
import Proofs.trace_posdef_geodesic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.analytic_matrix_implicit_function
open Matrix Filter Topology almost_complex_lattice_automorphic.L geodesic_trace_ball_properties
open NormedSpace (exp)

section
variable {E F κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
  [DecidableEq κ] {f : E → Matrix κ κ ℝ} {u : E → κ → ℝ} {x : E}
theorem analytic_local_inverse_homogeneous_map_transfer_and_scaling [CompleteSpace E] [FiniteDimensional ℝ F] {f : E × F → F} (analytic : AnalyticAt ℝ f (x, 0)) (l : F →ₗ[ℝ] F)
    (i : Function.Injective l) (e : ∀ᶠ v in 𝓝 0, f (x, v) = l v) :
    ∃ ψ : E → F, Tendsto ψ (𝓝 x) (𝓝 0) ∧ ∀ᶠ p in 𝓝 (x, 0), f p = 0 ↔ ψ p.1 = p.2 := by
  have := FiniteDimensional.complete ℝ F
  have d := analytic.hasStrictFDerivAt
  have inv_apply_2 : (fderiv ℝ f (x, 0) ∘L .inr ℝ E F).IsInvertible := ⟨(LinearEquiv.ofInjectiveEndo l i).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v => (DFunLike.congr_fun ((d.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right x 0)).unique
      (l.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq e)) v).symm⟩
  exact ⟨_, d.tendsto_implicitFunctionOfProdDomain inv_apply_2, (d.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv_apply_2).mono
    fun p k => by rwa [e.self_of_nhds, map_zero] at k⟩
def matrix_entrywise_analytic_analytic_matrix_implicit_function (f : E → Matrix κ κ ℝ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun y => f y i j) x
theorem matrix_entrywise_analytic_analytic_matrix_implicit_function.det (h : matrix_entrywise_analytic_analytic_matrix_implicit_function f x) : AnalyticAt ℝ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem matrix_entrywise_analytic_analytic_matrix_implicit_function.action_preserves_membership (h : matrix_entrywise_analytic_analytic_matrix_implicit_function f x) (d : (f x).det ≠ 0) : matrix_entrywise_analytic_analytic_matrix_implicit_function (fun y => (f y)⁻¹) x := fun i j => by
  have e : ∀ A : Matrix κ κ ℝ, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  refine ((h.det.inv d).mul (matrix_entrywise_analytic_analytic_matrix_implicit_function.det (f := fun u => (f u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
    (.of_forall fun u => e _)
  by_cases u : a = j
  · exact (analyticAt_const (v := (Pi.single i 1 : κ → ℝ) b)).congr (.of_forall fun _ => (updateRow_apply.trans (if_pos u)).symm)
  · exact (h a b).congr (.of_forall fun _ => (updateRow_apply.trans (if_neg u)).symm)
omit [DecidableEq κ] in
theorem matrix_entrywise_analytic_analytic_matrix_implicit_function.map_submodule_by_linear (h : matrix_entrywise_analytic_analytic_matrix_implicit_function f x) (k : AnalyticAt ℝ u x) : AnalyticAt ℝ (fun y => f y *ᵥ u y) x :=
  analyticAt_pi_iff.2 fun i => Finset.analyticAt_fun_sum _ fun j _ => (h i j).mul (analyticAt_pi_iff.1 k j)
omit [DecidableEq κ] [Fintype κ] in
theorem matrix_entrywise_analytic_analytic_matrix_implicit_function.linear_combination_of_evaluations [FiniteDimensional ℝ E] (A : Matrix κ κ ℝ) (l : E →ₗ[ℝ] Matrix κ κ ℝ) : matrix_entrywise_analytic_analytic_matrix_implicit_function (fun y => A + l y) x := fun i j =>
  analyticAt_const.add ((LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ l)).analyticAt x)
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {c : vec_2 D.n ℝ}
theorem Z_satisfies_relation (h : c ∈ D.X) : ∀ᶠ y in 𝓝 c, y ∈ special_mu_set D.L → y ∈ D.X := by
  have h0 := X_mem_domain_of_L h
  have cp : Continuous (inverse_shifted_imag_sq_is_order_1_smooth D.L c) := by unfold inverse_shifted_imag_sq_is_order_1_smooth left_mult_conjugation; fun_prop
  have ce := (N.matrix_exponential_convergence.matrix_exp_properties_hold.2 D).1
  have K : IsCompact {Y | Y ⬝ᵥ neg_j_times_tau D.L c *ᵥ Y ≤ 1} := annihilator_is_zero (posDef_simultaneous_diagonalization_lie h0) 1 (isClosed_le (by fun_prop) continuous_const) fun _ => id
  have one_le_I_one : IsOpen {p : vec_2 D.n ℝ × vec_2 D.n ℝ | inverse_shifted_imag_sq_is_order_1_smooth D.L c p.1 < D.n + p.2 ⬝ᵥ neg_j_times_tau D.L c *ᵥ p.2} :=
    isOpen_lt (cp.comp continuous_fst) (by fun_prop)
  have c2 : Continuous fun p : vec_2 D.n ℝ × vec_2 D.n ℝ => exp (ad D.L ℝ (-p.2)) *ᵥ p.1 :=
    (ce.comp' continuous_snd.neg).matrix_mulVec continuous_fst
  have one_le_two_pow_nat := IsOpen.preimage c2 (isOpen_ne_fun (f := fun z => (4 + (ad D.L ℝ c - ad D.L ℝ z) ^ 2).det) (by fun_prop)
    (continuous_const (y := 0)))
  have o := one_le_I_one.union one_le_two_pow_nat
  generalize hO : (_ ∪ _ : Set (vec_2 D.n ℝ × vec_2 D.n ℝ)) = O at o
  filter_upwards [(cp.tendsto c).eventually_le_const ((self_distance_is_n h0).trans_lt (lt_add_one _)),
    K.eventually_forall_of_forall_eventually (x₀ := c) (P := fun y Y => (y, Y) ∈ O) fun Y _ => o.mem_nhds (hO.le <| by
      by_cases z : Y = 0
      · exact .inr (by simpa [z, ad_zero_simultaneous_diagonalization_lie] using (PosDef.ofNat 4).det_pos.ne')
      · exact .inl ((self_distance_is_n h0).trans_lt (lt_add_of_pos_right _ ((posDef_simultaneous_diagonalization_lie h0).dotProduct_mulVec_pos z))))] with y a b m
  obtain ⟨Y, p, z, k, t, rfl⟩ := eval_shift_hom h0 m
  have := low h0 p
  rw [inverse_shifted_imag_sq_is_order_1_smooth, upper_tail_sup, p.e_is_idempotent h0 rfl, ← p.e_is_idempotent h0 t] at this
  have d := (hO.ge (b Y (le_of_add_le_add_left (this.trans a)))).resolve_left this.not_gt
  rw [Set.mem_preimage, mulVec_mulVec, ad_negation_simultaneous_diagonalization_lie, mul_eq_one_comm.1 (exp_delta_mul_exp_neg_delta _), one_mulVec] at d
  rw [joint_condition_transfer h0 k t d]
  exact exp_ad_preserves_set Y h

theorem compose_power_map {n : ℕ} {A : sq_matrix n ℝ} {v : vec_2 n ℝ} {t : ℝ} (p : A *ᵥ A *ᵥ v = -v) (e : exp (t • A) *ᵥ v = v)
    (e' : exp (t • A) *ᵥ A *ᵥ v = A *ᵥ v) (z : Complex.exp (t * Complex.I) ≠ 1) : v = 0 := by
  have k : Real.cos t • v - Real.sin t • A *ᵥ v = v := dotProduct_eq _ _ fun u => by
    have d := fun t => (((Real.hasDerivAt_cos t).fun_mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.G.exp_of_nilpotent_truncated_series A u v t)).fun_sub ((Real.hasDerivAt_sin t).fun_mul
      (matrix_entrywise_analytic_complex_structure_analytic_matrices.G.exp_of_nilpotent_truncated_series A u (A *ᵥ v) t))).congr_deriv (g' := 0) (by rw [p, mulVec_neg, dotProduct_neg]; ring)
    simpa [e, e', dotProduct_comm _ u, -mulVec_mulVec] using
      is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  have k' := congrArg (A *ᵥ ·) k
  simp only [mulVec_sub, mulVec_smul, p] at k'
  have s := Real.sin_sq_add_cos_sq t
  refine (smul_eq_zero.1 (show ((Real.cos t - 1) ^ 2 + Real.sin t ^ 2) • v = 0 by
    linear_combination (norm := module) (Real.cos t - 1) • k + Real.sin t • k')).resolve_left fun q => z ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, show Real.cos t = 1 by nlinarith,
    show Real.sin t = 0 by nlinarith]
  simp

variable (c) in
def symplectic_family_condition (y : vec_2 D.n ℝ) : sq_matrix D.n ℝ := (1 + ad D.L ℝ c ^ 2 - ad D.L ℝ c) + ad D.L ℝ y * ad D.L ℝ c ^ 2
variable (c) in
def restrict_last_coords (y : vec_2 D.n ℝ) : vec_2 D.n ℝ := (symplectic_family_condition c y)⁻¹ *ᵥ (y - c)
theorem scaled_vector_equals_b {b y : vec_2 D.n ℝ} (p : eigenvector_equation D.L c b) (e : (1 - ad D.L ℝ b) *ᵥ y = (1 + ad D.L ℝ b) *ᵥ c) (d : (symplectic_family_condition c y).det ≠ 0) :
    restrict_last_coords c y = b := by
  rw [restrict_last_coords, show y - c = symplectic_family_condition c y *ᵥ b from ?_, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
  simp only [symplectic_family_condition, add_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, anti_commutation_iff.1 p, mulVec_neg, ad_antisymmetric_simultaneous_diagonalization_lie b] at e ⊢
  linear_combination (norm := module) e

theorem span_implies : unique_fixed_point_nearby := fun D c h t z => by
  have h0 := X_mem_domain_of_L h
  have am : matrix_entrywise_analytic_analytic_matrix_implicit_function (symplectic_family_condition c) c := matrix_entrywise_analytic_analytic_matrix_implicit_function.linear_combination_of_evaluations _ (LinearMap.mulRight ℝ _ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ)
  have d0 : (symplectic_family_condition c c).det ≠ 0 := by
    rw [show symplectic_family_condition c c = (1 - ad D.L ℝ c) * (1 - ad D.L ℝ c) by
      rw [symplectic_family_condition]; linear_combination (norm := noncomm_ring) h0.1, det_mul]
    exact mul_self_ne_zero.2 (left_ne_zero_of_mul ((det_mul _ (1 + 1 + ad D.L ℝ c + ad D.L ℝ c ^ 2)).symm.trans_ne (by
      rw [show (1 - ad D.L ℝ c) * (1 + 1 + ad D.L ℝ c + ad D.L ℝ c ^ 2) = 1 + 1 by
        linear_combination (norm := noncomm_ring) -h0.1]
      exact (PosDef.one.add PosDef.one).det_pos.ne')))
  have d1 := am.det.continuousAt.eventually_ne d0
  have ad_orthogonality : AnalyticAt ℝ (restrict_last_coords c) c := (am.action_preserves_membership d0).map_submodule_by_linear (analyticAt_id.sub analyticAt_const)
  have ap : AnalyticAt ℝ (real_to_complex D.L c) 0 := (((matrix_entrywise_analytic_analytic_matrix_implicit_function.linear_combination_of_evaluations 1 (-ad_linear_map_simultaneous_diagonalization_lie D.L ℝ)).action_preserves_membership (by simp)).map_submodule_by_linear ((matrix_entrywise_analytic_analytic_matrix_implicit_function.linear_combination_of_evaluations 1 (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ)).map_submodule_by_linear
    (analyticAt_const (v := c)))).congr (.of_forall fun b => by simp only [real_to_complex, mulVec_mulVec, sub_eq_add_neg]; rfl)
  have hm := exp_conjugation_formula (L := D.L) (t • c)
  have g1 : exp (ad D.L ℝ (t • c)) *ᵥ c = c := ((N.matrix_exponential_convergence.matrix_exp_properties_hold.1 _ _).1 0 c (by
    rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ad_self_zero, smul_zero, zero_smul])).trans (by simp)
  have g2 := hm.commutator_x c
  have scaling_factor_existence := fun v p e e' => compose_power_map (A := ad D.L ℝ c) (v := v) p e e' z
  rw [g1] at g2
  rw [← ad_smul_linear_bilinear_symplectic_bounds] at scaling_factor_existence
  generalize exp (ad D.L ℝ (t • c)) = g₀ at hm g1 g2 scaling_factor_existence
  obtain ⟨π, p1, p2⟩ : ∃ π : vec_2 D.n ℝ →L[ℝ] vec_2 D.n ℝ, (∀ v, eigenvector_equation D.L c (π v)) ∧ ∀ v, eigenvector_equation D.L c v → π v = v :=
    ⟨LinearMap.toContinuousLinearMap ((ad D.L ℝ c).mulVecLin ∘ₗ (-(ad D.L ℝ c).mulVecLin)), fun v => ad_y_in_range h0 _,
      fun v p => (mulVec_neg _ _).trans (neg_eq_iff_eq_neg.2 (anti_commutation_iff.1 p))⟩
  have two_pow_le_ack_three : ∀ v, eigenvector_equation D.L c (g₀ *ᵥ π v) := fun v => anti_commutation_iff.2 (by rw [← g2, ← g2, anti_commutation_iff.1 (p1 v), mulVec_neg])
  have a1 : AnalyticAt ℝ (fun v => real_to_complex D.L c (π v)) 0 := ap.comp_of_eq (π.analyticAt 0) (map_zero π)
  have e1 : real_to_complex D.L c (π 0) = c := by rw [map_zero]; exact (cayley_zero_in_domain h0).2.symm
  have a2 : AnalyticAt ℝ (fun p : (Fin D.n → Fin D.n → ℝ) × vec_2 D.n ℝ => of p.1 *ᵥ real_to_complex D.L c (π p.2)) (g₀, 0) :=
    matrix_entrywise_analytic_analytic_matrix_implicit_function.map_submodule_by_linear (fun i j => show AnalyticAt ℝ (fun y : (Fin D.n → Fin D.n → ℝ) × vec_2 D.n ℝ => y.1 i j) _ from
      analyticAt_pi_iff.1 (show AnalyticAt ℝ (fun y : (Fin D.n → Fin D.n → ℝ) × vec_2 D.n ℝ => y.1 i) _ from
        analyticAt_pi_iff.1 analyticAt_fst i) j) (a1.comp_of_eq analyticAt_snd rfl)
  have e2 : g₀ *ᵥ real_to_complex D.L c (π 0) = c := by rw [e1, g1]
  have d2 := (a2.continuousAt.tendsto.mono_right (congrArg 𝓝 e2).le).eventually (d1.and (Z_satisfies_relation h))
  have bound_iterated : ∀ᶠ v in 𝓝 0, π v ∈ L.reindex_family_via_equiv_structure_transfer_via_reindexing D.L c := ((π.continuous.tendsto' 0 0 (map_zero π)).eventually
    (set_is_neighborhood h0 (cayley_zero_in_domain h0).1)).mono fun v k => k (p1 v)
  obtain ⟨ψ, s1, s2⟩ := analytic_local_inverse_homogeneous_map_transfer_and_scaling (E := Fin D.n → Fin D.n → ℝ) (f := fun p : (Fin D.n → Fin D.n → ℝ) × vec_2 D.n ℝ => restrict_last_coords c (of p.1 *ᵥ real_to_complex D.L c (π p.2)) - p.2) (x := g₀)
    ((ad_orthogonality.comp_of_eq a2 e2).sub analyticAt_snd) (g₀.mulVecLin ∘ₗ π.toLinearMap - LinearMap.id)
    ((injective_iff_map_eq_zero _).2 fun v k => by
      have k : g₀ *ᵥ π v = v := sub_eq_zero.1 k
      have p := k ▸ two_pow_le_ack_three v
      rw [p2 v p] at k
      exact scaling_factor_existence v (anti_commutation_iff.1 p) k (by rw [g2, k]))
    ((bound_iterated.and ((Continuous.prodMk_right g₀).continuousAt.eventually d2)).mono fun v k => congrArg (· - v) (scaled_vector_equals_b (two_pow_le_ack_three v) (by
      have := congrArg (g₀ *ᵥ ·) ((cayley_transform_equation (z := c) k.1).1 rfl)
      simp only [add_mulVec, sub_mulVec, one_mulVec, mulVec_add, mulVec_sub, hm.commutator_x, g1] at this ⊢
      exact this) k.2.1))
  obtain ⟨A, u1, B, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := eventually_prod_iff.1 ((nhds_prod_eq (x := g₀) (y := (0 : vec_2 D.n ℝ))).ge (s2.and d2))
  have left_gap_positive_part_langlands_T_sequence_bounds : ∀ y ∈ D.X, (symplectic_family_condition c y).det ≠ 0 → real_to_complex D.L c (π (restrict_last_coords c y)) = y := fun y m d => by
    obtain ⟨b, q, rfl⟩ := (complexify_cone_eq_image h0).1.le ((on_X_is_X h).ge m)
    rw [scaled_vector_equals_b q.1 ((cayley_transform_equation q).1 rfl) d, p2 b q.1]
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (d1.and ((ad_orthogonality.continuousAt.tendsto.mono_right (congrArg 𝓝
    (show restrict_last_coords c c = 0 by rw [restrict_last_coords, sub_self, mulVec_zero])).le).eventually double_submodule_via_product))), fun O o => ?_⟩
  have extended_sum_with_sigma : ∀ v, π v ∈ L.reindex_family_via_equiv_structure_transfer_via_reindexing D.L c → real_to_complex D.L c (π v) ∈ D.X := fun v k => (on_X_is_X h).le ((complexify_cone_eq_image h0).1.ge ⟨_, k, rfl⟩)
  filter_upwards [u1, s1.eventually (double_submodule_via_product.and (bound_iterated.and ((tendsto_nhdsWithin_iff.2
    ⟨a1.continuousAt.tendsto.mono_right (congrArg 𝓝 e1).le, bound_iterated.mono extended_sum_with_sigma⟩).eventually o)))] with g matrix_right_inverse matrix_left_inverse a
  obtain ⟨v1, v2, v3⟩ := triple_product_of_t_minus_one_is_zero matrix_right_inverse matrix_left_inverse.1
  refine ⟨_, matrix_left_inverse.2.2, (left_gap_positive_part_langlands_T_sequence_bounds _ (v3 (parabolic_automorphism_structure.special_mu_set a.2 (mul_nonsing_inv g a.1) (X_mem_domain_of_L (extended_sum_with_sigma _ matrix_left_inverse.2.1)))) v2).symm.trans
    (congrArg (fun v => real_to_complex D.L c (π v)) (sub_eq_zero.1 (v1.2 rfl))), fun q m e => (left_gap_positive_part_langlands_T_sequence_bounds q m.1 m.2.1).symm.trans
    (congrArg (fun v => real_to_complex D.L c (π v)) ((triple_product_of_t_minus_one_is_zero matrix_right_inverse m.2.2).1.1 (sub_eq_zero.2 ?_)).symm)⟩
  exact congrArg (restrict_last_coords c) ((congrArg (g *ᵥ ·) (left_gap_positive_part_langlands_T_sequence_bounds q m.1 m.2.1)).trans e)

end almost_complex_lattice_automorphic.galois_descent_framework.analytic_matrix_implicit_function
