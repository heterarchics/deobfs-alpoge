import Proofs.matrix_lie_group_analytic
import Proofs.frechet_analytic_iterated_derivatives

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform
open Matrix Complex Filter Topology
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition structural_axioms arc_relation_property)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt analytic_at_iff_subalgebra_membership unit_product stability_inverse map_finset_sum_matrix)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V p_adic_lift_bound E cocycle_multiplicativity projector_pair_structure)
open almost_complex_lattice_automorphic.group_action_analytic_solution.analytic_matrix_valued_functions (linear_combination_of_evaluations)
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y y' : vec_2 D.n ℝ} {ξ η Z : vec_2 D.n ℂ} {G : sq_matrix D.n ℂ} {f : function_fin_to_complex D} {k : ℕ} {φ : vec_2 D.n ℂ → ℂ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {a b K P P' Q Q' g g' M : Matrix κ κ ℂ}
theorem three_way_shifted_sum (c : b * a = a * b) (h0 : b ^ 3 = 0) (h1 : (a + b) ^ 3 = 0) (h2 : (a - b) ^ 3 = 0) : a * (a * b) = 0 := by
  have c' : ∀ X, b * (a * X) = a * (b * X) := fun X => by rw [← mul_assoc, c, mul_assoc]
  simp only [pow_three, mul_add, add_mul, mul_sub, sub_mul, c, c'] at h0 h1 h2
  linear_combination (norm := module) (6 : ℂ)⁻¹ • h1 - (6 : ℂ)⁻¹ • h2 - (3 : ℂ)⁻¹ • h0
theorem dual_rep (u : K.det ≠ 0) (hP : Pᵀ * K = K * P') (hQ : Qᵀ * K = K * Q') (hg : gᵀ * K = K * g') :
    Q * (g * P) = g * P ↔ P' * g' * Q' = P' * g' := by
  have e1 : (g * P)ᵀ * K = K * (P' * g') := by rw [transpose_mul, mul_assoc, hg, ← mul_assoc, hP, mul_assoc]
  have e2 : (Q * (g * P))ᵀ * K = K * (P' * g' * Q') := by rw [transpose_mul, mul_assoc, hQ, ← mul_assoc, e1, mul_assoc]
  exact ⟨fun h => N.matrix_regularity_and_sqrt.left_cancel_invertible_matrix u (by rw [← e2, ← e1, h]), fun h => transpose_injective (N.matrix_regularity_and_sqrt.right_cancel_invertible_matrix u (by rw [e2, e1, h]))⟩
theorem trace_invariance_under_conjugation_matrix_flow_and_coordinate_transform (h : projector_pair_structure P Q g) (k : P * (M * P) = M * P) : (Q * (g * M * g⁻¹)).trace = (P * M).trace := by
  have e : g * M * g⁻¹ * Q = g * P * (M * P) * g⁻¹ * Q := by
    rw [mul_assoc g P, k, mul_assoc _ g⁻¹, mul_assoc _ g⁻¹, ← mul_assoc g, mul_assoc _ P, h.b]
  rw [trace_mul_comm, e, trace_mul_comm, ← mul_assoc, ← mul_assoc Q, h.a, trace_mul_comm, mul_assoc g,
    nonsing_inv_mul_cancel_left _ _ h.u, k, trace_mul_comm]
end
theorem duality_commutation (y : vec_2 D.n ℝ) : (D.filter_add_step y)ᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * D.pm y := by
  have := congrArg transpose (N.matrix_regularity_and_sqrt.ad_L_conjugate_transpose_relation (unit_conjugate y))
  rw [transpose_mul, transpose_mul, transpose_transpose, L.ad_trace_form_symmetric] at this
  exact this.symm
theorem pm_v_anihilation_idempotent (hy : y ∈ D.X) (h : D.pm y *ᵥ Z = 0) : D.filter_add_step y * (ad D.L ℂ Z * D.filter_add_step y) = ad D.L ℂ Z * D.filter_add_step y :=
  (dual_rep (L.M_nonsingular D.mem) (duality_commutation y) (duality_commutation y) ((L.ad_transpose_anti_commute Z).trans (mul_neg _ _).symm)).2 (by
    rw [mul_neg, neg_mul]
    exact congrArg _ (N.matrix_regularity_and_sqrt.ad_L_b_projector_sandwich_identity (N.matrix_regularity_and_sqrt.uniform_ball hy) h))
theorem pm_map_sigma_mul_G_identity (σ : ℂ →+* ℂ) (a : is_good_transform D G) (m : projector_pair_structure ((D.filter_add_step y).map σ) (D.filter_add_step y') G) :
    (D.pm y).map σ * G⁻¹ * D.pm y' = (D.pm y).map σ * G⁻¹ ∧ D.pm y' * G * (D.pm y).map σ = D.pm y' * G := by
  have s : (transpose_relation D.L ℂ).map σ = transpose_relation D.L ℂ := Matrix.ext fun _ _ => map_intCast σ _
  have p : ((D.filter_add_step y).map σ)ᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * (D.pm y).map σ := by
    rw [← s, ← Matrix.map_mul, ← duality_commutation, Matrix.map_mul]; rfl
  have u := mul_nonsing_inv _ a.1
  have k : ∀ g g' : sq_matrix D.n ℂ, is_good_transform D g → g * g' = 1 → gᵀ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * g' := fun g g' a e =>
    ((congrArg (· * g') (N.matrix_regularity_and_sqrt.unit_conjugates_form a)).symm.trans (by rw [mul_assoc, e, mul_one])).symm
  exact ⟨(dual_rep (L.M_nonsingular D.mem) p (duality_commutation y') (k _ _ a u)).1 m.a,
    (dual_rep (L.M_nonsingular D.mem) (duality_commutation y') p (k _ _ (stability_inverse a u) (nonsing_inv_mul _ a.1))).1 m.b⟩
theorem index_type_constructor (σ : ℂ →+* ℂ) (hy : y ∈ D.X) (a : is_good_transform D G) (m : projector_pair_structure ((D.filter_add_step y).map σ) (D.filter_add_step y') G) (Z : vec_2 D.n ℂ) :
    (D.pm y *ᵥ Z = 0 ↔ D.pm y' *ᵥ G *ᵥ (σ ∘ Z) = 0) ∧
      (D.pm y *ᵥ Z = 0 → σ (D.filter_add_step y * ad D.L ℂ Z).trace = (D.filter_add_step y' * ad D.L ℂ (G *ᵥ (σ ∘ Z))).trace) := by
  obtain ⟨d1, d2⟩ := pm_map_sigma_mul_G_identity σ a m
  refine ⟨⟨fun h => ?_, fun h => funext fun i => σ.injective ?_⟩, fun h => ?_⟩
  · rw [mulVec_mulVec, ← d2, ← mulVec_mulVec, phi_mul_vec_compat, h]
    exact (congrArg _ (funext fun _ => map_zero σ)).trans (mulVec_zero _)
  · have := congrArg (· *ᵥ G *ᵥ (σ ∘ Z)) d1
    simp only [← mulVec_mulVec, h, mulVec_zero] at this
    rw [mulVec_mulVec _ G⁻¹, nonsing_inv_mul _ a.1, one_mulVec, phi_mul_vec_compat] at this
    exact (congrFun this i).symm.trans (map_zero σ).symm
  · rw [← mul_nonsing_inv_cancel_right G (ad D.L ℂ (G *ᵥ _)) a.1, ← a.2, map_ad_map,
      trace_invariance_under_conjugation_matrix_flow_and_coordinate_transform m (by rw [← Matrix.map_mul, ← Matrix.map_mul, pm_v_anihilation_idempotent hy h]), ← Matrix.map_mul]
    exact map_sum σ _ _
theorem coeff_is_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {u j : F → ℂ} {p : F} (hu : DifferentiableAt ℂ u p)
    (hj : DifferentiableAt ℂ j p) (n : j p ≠ 0) (W : F) :
    fderiv ℂ (fun q => u q / j q ^ k) p W = (fderiv ℂ u p W - k * (fderiv ℂ j p W / j p) * u p) / j p ^ k := by
  have := (hu.hasFDerivAt.mul (((hasDerivAt_pow k (j p)).inv (pow_ne_zero k n)).comp_hasFDerivAt p hj.hasFDerivAt)).fderiv
  refine (DFunLike.congr_fun this W).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp, Pi.inv_apply]
  cases k
  · simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

variable (D) in
def delta_i : vec_2 D.n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (D.filter_add_step D.y₀) ∘ₗ L.ad_linear_map_simultaneous_diagonalization_lie D.L ℂ)
variable (K : matrix_inverse_data D)
def property_z_monotone_in_R : vec_2 D.n ℂ →L[ℂ] Fin K.N → ℂ := LinearMap.toContinuousLinearMap K.A.mulVecLin
theorem V_explicit_formula (z : ℂ × vec_2 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) :
    K.V z p = (p.1 * (z.1 - delta_i D (D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2)), property_z_monotone_in_R K (D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2)) := rfl
theorem pm_y0_B_v_eq_B_v (v : Fin K.N → ℂ) : D.pm D.y₀ *ᵥ K.B *ᵥ v = K.B *ᵥ v := by rw [mulVec_mulVec, K.op.2.2.2.2]
theorem B_mul_eq_pm_y0 (Z : vec_2 D.n ℂ) : K.B *ᵥ property_z_monotone_in_R K Z = D.pm D.y₀ *ᵥ Z := (mulVec_mulVec _ _ _).trans (by rw [K.ad_orthogonality.2])
theorem B_v_eq_v (v : Fin K.N → ℂ) : property_z_monotone_in_R K (K.B *ᵥ v) = v := (mulVec_mulVec v K.A K.B).trans (by rw [K.ad_orthogonality.1, one_mulVec])
theorem lift_to_O (h : D.pm D.y₀ *ᵥ Z = 0) : property_z_monotone_in_R K Z = 0 := by rw [← B_v_eq_v K (property_z_monotone_in_R K Z), B_mul_eq_pm_y0, h, map_zero]
theorem star_pair_index (h : D.pm D.y₀ *ᵥ ξ = ξ) : D.pm D.y₀ *ᵥ (-ξ) = -ξ := by rw [mulVec_neg, h]
omit K in
theorem ad_L_eigenvectors_orthogonal (h : D.pm D.y₀ *ᵥ ξ = ξ) (k : D.pm D.y₀ *ᵥ η = η) : ad D.L ℂ ξ *ᵥ η = 0 := by
  rw [← k, mulVec_mulVec]
  exact (congrArg (· *ᵥ η) (N.matrix_regularity_and_sqrt.ad_L_a_times_conj_ad_L_b_zero (N.matrix_regularity_and_sqrt.uniform_ball zero_mem_V) h)).trans (zero_mulVec _)
theorem V_analytic_at (z : ℂ × vec_2 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : AnalyticAt ℂ (K.V z) p :=
  have b : AnalyticAt ℂ (fun q : ℂ × (Fin K.N → ℂ) => D.e2 (-(K.B *ᵥ q.2)) *ᵥ z.2) p :=
    analytic_at_iff_subalgebra_membership.1 ((is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (analytic_at_iff_subalgebra_membership.2 ((linear_combination_of_evaluations K.B.mulVecLin _).comp analyticAt_snd)).neg_2).map_submodule_by_linear (is_polynomial_function_analytic_geometry_and_lie_algebra.const _))
  (analyticAt_fst.mul (analyticAt_const.sub (((delta_i D).analyticAt _).comp b))).prod (((property_z_monotone_in_R K).analyticAt _).comp b)
theorem V_B_v_formula (a : ℂ) (v : Fin K.N → ℂ) (p : ℂ × (Fin K.N → ℂ)) : K.V (a, K.B *ᵥ v) p = (p.1 * a, v) := by
  rw [V_explicit_formula, e2_fixes_invariant_vector (star_pair_index (pm_y0_B_v_eq_B_v K _)) (pm_y0_B_v_eq_B_v K _), B_v_eq_v, show delta_i D (K.B *ᵥ v) = 0 from
    (congrArg trace (annihilates_invariant (pm_y0_B_v_eq_B_v K v))).trans (trace_zero _ _), sub_zero]
theorem hat_k_V_derivative_formula (z : ℂ × vec_2 D.n ℂ) (s : ℂ) {v : Fin K.N → ℂ} (h : DifferentiableAt ℂ (fun v => f (K.pt v)) v) :
    dvd_map K.V z (K.hat k f) (s, v) = s ^ k * (k * z.1 * f (K.pt v) + (fderiv ℂ (fun v => f (K.pt v)) v
      (property_z_monotone_in_R K (D.e2 (-(K.B *ᵥ v)) *ᵥ z.2)) - k * delta_i D (D.e2 (-(K.B *ᵥ v)) *ᵥ z.2) * f (K.pt v))) := by
  have := (((hasDerivAt_pow k s).comp_hasFDerivAt (s, v) (hasFDerivAt_fst (𝕜 := ℂ) (p := (s, v)))).mul
    (h.hasFDerivAt.comp (s, v) (hasFDerivAt_snd (𝕜 := ℂ) (p := (s, v))))).fderiv
  refine (DFunLike.congr_fun this _).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp, V_explicit_formula,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  cases k
  · simp
  · rw [Nat.add_sub_cancel]
    ring
theorem fderiv_equals_directional (hy : y ∈ D.X) (h : DifferentiableAt ℂ (fun v => f (K.pt v)) (K.cd y)) : K.seminorm_vanishes_on_j k Z f y =
    fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (property_z_monotone_in_R K (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ Z)) -
      k * delta_i D (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ Z) * f y := by
  rw [matrix_inverse_data.seminorm_vanishes_on_j, hat_k_V_derivative_formula K _ _ h, (K.bij.2 y hy).2.1]; simp
theorem kauffman_pt_tendsto (hy : y ∈ D.X) : Tendsto K.pt (𝓝 (K.cd y)) (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2
  ⟨(K.analytic.1 _ (K.bij.2 y hy).1).continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 (K.bij.2 y hy).2.1)),
    (K.op.1.eventually_mem (K.bij.2 y hy).1).mono fun v h => (K.bij.1 v h).1⟩
theorem structure_lt_m.scaled_y0 (h : structure_lt_m φ f y) (hy : y ∈ D.X) : (fun v => f (K.pt v)) =ᶠ[𝓝 (K.cd y)] fun v => φ (K.B *ᵥ v) := by
  filter_upwards [(kauffman_pt_tendsto K hy).eventually h.2, K.op.1.eventually_mem (K.bij.2 y hy).1] with v a b
  rw [a, ← (K.bij.2 _ (K.bij.1 v b).1).2.2, (K.bij.1 v b).2]
theorem analyticity_equiv (hy : y ∈ D.X) : analytic_at_point_galois_descent_framework D f y ↔ AnalyticAt ℂ (fun v => f (K.pt v)) (K.cd y) :=
  have e : ∀ x ∈ D.X, property_z_monotone_in_R K (D.co D.y₀ x) = K.cd x := fun x h => by rw [← (K.bij.2 x h).2.2, B_v_eq_v]
  ⟨fun ⟨_, h⟩ => (h.1.comp_of_eq (linear_combination_of_evaluations K.B.mulVecLin _) (K.bij.2 y hy).2.2).congr (structure_lt_m.scaled_y0 K h hy).symm,
    fun h => ⟨_, h.comp_of_eq ((property_z_monotone_in_R K).analyticAt _) (e y hy), eventually_nhdsWithin_of_forall fun x hx =>
      congrArg f ((congrArg K.pt (e x hx)).trans (K.bij.2 x hx).2.1).symm⟩⟩
theorem hat_analytic_at_cd (hy : y ∈ D.X) (h : analytic_at_point_galois_descent_framework D f y) (s : ℂ) : AnalyticAt ℂ (K.hat k f) (s, K.cd y) :=
  (analyticAt_fst.pow k).mul (((analyticity_equiv K hy).1 h).comp_of_eq analyticAt_snd rfl)
theorem hat_k_analytic_converse (hy : y ∈ D.X) {s : ℂ} (n : s ≠ 0) (h : AnalyticAt ℂ (K.hat k f) (s, K.cd y)) : analytic_at_point_galois_descent_framework D f y :=
  (analyticity_equiv K hy).2 ((analyticAt_const.mul (h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)).congr
    (.of_forall fun v => inv_mul_cancel_left₀ (pow_ne_zero k n) (f (K.pt v))))
theorem hat_k_vector_field_identity (hy : y ∈ D.X) (h : analytic_at_point_galois_descent_framework D f y) (s : ℂ) (z : ℂ × vec_2 D.n ℂ) :
    dvd_map K.V z (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k ((k * z.1) • f + K.seminorm_vanishes_on_j k z.2 f) := by
  filter_upwards [continuousAt_snd.tendsto.eventually (((analyticity_equiv K hy).1 h).eventually_analyticAt.and
    (K.op.1.eventually_mem (K.bij.2 y hy).1))] with q ⟨a, b⟩
  obtain ⟨m, e⟩ := K.bij.1 _ b
  rw [matrix_inverse_data.hat, Pi.add_apply, fderiv_equals_directional K m (e.symm ▸ a.differentiableAt), e]
  exact hat_k_V_derivative_formula K z q.1 a.differentiableAt
theorem star_matrix_relations : D.filter_add_step D.y₀ = K.B.map star * K.A.map star ∧ K.A.map star * K.B.map star = 1 := by
  refine ⟨Eq.trans ?_ ((congrArg (·.map (starRingEnd ℂ)) K.ad_orthogonality.2.symm).trans (Matrix.map_mul (f := starRingEnd ℂ))),
    (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
    ((congrArg (·.map (starRingEnd ℂ)) K.ad_orthogonality.1).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
  rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.pm, N.matrix_regularity_and_sqrt.ad_map_eq, show (ad D.L ℝ D.y₀).map ofReal ^ 2 = (ad D.L ℝ D.y₀ ^ 2).map ofReal from
    (map_pow ofRealHom.mapMatrix _ 2).symm]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_sub, conj_I,
    conj_ofReal, map_inv₀, map_ofNat]
  ring
theorem det_times_eigenvalue_product_one (G : sq_matrix D.n ℂ) (y : vec_2 D.n ℝ) : D.twisted_determinant G y = (K.A.map star * G * E D y * K.B.map star).det := by
  rw [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, (star_matrix_relations K).1, show ∀ (A : Matrix (Fin K.N) _ ℂ) (B : Matrix _ (Fin K.N) ℂ), B * A * G * E D y * (B * A) + (1 - B * A) =
    1 + B * ((A * G * E D y * B - 1) * A) from fun A B => by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.one_mul]
      abel, det_one_add_mul_comm, Matrix.mul_assoc (_ - 1), (star_matrix_relations K).2, mul_one, add_sub_cancel]
theorem kauffman_preserves_space (product_height : group_action_analytic_solution.m_property) (h : f ∈ D.tempered_analytic_functions) : K.seminorm_vanishes_on_j k Z f ∈ D.tempered_analytic_functions := by
  obtain ⟨𝓗, m, d, c, a⟩ := product_height D K.tochart_data_structure
  have cg : ∀ f f' : function_fin_to_complex D, f ∈ D.tempered_analytic_functions → (∀ y ∈ D.X, f' y = f y) → f' ∈ D.tempered_analytic_functions := fun f f' ⟨⟨φ, a, b⟩, C, k, c⟩ e =>
    ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ c y hy⟩
  have F : (fun v => f (K.pt v)) ∈ 𝓗 := (m _).2 (cg _ _ h fun y hy => congrArg f (K.bij.2 y hy).2.1)
  have b : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓗 fun v => D.e2 (-(K.B *ᵥ v)) *ᵥ Z := (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (is_polynomial_function_analytic_geometry_and_lie_algebra.neg_2 (v := fun v => K.B *ᵥ v) fun i =>
    map_finset_sum_matrix (fun j => 𝓗.algebraMap_mem (K.B i j)) c)).map_submodule_by_linear (is_polynomial_function_analytic_geometry_and_lie_algebra.const _)
  have l : ∀ (v : Fin K.N → ℂ), v = ∑ i, v i • Pi.single i (1 : ℂ) := fun v => by ext j; simp [Pi.single_apply]
  refine cg _ _ ((m _).1 (sub_mem (map_finset_sum_matrix (f := fun i v => property_z_monotone_in_R K (D.e2 (-(K.B *ᵥ v)) *ᵥ Z) i)
    (fun i => map_finset_sum_matrix (fun j => 𝓗.algebraMap_mem (K.A i j)) b) fun i => d _ F (Pi.single i 1)) (mul_mem (mul_mem
      (𝓗.algebraMap_mem k) (map_finset_sum_matrix b fun i => 𝓗.algebraMap_mem (delta_i D (Pi.single i 1)))) F))) fun y hy => ?_
  rw [fderiv_equals_directional K hy ((a f).1 h.1 _ (K.bij.2 y hy).1).differentiableAt, l (property_z_monotone_in_R K _), map_sum, congrArg (delta_i D) (ext_galois_basis _), map_sum]
  simp [(K.bij.2 y hy).2.1]

variable (property_N : structural_axioms)
include property_N
theorem multiplicative_map_preserves_nilpotent (h : D.pm D.y₀ *ᵥ ξ = ξ) : ad D.L ℂ ξ ^ 3 = 0 := ((property_N D).2.2 _ zero_mem_V).2.1 _ h
theorem vector_field_KV_fderiv (z : ℂ × vec_2 D.n ℂ) (p q : ℂ × (Fin K.N → ℂ)) {b : vec_2 D.n ℂ} (hb : D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2 = b) :
    fderiv ℂ (K.V z) p q = (q.1 * (z.1 - delta_i D b) + p.1 * delta_i D (ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b),
      -property_z_monotone_in_R K (ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b)) := by
  have c : ad D.L ℂ (K.B *ᵥ q.2) * ad D.L ℂ (K.B *ᵥ p.2) = ad D.L ℂ (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) := by
    rw [← sub_eq_zero, ← L.ad_antisymmetry_lie_algebra_adjoint_properties, ad_L_eigenvectors_orthogonal (pm_y0_B_v_eq_B_v K _) (pm_y0_B_v_eq_B_v K _), L.ad_zero_simultaneous_diagonalization_lie]
  have t := three_way_shifted_sum c (multiplicative_map_preserves_nilpotent property_N (pm_y0_B_v_eq_B_v K _)) (by rw [← L.ad_additive_adjoint_structure_constants, ← mulVec_add, multiplicative_map_preserves_nilpotent property_N (pm_y0_B_v_eq_B_v K _)])
    (by rw [← L.ad_subtractive_simultaneous_diagonalization_lie, ← mulVec_sub, multiplicative_map_preserves_nilpotent property_N (pm_y0_B_v_eq_B_v K _)])
  obtain ⟨w, hw⟩ : ∃ w, ∀ s : ℂ, D.e2 (-(K.B *ᵥ (p.2 + s • q.2))) *ᵥ z.2 = b + s • (s • w - ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b) := by
    refine ⟨((2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2) *ᵥ z.2, fun s => ?_⟩
    rw [← hb, mulVec_mulVec z.2, ← smul_mulVec, ← sub_mulVec, ← smul_mulVec, ← add_mulVec]
    congr 1
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, mulVec_add, mulVec_smul, L.ad_negation_simultaneous_diagonalization_lie, L.ad_additive_adjoint_structure_constants, L.ad_smul_linear_bilinear_symplectic_bounds, sq, mul_neg, neg_mul, neg_neg, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, c, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.matrix_mul_right_cancel c, mul_assoc, t]
    module
  generalize ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b = r at hw ⊢
  refine (N.matrix_regularity_and_sqrt.finite_dimensional_join (c := K.V z p) (ψ := fun s => (q.1 * (z.1 - delta_i D (b + s • (s • w - r))) - p.1 * delta_i D (s • w - r),
    property_z_monotone_in_R K (s • w - r))) (V_analytic_at K z p).differentiableAt (by fun_prop) fun s => ?_).trans (by simp)
  rw [V_explicit_formula, V_explicit_formula, Prod.snd_add, Prod.smul_snd, hw, hb]
  refine Prod.ext ?_ (by simp)
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, map_add, map_smul]
  ring
theorem lie_bracket_KV (u z : ℂ × vec_2 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) :
    VectorField.lieBracket ℂ (K.V u) (K.V z) p = -K.V (0, ad D.L ℂ u.2 *ᵥ z.2) p := by
  have a := (property_N D).1 _ (multiplicative_map_preserves_nilpotent property_N (star_pair_index (pm_y0_B_v_eq_B_v K p.2)))
  rw [VectorField.lieBracket, vector_field_KV_fderiv K property_N z p _ rfl, vector_field_KV_fderiv K property_N u p _ rfl, V_explicit_formula, V_explicit_formula, V_explicit_formula, L.parabolic_automorphism_structure.commutator_x a.2]
  generalize D.e2 _ *ᵥ u.2 = a
  generalize D.e2 _ *ᵥ z.2 = b
  have q : ∀ a, D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ a = D.pm D.y₀ *ᵥ a := fun a => by rw [← B_mul_eq_pm_y0 K a, pm_y0_B_v_eq_B_v]
  have z : ∀ a, D.pm D.y₀ *ᵥ (a - D.pm D.y₀ *ᵥ a) = 0 := fun a => by rw [mulVec_sub, q, sub_self]
  have e : ad D.L ℂ a *ᵥ b = ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b) + ad D.L ℂ (D.pm D.y₀ *ᵥ a) *ᵥ b -
      ad D.L ℂ (D.pm D.y₀ *ᵥ b) *ᵥ a := by
    rw [L.ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mulVec_sub, mulVec_sub, ad_L_eigenvectors_orthogonal (q a) (q b), L.ad_antisymmetric_simultaneous_diagonalization_lie a (_ *ᵥ b)]
    abel
  have e1 : property_z_monotone_in_R K (ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b)) = 0 := lift_to_O K (by
    rw [mulVec_mulVec, ← show D.pm D.y₀ * _ * D.pm D.y₀ = D.pm D.y₀ * _ from N.matrix_regularity_and_sqrt.ad_L_b_projector_sandwich_identity (N.matrix_regularity_and_sqrt.uniform_ball zero_mem_V) (z a),
      ← mulVec_mulVec, z, mulVec_zero])
  have e2 : delta_i D (ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b)) = 0 := by
    have k : ∀ A B : sq_matrix D.n ℂ, D.filter_add_step D.y₀ * (B * D.filter_add_step D.y₀) = B * D.filter_add_step D.y₀ →
        (D.filter_add_step D.y₀ * (A * B)).trace = (A * D.filter_add_step D.y₀ * (B * D.filter_add_step D.y₀)).trace := fun A B h => by
      rw [trace_mul_comm, mul_assoc, mul_assoc, h]
    show (D.filter_add_step D.y₀ * ad D.L ℂ _).trace = 0
    rw [L.ad_antisymmetry_lie_algebra_adjoint_properties, mul_sub, trace_sub, k _ _ (pm_v_anihilation_idempotent zero_mem_V (z a)), k _ _ (pm_v_anihilation_idempotent zero_mem_V (z b)), trace_mul_comm, sub_self]
  simp only [B_mul_eq_pm_y0]
  rw [e, map_sub, map_add, map_sub, map_add, e1, e2]
  exact Prod.ext (by simp only [Prod.fst_sub, Prod.fst_neg]; ring) (by simp only [Prod.snd_sub, Prod.snd_neg]; abel)

variable (ch : arc_relation_property)
include ch
theorem co_identity (hy : y ∈ D.X) : delta_i D (D.e2 (-D.co D.y₀ y) *ᵥ Z) = la D Z (D.co D.y₀ y) := by
  have i := exponential_inverse_identity ch hy
  show (D.filter_add_step D.y₀ * ad D.L ℂ _).trace = _
  rw [L.parabolic_automorphism_structure.ad_linear_expansion (stability_inverse (p_adic_lift_bound ch property_N hy).1 (mul_eq_one_comm.1 i)).2 i, ← mul_assoc, ← mul_assoc,
    matrix_entrywise_analytic_complex_structure_analytic_matrices.P.mul_e2_eq_self zero_mem_V (star_pair_index (distance_bound_for_approximants_probabilistic_independence_bounds ch hy)), la, ← mul_assoc, trace_mul_comm _ (D.filter_add_step D.y₀), ← mul_assoc, ← mul_assoc, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_composition_eq_inter zero_mem_V]
theorem kauffman_equals_T (hy : y ∈ D.X) (h : structure_lt_m φ f y) : K.seminorm_vanishes_on_j k Z f y = T D k Z φ (D.co D.y₀ y) := by
  have e := (K.bij.2 y hy).2.2
  have d := (e ▸ h.1.differentiableAt.hasFDerivAt :).comp (K.cd y)
    (LinearMap.toContinuousLinearMap K.B.mulVecLin).hasFDerivAt
  rw [fderiv_equals_directional K hy ((analyticity_equiv K hy).1 ⟨_, h⟩).differentiableAt, (h.scaled_y0 K hy).fderiv_eq, T, V, ← B_mul_eq_pm_y0 K, ← co_identity property_N ch hy,
    h.self hy, ← e]
  exact congrArg (· - _) (DFunLike.congr_fun d.fderiv _)
omit K in
theorem minimal_bound_implies_main (product_height : group_action_analytic_solution.m_property) : structure_full_axioms := fun D K => by
  refine ⟨V_analytic_at K, fun p => ⟨⟨fun u z => ?_, fun c z => ?_⟩, fun v => (V_B_v_formula K 0 v p).trans (by rw [mul_zero])⟩,
    fun u z p F a => ?_, fun _ _ _ => kauffman_preserves_space K product_height, fun y hy => ⟨fun g => det_times_eigenvalue_product_one K g y, fun s => ⟨fun Z h => ?_,
      fun k f => ⟨fun n => ⟨fun h => hat_analytic_at_cd K hy h s, hat_k_analytic_converse K hy n⟩, fun h => hat_k_vector_field_identity K hy h s⟩⟩⟩⟩
  · simp only [V_explicit_formula, Prod.fst_add, Prod.snd_add, mulVec_add, map_add, Prod.mk_add_mk]
    exact Prod.ext (by ring) rfl
  · simp only [V_explicit_formula, Prod.smul_fst, Prod.smul_snd, mulVec_smul, map_smul, Prod.smul_mk, smul_eq_mul]
    exact Prod.ext (by ring) rfl
  · refine (VectorField.fderiv_apply_lieBracket a.contDiffAt le_top (V_analytic_at K z p).differentiableAt
      (V_analytic_at K u p).differentiableAt).symm.trans ?_
    rw [lie_bracket_KV K property_N, map_neg]; rfl
  · obtain ⟨c1, c2⟩ := index_type_constructor (RingHom.id ℂ) zero_mem_V (p_adic_lift_bound ch property_N hy).1 (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E_relates_diag_y0_diag_y ch property_N hy) (D.e2 (-D.co D.y₀ y) *ᵥ Z)
    rw [show E D y *ᵥ (RingHom.id ℂ ∘ (D.e2 (-D.co D.y₀ y) *ᵥ Z)) = Z from (mulVec_mulVec Z (E D y) (D.e2 (-D.co D.y₀ y))).trans (by
      rw [mul_eq_one_comm.1 (exponential_inverse_identity ch hy), one_mulVec])] at c1 c2
    rw [V_explicit_formula, V_explicit_formula, (K.bij.2 y hy).2.2, lift_to_O K (c1.2 h), ← c2 (c1.2 h), mulVec_zero, map_zero, map_zero, sub_zero, zero_sub]
    rfl
omit ch K in
theorem select_as_sum (hy : y ∈ D.X) (a : is_good_transform D G) (t : is_fixed_point_condition D G y y') : map_submodule_by_linear D G y = y' :=
  (((property_N D).2.2 _ hy).2.2.2 _ _ a t).1 _ (Classical.epsilon_spec ⟨y', t⟩)
omit K in
theorem cast_to_complex (galois_span : N.spectral_data_statement) : trivial_spectrum := fun D K G a y hy y' t => by
  have t1 : Tendsto (fun b : sq_matrix D.n ℂ × vec_2 D.n ℝ => b.1 * E D b.2) (𝓝 G ×ˢ 𝓝[D.X] y) (𝓝 (G * E D y)) :=
    tendsto_fst.mul (((is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (analytic_at_iff_subalgebra_membership.2 analyticAt_id)).analytic.continuousAt.tendsto.comp (coordinate_map_continuous_matrix_flow_and_coordinate_transform ch hy)).comp tendsto_snd)
  refine ⟨select_as_sum property_N hy a t, fun O hO => ?_, ?_, fun k f ⟨φ, h⟩ => ?_⟩
  · obtain ⟨Ψ, -, -, q⟩ := small_truncation_span ch property_N galois_span (unit_product a (p_adic_lift_bound ch property_N hy).1) ((ad_trace_zero ch property_N hy a).1 t)
    filter_upwards [t1.eventually (q O hO), tendsto_snd.eventually eventually_mem_nhdsWithin] with b r m a'
    obtain ⟨z, o, s, -⟩ := r (unit_product a' (p_adic_lift_bound ch property_N m).1)
    rw [← ad_trace_zero ch property_N m a'] at s
    rw [select_as_sum property_N m a' s]
    exact ⟨s, o⟩
  · have c : Continuous fun M : sq_matrix D.n ℂ => D.twisted_determinant M D.y₀ := ((((continuous_const.mul continuous_id).mul continuous_const).mul
      continuous_const).add continuous_const).matrix_det
    rw [eval_shift_identity_matrix_flow_and_coordinate_transform]
    exact ((c.tendsto _).comp t1).congr fun b => (eval_shift_identity_matrix_flow_and_coordinate_transform _ _).symm
  obtain ⟨ψ, p1, p2, two_pow_le_ack_three⟩ := multiplicative_action_instance ch property_N galois_span hy a t
  have e : ψ (D.co D.y₀ y) = D.co D.y₀ y' := by
    obtain ⟨z, -, s, e⟩ := (p2 _ univ_mem).self_of_nhdsWithin hy
    rw [← e, ← select_as_sum property_N hy a s, select_as_sum property_N hy a t]
  have j := analytic_at_eval_composite (p := D.co D.y₀ y) ((matrix_entrywise_polynomial_growth_bound.const G).mul (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (analytic_at_iff_subalgebra_membership.2 analyticAt_id))) D.y₀
  have n := nonvanishing_on_orbit ch property_N hy a t
  have n' := (eval_shift_identity_matrix_flow_and_coordinate_transform G y).symm.trans_ne n
  have u := h.1.comp_of_eq p1 e
  have R : structure_lt_m (fun ξ => φ (ψ ξ) / D.twisted_determinant (G * D.e2 ξ) D.y₀ ^ k) (rescaled_function D G k f) y := ⟨u.div (j.pow k) (pow_ne_zero k n'), by
    filter_upwards [p2 _ h.2, self_mem_nhdsWithin] with x ⟨z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ hx
    rw [rescaled_function, select_as_sum property_N hx a total_scale, ← power_p_minus_one_in_closure, ← eval_shift_identity_matrix_flow_and_coordinate_transform]
    exact congrArg (· / _) integer_matrix_one⟩
  refine ⟨⟨_, R⟩, fun Z => ?_⟩
  have d : fderiv ℂ (fun ξ => φ (ψ ξ)) (D.co D.y₀ y) (V D Z (D.co D.y₀ y)) =
      fderiv ℂ φ (D.co D.y₀ y') (V D (G *ᵥ Z) (D.co D.y₀ y')) := by
    rw [← (two_pow_le_ack_three Z).1, ← e]
    exact DFunLike.congr_fun (fderiv_comp _ ((congrArg (DifferentiableAt ℂ φ) e).mpr h.1.differentiableAt) p1.differentiableAt) _
  rw [kauffman_equals_T K property_N ch hy R, rescaled_function, select_as_sum property_N hy a t, kauffman_equals_T K property_N ch t.1 h, T, T, coeff_is_integral (u := fun ξ => φ (ψ ξ))
    (j := fun ξ => D.twisted_determinant (G * D.e2 ξ) D.y₀) u.differentiableAt j.differentiableAt n', d, (two_pow_le_ack_three Z).2, ← eval_shift_identity_matrix_flow_and_coordinate_transform, e,
    mul_div_cancel_right₀ _ n]
  ring

end almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform
