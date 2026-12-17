import Proofs.parametrized_independent_family
import Proofs.analytic_holomorphic_frame
import Proofs.derivative_eigenvector_relations
import Proofs.matrix_adjoint_invertibility
import Proofs.matrix_exp_structural_axioms
import Proofs.peirce_condition_projections

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_approximation_on_closed_ball
open almost_complex_lattice_automorphic Matrix Complex Metric Filter Topology Function.Periodic
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra pos_sqrt_matrix mod_p_map ad_L_conjugate_transpose_relation right_cancel_invertible_matrix)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (projector_pair_structure prod_X_sub_C E zero_mem_V p_composition_eq_inter matrix_mul_right_cancel)
open scoped Real
structure good_element_structure_graded_factorization_step : Prop where
  (ch : N.arc_relation_property) (property_N : N.structural_axioms) (ev : N.matrix_exp_properties) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions)
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y y' e : vec_2 D.n ℝ} {A g : sq_matrix D.n ℂ}

def multiplicative_submultiplicative (A : sq_matrix D.n ℂ) (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ D.filter_add_step y * A = A ∧ ∃ u, A * u = D.filter_add_step y
theorem multiplicative_submultiplicative.transpose_2 (h : multiplicative_submultiplicative A x) (a : is_good_transform D g) (t : is_fixed_point_condition D g x y) : multiplicative_submultiplicative (g * A) y := by
  obtain ⟨hx, h, u, k⟩ := h
  have m := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.map_submodule_by_linear hx a t
  refine ⟨t.1, by rw [← h, ← mul_assoc g, matrix_mul_right_cancel m.a], u * (g⁻¹ * D.filter_add_step y), ?_⟩
  rw [mul_assoc, matrix_mul_right_cancel k, m.b, mul_nonsing_inv_cancel_left _ _ m.u]
theorem multiplicative_submultiplicative.to (h : multiplicative_submultiplicative A x) (a : is_good_transform D g) (h' : multiplicative_submultiplicative (g * A) y) : is_fixed_point_condition D g x y := by
  obtain ⟨-, h, u, k⟩ := h
  obtain ⟨hy, h', u', k'⟩ := h'
  have s := (a.2 (unit_conjugate x)).symm
  have q : pos_sqrt_matrix (ad D.L ℂ (g *ᵥ unit_conjugate x)) * g = g * D.filter_add_step x := by
    simp only [pos_sqrt_matrix, data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.embed_right_real, sq, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, s, matrix_mul_right_cancel s]
  have t : ∀ {a b}, pos_sqrt_matrix (ad D.L ℂ b) * pos_sqrt_matrix (ad D.L ℂ a) = pos_sqrt_matrix (ad D.L ℂ a) → mod_p_map (ad D.L ℂ a) * mod_p_map (ad D.L ℂ b) = mod_p_map (ad D.L ℂ a) :=
    fun h => transpose_injective (right_cancel_invertible_matrix (L.M_nonsingular D.mem) (by rw [transpose_mul, mul_assoc, ad_L_conjugate_transpose_relation, ← mul_assoc, ad_L_conjugate_transpose_relation, mul_assoc, h]))
  refine ⟨hy, N.matrix_regularity_and_sqrt.pos_sqrt_vec_eigen_one (N.matrix_regularity_and_sqrt.to_module_map (N.matrix_regularity_and_sqrt.uniform_ball hy) (t (right_cancel_invertible_matrix a.1.ne_zero ?_)) (t ?_))⟩
  · rw [mul_assoc, q, ← k, ← mul_assoc g]; exact matrix_mul_right_cancel h' u
  · show _ * D.filter_add_step y = D.filter_add_step y
    rw [← k', mul_assoc g, matrix_mul_right_cancel q, mul_assoc, matrix_mul_right_cancel h]
theorem multiplicative_submultiplicative.mul (h : multiplicative_submultiplicative A y) (d : g.det ≠ 0) : multiplicative_submultiplicative (A * g) y :=
  ⟨h.1, matrix_mul_right_cancel h.2.1 g, h.2.2.elim fun u k => ⟨g⁻¹ * u, by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, k]⟩⟩
theorem multiplicative_submultiplicative.smul (h : multiplicative_submultiplicative A y) {t : ℂ} (n : t ≠ 0) : multiplicative_submultiplicative (t • A) y :=
  ⟨h.1, by rw [mul_smul_comm, h.2.1], h.2.2.elim fun u k => ⟨t⁻¹ • u, by rw [smul_mul_smul_comm, mul_inv_cancel₀ n, one_smul, k]⟩⟩
theorem relation_closed_under_limits_analytic_approximation_on_closed_ball {l : Filter ℂ} [l.NeBot] {a b : ℂ → vec_2 D.n ℝ} (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) (m : y ∈ D.X)
    (h : ∀ᶠ s in l, is_fixed_point_condition D g (a s) (b s)) : is_fixed_point_condition D g x y := by
  have c : Continuous (unit_conjugate : vec_2 D.n ℝ → _) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
  have c2 : Continuous D.filter_add_step := by unfold data_bundle_almost_complex_lattice_automorphic.filter_add_step data_bundle_almost_complex_lattice_automorphic.embed_right_real ad unit_conjugate; fun_prop
  have abs_le_one_cases : Continuous fun p : vec_2 D.n ℝ × vec_2 D.n ℝ => unit_conjugate p.2 - g *ᵥ unit_conjugate p.1 :=
    (c.comp continuous_snd).sub ((continuous_const (y := g)).matrix_mulVec (c.comp continuous_fst))
  have main_result_step_three : Continuous fun p : vec_2 D.n ℝ × vec_2 D.n ℝ => D.filter_add_step p.2 := c2.comp continuous_snd
  have := (isClosed_eq (main_result_step_three.matrix_mulVec abs_le_one_cases) abs_le_one_cases).mem_of_tendsto (ha.prodMk_nhds hb) (h.mono fun _ u => u.2)
  exact ⟨m, this⟩

def combined_map_def (A : sq_matrix D.n ℂ) (o : Option (Fin D.n × Fin D.n)) : ℂ :=
  o.elim (prod_X_sub_C (D.filter_add_step D.y₀) A).det fun q => (A * (prod_X_sub_C (D.filter_add_step D.y₀) A).adjugate) q.1 q.2
theorem matrix_entry_in_subalgebra {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {A : X → sq_matrix D.n ℂ} (h : matrix_entrywise_polynomial_growth_bound 𝓡 A) (o) : (fun s => combined_map_def (A s) o) ∈ 𝓡 := by
  have k : matrix_entrywise_polynomial_growth_bound 𝓡 fun s => prod_X_sub_C (D.filter_add_step D.y₀) (A s) := (((matrix_entrywise_polynomial_growth_bound.const _).mul h).mul (matrix_entrywise_polynomial_growth_bound.const _)).add (matrix_entrywise_polynomial_growth_bound.const _)
  let B : sq_matrix D.n 𝓡 := of fun i j => ⟨_, k i j⟩
  let φ := fun s => (Pi.evalRingHom (fun _ => ℂ) s).comp 𝓡.val.toRingHom
  rcases o with _ | q
  exacts [(congrArg (· ∈ 𝓡) (funext fun s => (φ s).map_det B)).mp B.det.2, h.mul (fun i j => (congrArg (· ∈ 𝓡)
    (funext fun s => congrFun (congrFun ((φ s).map_adjugate B) i) j)).mp (B.adjugate i j).2) q.1 q.2]
theorem e2_additive_for_commuting_nilpotents {Z Z' : vec_2 D.n ℂ} (c : ad D.L ℂ Z * ad D.L ℂ Z' = ad D.L ℂ Z' * ad D.L ℂ Z) (t : ad D.L ℂ Z * ad D.L ℂ Z' * ad D.L ℂ Z' = 0)
    (t' : ad D.L ℂ Z * ad D.L ℂ Z * ad D.L ℂ Z' = 0) : D.e2 (Z + Z') = D.e2 Z * D.e2 Z' :=
  (congrArg L.truncated_expansion (L.ad_additive_adjoint_structure_constants _ _)).trans (L.truncated_expansion_additive c t t')
theorem e2_of_zero : D.e2 0 = 1 := by rw [data_bundle_almost_complex_lattice_automorphic.e2, L.ad_zero_simultaneous_diagonalization_lie]; simp
theorem abs_le_one_cases (h : ad D.L ℝ e ^ 3 = 0) : ad D.L ℂ (unit_conjugate e) * ad D.L ℂ (unit_conjugate e) * ad D.L ℂ (unit_conjugate e) = 0 := by
  have := congrArg ofRealHom.mapMatrix h
  rwa [map_pow, map_zero, pow_three', show ofRealHom.mapMatrix _ = _ from (L.ad_complex_lifts_real e).symm] at this
theorem e2_additive_on_eigenvector (h : ad D.L ℝ e ^ 3 = 0) (w z : ℂ) : D.e2 ((w + z) • unit_conjugate e) = D.e2 (w • unit_conjugate e) * D.e2 (z • unit_conjugate e) := by
  rw [add_smul, e2_additive_for_commuting_nilpotents] <;> simp only [L.ad_smul_linear_bilinear_symplectic_bounds, smul_mul_smul_comm, abs_le_one_cases h, smul_zero, mul_comm w z]

variable (H : good_element_structure_graded_factorization_step)
include H
theorem multiplicative_submultiplicative.eq (h : multiplicative_submultiplicative A y) (h' : multiplicative_submultiplicative A y') : y' = y := (((H.property_N D).2.2 y h.1).2.2.2 1 y N.matrix_regularity_and_sqrt.one_is_in_domain (N.matrix_regularity_and_sqrt.unit_one_diagonal h.1)).1 _
  (h.to N.matrix_regularity_and_sqrt.one_is_in_domain ((one_mul A).symm ▸ h'))
theorem relation_exists_for_X (h : y ∈ D.X) : multiplicative_submultiplicative (E D y * D.filter_add_step D.y₀) y :=
  multiplicative_submultiplicative.transpose_2 ⟨zero_mem_V, p_composition_eq_inter zero_mem_V, 1, mul_one _⟩ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_adic_lift_bound H.ch H.property_N h).1 (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_adic_lift_bound H.ch H.property_N h).2.1
theorem exp_action_on_X (h : ad D.L ℝ e ^ 3 = 0) (m : x ∈ D.X) : is_fixed_point_condition D (D.e2 (unit_conjugate e)) x (NormedSpace.exp (ad D.L ℝ e) *ᵥ x) :=
  (H.ev.2 D).2 e h ▸ galois_descent_framework.matrix_flow_and_coordinate_transform.mapped_matrix_preserves_domain ((L.exp_ad_preserves_data_structure D e).2 x m)
theorem for_scaled_eigenvector (h : ad D.L ℝ e ^ 3 = 0) (w : ℂ) : is_good_transform D (D.e2 (w • unit_conjugate e)) :=
  (H.property_N D).1 _ (by rw [L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, pow_three' (ad _ _ _), abs_le_one_cases h, smul_zero])
theorem lift_zmod_equidistribution_approximation (h : ad D.L ℝ e ^ 3 = 0) {w : ℂ} (i : w.im = 0) (m : x ∈ D.X) : ∃ y, is_fixed_point_condition D (D.e2 (w • unit_conjugate e)) x y :=
  ⟨_, (show unit_conjugate (w.re • e) = w • unit_conjugate e from funext fun k => (ofReal_mul _ _).trans (congrArg (· * _) (Complex.ext rfl i.symm))) ▸
    exp_action_on_X H (by rw [L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, h, smul_zero]) m⟩
theorem affine_set (D : data_bundle_almost_complex_lattice_automorphic) : ∃ (n : ℕ) (K : data_structure_height_bounds_and_theta_series_approximation n (Fin D.n × Fin D.n)) (pt : _ → vec_2 D.n ℝ) (B : _ →L[ℂ] vec_2 D.n ℂ),
    (∀ v ∈ K.Ω, pt v ∈ D.X ∧ D.co D.y₀ (pt v) = B v ∧ ContinuousAt pt v) ∧ (∀ y ∈ D.X, ∃ v ∈ K.Ω, pt v = y) ∧
    ∀ A, (hypothesis_structure_nonzero_weights K (combined_map_def A) → multiplicative_submultiplicative A (pt (K.Λ (trace_JAJA (combined_map_def A))))) ∧ ∀ y, A * D.filter_add_step D.y₀ = A → multiplicative_submultiplicative A y → hypothesis_structure_nonzero_weights K (combined_map_def A) := by
  obtain ⟨c, -⟩ := H.matrix_entry_bound_conjTranspose D
  have pm : ∀ v, D.pm D.y₀ *ᵥ c.B *ᵥ v = c.B *ᵥ v := fun v => by rw [mulVec_mulVec, c.op.2.2.2.2]
  have co : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v u => by rw [← (c.bij.2 _ (c.bij.1 v u).1).2.2, (c.bij.1 v u).2]
  obtain ⟨S, hS⟩ := (LinearMap.mulRight ℂ (D.filter_add_step D.y₀) ∘ₗ L.ad_linear_map_simultaneous_diagonalization_lie D.L ℂ ∘ₗ c.B.mulVecLin).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v z => c.op.2.2.2.1 ((orbit_closure_filter.inj zero_mem_V (pm v) fun u w => by
      rw [← orbit_closure_filter.fixes_I_eigenvector w, mulVec_mulVec, show ad D.L ℂ (c.B *ᵥ v) * D.filter_add_step D.y₀ = 0 from z, zero_mulVec]).trans (mulVec_zero _).symm))
  let K : data_structure_height_bounds_and_theta_series_approximation c.N (Fin D.n × Fin D.n) := ⟨c.Ω, fun v q => (D.e2 (c.B *ᵥ v) * D.filter_add_step D.y₀) q.1 q.2, LinearMap.toContinuousLinearMap
    (S ∘ₗ LinearMap.mulLeft ℂ (1 - D.filter_add_step D.y₀ - D.pm D.y₀) ∘ₗ IsLinearMap.mk' (fun φ => of fun i j => φ (i, j)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩),
    ⟨c.op.1, c.op.2.1, c.op.2.2.1⟩, differentiable_pi.2 fun q v => AnalyticAt.differentiableAt ((N.matrix_regularity_and_sqrt.analytic_at_iff_subalgebra_membership.2
      ((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt v)).e2.mul (matrix_entrywise_polynomial_growth_bound.const _) q.1 q.2), fun v =>
    (congrArg S (show _ * (_ * _) = ad D.L ℂ (c.B *ᵥ v) * _ from ext_iff_mulVec.2 fun u => by
      simp only [← mulVec_mulVec]; exact (orbit_closure_filter.cross_eigenvector_relations (orbit_closure_filter.pm_fixed_implies_neg_I_eigen zero_mem_V (pm v)) (transcendence_degree.shifts_eigenvalue zero_mem_V u)).2)).trans (LinearMap.congr_fun hS v)⟩
  refine ⟨_, K, c.pt, LinearMap.toContinuousLinearMap c.B.mulVecLin, fun v u => ⟨(c.bij.1 v u).1, co v u, (c.analytic.1 v u).continuousAt⟩,
    fun y u => ⟨_, (c.bij.2 y u).1, (c.bij.2 y u).2.1⟩, fun A => ⟨fun ⟨n, v, u, k⟩ => ?_, fun y a ⟨m, b, u, k⟩ => ?_⟩⟩
  · replace n : (prod_X_sub_C (D.filter_add_step D.y₀) A).det ≠ 0 := n
    have := (relation_exists_for_X H (c.bij.1 v u).1).mul n
    rwa [E, co v u, show D.e2 _ * _ = (prod_X_sub_C (D.filter_add_step D.y₀) A).det⁻¹ • (A * adjugate (prod_X_sub_C _ A)) from Matrix.ext fun i j => congrFun k (i, j),
      smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, inv_smul_smul₀ n, ← K.analytic.2 v, k] at this
  have p := p_composition_eq_inter (D := D) zero_mem_V
  have d : (prod_X_sub_C (D.filter_add_step D.y₀) A).det ≠ 0 := (isUnit_det_of_right_inverse ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.block_diagonal_map_mul p A (u * E D y)).symm.trans (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.projector_transform_identity (by
    rw [a, matrix_mul_right_cancel k, mul_assoc, mul_assoc, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.E_relates_diag_y0_diag_y H.ch H.property_N m).a, matrix_mul_right_cancel (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_adic_lift_bound H.ch H.property_N m).2.2, p])))).ne_zero
  have e1 : E D y * D.filter_add_step D.y₀ * prod_X_sub_C (D.filter_add_step D.y₀) A = A := by
    rw [prod_X_sub_C, mul_assoc, mul_add, mul_sub, mul_one, p, sub_self, add_zero, mul_assoc, a, matrix_mul_right_cancel p, show D.filter_add_step D.y₀ * A = (E D y)⁻¹ * A by
      rw [← b, matrix_mul_right_cancel (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_symm_c H.ch H.property_N m), mul_assoc], mul_nonsing_inv_cancel_left _ _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_adic_lift_bound H.ch H.property_N m).1.1]
  refine ⟨d, _, (c.bij.2 y m).1, funext fun q => congrFun (congrFun (show D.e2 (c.B *ᵥ c.cd y) * D.filter_add_step D.y₀ =
    (prod_X_sub_C (D.filter_add_step D.y₀) A).det⁻¹ • (A * adjugate (prod_X_sub_C (D.filter_add_step D.y₀) A)) from ?_) q.1) q.2⟩
  rw [(c.bij.2 y m).2.2, eq_inv_smul_iff₀ d, ← mul_one (D.e2 _ * _), ← mul_smul_comm, ← mul_adjugate, ← mul_assoc, e1]

theorem to_nat_primrec : antitone_cone_extension := fun D e h x hx b w i x' hx' => by
  rcases i.eq_or_lt with i | i
  · exact lift_zmod_equidistribution_approximation H h i.symm hx'
  obtain ⟨n, K, pt, B, d1, d2, d3⟩ := affine_set H D
  obtain ⟨v₀, m₀, rfl⟩ := d2 x hx
  obtain ⟨v, m, rfl⟩ := d2 x' hx'
  have k : ∀ v ∈ K.Ω, ∀ w : ℂ, hypothesis_structure_nonzero_weights K (combined_map_def (D.e2 (w • unit_conjugate e) * (D.e2 (B v) * D.filter_add_step D.y₀))) ↔ ∃ y, is_fixed_point_condition D (D.e2 (w • unit_conjugate e)) (pt v) y := fun v u w =>
    have s : multiplicative_submultiplicative (D.e2 (B v) * D.filter_add_step D.y₀) (pt v) := (d1 v u).2.1 ▸ relation_exists_for_X H (d1 v u).1
    ⟨fun a => ⟨_, s.to (for_scaled_eigenvector H h w) ((d3 _).1 a)⟩, fun ⟨y, t⟩ => (d3 _).2 y (by rw [mul_assoc, mul_assoc, p_composition_eq_inter zero_mem_V]) (s.transpose_2 (for_scaled_eigenvector H h w) t)⟩
  have := isometry_null_implies_zero (f := fun q => combined_map_def (D.e2 ((q.2 - I) • unit_conjugate e) * (D.e2 (B q.1) * D.filter_add_step D.y₀))) (matrix_entry_in_subalgebra ((is_polynomial_function_analytic_geometry_and_lie_algebra.e2 fun i => mul_mem
    (sub_mem second_projection_in_polynomial_subalgebra ((congruence_sequence_property _).algebraMap_mem I)) ((congruence_sequence_property _).algebraMap_mem _)).mul ((is_polynomial_function_analytic_geometry_and_lie_algebra.e2 fun i => analytic_lift_in_polynomial_subalgebra fun v _ =>
      analyticAt_pi_iff.1 (B.analyticAt v) i).mul (matrix_entrywise_polynomial_growth_bound.const _)))) (fun v u τ t => (k v u _).2 (lift_zmod_equidistribution_approximation H h (sub_eq_zero.2 t) (d1 v u).1)) m₀
    (fun τ t => (k _ m₀ _).2 (b _ (sub_nonneg.2 t))) v m (w + I) (lt_add_of_pos_left _ i)
  exact (k v m w).1 (by simpa only [add_sub_cancel_right] using this)

theorem analytic_parametrization_bound (h : ad D.L ℝ e ^ 3 = 0) {m : ℂ → sq_matrix D.n ℂ} {C : ℝ} {k : ℕ} (a : ∀ z ∈ bounded_rational_matrix_shadowing_orbit_matrix_bounds, (∀ i j, DifferentiableAt ℂ (m · i j) z) ∧
      m (z + 1) = m z ∧ m z * D.filter_add_step D.y₀ = m z ∧ ∃ y, multiplicative_submultiplicative (D.e2 (z • unit_conjugate e) * m z) y)
    (to_onnf_abbrev : ∀ z : ℂ, 0 < z.im → ∀ i j, ‖m z i j‖ ≤ C * Real.exp (k * z.im)) : transcendence_setup_transcendence_approximation_main e ∧ ∃ β : ℂ → vec_2 D.n ℝ, Set.MapsTo β q_expansion_image_ball D.X ∧
      AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) q_expansion_image_ball ∧ ∀ z ∈ bounded_rational_matrix_shadowing_orbit_matrix_bounds, multiplicative_submultiplicative (m z) (β (qParam 1 z)) := by
  obtain ⟨n, K, pt, B, d1, -, d3⟩ := affine_set H D
  choose M matrix_M_is_positive derivation_mul_valuation_bound_valuation_quadratic_form_bounds using fun i j => construct_lattice_data (f := fun z => qParam 1 z ^ k * m z i j) (C := C)
    (fun z u => ((differentiable_qParam z).pow k).mul ((a z u).1 i j)) (fun z u => by
      rw [(a z u).2.1, qParam, qParam, mul_add, add_div, exp_add, ofReal_one, mul_one, div_one (2 * π * I), exp_two_pi_mul_I, mul_one])
    fun z u => by
      rw [norm_mul, norm_pow, norm_qParam, ← Real.exp_nat_mul]
      refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (show _ ≤ -(k * z.im) from ?_)) (norm_nonneg _)).trans ?_
      · rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by nlinarith [Real.two_le_pi]) k.cast_nonneg
      · rw [Real.exp_neg, inv_mul_le_iff₀' (Real.exp_pos _)]; exact to_onnf_abbrev z u i j
  have q0 : ∀ z, qParam 1 z ^ k ≠ 0 := fun z => pow_ne_zero k (exp_ne_zero _)
  obtain ⟨f, f1, f2⟩ : ∃ f : ℂ × ℂ → _ → ℂ, (∀ o, (f · o) ∈ congruence_sequence_property q_expansion_image_ball) ∧ ∀ z ∈ bounded_rational_matrix_shadowing_orbit_matrix_bounds, ∀ w, f (qParam 1 z, w) = combined_map_def (qParam 1 z ^ k • (D.e2 (w • unit_conjugate e) * m z)) :=
    ⟨fun q => combined_map_def (D.e2 (q.2 • unit_conjugate e) * of fun i j => M i j q.1), matrix_entry_in_subalgebra ((is_polynomial_function_analytic_geometry_and_lie_algebra.e2 fun i => mul_mem second_projection_in_polynomial_subalgebra ((congruence_sequence_property _).algebraMap_mem _)).mul
      fun i j => analytic_lift_in_polynomial_subalgebra (matrix_M_is_positive i j)), fun z u w => congrArg combined_map_def ((congrArg (D.e2 (w • unit_conjugate e) * ·) (show _ = qParam 1 z ^ k • m z from
        Matrix.ext fun i j => derivation_mul_valuation_bound_valuation_quadratic_form_bounds i j z u)).trans (mul_smul_comm _ _ (m z)))⟩
  have g1 : ∀ z ∈ bounded_rational_matrix_shadowing_orbit_matrix_bounds, ∀ w, (∀ x ∈ D.X, ∃ y, is_fixed_point_condition D (D.e2 ((w - z) • unit_conjugate e)) x y) → hypothesis_structure_nonzero_weights K (f (qParam 1 z, w)) := fun z u w t => by
    obtain ⟨y, s⟩ := (a z u).2.2.2
    obtain ⟨y', t⟩ := t y s.1
    have := (s.transpose_2 (for_scaled_eigenvector H h _) t).smul (q0 z)
    rw [← mul_assoc, ← e2_additive_on_eigenvector h, sub_add_cancel] at this
    rw [f2 z u w]
    exact (d3 _).2 y' (by rw [smul_mul_assoc, mul_assoc, (a z u).2.2.1]) this
  obtain ⟨F, solve_linear_system, zmod_two⟩ := analytic_family_q_expansion f1 fun z u w i => g1 z u w fun x => lift_zmod_equidistribution_approximation H h (sub_eq_zero.2 i)
  have g2 : ∀ z ∈ bounded_rational_matrix_shadowing_orbit_matrix_bounds, ∀ w, hypothesis_structure_nonzero_weights K (F (qParam 1 z, w)) → multiplicative_submultiplicative (D.e2 (w • unit_conjugate e) * m z) (pt (K.Λ (trace_JAJA (F (qParam 1 z, w))))) := fun z u w s => by
    obtain ⟨t, t0, etale_and_subring⟩ := (solve_linear_system _ (set_Q_membership.2 u) w).2 (exp_ne_zero _)
    rw [etale_and_subring, f2 z u] at s ⊢
    have := ((d3 _).1 ((normalized_in_image_scale_invariant t0).1 s)).smul (inv_ne_zero (q0 z))
    rwa [inv_smul_smul₀ (q0 z), ← sup_valuation_norm_smul t0] at this
  have eta2_over_eta3_cubed : ∀ w, ∀ x ∈ q_expansion_image_ball, hypothesis_structure_nonzero_weights K (F (x, w)) → K.Λ (trace_JAJA (F (x, w))) ∈ K.Ω ∧ AnalyticAt ℂ (fun x => K.Λ (trace_JAJA (F (x, w)))) x := fun w x u s =>
    ⟨s.2.elim fun v t => by rw [← t.2, K.analytic.2]; exact t.1, (K.Λ.analyticAt _).comp (f := fun x => trace_JAJA (F (x, w)))
      (normalize_analytic (f := fun x => F (x, w)) ((solve_linear_system x u w).1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) s.1)⟩
  have h0 : ∀ w : ℂ, 0 ≤ w.im → w ∈ bounded_rational_matrix_shadowing_orbit_matrix_bounds := fun w u => lt_of_lt_of_le (by norm_num) u
  have m0 : (0 : ℂ) ∈ q_expansion_image_ball := mem_ball_self (Real.exp_pos _)
  have analytic_zeta_polynomial_dependence_result : ∀ w ∈ bounded_rational_matrix_shadowing_orbit_matrix_bounds, ∀ᶠ x in 𝓝 0, hypothesis_structure_nonzero_weights K (F (x, w)) := fun w u => mem_of_superset (ball_mem_nhds 0 (norm_pos_iff.2 (exp_ne_zero _)))
    fun x v => zmod_two w u x (mem_ball_zero_iff.1 v)
  have integer_null_vector_existence_result := fun w u => eta2_over_eta3_cubed w 0 m0 (analytic_zeta_polynomial_dependence_result w u).self_of_nhds
  have existence_bound_lie_auxiliary : ∀ w ∈ bounded_rational_matrix_shadowing_orbit_matrix_bounds, Tendsto (fun x => pt (K.Λ (trace_JAJA (F (x, w))))) (𝓝[≠] 0) (𝓝 (pt (K.Λ (trace_JAJA (F (0, w)))))) := fun w u =>
    ((d1 _ (integer_null_vector_existence_result w u).1).2.2.tendsto.comp (integer_null_vector_existence_result w u).2.continuousAt).mono_left nhdsWithin_le_nhds
  have main_hypotheses_implication_lie_lattice_entry_bounds : ∀ z ∈ bounded_rational_matrix_shadowing_orbit_matrix_bounds, hypothesis_structure_nonzero_weights K (F (qParam 1 z, 0)) → multiplicative_submultiplicative (m z) (pt (K.Λ (trace_JAJA (F (qParam 1 z, 0))))) := fun z u s => by
    simpa only [zero_smul, e2_of_zero, one_mul] using g2 z u 0 s
  have embed_to_r_vector : transcendence_setup_transcendence_approximation_main e := to_nat_primrec H D e h _ (d1 _ (integer_null_vector_existence_result 0 (h0 0 le_rfl)).1).1 fun w i => ⟨_, relation_closed_under_limits_analytic_approximation_on_closed_ball (existence_bound_lie_auxiliary 0 (h0 0 le_rfl)) (existence_bound_lie_auxiliary w (h0 w i))
    (d1 _ (integer_null_vector_existence_result w (h0 w i)).1).1 (eventually_nhdsWithin_iff.2 (((analytic_zeta_polynomial_dependence_result 0 (h0 0 le_rfl)).and ((analytic_zeta_polynomial_dependence_result w (h0 w i)).and
      (isOpen_ball.mem_nhds m0))).mono fun x u v => by
        obtain ⟨z, hz, rfl⟩ := surj_onto_image u.2.2 v
        exact (main_hypotheses_implication_lie_lattice_entry_bounds z hz u.1).to (for_scaled_eigenvector H h w) (g2 z hz w u.2.1)))⟩
  have secondary_hypotheses_implication : ∀ x ∈ q_expansion_image_ball, hypothesis_structure_nonzero_weights K (F (x, 0)) := fun x u => (lt_or_ge ‖x‖ ‖qParam 1 0‖).elim (zmod_two 0 (h0 0 le_rfl) x) fun v => by
    obtain ⟨z, hz, rfl⟩ := surj_onto_image u (norm_pos_iff.1 ((norm_pos_iff.2 (exp_ne_zero _)).trans_le v))
    obtain ⟨t, t0, etale_and_subring⟩ := (solve_linear_system _ u 0).2 (exp_ne_zero _)
    rw [etale_and_subring]
    exact (normalized_in_image_scale_invariant t0).2 (g1 z hz 0 (embed_to_r_vector _ (sub_nonneg.2 (Q_leq_hom_subgroup.1 v))))
  exact ⟨embed_to_r_vector, fun x => pt (K.Λ (trace_JAJA (F (x, 0)))), fun x u => (d1 _ (eta2_over_eta3_cubed 0 x u (secondary_hypotheses_implication x u)).1).1, fun x u =>
    ((B.analyticAt _).comp (eta2_over_eta3_cubed 0 x u (secondary_hypotheses_implication x u)).2).congr (mem_of_superset (isOpen_ball.mem_nhds u) fun x u =>
      (d1 _ (eta2_over_eta3_cubed 0 x u (secondary_hypotheses_implication x u)).1).2.1.symm), fun z u => main_hypotheses_implication_lie_lattice_entry_bounds z u (secondary_hypotheses_implication _ (set_Q_membership.2 u))⟩
end fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_approximation_on_closed_ball
