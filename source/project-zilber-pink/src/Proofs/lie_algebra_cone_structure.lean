import Proofs.quadratic_form_nonvanishing
import Proofs.bordered_matrix_killing_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.H
open Matrix Complex Filter Topology automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure almost_complex_lattice_automorphic.group_action_analytic_solution.bilinear_symplectic_bounds almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form
open group_action_analytic_solution (chart_data_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (auxiliary_structure_parametric_polynomial_construction_3 assignment_family)
open N (is_good_transform is_fixed_point_condition)
open N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt analytic_at_iff_subalgebra_membership unit_product unit_conjugates_form)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.Y (inverse_branch_def inverse_branch_satisfies_equation co_exp_ad_eq_xi trace_via_single_entries hom_composition_action ex_norm_formula_analytic_inverse_branch)
open matrix_quadratic_form_bounds (ex)
open scoped N.special_point_condition
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} {g : sq_matrix D.n ℂ} {M k : ℕ}

theorem adjoin_matrix : Lie.main_structural_properties := L.lie_algebra_property_instance
theorem e_is : Lie.coefficient_integral_formula := L.lie_instance
theorem block_embed : assignment_family := matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.block_embed prod_pow_units property_N galois_span small_nats_distinct_mod_p_private
theorem has_deriv_at_smul_mul (A : sq_matrix D.n ℂ) {Y : ℝ → vec_2 D.n ℂ} {Y' : vec_2 D.n ℂ} (h : HasDerivAt Y Y' 0) : HasDerivAt (fun t => A *ᵥ Y t) (A *ᵥ Y') 0 :=
  ((LinearMap.toContinuousLinearMap A.mulVecLin).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
theorem zero_under_ad_eigenvalue {Y W : ℝ → vec_2 D.n ℂ} {Y' W' u : vec_2 D.n ℂ} (a : HasDerivAt Y Y' 0) (b : HasDerivAt W W' 0) (hy : y ∈ D.X) (z : Y 0 = unit_conjugate y)
    (r : ∀ᶠ t in 𝓝 0, ad D.L ℂ (Y t) *ᵥ W t = I • W t) (e : ad D.L ℂ (unit_conjugate y) *ᵥ u = I • u) : fixed_subfield_def D u W' = 0 := by
  have d : HasDerivAt (fun t => ad D.L ℂ (Y t) *ᵥ W t) (ad D.L ℂ (Y 0) *ᵥ W' + ad D.L ℂ Y' *ᵥ W 0) 0 := by
    simp only [ad, sum_mulVec, smul_mulVec, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 a i).fun_smul (has_deriv_at_smul_mul _ b)
  have k := congrArg (fixed_subfield_def D u) (d.unique ((b.fun_const_smul I).congr_of_eventuallyEq r))
  have height_zero_real := r.self_of_nhds
  rw [z] at height_zero_real k
  have z' : ad D.L ℂ (W 0) *ᵥ u = 0 := w_is_grade_zero (E := (D.embed_right_real y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (uniform_ball (X_subset_of_L hy)) (shift height_zero_real) e
  rw [ad_antisymmetric_simultaneous_diagonalization_lie Y'] at k
  simp only [map_add, map_neg, map_smul, bilinear_form_ad_antisymmetry, z', e, LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply] at k
  linear_combination (I / 2) * k + fixed_subfield_def D u W' * I_mul_I
theorem det_zero_from_eigenvector {N : ℕ} {x : Fin (N + 1) → ℂ} {l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ} {n : Fin N → ℂ} {μ : ℂ} (z : n ≠ 0)
    (h : ∀ i, l i n = x i * μ) : (taylor_determinant x l).det = 0 :=
  exists_mulVec_eq_zero_iff.1 ⟨Fin.cons (-μ) n, fun e => z (funext fun p => congrFun e p.succ), funext fun i => by
    rw [mulVec, dotProduct, Fin.sum_univ_succ]
    change x i * -μ + ∑ p, l i (Pi.single p 1) * n p = 0
    rw [mul_neg, ← h, neg_add_eq_zero]
    conv_lhs => rw [pi_eq_sum_univ' n, map_sum]
    exact Finset.sum_congr rfl fun p _ => (map_smul _ _ _).trans (mul_comm _ _)⟩

variable (c : chart_data_structure D)
def W_x_T_l (f : Fin (c.N + 1) → vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : ℂ :=
  (taylor_determinant (fun i => f i y) fun i => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y)).det
theorem differentiable_at_composition_phragmen_lindelof_decay {f : vec_2 D.n ℝ → ℂ} (h : D.smooth_decay_condition f) {v : Fin c.N → ℂ} (m : v ∈ c.Ω) : DifferentiableAt ℂ (fun v => f (c.pt v)) v :=
  ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_on_chart_iff c).1 h).differentiableAt (c.op.1.mem_nhds m)
section
variable {v : Fin c.N → ℂ} (h : v ∈ c.Ω) (a : is_good_transform D g) {φ : (Fin c.N → ℂ) → Fin c.N → ℂ} (d : DifferentiableAt ℂ φ v)
  (t : ∀ᶠ x in 𝓝 v, φ x ∈ c.Ω ∧ is_fixed_point_condition D g (c.pt x) (c.pt (φ x)))
include h a d t
theorem jacobian_det_times_density_eq_one : D.twisted_determinant g (c.pt v) * (LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap).det = 1 := by
  obtain ⟨m1, t0⟩ := t.self_of_nhds
  generalize hA : LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap = A
  have e2 : ∀ u w, D.embed_right_real (c.pt (φ v)) *ᵥ u = I • u →
      fixed_subfield_def D u (unit_conjugate (fderiv ℝ c.pt (φ v) (A *ᵥ w))) = fixed_subfield_def D u (g *ᵥ unit_conjugate (fderiv ℝ c.pt v w)) := fun u w e => by
    have l : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have x : HasDerivAt (fun t : ℝ => unit_conjugate (c.pt (v + t • w))) (unit_conjugate (fderiv ℝ c.pt v w)) 0 :=
      (LinearMap.toContinuousLinearMap (real_to_complex_linear_map_simultaneous_diagonalization_lie D.n)).hasFDerivAt.comp_hasDerivAt 0
        ((c.analytic.1 v h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp))
    have y : HasDerivAt (fun t : ℝ => unit_conjugate (c.pt (φ (v + t • w)))) (unit_conjugate (fderiv ℝ c.pt (φ v) (A *ᵥ w))) 0 := by
      rw [← hA, LinearMap.toMatrix'_mulVec]
      exact (LinearMap.toContinuousLinearMap (real_to_complex_linear_map_simultaneous_diagonalization_lie D.n)).hasFDerivAt.comp_hasDerivAt 0
        (((c.analytic.1 _ m1).differentiableAt.hasFDerivAt.comp v (d.hasFDerivAt.restrictScalars ℝ)).comp_hasDerivAt_of_eq 0 l (by simp))
    rw [← sub_eq_zero, ← map_sub]
    refine zero_under_ad_eigenvalue y (y.fun_sub (has_deriv_at_smul_mul g x)) t0.1 (by simp) (((show Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) by
      simpa using l.continuousAt.tendsto).eventually t).mono fun s q => ?_) e
    have := J_eigenvalue (X_subset_of_L q.2.1) (unit_conjugate (c.pt (φ (v + s • w))) - g *ᵥ unit_conjugate (c.pt (v + s • w)))
    rwa [q.2.2] at this
  have g_inverse_lipschitz : ∀ η w, D.embed_right_real D.y₀ *ᵥ η = I • η →
      fixed_subfield_def D (g *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = fixed_subfield_def D η (c.B *ᵥ w) := fun η w e => by
    have f := param_matrix c adjoin_matrix e_is h e
    have f1 := congrArg (· *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.map_submodule_by_linear (c.bij.1 v h).1 a t0).a
    simp only [← mulVec_mulVec, fixes_I_eigenvector f] at f1
    have f2 := J_eigenvalue (X_subset_of_L t0.1) (g *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η)
    rw [f1] at f2
    have p := pair_height_add c adjoin_matrix e_is m1 f2 (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := w_is_grade_zero (E := (D.embed_right_real D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) neg_I_squared
      (uniform_ball D.mem) (shift (mulvec_KB_eq_neg_I_smul c v)) (mulvec_KB_eq_neg_I_smul c w)
    have z' : ∀ x, fixed_subfield_def D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← bilinear_form_ad_antisymmetry, z, map_zero]
    rw [e2 _ _ f2, bilinear_form_matrix_repr, unit_conjugates_form a, ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((pair_height_add c adjoin_matrix e_is h f w).symm.trans p)]
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨R, hR⟩ : ∃ R, R = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * R = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := matrix_image c adjoin_matrix e_is x
    rw [hR, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : R * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hR, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * R)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.filter_add_step D.y₀ * g * D.e2 (c.B *ᵥ v) * D.filter_add_step D.y₀ + (1 - D.filter_add_step D.y₀))ᵀ * transpose_relation D.L ℂ *
      (1 + c.B * ((A - 1) * R)) = transpose_relation D.L ℂ := matrix_bilinear_form_injective fun u x => by
    have b : ∀ s w, fixed_subfield_def D (D.filter_add_step D.y₀ *ᵥ s) (c.B *ᵥ w) = fixed_subfield_def D s (c.B *ᵥ w) := fun s w => by
      rw [← bilinear_form_pm_conjugate, pm_fixes_neg_I_eigenvector (mulvec_KB_eq_neg_I_smul c w)]
    have a := g_inverse_lipschitz _ (R *ᵥ x) (J_eigenvalue D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← bilinear_form_matrix_repr, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = fixed_subfield_def D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, bilinear_form_pm_conjugate, fixes_I_eigenvector (J_eigenvalue D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, co_composition_eq_B_mul c h]
  exact mul_right_cancel₀ (M_nonsingular D.mem) (this.trans (one_mul _).symm)
theorem wronskian_det_scaling_formula {f : Fin (c.N + 1) → vec_2 D.n ℝ → ℂ} (hf : ∀ i, D.smooth_decay_condition (f i)) {H : Fin (c.N + 1) → (Fin c.N → ℂ) → ℂ}
    {l : Fin (c.N + 1) → (Fin c.N → ℂ) →L[ℂ] ℂ} (b : ∀ i, HasFDerivAt (H i) (l i) v)
    (e : ∀ i, ∀ᶠ x in 𝓝 v, f i (c.pt (φ x)) = D.twisted_determinant g (c.pt x) ^ k * H i x) :
    W_x_T_l c f (c.pt (φ v)) = D.twisted_determinant g (c.pt v) ^ ((c.N + 1) * k + 1) * (taylor_determinant (fun i => H i v) l).det := by
  have m := t.self_of_nhds.1
  have q := det_bordered_scaling (x := fun i => H i v) (x' := fun i => f i (c.pt (φ v))) (l := l)
    (l' := fun i => fderiv ℂ (fun v => f i (c.pt v)) (φ v)) (μ := fderiv ℂ (fun v => D.twisted_determinant g (c.pt v) ^ k) v)
    (M := LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap) (fun i => (e i).self_of_nhds) fun i w => by
      rw [LinearMap.toMatrix'_mulVec]
      exact congrArg (· w) ((HasFDerivAt.comp (g := fun v => f i (c.pt v)) v (differentiable_at_composition_phragmen_lindelof_decay c (hf i) m).hasFDerivAt d.hasFDerivAt).unique
        ((((differentiable_at_composition_phragmen_lindelof_decay c (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined small_nats_distinct_mod_p_private g).1 h).fun_pow k).hasFDerivAt.mul (b i)).congr_of_eventuallyEq (e i)))
  rw [W_x_T_l, (c.bij.1 _ m).2, pow_succ', mul_comm (c.N + 1), pow_mul, mul_assoc, ← q, mul_left_comm, jacobian_det_times_density_eq_one c h a d t, mul_one]
end
theorem aeval_is_ad_invariant (a : D.cone_data_approximation_admissibility) (j : Fin a.m) : ∃ φ : ℂ × (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ p : ℂ × (Fin c.N → ℂ), 0 ≤ p.1.im → p.2 ∈ c.Ω →
    AnalyticAt ℂ φ p ∧ φ p ∈ c.Ω ∧ is_fixed_point_condition D (G a (Pi.single j 1) p.1) (c.pt p.2) (c.pt (φ p)) := by
  obtain ⟨F, -, hF⟩ := left c
  have a0 : ∀ v, is_good_transform D (D.e2 (c.B *ᵥ v)) := fun v => (property_N D).1 _ (((property_N D).2.2 _ y0_in_X_adjoint_action_invariant_subspace).2.1 _ (pm_fixes_neg_I_eigenvector (mulvec_KB_eq_neg_I_smul c v)))
  refine ⟨fun p => F (D.co D.y₀ (inverse_branch_def D.y₀ (G a (Pi.single j 1) p.1 * D.e2 (c.B *ᵥ p.2)))), fun p z m => ?_⟩
  obtain ⟨y, t⟩ := option_elim_position_map (c.bij.1 _ m).1 (a := a) (single_entry_nonneg j) p.1 z
  have t' := (hom_composition_action property_N y0_in_X_adjoint_action_invariant_subspace (a0 p.2) (co_composition_eq_B_mul c m ▸ (((prod_pow_units D).1 _ y0_in_X_adjoint_action_invariant_subspace).2 _ (c.bij.1 _ m).1).2.1) (G_is_in_domain _ _ _)).1 t
  refine ⟨((LinearMap.toContinuousLinearMap F).analyticAt _).comp (co_exp_ad_eq_xi property_N galois_span y0_in_X_adjoint_action_invariant_subspace
    (G := fun p : ℂ × (Fin c.N → ℂ) => G a (Pi.single j 1) p.1 * D.e2 (c.B *ᵥ p.2)) (matrix_entrywise_polynomial_growth_bound.mul
      (fun i l => AnalyticAt.comp (g := fun ζ => G a (Pi.single j 1) ζ i l) (G_analytic_at _ _ _ i l) analyticAt_fst)
      (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (analytic_at_iff_subalgebra_membership.2 (((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt _).comp analyticAt_snd))))
    (fun q => unit_product (G_is_in_domain _ _ _) (a0 _)) t').2.2, ?_⟩
  beta_reduce
  rw [trace_via_single_entries property_N y0_in_X_adjoint_action_invariant_subspace (unit_product (G_is_in_domain _ _ _) (a0 _)) t', hF y t.1, (c.bij.2 y t.1).2.1]
  exact ⟨(c.bij.2 y t.1).1, t⟩
theorem phi_fixes_and_has_nonzero_derivative {a : D.cone_data_approximation_admissibility} {j : Fin a.m} {v : Fin c.N → ℂ} (h : v ∈ c.Ω) {φ : ℂ × (Fin c.N → ℂ) → Fin c.N → ℂ}
    (hφ : ∀ p : ℂ × (Fin c.N → ℂ), 0 ≤ p.1.im → p.2 ∈ c.Ω →
      AnalyticAt ℂ φ p ∧ φ p ∈ c.Ω ∧ is_fixed_point_condition D (G a (Pi.single j 1) p.1) (c.pt p.2) (c.pt (φ p))) :
    φ (0, v) = v ∧ ∃ n, n ≠ 0 ∧ HasDerivAt (fun ζ : ℂ => φ (ζ, v)) n 0 := by
  have hx := (c.bij.1 v h).1
  have r : ∀ u : ℝ, c.pt (φ (u, v)) = exp_quadratic_approx (u • int_to_real_matrix_map (a.N j)) *ᵥ c.pt v := fun u => by
    rw [← linear_combination_single_basis_phragmen_lindelof_decay, ← trace_via_single_entries property_N hx (G_is_in_domain _ _ _) (eigenvector_property_of_scaled_map a _ hx u), trace_via_single_entries property_N hx (G_is_in_domain _ _ _) (hφ (u, v) le_rfl h).2.2]
  have height_zero_real : φ (0, v) = v := by
    rw [← (c.bij.1 _ (hφ (0, v) le_rfl h).2.1).2, show c.pt (φ (0, v)) = _ from r 0, exp_approx_action_on_vector]
    simp [(c.bij.1 v h).2]
  have n := ((hφ (0, v) le_rfl h).1.comp (f := fun ζ : ℂ => (ζ, v)) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  generalize deriv (φ ∘ fun ζ : ℂ => (ζ, v)) 0 = n' at n
  refine ⟨height_zero_real, n', fun e => nonvanishing_commutator a hx j ?_, n⟩
  have n1 : HasDerivAt (fun u : ℝ => φ (u, v)) n' 0 := hasDerivAt_pi.2 fun l => (hasDerivAt_pi.1 n l).comp_ofReal (z := 0)
  have b := (c.analytic.1 v h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 n1 height_zero_real.symm
  rw [e, map_zero] at b
  simp only [Function.comp_def, r, exp_approx_action_on_vector, smul_lie, lie_smul] at b
  simpa using ((((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add _).fun_add (((hasDerivAt_id' (0 : ℝ)).fun_smul
    ((hasDerivAt_id' (0 : ℝ)).smul_const _)).fun_const_smul _)).unique b
omit c in
theorem det_tendsto_zero_along_path {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Θ : Fin (N + 1) → E → ℂ} {p : ℝ → E} {p₀ : E}
    (A : (Fin N → ℂ) →L[ℂ] E) (a : ∀ i, AnalyticAt ℂ (Θ i) p₀) (l : Tendsto p atTop (𝓝 p₀))
    (z : (taylor_determinant (fun i => Θ i p₀) fun i => (fderiv ℂ (Θ i) p₀).comp A).det = 0) :
    Tendsto (fun t => (taylor_determinant (fun i => Θ i (p t)) fun i => (fderiv ℂ (Θ i) (p t)).comp A).det) atTop (𝓝 0) := by
  rw [← z]
  exact (continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun s => Fin.cases
    ((a i).continuousAt.tendsto.comp l) (fun s => ((a i).fderiv.continuousAt.clm_apply
      (continuousAt_const (y := A (Pi.single s 1)))).tendsto.comp l) s)

set_option maxHeartbeats 800000 in
theorem wronskian_growth_bound (M0 : 0 < M) {f : Fin (c.N + 1) → vec_2 D.n ℝ → ℂ} (hf : ∀ i, D.symplectic_change_of_basis M k (f i)) : auxiliary_structure_parametric_polynomial_construction_3 D ((c.N + 1) * k + 1) (W_x_T_l c f) := by
  intro a x hx j y hy
  obtain ⟨η, eta_pos, O, nhds_eventually, o', -, H⟩ := block_embed D M a {x} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  choose Θ a1 a2 _ using fun i => H k (f i) (hf i)
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x hx).1, (c.bij.2 x hx).2.1⟩
  obtain ⟨φ, hφ⟩ := aeval_is_ad_invariant c a j
  obtain ⟨B, hB⟩ : ∃ B : (Fin c.N → ℂ) →L[ℂ] vec_2 D.n ℂ, ∀ x, B x = c.B *ᵥ x := ⟨LinearMap.toContinuousLinearMap c.B.mulVecLin, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ → Fin a.m → ℂ, ∀ ζ, q ζ = fun l => ex (Pi.single (M := fun _ => ℂ) j ζ l / (2 * M)) := ⟨_, fun _ => rfl⟩
  obtain ⟨q₀, h0⟩ : ∃ q₀ : Fin a.m → ℂ, ∀ l, q₀ l = if l = j then 0 else 1 := ⟨_, fun _ => rfl⟩
  have subtype_base_element : B v ∈ O := o' ⟨_, rfl, (co_composition_eq_B_mul c h).trans (hB v).symm⟩
  have h_norm_eq_2 : ∀ᶠ x in 𝓝 v, x ∈ c.Ω ∧ B x ∈ O := (c.op.1.eventually_mem h).and ((B.continuous.tendsto v).eventually (nhds_eventually.eventually_mem subtype_base_element))
  have s_iota_equals_s_e_iota : ∀ ζ : ℂ, 0 ≤ ζ.im → ∀ l, -η < (Pi.single (M := fun _ => ℂ) j ζ l).im := fun ζ z l => by
    by_cases e : l = j
    · rw [e, Pi.single_eq_same]; linarith
    · simp [e, eta_pos]
  replace a2 : ∀ i x, x ∈ c.Ω ∧ B x ∈ O → ∀ ζ y, 0 ≤ ζ.im → is_fixed_point_condition D (G a (Pi.single j 1) ζ) (c.pt x) y →
      f i y = D.twisted_determinant (G a (Pi.single j 1) ζ) (c.pt x) ^ k * Θ i (q ζ, B x) := fun i x m ζ y z t => by
    rw [G_single_coefficient] at t ⊢
    rw [← a2 i _ (c.bij.1 x m.1).1 (by rw [co_composition_eq_B_mul c m.1, ← hB]; exact m.2) _ y (s_iota_equals_s_e_iota ζ z) t, co_composition_eq_B_mul c m.1, hq, hB, mul_comm]
  have m0 : q₀ ∈ Metric.ball 0 (Real.exp (Real.pi * η / M)) := Metric.closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity))
    (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => by rw [h0]; split_ifs <;> simp))
  have lq : ∀ u : ℝ, Tendsto (fun t : ℝ => q (I * t + u)) atTop (𝓝 q₀) := fun u => tendsto_pi_nhds.2 fun l => by
    simp only [hq, h0]
    split_ifs with e
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [ex_norm_formula_analytic_inverse_branch M0, e, Pi.single_eq_same, add_im, I_mul_im, ofReal_re, ofReal_im, add_zero]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    · simp [e, ex]
  have p_adic_prime_nonzero := lq 0
  simp only [ofReal_zero, add_zero] at p_adic_prime_nonzero
  have it : ∀ t : ℝ, 0 ≤ t → 0 ≤ (I * t).im := fun t h => by simpa using h
  have fd : ∀ i, ∀ r ∈ Metric.ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)), HasFDerivAt (fun x => Θ i (r, B x))
      ((fderiv ℂ (Θ i) (r, B v)).comp ((0 : _ →L[ℂ] _).prod B)) v := fun i r m =>
    HasFDerivAt.comp (g := Θ i) v (a1 i _ ⟨m, subtype_base_element⟩).differentiableAt.hasFDerivAt ((hasFDerivAt_const r v).prodMk B.hasFDerivAt)
  have z : (taylor_determinant (fun i => Θ i (q₀, B v)) fun i => (fderiv ℂ (Θ i) (q₀, B v)).comp ((0 : _ →L[ℂ] _).prod B)).det = 0 := by
    obtain ⟨height_zero_real, n', n0, n⟩ := phi_fixes_and_has_nonzero_derivative c h hφ
    have μ := ((analyticity_of_composed_evaluation a (Pi.single j 1) 1 (c.pt v) 0).differentiableAt.fun_pow k).hasDerivAt
    have n1 := n.continuousAt.tendsto.comp (continuous_ofReal.tendsto 0)
    rw [height_zero_real] at n1
    refine det_zero_from_eigenvector n0 fun i => ((((fd i _ m0).comp_hasDerivAt_of_eq 0 n height_zero_real.symm).comp_ofReal
      (z := 0)).unique (((μ.const_mul _).comp_ofReal (z := 0)).congr_of_eventuallyEq ((n1.eventually h_norm_eq_2).mono fun u m => ?_)))
    replace m : φ (u, v) ∈ c.Ω ∧ B (φ (u, v)) ∈ O := m
    refine tendsto_nhds_unique_of_eventuallyEq ((a1 i (q₀, B (φ (u, v))) ⟨m0, m.2⟩).continuousAt.tendsto.comp
      (p_adic_prime_nonzero.prodMk_nhds tendsto_const_nhds)) (((a1 i (q₀, B v) ⟨m0, subtype_base_element⟩).continuousAt.tendsto.comp
        ((lq u).prodMk_nhds tendsto_const_nhds)).mul_const _) ((eventually_ge_atTop 0).mono fun t t0 => ?_)
    have t1 := (hφ (u, v) le_rfl h).2.2
    have t2 := (hφ (I * t, _) (it t t0) m.1).2.2
    have sum_bounded_by_next_growth := (hom_composition_action property_N hx (G_is_in_domain _ _ _) t1 (G_is_in_domain _ _ _)).1 t2
    rw [← g_additive_in_gamma] at sum_bounded_by_next_growth
    have e := (a2 i _ m _ _ (it t t0) t2).symm.trans (a2 i v ⟨h, subtype_base_element⟩ _ _ (by simpa using t0) sum_bounded_by_next_growth)
    rw [g_additive_in_gamma, j_cocycle_multiplicative hx t1, mul_pow, mul_assoc] at e
    simpa only [one_mul, mul_comm, Function.comp] using mul_left_cancel₀ (pow_ne_zero _ (jacobian_nonzero_on_domain t1.1 t2)) e
  refine (det_tendsto_zero_along_path _ (fun i => a1 i _ ⟨m0, subtype_base_element⟩) (p_adic_prime_nonzero.prodMk_nhds tendsto_const_nhds) z).congr' ((eventually_ge_atTop 0).mono fun t t0 => ?_)
  have t1 := hφ (I * t, v) (it t t0) h
  have w := wronskian_det_scaling_formula c h (G_is_in_domain a (Pi.single j 1) (I * t)) (φ := fun x => φ (I * t, x)) (k := k)
    (t1.1.comp (f := fun x => (I * t, x)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    (h_norm_eq_2.mono fun x m => (hφ (I * t, x) (it t t0) m.1).2) (fun i => (hf i).1.1) (fun i => fd i _ (hq _ ▸ matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.ex_maps_to_ball M0 (s_iota_equals_s_e_iota _ (it t t0))))
    fun i => h_norm_eq_2.mono fun x m => a2 i x m _ _ (it t t0) (hφ (I * t, x) (it t t0) m.1).2.2
  beta_reduce
  rw [← trace_via_single_entries property_N hx (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.e2_is_unit property_N a _) (hy t t0), ← G_single_coefficient, trace_via_single_entries property_N hx (G_is_in_domain _ _ _) t1.2.2, w,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (jacobian_nonzero_on_domain hx t1.2.2))]

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.H
