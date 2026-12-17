import Proofs.symplectic_bilinear_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form
open Matrix Complex Filter Topology automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure almost_complex_lattice_automorphic.group_action_analytic_solution.analytic_matrix_valued_functions almost_complex_lattice_automorphic.group_action_analytic_solution.bilinear_symplectic_bounds

section
variable {N : ℕ}
def fromBlocks_2 (a : ℂ) (r : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of (Fin.cons (Fin.cons a r) fun p => Fin.cons 0 (M p))
lemma det_border_extension (a : ℂ) (r : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : (fromBlocks_2 a r M).det = a * M.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun p _ => by
    rw [show fromBlocks_2 a r M p.succ 0 = 0 from rfl, mul_zero, zero_mul], add_zero]
  exact congrArg (· * M.det) (one_mul a)
def taylor_determinant (x : Fin (N + 1) → ℂ) (l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of fun i => Fin.cons (x i) fun p => l i (Pi.single p 1)
lemma bordered_matrix_mul_extension (x : Fin (N + 1) → ℂ) (l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ) (a : ℂ) (r : Fin N → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    taylor_determinant x l * fromBlocks_2 a r M = of fun i => Fin.cons (x i * a) fun q => x i * r q + l i (M *ᵥ Pi.single q 1) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ((congrArg _ (Finset.sum_eq_zero fun p _ => mul_zero _)).trans (add_zero _))
    (fun q => congrArg (x i * r q + ·) ?_) j
  rw [pi_eq_sum_univ' (M *ᵥ Pi.single q 1), map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, mulVec_single_one]
  exact mul_comm _ _
lemma det_bordered_scaling {x x' : Fin (N + 1) → ℂ} {l l' : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ} {s : ℂ} {μ : (Fin N → ℂ) → ℂ}
    {M : Matrix (Fin N) (Fin N) ℂ} (a : ∀ i, x' i = s * x i) (b : ∀ i w, l' i (M *ᵥ w) = s * l i w + x i * μ w) :
    (taylor_determinant x' l').det * M.det = s ^ (N + 1) * (taylor_determinant x l).det := by
  have : taylor_determinant x' l' * fromBlocks_2 1 0 M = taylor_determinant x l * fromBlocks_2 s (fun q => μ (Pi.single q 1)) (s • 1) := by
    rw [bordered_matrix_mul_extension, bordered_matrix_mul_extension]
    refine congrArg of (funext fun i => congrArg₂ _ (by rw [a, mul_one, mul_comm]) (funext fun q => ?_))
    rw [b, smul_mulVec, one_mulVec, map_smul, Pi.zero_apply, mul_zero, zero_add, add_comm, smul_eq_mul]
  have := congrArg det this
  rw [det_mul, det_mul, det_border_extension, det_border_extension, one_mul, det_smul, det_one, mul_one, Fintype.card_fin] at this
  rw [this]; ring
end

variable {D : data_bundle_almost_complex_lattice_automorphic}
variable (D) in
def fixed_subfield_def : vec_2 D.n ℂ →ₗ[ℂ] vec_2 D.n ℂ →ₗ[ℂ] ℂ := toBilin' (transpose_relation D.L ℂ)
lemma bilinear_form_matrix_repr (S T : sq_matrix D.n ℂ) (x y : vec_2 D.n ℂ) : fixed_subfield_def D (S *ᵥ x) (T *ᵥ y) = x ⬝ᵥ (Sᵀ * transpose_relation D.L ℂ * T) *ᵥ y := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  exact toBilin'_apply' _ _ _
lemma bilinear_form_ad_antisymmetry (a x y : vec_2 D.n ℂ) : fixed_subfield_def D x (ad D.L ℂ a *ᵥ y) = -fixed_subfield_def D (ad D.L ℂ a *ᵥ x) y := by
  have e := bilinear_form_matrix_repr 1 (ad D.L ℂ a) x y
  have e' := bilinear_form_matrix_repr (ad D.L ℂ a) 1 x y
  rw [one_mulVec] at e e'
  rw [e, e', transpose_one, one_mul, mul_one, eq_neg_of_add_eq_zero_left (ad_antisymmetry_simultaneous_diagonalization_lie a), neg_mulVec, dotProduct_neg, neg_neg]
lemma bilinear_form_pm_conjugate (y : vec_2 D.n ℝ) (x x' : vec_2 D.n ℂ) : fixed_subfield_def D x (D.pm y *ᵥ x') = fixed_subfield_def D (D.filter_add_step y *ᵥ x) x' := by
  simp only [pm_commutes_with_group_action, decomposition_anticommutation_and_eigenvalue_decomposition, data_bundle_almost_complex_lattice_automorphic.embed_right_real, map_smul, map_sub, map_add, map_neg, bilinear_form_ad_antisymmetry, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.neg_apply, smul_eq_mul]
  ring
lemma real_to_complex_commute (γ : gl_int D.n) (y : vec_2 D.n ℝ) : unit_conjugate (gl_int_to_matrix_R ℝ γ *ᵥ y) = gl_int_to_matrix_R ℂ γ *ᵥ unit_conjugate y := funext fun i => by
  simp [unit_conjugate, mulVec, dotProduct]
lemma membership_preserved_on_X {f f' : vec_2 D.n ℝ → ℂ} (h : f ∈ D.tempered_analytic_functions) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.tempered_analytic_functions :=
  let ⟨⟨φ, a, b⟩, C, k, d⟩ := h
  ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ d y hy⟩

variable (c : chart_data_structure D) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula)
lemma mulvec_KB_eq_neg_I_smul (w : Fin c.N → ℂ) : D.embed_right_real D.y₀ *ᵥ c.B *ᵥ w = -I • c.B *ᵥ w := by
  rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact J_pm_eigenvalue D.mem _
include hc ce

lemma matrix_image (x : vec_2 D.n ℂ) : ∃ w, c.B *ᵥ w = D.pm D.y₀ *ᵥ x := by
  have e := J_pm_eigenvalue D.mem x
  generalize D.pm D.y₀ *ᵥ x = ξ at *
  obtain ⟨t, t0, h⟩ := ((show Tendsto (fun t : ℝ => t • re_part_linear_map _ ξ) (𝓝 0) (𝓝 0) from
    Continuous.tendsto' (by fun_prop) _ _ (zero_smul _ _)).eventually (lie_orbit_locally_closed D.mem (zero_in_lie_orbit D.mem))).exists_gt
  have h := h (Submodule.smul_mem _ _ (pp_from_eigenvalue e).1)
  have := (c.bij.2 _ ((hc _ D.L D.y₀ D.mem).1.mapsTo h)).2.2.trans ((ce D _ y0_in_X_adjoint_action_invariant_subspace).2.2 _ h).1
  rw [← map_smul, (pp_from_eigenvalue (L := D.L) (J := D.y₀) (ξ := t • ξ) (by
    rw [mulVec_smul, show ad D.L ℂ (unit_conjugate D.y₀) *ᵥ ξ = _ from e, smul_comm])).2] at this
  exact ⟨t⁻¹ • _, by rw [mulVec_smul, this, inv_smul_smul₀ t0.ne']⟩

variable {v : Fin c.N → ℂ} (h : v ∈ c.Ω)
include h
lemma pair_height_add {u : vec_2 D.n ℂ} (e : D.embed_right_real (c.pt v) *ᵥ u = I • u) (w : Fin c.N → ℂ) :
    fixed_subfield_def D u (unit_conjugate (fderiv ℝ c.pt v w)) = I * fixed_subfield_def D u (c.B *ᵥ w) := by
  have k := congrArg (fixed_subfield_def D u) (tau_difference_formula hc ce c.B (c.analytic.1 v h).differentiableAt
    ((c.op.1.eventually_mem h).mono fun x hx => ⟨(c.bij.1 x hx).1, co_composition_eq_B_mul c hx⟩) rfl w)
  have r := (rel hc ce y0_in_X_adjoint_action_invariant_subspace (c.bij.1 v h).1).2
  rw [co_composition_eq_B_mul c h] at r
  have z : ad D.L ℂ _ *ᵥ u = 0 := w_is_grade_zero (E := (D.embed_right_real (c.pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I
    (uniform_ball (X_subset_of_L (c.bij.1 v h).1)) (shift r) e
  have e : ad D.L ℂ (unit_conjugate (c.pt v)) *ᵥ u = I • u := e
  rw [ad_eq_linear_map, map_sub, sub_mulVec, ← ad_eq_linear_map, ← ad_eq_linear_map, e, sub_eq_zero] at z
  rw [ad_antisymmetric_simultaneous_diagonalization_lie (c.B *ᵥ w)] at k
  simp only [map_add, map_sub, map_neg, map_smul, bilinear_form_ad_antisymmetry, ← z, e, LinearMap.smul_apply, smul_eq_mul] at k
  linear_combination (I / 2) * k + (fixed_subfield_def D u (unit_conjugate (fderiv ℝ c.pt v w)) - I * fixed_subfield_def D u (c.B *ᵥ w)) * I_mul_I

lemma param_matrix {η : vec_2 D.n ℂ} (e : D.embed_right_real D.y₀ *ᵥ η = I • η) :
    D.embed_right_real (c.pt v) *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η = I • D.e2 (c.B *ᵥ v) *ᵥ η := by
  have r := (rel hc ce y0_in_X_adjoint_action_invariant_subspace (c.bij.1 v h).1).2
  rw [co_composition_eq_B_mul c h] at r
  have s := shift (mulvec_KB_eq_neg_I_smul c v)
  have z : ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ η = 0 :=
    W_cubed_zero (E := (D.embed_right_real D.y₀).mulVecLin) (W := (ad D.L ℂ (c.B *ᵥ v)).mulVecLin) neg_I_squared (uniform_ball D.mem) s η
  have e : ad D.L ℂ (unit_conjugate D.y₀) *ᵥ η = I • η := e
  refine matrix_right_inverse (E := (D.embed_right_real (c.pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (uniform_ball (X_subset_of_L (c.bij.1 v h).1))
    (shift r) ?_
  rw [mulVecLin_apply, mulVecLin_apply, ad_eq_linear_map (_ - _), map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec]
  refine congrArg (HSub.hSub (D.embed_right_real (c.pt v) *ᵥ _)) ?_
  simp only [← ad_eq_linear_map, data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add, mulVec_smul, s, e, z]
  module

theorem twisted_discriminant {γ : gl_int D.n} (g : preserves_structure D.L D.y₀ γ) : D.twisted_determinant (gl_int_to_matrix_R ℂ γ) (c.pt v) *
    (LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (multiplicative_action_instance γ (c.pt v))) v).toLinearMap).det = 1 := by
  obtain ⟨m1, double_poly_map, -⟩ := c.bij.2 _ (group_action_preserves_subset g (c.bij.1 v h).1)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (multiplicative_action_instance γ (c.pt v))) v
    (c.analytic.1 _ m1).differentiableAt.hasFDerivAt
    ((c.jet_implies γ g v h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
      (((LinearMap.toContinuousLinearMap (gl_int_to_matrix_R ℝ γ).mulVecLin).hasFDerivAt.comp v
        (c.analytic.1 v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          ((c.op.1.eventually_mem h).mono fun x hx => (c.bij.2 _ (group_action_preserves_subset g (c.bij.1 x hx).1)).2.1))
  generalize hA : LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (multiplicative_action_instance γ (c.pt v))) v).toLinearMap = A
  have e2 : ∀ w, fderiv ℝ c.pt (c.cd (multiplicative_action_instance γ (c.pt v))) (A *ᵥ w) = gl_int_to_matrix_R ℝ γ *ᵥ fderiv ℝ c.pt v w := fun w => by
    rw [← hA, LinearMap.toMatrix'_mulVec]; exact congrArg (· w) e1
  have g_inverse_lipschitz : ∀ η w, D.embed_right_real D.y₀ *ᵥ η = I • η →
      fixed_subfield_def D (gl_int_to_matrix_R ℂ γ *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = fixed_subfield_def D η (c.B *ᵥ w) := fun η w e => by
    have f := param_matrix c hc ce h e
    have p := pair_height_add c hc ce m1 (u := gl_int_to_matrix_R ℂ γ *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (by
      rw [double_poly_map, data_bundle_almost_complex_lattice_automorphic.embed_right_real, multiplicative_action_instance, real_to_complex_commute, mulVec_mulVec, ← ad_int_equivariance g, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ f) (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := w_is_grade_zero (E := (D.embed_right_real D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) neg_I_squared
      (uniform_ball D.mem) (shift (mulvec_KB_eq_neg_I_smul c v)) (mulvec_KB_eq_neg_I_smul c w)
    have z' : ∀ x, fixed_subfield_def D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← bilinear_form_ad_antisymmetry, z, map_zero]
    rw [e2, real_to_complex_commute, bilinear_form_matrix_repr, M_invariant_under_int_symplectic g, ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((pair_height_add c hc ce h f w).symm.trans p)]
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * G = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := matrix_image c hc ce x
    rw [hG, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : G * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hG, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.filter_add_step D.y₀ * gl_int_to_matrix_R ℂ γ * D.e2 (c.B *ᵥ v) * D.filter_add_step D.y₀ + (1 - D.filter_add_step D.y₀))ᵀ * transpose_relation D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = transpose_relation D.L ℂ := matrix_bilinear_form_injective fun u x => by
    have b : ∀ s w, fixed_subfield_def D (D.filter_add_step D.y₀ *ᵥ s) (c.B *ᵥ w) = fixed_subfield_def D s (c.B *ᵥ w) := fun s w => by
      rw [← bilinear_form_pm_conjugate, pm_fixes_neg_I_eigenvector (mulvec_KB_eq_neg_I_smul c w)]
    have a := g_inverse_lipschitz _ (G *ᵥ x) (J_eigenvalue D.mem u)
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

omit h c in
theorem growth_rate_existence (product_height : m_property) : jacobian_determinant_bound_group_action_analytic_solution := fun D c M k f hf => by
  obtain ⟨𝓗, h1, h2, -, h3⟩ := product_height D c
  have m : ∀ i, (fun v => f i (c.pt v)) ∈ 𝓗 := fun i =>
    (h1 _).2 (membership_preserved_on_X (hf i).1 fun y hy => congrArg (f i) (c.bij.2 y hy).2.1)
  have analytic : ∀ i, AnalyticOnNhd ℂ (fun v => f i (c.pt v)) c.Ω := fun i => (h3 _).1 (hf i).1.1
  refine ⟨?_, fun γ hγ y hy => ?_⟩
  · let W : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) 𝓗 :=
      of fun i => Fin.cons ⟨_, m i⟩ fun p => ⟨_, h2 _ (m i) (Pi.single p 1)⟩
    refine membership_preserved_on_X ((h1 _).1 W.det.2) fun y hy => Eq.trans (congrArg det (Matrix.ext fun i j => ?_))
      (RingHom.map_det ((Pi.evalRingHom _ (c.cd y)).comp 𝓗.val.toRingHom) W).symm
    exact Fin.cases (congrArg (f i) (c.bij.2 y hy).2.1.symm) (fun _ => rfl) j
  have g := membership_implies_condition hγ
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  have transition_matrix_e7_padic_matrix_and_dense_action : AnalyticAt ℂ (fun v => D.twisted_determinant (gl_int_to_matrix_R ℂ γ) (c.pt v) ^ k) v := by
    have a : matrix_entry_analytic_analytic_matrix_valued_functions ℂ (fun v => ad D.L ℂ (c.B *ᵥ v)) v := .ad D.L (linear_combination_of_evaluations c.B.mulVecLin v)
    refine ((((((matrix_entry_analytic_analytic_matrix_valued_functions.const (D.filter_add_step D.y₀ * gl_int_to_matrix_R ℂ γ)).mul (((matrix_entry_analytic_analytic_matrix_valued_functions.const 1).add a).add (a.e_is_idempotent.smul (2 : ℂ)⁻¹))).mul
      (.const (D.filter_add_step D.y₀))).add (.const (1 - D.filter_add_step D.y₀))).det.congr
        ((c.op.1.eventually_mem h).mono fun x hx => ?_)).pow k :)
    beta_reduce
    rw [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, co_composition_eq_B_mul c hx, data_bundle_almost_complex_lattice_automorphic.e2]
  have e := det_bordered_scaling (x := fun i => f i (c.pt v)) (x' := fun i => f i (multiplicative_action_instance γ (c.pt v)))
    (l := fun i => fderiv ℂ (fun v => f i (c.pt v)) v)
    (l' := fun i => fderiv ℂ (fun v => f i (c.pt v)) (c.cd (multiplicative_action_instance γ (c.pt v))))
    (μ := fderiv ℂ (fun v => D.twisted_determinant (gl_int_to_matrix_R ℂ γ) (c.pt v) ^ k) v)
    (M := LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (multiplicative_action_instance γ (c.pt v))) v).toLinearMap)
    (fun i => (hf i).2 γ hγ _ hy) fun i w => by
      rw [LinearMap.toMatrix'_mulVec]
      exact congrArg (· w) ((HasFDerivAt.comp (g := fun v => f i (c.pt v)) (f := fun v => c.cd (multiplicative_action_instance γ (c.pt v))) v
        (analytic i _ (c.bij.2 _ (group_action_preserves_subset g hy)).1).differentiableAt.hasFDerivAt
        (c.jet_implies γ g v h).differentiableAt.hasFDerivAt).unique
          ((transition_matrix_e7_padic_matrix_and_dense_action.differentiableAt.hasFDerivAt.mul (analytic i v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
            ((c.op.1.eventually_mem h).mono fun x hx => (congrArg (f i) (c.bij.2 _ (group_action_preserves_subset g (c.bij.1 x hx).1)).2.1).trans
              ((hf i).2 γ hγ _ (c.bij.1 x hx).1))))
  have j := twisted_discriminant c hc ce h g
  beta_reduce
  rw [(c.bij.1 v h).2, pow_succ', mul_comm (c.N + 1), pow_mul, mul_assoc]
  exact ((congrArg _ e.symm).trans ((mul_left_comm _ _ _).trans ((congrArg _ j).trans (mul_one _)))).symm

end almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form
