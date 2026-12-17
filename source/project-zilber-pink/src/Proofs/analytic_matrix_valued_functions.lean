import Proofs.analytic_chart_polynomial_data
import Proofs.operator_eigen_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution.analytic_matrix_valued_functions
open Matrix Complex Filter Topology automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure theta_series_lie_algebra.good_uniformization_hypotheses

section
variable {𝕜 E A : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedField A]
  [NormedAlgebra 𝕜 A] {x : E}
  {κ : Type} [Fintype κ] [DecidableEq κ] {F G : E → Matrix κ κ A}
variable (𝕜) in
def matrix_entry_analytic_analytic_matrix_valued_functions (F : E → Matrix κ κ A) (x : E) : Prop := ∀ i j, AnalyticAt 𝕜 (fun w => F w i j) x
section
omit [DecidableEq κ]
lemma matrix_entry_analytic_analytic_matrix_valued_functions.mul (a : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 F x) (b : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 G x) : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 (fun w => F w * G w) x := fun i j =>
  Finset.analyticAt_fun_sum _ fun k _ => (a i k).mul (b k j)
lemma matrix_entry_analytic_analytic_matrix_valued_functions.map_submodule_by_linear (a : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 F x) {v : E → κ → A} (b : AnalyticAt 𝕜 v x) : AnalyticAt 𝕜 (fun w => F w *ᵥ v w) x :=
  AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun k _ =>
    (a i k).mul ((analyticAt_pi_iff (f := fun k w => v w k)).1 b k)
omit [Fintype κ]
lemma matrix_entry_analytic_analytic_matrix_valued_functions.const (M : Matrix κ κ A) : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 (fun _ : E => M) x := fun _ _ => analyticAt_const
lemma matrix_entry_analytic_analytic_matrix_valued_functions.add (a : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 F x) (b : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 G x) : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 (fun w => F w + G w) x := fun i j => (a i j).add (b i j)
lemma matrix_entry_analytic_analytic_matrix_valued_functions.sub_2 (a : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 F x) (b : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 G x) : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 (fun w => F w - G w) x := fun i j => (a i j).sub (b i j)
lemma matrix_entry_analytic_analytic_matrix_valued_functions.neg_2 (a : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 F x) : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 (fun w => -F w) x := fun i j => (a i j).neg
lemma matrix_entry_analytic_analytic_matrix_valued_functions.smul (a : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 F x) (s : A) : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 (fun w => s • F w) x := fun i j => analyticAt_const.mul (a i j)
end
lemma matrix_entry_analytic_analytic_matrix_valued_functions.e_is_idempotent (a : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 F x) : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 (fun w => F w ^ 2) x := by simp only [pow_two]; exact a.mul a
lemma matrix_entry_analytic_analytic_matrix_valued_functions.det (a : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 F x) : AnalyticAt 𝕜 (fun w => (F w).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => a _ _)
lemma matrix_entry_analytic_analytic_matrix_valued_functions.action_preserves_membership (a : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 F x) (d : (F x).det ≠ 0) : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 (fun w => (F w)⁻¹) x := fun i j => by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', adjugate_apply]
  refine (a.det.inv d).mul (matrix_entry_analytic_analytic_matrix_valued_functions.det (F := fun w => (F w).updateRow j (Pi.single i 1)) fun p q => ?_)
  rcases eq_or_ne p j with rfl | e
  · simp only [updateRow_self]; exact analyticAt_const
  · simp only [updateRow_ne e]; exact a p q
lemma matrix_entry_analytic_analytic_matrix_valued_functions.ad {n : ℕ} (L : structure_alt_jac n) {v : E → Fin n → A} (b : AnalyticAt 𝕜 v x) : matrix_entry_analytic_analytic_matrix_valued_functions 𝕜 (fun w => ad L A (v w)) x := fun i j => by
  simp only [almost_complex_lattice_automorphic.ad, Matrix.sum_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => ((analyticAt_pi_iff (f := fun k w => v w k)).1 b k).mul analyticAt_const
end

lemma linear_combination_of_evaluations {𝕜 E F : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →ₗ[𝕜] F) (x : E) : AnalyticAt 𝕜 f x :=
  (LinearMap.toContinuousLinearMap f).analyticAt x

lemma auxiliary_analytic_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {φ : E → F} {v : E}
    (d : DifferentiableAt ℝ φ v) (h : ∀ w, fderiv ℝ φ v (I • w) = I • fderiv ℝ φ v w) : DifferentiableAt ℂ φ v := by
  have k : ∀ (s : ℂ) w, fderiv ℝ φ v (s • w) = s • fderiv ℝ φ v w := fun s w => by
    rw [← re_add_im s]
    simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul, h]
  exact (differentiableAt_iff_restrictScalars ℝ d).2 ⟨{ fderiv ℝ φ v with map_smul' := k }, rfl⟩

lemma zero_in_lie_orbit {n : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) : 0 ∈ Lie.ramsey_countable_set_all L J :=
  ⟨zero_mem _, by rw [ad_eq_linear_map, map_zero, zero_pow two_ne_zero, sub_zero, mul_one]; exact left_kernel_of_one_minus_eps.2⟩

lemma lie_orbit_locally_closed {n : ℕ} {L : structure_alt_jac n} {J b₀ : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (h : b₀ ∈ Lie.ramsey_countable_set_all L J) :
    ∀ᶠ b in 𝓝 b₀, b ∈ Lie.pp L J → b ∈ Lie.ramsey_countable_set_all L J := by
  have cS : Continuous fun b => Lie.neg_j_times_tau L J * (1 - ad L ℝ b ^ 2) := continuous_matrix fun i j =>
    continuous_iff_continuousAt.2 fun v =>
      ((matrix_entry_analytic_analytic_matrix_valued_functions.const _).mul ((matrix_entry_analytic_analytic_matrix_valued_functions.const 1).sub_2 (matrix_entry_analytic_analytic_matrix_valued_functions.ad (𝕜 := ℝ) L analyticAt_id).e_is_idempotent) i j).continuousAt
  refine (automorphic_forms_lie_algebra.commutator_triple_identities.span_membership_set (X := vec_2 n ℝ) (V := vec_2 n ℝ) (E := {q | q.2 ⬝ᵥ (Lie.neg_j_times_tau L J * (1 - ad L ℝ q.1 ^ 2)) *ᵥ q.2 ≤ 0})
    (isClosed_le (continuous_snd.dotProduct ((cS.comp continuous_fst).matrix_mulVec continuous_snd)) continuous_const)
    (fun x v s h => ?_) (x₀ := b₀) fun u k => by_contra fun u0 => (h.2.dotProduct_mulVec_pos u0).not_ge k).mono
      fun x hx m => ⟨m, .of_dotProduct_mulVec_pos ?_ fun u u0 => not_le.1 fun k => u0 (hx u k)⟩
  · change (s • v) ⬝ᵥ _ *ᵥ (s • v) ≤ 0
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h
  · change (Lie.neg_j_times_tau L J * (1 - ad L ℝ x ^ 2))ᵀ = _
    rw [transpose_mul, show (Lie.neg_j_times_tau L J)ᵀ = Lie.neg_j_times_tau L J from left_kernel_of_one_minus_eps.2.1, transpose_sub, transpose_one, pow_two,
      transpose_mul, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, sym left_kernel_of_one_minus_eps m, ← mul_assoc, sym left_kernel_of_one_minus_eps m, mul_assoc]

variable {D : data_bundle_almost_complex_lattice_automorphic} (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula)
include hc ce

theorem analytic_at_coe_map {y₁ y : vec_2 D.n ℝ} (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : AnalyticAt ℝ (D.co y₁) y := by
  have a : matrix_entry_analytic_analytic_matrix_valued_functions ℝ D.embed_right_real y := .ad D.L (linear_combination_of_evaluations (real_to_complex_linear_map_simultaneous_diagonalization_lie D.n) y)
  have p : matrix_entry_analytic_analytic_matrix_valued_functions ℝ D.pm y := ((a.smul I).sub_2 a.e_is_idempotent).smul _
  exact ((((p.mul (.const _)).add (((matrix_entry_analytic_analytic_matrix_valued_functions.const 1).sub_2 p).mul (.const _))).action_preserves_membership (det_nonzero_one_point hc ce h₁ h)).map_submodule_by_linear
    (p.map_submodule_by_linear analyticAt_const)).const_smul (c := I)

theorem tau_difference_formula {N : ℕ} (B : Matrix (Fin D.n) (Fin N) ℂ) {pt : (Fin N → ℂ) → vec_2 D.n ℝ} {v : Fin N → ℂ}
    (d : DifferentiableAt ℝ pt v) (h : ∀ᶠ x in 𝓝 v, pt x ∈ D.X ∧ D.co D.y₀ (pt x) = B *ᵥ x) {z : vec_2 D.n ℂ}
    (hz : z = unit_conjugate D.y₀ + I • B *ᵥ v) (w : Fin N → ℂ) :
    ad D.L ℂ z *ᵥ unit_conjugate (fderiv ℝ pt v w) + I • ad D.L ℂ (B *ᵥ w) *ᵥ unit_conjugate (pt v) =
      I • (unit_conjugate (fderiv ℝ pt v w) - I • B *ᵥ w) := by
  have mv : ∀ (M : sq_matrix D.n ℂ) {y : ℝ → vec_2 D.n ℂ} {y'}, HasDerivAt y y' 0 → HasDerivAt (fun t => M *ᵥ y t) (M *ᵥ y') 0 :=
    fun M _ _ h => ((LinearMap.toContinuousLinearMap M.mulVecLin).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have l : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have y : HasDerivAt (fun t : ℝ => unit_conjugate (pt (v + t • w))) (unit_conjugate (fderiv ℝ pt v w)) 0 :=
    (LinearMap.toContinuousLinearMap (real_to_complex_linear_map_simultaneous_diagonalization_lie D.n)).hasFDerivAt.comp_hasDerivAt 0
      (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp))
  have a := (mv (ad D.L ℂ z) y).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_smul ((mv (ad D.L ℂ (B *ᵥ w)) y).fun_const_smul I))
  have b := (y.fun_sub (((hasDerivAt_id' (0 : ℝ)).smul_const (I • B *ᵥ w)).const_add z)).fun_const_smul I
  have := a.unique (b.congr_of_eventuallyEq ?_)
  · simpa only [zero_smul, zero_add, add_zero, one_smul] using this
  filter_upwards [(show Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) by simpa using l.continuousAt.tendsto).eventually h]
    with t ⟨h1, h2⟩
  have r := (rel hc ce y0_in_X_adjoint_action_invariant_subspace h1).2
  have s : D.embed_right_real (pt (v + t • w)) *ᵥ unit_conjugate (pt (v + t • w)) = 0 := by
    have := ad_antisymmetric_simultaneous_diagonalization_lie (L := D.L) (unit_conjugate (pt (v + t • w))) (unit_conjugate (pt (v + t • w)))
    change ad D.L ℂ _ *ᵥ _ = 0
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this
  rw [h2, mulVec_add, mulVec_smul, smul_add, ← add_assoc, ← hz, smul_comm I t] at r
  rw [← r, mulVec_sub, s, zero_sub, mulVec_add, mulVec_smul, mulVec_smul, ad_antisymmetric_simultaneous_diagonalization_lie z, ad_antisymmetric_simultaneous_diagonalization_lie (B *ᵥ w), neg_add, smul_neg,
    smul_neg]
  rfl

theorem construct_H_from_e {N : ℕ} (B : Matrix (Fin D.n) (Fin N) ℂ) {pt : (Fin N → ℂ) → vec_2 D.n ℝ} {v : Fin N → ℂ}
    (d : DifferentiableAt ℝ pt v) (h : ∀ᶠ x in 𝓝 v, pt x ∈ D.X ∧ D.co D.y₀ (pt x) = B *ᵥ x) (w : Fin N → ℂ) :
    fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w) := by
  obtain ⟨z, hz⟩ : ∃ z, z = unit_conjugate D.y₀ + I • B *ᵥ v := ⟨_, rfl⟩
  have k := tau_difference_formula hc ce B d h hz
  obtain ⟨h1, h2⟩ := h.self_of_nhds
  have r := (rel hc ce y0_in_X_adjoint_action_invariant_subspace h1).2
  rw [h2, ← hz] at r
  have a := k w
  have b := k (I • w)
  rw [mulVec_smul, ad_eq_linear_map (I • _), map_smul (ad_linear_map_simultaneous_diagonalization_lie D.L ℂ), smul_mulVec, ← ad_eq_linear_map] at b
  have e := (pp_from_eigenvalue (L := D.L) (J := -pt v) (ξ := unit_conjugate (fderiv ℝ pt v w) + I • unit_conjugate (fderiv ℝ pt v (I • w))) (by
    rw [embed_real_eq_complex_map (-_), map_neg, ad_eq_linear_map, map_neg, neg_mulVec, neg_smul, neg_inj]
    refine matrix_right_inverse (E := (D.embed_right_real (pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (uniform_ball (X_subset_of_L h1)) (shift r) ?_
    rw [mulVecLin_apply, mulVecLin_apply, ad_eq_linear_map (_ - z), map_sub, sub_mulVec, ← ad_eq_linear_map z, mulVec_add (ad D.L ℂ z),
      mulVec_smul (ad D.L ℂ z)]
    refine congrArg (HSub.hSub (D.embed_right_real (pt v) *ᵥ _)) ?_
    linear_combination (norm := module) -a - I • b +
      I_mul_I • (I • ad D.L ℂ (B *ᵥ w) *ᵥ unit_conjugate (pt v) + (I * I) • B *ᵥ w))).2
  have := congrArg (image_sublattice D.n) e
  rw [re_part_of_embedded, Lie.evaluated_family_in_kernel, im_part_of_embedded, im_part_of_embedded, Lie.commutator_x, ad_eq_linear_map, map_neg, neg_mulVec] at this
  exact this.symm

theorem ex (differentiable_implies_analytic_opaque : differentiable_implies_analytic_good_uniformization_hypotheses) (D : data_bundle_almost_complex_lattice_automorphic) : Nonempty (chart_data_structure D) := by
  obtain ⟨bij, matrix_map_subtype, extract_witness_from_existential_bounded_field_degree_framework, -⟩ := hc _ D.L D.y₀ D.mem
  let V := LinearMap.range (D.pm D.y₀).mulVecLin
  let b := Module.finBasis ℂ V
  let T := V.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have inj : Function.Injective T := Subtype.val_injective.comp b.equivFun.symm.injective
  obtain ⟨F, hF⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have transcendence_degree : ∀ v, F (T v) = v := LinearMap.congr_fun hF
  have class_zero_characterization : ∀ v, D.embed_right_real D.y₀ *ᵥ T v = -I • T v := fun v => by
    obtain ⟨x, e⟩ := (b.equivFun.symm v).2
    rw [show T v = D.pm D.y₀ *ᵥ x from e.symm]
    exact J_pm_eigenvalue D.mem x
  have field_trace : ∀ ξ, D.embed_right_real D.y₀ *ᵥ ξ = -I • ξ → T (F ξ) = ξ := fun ξ e => by
    have : T (b.equivFun ⟨ξ, ξ, pm_fixes_neg_I_eigenvector e⟩) = ξ := by simp [T]
    rw [← this, transcendence_degree]
  have h_pow_le_mul := LinearMap.toMatrix'_mulVec T
  let R := re_part_linear_map D.n ∘ₗ T.restrictScalars ℝ
  let pt := fun v => Lie.epsilon_lift D.L D.y₀ (R v)
  let cd := fun y => F (D.co D.y₀ y)
  have p1 : ∀ v ∈ R ⁻¹' Lie.ramsey_countable_set_all D.L D.y₀, pt v ∈ D.X ∧ D.co D.y₀ (pt v) = T v := fun v h =>
    ⟨bij.mapsTo h, ((ce D _ y0_in_X_adjoint_action_invariant_subspace).2.2 _ h).1.trans (pp_from_eigenvalue (class_zero_characterization v)).2⟩
  have p2 : ∀ y ∈ D.X, cd y ∈ R ⁻¹' Lie.ramsey_countable_set_all D.L D.y₀ ∧ pt (cd y) = y := fun y h => by
    obtain ⟨a, ha, e1, e2⟩ := theta_proportionality hc ce y0_in_X_adjoint_action_invariant_subspace h
    have : R (cd y) = a := by
      change re_part_linear_map _ (T (F _)) = a
      rw [field_trace _ (rel hc ce y0_in_X_adjoint_action_invariant_subspace h).1, e2, Lie.evaluated_family_in_kernel, re_part_of_embedded]
    exact ⟨show R (cd y) ∈ _ from this ▸ ha, (congrArg _ this).trans e1.symm⟩
  have two_pow_le_ack_three : ∀ v ∈ R ⁻¹' Lie.ramsey_countable_set_all D.L D.y₀, cd (pt v) = v := fun v h => (congrArg F (p1 v h).2).trans (transcendence_degree v)
  have complexity_ratio : ∀ v, matrix_entry_analytic_analytic_matrix_valued_functions ℝ (fun v => ad D.L ℝ (R v)) v := fun v => .ad D.L (linear_combination_of_evaluations R v)
  have op : IsOpen (R ⁻¹' Lie.ramsey_countable_set_all D.L D.y₀) := isOpen_iff_mem_nhds.2 fun v h =>
    ((linear_combination_of_evaluations R v).continuousAt.eventually (lie_orbit_locally_closed D.mem h)).mono fun x hx => hx (pp_from_eigenvalue (class_zero_characterization x)).1
  have a1 : AnalyticOnNhd ℝ pt (R ⁻¹' Lie.ramsey_countable_set_all D.L D.y₀) := fun v h =>
    ((((matrix_entry_analytic_analytic_matrix_valued_functions.const 1).sub_2 (complexity_ratio v)).action_preserves_membership (lift_mul_invariance h)).mul ((matrix_entry_analytic_analytic_matrix_valued_functions.const 1).add (complexity_ratio v))).map_submodule_by_linear analyticAt_const
  have a2 : ∀ y ∈ D.X, AnalyticAt ℝ cd y := fun y h => (linear_combination_of_evaluations (F.restrictScalars ℝ) _).comp (analytic_at_coe_map hc ce y0_in_X_adjoint_action_invariant_subspace h)
  have c : ∀ v ∈ R ⁻¹' Lie.ramsey_countable_set_all D.L D.y₀, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w) := fun v h =>
    construct_H_from_e hc ce (LinearMap.toMatrix' T) (a1 v h).differentiableAt
      (mem_of_superset (op.mem_nhds h) fun x hx => ⟨(p1 x hx).1, (p1 x hx).2.trans (h_pow_le_mul x).symm⟩)
  refine ⟨⟨_, LinearMap.toMatrix' T, R ⁻¹' Lie.ramsey_countable_set_all D.L D.y₀, pt, cd, ⟨op, matrix_map_subtype.linear_preimage R, ?_,
    fun v w e => inj (by rwa [h_pow_le_mul, h_pow_le_mul] at e), ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, h_pow_le_mul, pm_fixes_neg_I_eigenvector (class_zero_characterization v)]⟩,
    ⟨fun v h => ⟨(p1 v h).1, two_pow_le_ack_three v h⟩, fun y h => ⟨(p2 y h).1, (p2 y h).2, (h_pow_le_mul _).trans (field_trace _ (rel hc ce y0_in_X_adjoint_action_invariant_subspace h).1)⟩⟩,
    ⟨a1, fun y h => (a2 y h).continuousAt.continuousWithinAt⟩, c, fun γ hγ => ?_⟩⟩
  · obtain ⟨K, -, hK⟩ := R.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 fun v w e => inj (by
      rw [← (pp_from_eigenvalue (class_zero_characterization v)).2, ← (pp_from_eigenvalue (class_zero_characterization w)).2]
      exact congrArg _ e))
    exact hK.isBounded_preimage extract_witness_from_existential_bounded_field_degree_framework
  let g := LinearMap.toContinuousLinearMap (gl_int_to_matrix_R ℝ γ).mulVecLin
  have d : DifferentiableOn ℂ (fun v => cd (multiplicative_action_instance γ (pt v))) (R ⁻¹' Lie.ramsey_countable_set_all D.L D.y₀) := fun v h => by
    have m := group_action_preserves_subset hγ (p1 v h).1
    obtain ⟨m1, double_poly_map⟩ := p2 _ m
    have d1 := g.hasFDerivAt.comp v (a1 v h).differentiableAt.hasFDerivAt
    have d2 : DifferentiableAt ℝ (fun v => cd (multiplicative_action_instance γ (pt v))) v :=
      DifferentiableAt.comp (g := cd) (f := g ∘ pt) v (a2 _ m).differentiableAt d1.differentiableAt
    have d3 := (a1 _ m1).differentiableAt.hasFDerivAt
    have e1 := (HasFDerivAt.comp (g := pt) (f := fun v => cd (multiplicative_action_instance γ (pt v))) v d3 d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq
      (mem_of_superset (op.mem_nhds h) fun x hx => (p2 _ (group_action_preserves_subset hγ (p1 x hx).1)).2))
    have e2 := (HasFDerivAt.comp (g := cd) (f := pt) _ (a2 _ (p1 _ m1).1).differentiableAt.hasFDerivAt d3).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (mem_of_superset (op.mem_nhds m1) two_pow_le_ack_three))
    have g_inverse_lipschitz : ∀ w, fderiv ℝ pt (cd (multiplicative_action_instance γ (pt v))) (fderiv ℝ (fun v => cd (multiplicative_action_instance γ (pt v))) v w) =
        gl_int_to_matrix_R ℝ γ *ᵥ fderiv ℝ pt v w := fun w => congrArg (· w) e1
    refine (auxiliary_analytic_bound d2 fun w => Function.LeftInverse.injective (f := fderiv ℝ pt (cd (multiplicative_action_instance γ (pt v))))
      (g := fderiv ℝ cd (pt (cd (multiplicative_action_instance γ (pt v))))) (fun w => congrArg (· w) e2) ?_).differentiableWithinAt
    rw [g_inverse_lipschitz, c v h, c _ m1, g_inverse_lipschitz, double_poly_map, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ad_int_equivariance hγ]
    rfl
  exact fun v h => AnalyticAt.pi fun p => differentiable_implies_analytic_opaque _ _ _ op (differentiableOn_pi.1 d p) v h

theorem chart_data_nonempty (differentiable_implies_analytic_opaque : differentiable_implies_analytic_good_uniformization_hypotheses) : domain_topology_conditions := fun D => by
  obtain ⟨c⟩ := ex hc ce differentiable_implies_analytic_opaque D
  let P := MvPolynomial (Fin c.N) ℂ
  let Z : vec_2 D.n P := c.B.map MvPolynomial.C *ᵥ MvPolynomial.X
  let e : vec_2 D.n P → sq_matrix D.n P := fun Z => 1 + ad D.L P Z + (MvPolynomial.C (2 : ℂ)⁻¹ : P) • ad D.L P Z ^ 2
  have he : ∀ v Z, (MvPolynomial.eval v).mapMatrix (e Z) = D.e2 fun i => MvPolynomial.eval v (Z i) := fun v Z => by
    have a : (MvPolynomial.eval v).mapMatrix (ad D.L P Z) = ad D.L ℂ fun i => MvPolynomial.eval v (Z i) := by
      ext p q; simp [ad, Matrix.sum_apply]
    rw [map_add, map_add, map_one, data_bundle_almost_complex_lattice_automorphic.e2, ← a, ← map_pow]
    generalize ad D.L P Z ^ 2 = Q
    exact congrArg _ (Matrix.ext fun p q => (map_mul (MvPolynomial.eval v) _ (Q p q)).trans
      (congrArg (· * MvPolynomial.eval v (Q p q)) (MvPolynomial.eval_C _)))
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ v i, MvPolynomial.eval v (Z i) = (c.B *ᵥ v) i := fun v i => by simp [Z, mulVec, dotProduct]
  have e1 : ∀ v, (MvPolynomial.eval v).mapMatrix (e Z) = D.e2 (c.B *ᵥ v) := fun v =>
    (he v Z).trans (congrArg _ (funext (one_point_weighted_sum_probabilistic_independence_bounds v)))
  have e2 : ∀ v, (MvPolynomial.eval v).mapMatrix (e (-Z)) = D.e2 (-(c.B *ᵥ v)) := fun v =>
    (he v _).trans (congrArg _ (funext fun i => (map_neg _ _).trans (congrArg _ (one_point_weighted_sum_probabilistic_independence_bounds v i))))
  refine ⟨c, fun M => ⟨fun γ v => c.cd (multiplicative_action_instance γ.1 (c.pt v)), (Units.coeHom _).comp (D.tag_of M).subtype, e Z, e (-Z),
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun v => ⟨e1 v, e2 v⟩⟩, fun v h => ⟨?_, fun γ => ?_⟩,
    Matrix.ext fun p q => MvPolynomial.funext fun v => ?_, idempotent_padic_matrix_lie_algebra D.mem⟩⟩
  · exact (congrArg c.cd (congrFun automorphic_forms_lie_algebra.root_system_parameters.gl_rep_one _)).trans (c.bij.1 v h).2
  · have m := c.bij.2 _ (group_action_preserves_subset (membership_implies_condition γ.2) (c.bij.1 v h).1)
    refine ⟨m.1, c.jet_implies _ (membership_implies_condition γ.2) v h, fun δ => ?_⟩
    beta_reduce
    rw [m.2.1]
    exact congrArg c.cd (congrFun (automorphic_forms_lie_algebra.root_system_parameters.action_composition_group_action_height_bounds_2 _ _) _)
  · have : (MvPolynomial.eval v).mapMatrix (e (-Z) * e Z) = (MvPolynomial.eval v).mapMatrix 1 := by
      rw [map_mul, e1, e2, map_one]
      exact e2_product_one D.mem (by rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact J_pm_eigenvalue D.mem _)
    exact congrFun (congrFun this p) q

end almost_complex_lattice_automorphic.group_action_analytic_solution.analytic_matrix_valued_functions
