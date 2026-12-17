import Proofs.spectral_sl2_analytic_2

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex
open scoped ContDiff ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.inverse_sq_list

theorem boltzmann_factor {P V : Type} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {K : Set P}
    (hK : IsCompact K) (f : P → V → ℝ) (h : V → ℝ) (hf : Continuous fun p : P × V => f p.1 p.2) (hh : Continuous h)
    (f2 : ∀ p (r : ℝ) v, f p (r • v) = r ^ 2 * f p v) (h2 : ∀ (r : ℝ) v, h (r • v) = r ^ 2 * h v)
    (pos : ∀ v ≠ 0, 0 < h v) : ∃ C, ∀ p ∈ K, ∀ v, f p v ≤ C * h v := by
  have ne : ∀ v ∈ sphere (0 : V) 1, v ≠ 0 := fun v ratio_le_sum_cross => ne_of_mem_sphere ratio_le_sum_cross one_ne_zero
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : V) 1)).bddAbove_image (f := fun p : P × V => f p.1 p.2 / h p.2)
    (hf.continuousOn.div (hh.comp continuous_snd).continuousOn fun p hp => (pos _ (ne _ hp.2)).ne')
  refine ⟨C, fun p hp v => ?_⟩
  by_cases ratio_le_sum_cross : v = 0
  · have e1 := f2 p 0 v
    have e2 := h2 0 v
    rw [zero_smul] at e1 e2
    rw [ratio_le_sum_cross, e1, e2]
    simp
  · have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 ratio_le_sum_cross
    have m : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    have e : f p (‖v‖⁻¹ • v) / h (‖v‖⁻¹ • v) ≤ C := hC ⟨(p, ‖v‖⁻¹ • v), ⟨hp, m⟩, rfl⟩
    rwa [f2, h2, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero n0)), div_le_iff₀ (pos v ratio_le_sum_cross)] at e

variable {n : ℕ}

theorem norm_sq_sum_identity (w : E n) : quadratic_form_re 1 w = ∑ j, ‖w j‖ ^ 2 := by
  simp only [quadratic_form_re, Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem measure_polynomial_expansion {A : E n →L[ℝ] E n} (h : ∀ w, quadratic_form_re 1 (A w) ≤ quadratic_form_re 1 w) : ‖A‖ ≤ n + 1 := by
  refine A.opNorm_le_bound (by positivity) fun w => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have h1 := h w
  rw [norm_sq_sum_identity, norm_sq_sum_identity] at h1
  have h2 : ‖A w j‖ ^ 2 ≤ ∑ j, ‖A w j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖A w j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h3 : ∑ j, ‖w j‖ ^ 2 ≤ n * ‖w‖ ^ 2 :=
    (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w j) 2).trans (by simp)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg ‖w‖), mul_nonneg n0 (sq_nonneg ‖w‖), sq_nonneg ‖w‖]

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} {y : E n}

theorem mollified_smooth [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] (h : smooth_implies_analytic_spectral_sl2_analytic_3) (hf : eventually_differentiable f y) :
    ContDiffAt ℝ ∞ f y := by
  obtain ⟨O, hO, op, m⟩ := _root_.eventually_nhds_iff.1 hf
  exact ((h (E n) F f O op fun z hz => (hO z hz).differentiableWithinAt).contDiffAt (op.mem_nhds m)).restrict_scalars ℝ

theorem linear_map_preserves_reduction [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (hf : DifferentiableAt ℂ f y) (v : E n) :
    fderiv ℝ f y (I • v) = I • fderiv ℝ f y v := by
  rw [hf.fderiv_restrictScalars ℝ]
  exact (fderiv ℂ f y).map_smul I v

theorem component_vanishes_at_complex_diff (hf : DifferentiableAt ℂ f y) (k : Fin n) : power_basis_from_adjoin k f y = 0 := by
  have e : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [power_basis_from_adjoin, e, linear_map_preserves_reduction hf, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

theorem contDiff_comp_continuous_linear (T : F →L[ℂ] F) (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => T (f z)) y :=
  (T.restrictScalars ℝ).contDiff.contDiffAt.comp y hf

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V)

theorem G_local_congruence {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.vec_val_eq_is_prop f y = G.vec_val_eq_is_prop f' y := by
  simp only [clifford_module_structure.vec_val_eq_is_prop, clifford_module_structure.a_evaluation, clifford_module_structure.b_evaluation, primrec_list_int_get, power_basis_from_adjoin, h.fderiv_eq]

theorem G_factors_through_fderiv : ∃ Φ : (E n →L[ℝ] V) →+ V, ∀ f y, G.b_evaluation f y = Φ (fderiv ℝ f y) := by
  refine ⟨AddMonoidHom.mk' (fun D => ∑ j, G.b j ((1 / 2 : ℂ) • (D (Pi.single j 1) + I • D (Pi.single j I))))
    fun D D' => ?_, fun _ _ => rfl⟩
  simp only [ContinuousLinearMap.add_apply, smul_add, map_add, Finset.sum_add_distrib]
  abel

theorem G_additive_triple (a b c : E n) : G.term_inv (a - b + c) = G.term_inv a - G.term_inv b + G.term_inv c := by
  simp only [clifford_module_structure.term_inv, smul_add, smul_sub, map_add, map_sub]
  abel

theorem G_zero : G.a_component 0 = 0 := by simp [clifford_module_structure.a_component, P_monotone_decreasing]

variable [FiniteDimensional ℂ V]

theorem reduction_map_nonvanishing_coefficient (h2 : Gamma_properties) (h4 : positive_definite_compatibility_axioms) {B : E n →L[ℝ] E n} (hB : commutes_with_I B) (pos : 0 < B.det) (v : V) :
    G.q (G.Γ B v) (G.σ (pull B 1) (G.Γ B v)) / (pull B 1).det = G.q v (G.σ 1 v) := by
  obtain ⟨-, -, -, -, integer_null_vector_existence_result, -⟩ := h2 n V G
  obtain ⟨-, -, -, -, -, -, -, l⟩ := h4 n V G 1 Matrix.PosDef.one
  obtain ⟨-, d, -, -, s⟩ := l B hB pos.ne'
  have hs : G.σ (pull B 1) (G.Γ B v) = G.Γ B (G.σ 1 v) := (congrArg (fun T : V →L[ℂ] V => T v) s).symm
  rw [d, Matrix.det_one, mul_one, hs, integer_null_vector_existence_result, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 pos.ne')]

theorem bound (h0 : complex_structure_axioms) (h2 : Gamma_properties) (h4 : positive_definite_compatibility_axioms) (h5 : sigma_operator_axioms) : ∃ C, ∀ (g g' : sq_matrix n)
    (A : E n →L[ℝ] E n) (u : V), g.PosDef → g'.PosDef → commutes_with_I A → (∀ w, quadratic_form_re g' (A w) ≤ quadratic_form_re g w) →
      (G.q (G.Γ A u) (G.σ g (G.Γ A u)) / g.det).re ≤ C * (G.q u (G.σ g' u) / g'.det).re := by
  obtain ⟨g1, g2, eta2_over_eta3_cubed, -⟩ := h2 n V G
  obtain ⟨nat_index_eq, pair_two_eq_add, -⟩ := h0 n
  haveI : ProperSpace V := FiniteDimensional.proper ℂ V
  haveI : ProperSpace (E n →L[ℝ] E n) := FiniteDimensional.proper ℝ _
  obtain ⟨h, hh⟩ : ∃ h : V → ℝ, ∀ v, h v = (G.q v (G.σ 1 v)).re := ⟨_, fun _ => rfl⟩
  have hc : Continuous h := by
    rw [funext hh]
    exact continuous_re.comp (G.q.continuous.clm_apply (G.σ 1).continuous)
  have hom : ∀ (r : ℝ) v, h (r • v) = r ^ 2 * h v := fun r v => by
    have hs : r • v = (r : ℂ) • v := rfl
    rw [hh, hh, hs, map_smulₛₗ G.q, conj_ofReal, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, re_ofReal_mul, re_ofReal_mul]
    ring
  obtain ⟨C, hC⟩ := boltzmann_factor (isCompact_closedBall (0 : E n →L[ℝ] E n) (n + 1)) (fun A v => h (G.Γ A v)) h
    (hc.comp ((eta2_over_eta3_cubed.continuous.comp continuous_fst).clm_apply continuous_snd)) hc
    (fun A r v => by rw [← hom]; exact congrArg h ((G.Γ A).map_smul (r : ℂ) v)) hom
    fun v ratio_le_sum_cross => by rw [hh]; exact (h5 n V G 1 Matrix.PosDef.one).2.2.1 v ratio_le_sum_cross
  refine ⟨C, fun g g' A u hg hg' _ le => ?_⟩
  obtain ⟨-, -, B, extended_pair_structure, h_lin_indep_11, -, e1, e2, pB, rfl⟩ := pair_two_eq_add g hg
  obtain ⟨-, -, B', h_degree_formula_2, degree_approximation, -, -, finrank_dual_sum, h_degree_formula_3, rfl⟩ := pair_two_eq_add g' hg'
  have ap : ∀ (X Y : E n →L[ℝ] E n) (v : V), G.Γ Y (G.Γ X v) = G.Γ (X ∘L Y) v := fun X Y v =>
    (congrArg (fun T : V →L[ℂ] V => T v) (g2 X Y)).symm
  obtain ⟨v, rfl⟩ : ∃ v, u = G.Γ B' v := ⟨G.Γ h_degree_formula_2 u, by rw [ap, finrank_dual_sum, g1]; rfl⟩
  have e : G.Γ A (G.Γ B' v) = G.Γ B (G.Γ ((B' ∘L A) ∘L extended_pair_structure) v) := by
    rw [ap, ap, ContinuousLinearMap.comp_assoc _ extended_pair_structure, e2, ContinuousLinearMap.comp_id]
  rw [e, reduction_map_nonvanishing_coefficient G h2 h4 h_lin_indep_11 pB, reduction_map_nonvanishing_coefficient G h2 h4 degree_approximation h_degree_formula_3, ← hh, ← hh]
  refine hC _ (mem_closedBall_zero_iff.2 (measure_polynomial_expansion fun w => ?_)) v
  have l := le (extended_pair_structure w)
  rw [((nat_index_eq B h_lin_indep_11).2.2.2.2.2 1).2.1, ((nat_index_eq B' degree_approximation).2.2.2.2.2 1).2.1,
    show B (extended_pair_structure w) = w from congrArg (fun T : E n →L[ℝ] E n => T w) e1] at l
  exact l

theorem Gamma_commutes_with_N (h3 : clifford_module_axioms) {A : E n →L[ℝ] E n} (hA : commutes_with_I A) (v : V) : G.Γ A (G.N v) = G.N (G.Γ A v) := by
  obtain ⟨-, -, -, two_le_W3_two_pow_2, complex_sum_le, -⟩ := h3 n V G
  have e := (two_le_W3_two_pow_2 A (complex_structure_I n) (complex_structure_I n) (ContinuousLinearMap.ext fun y => (hA y).symm)).1
  rw [complex_sum_le, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul]
  exact congrArg (fun T : V →L[ℂ] V => -I • T v) e

theorem decomposition_of_G (h : derivative_identities_axioms) {f : E n → V} {y : E n} (hf : ContDiffAt ℝ ∞ f y) :
    (2 : ℂ) • G.b_evaluation f y = G.vec_val_eq_is_prop f y - G.N (G.vec_val_eq_is_prop f y) + G.vec_val_eq_is_prop (fun z => G.N (f z)) y := by
  obtain ⟨-, -, -, -, e, -⟩ := h n V G f y hf
  have e' : G.vec_val_eq_is_prop f y = G.a_evaluation f y + G.b_evaluation f y := rfl
  linear_combination (norm := module) e - e'

theorem contDiff_G_pair (h3 : clifford_module_axioms) {W : E n → E n} {f : E n → V} {y : E n} (hW : ContDiffAt ℝ ∞ W y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => G.term_inv (W z) (f z)) y := by
  have zmod_lift_eq : ∀ w, G.term_inv w = ∑ j, w j • G.a' j := fun w => ((h3 n V G).1 0 w).2.2.2
  simp only [zmod_lift_eq, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hW j).smul (contDiff_comp_continuous_linear (G.a' j) hf)

theorem split (h2 : Gamma_properties) (h3 : clifford_module_axioms) (c : ℂ) {A : E n →L[ℝ] E n} (hA : commutes_with_I A) (w W W' : E n) (v : V) :
    c • G.Γ A (G.term_inv w v) =
      ∑ j, (c * (w - A W + W') j) • G.Γ A (G.a' j v) + G.term_inv W (c • G.Γ A v) - c • G.Γ A (G.term_inv W' v) := by
  have e1 : ∑ j, (c * (w - A W + W') j) • G.Γ A (G.a' j v) = c • G.Γ A (G.term_inv (w - A W + W') v) := by
    rw [((h3 n V G).1 0 (w - A W + W')).2.2.2, ContinuousLinearMap.sum_apply, map_sum, Finset.smul_sum]
    simp only [ContinuousLinearMap.smul_apply, map_smul, mul_smul]
  have e2 : G.Γ A (G.term_inv (A W) v) = G.term_inv W (G.Γ A v) :=
    congrArg (fun T : V →L[ℂ] V => T v) (((h2 n V G).2.2.2.2.2 A hA).2.2.1 W)
  rw [e1, G_additive_triple, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_add, map_sub, e2, map_smul]
  module

variable (hO : smooth_implies_analytic_spectral_sl2_analytic_3) (h3 : clifford_module_axioms) (hD : derivative_identities_axioms) (hN : equivariant_derivative_axiom) {τ : E n → E n} {y : E n} (hτ : eventually_differentiable τ y)
include hO h3 hD hN hτ

theorem G_chain_rule {f : E n → V} (hf : ContDiffAt ℝ ∞ f (τ y)) :
    G.b_evaluation (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y = G.Γ (fderiv ℝ τ y) (G.b_evaluation f (τ y)) := by
  have sτ := mollified_smooth hO hτ
  have n1 := hN n V G f τ y sτ hf
  have real_combined_power_bound := hN n V G _ τ y sτ (contDiff_comp_continuous_linear G.N hf)
  have ev : (fun z => G.N (G.Γ (fderiv ℝ τ z) (f (τ z)))) =ᶠ[𝓝 y] fun z => G.Γ (fderiv ℝ τ z) (G.N (f (τ z))) :=
    hτ.mono fun z hz => (Gamma_commutes_with_N G h3 (linear_map_preserves_reduction hz) _).symm
  refine smul_right_injective V (two_ne_zero (α := ℂ)) ?_
  change (2 : ℂ) • _ = (2 : ℂ) • _
  rw [← map_smul, decomposition_of_G G hD n1.1, decomposition_of_G G hD hf, G_local_congruence G ev, n1.2, real_combined_power_bound.2, map_add, map_sub,
    Gamma_commutes_with_N G h3 (linear_map_preserves_reduction hτ.self_of_nhds)]

theorem F_b_relation {f : E n → V} (hf : ContDiffAt ℝ ∞ f (τ y)) {ψ : E n → ℂ} (hψ : eventually_differentiable ψ y) :
    ContDiffAt ℝ ∞ (fun z => ψ z • G.Γ (fderiv ℝ τ z) (f (τ z))) y ∧
      G.b_evaluation (fun z => ψ z • G.Γ (fderiv ℝ τ z) (f (τ z))) y = ψ y • G.Γ (fderiv ℝ τ y) (G.b_evaluation f (τ y)) := by
  have n1 := (hN n V G f τ y (mollified_smooth hO hτ) hf).1
  have h_cont_diff_residual := mollified_smooth hO hψ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e, -⟩ := hD n V G _ y n1
  refine ⟨h_cont_diff_residual.smul n1, ?_⟩
  rw [e ψ h_cont_diff_residual, G_chain_rule G hO h3 hD hN hτ hf]
  simp only [component_vanishes_at_complex_diff hψ.self_of_nhds, zero_smul, Finset.sum_const_zero, add_zero]

theorem contdiff_smul_gamma_covariantDeriv_eq (h2 : Gamma_properties) {W w W' : E n → E n} {φ : E n → ℂ} {u : E n → V} (hφ : eventually_differentiable φ y)
    (hu : ContDiffAt ℝ ∞ u (τ y)) (h0 : G.b_evaluation u (τ y) = 0) :
    G.b_evaluation (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 ∧
      (ContDiffAt ℝ ∞ W y → ContDiffAt ℝ ∞ W' (τ y) → eventually_differentiable (fun z => w z - fderiv ℝ τ z (W z) + W' (τ z)) y →
        ContDiffAt ℝ ∞ (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.term_inv (w z) (u (τ z)))) y ∧
        G.b_evaluation (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.term_inv (w z) (u (τ z)))) y =
          G.a_component (fderiv ℝ W y) (φ y • G.Γ (fderiv ℝ τ y) (u (τ y))) -
            φ y • G.Γ (fderiv ℝ τ y) (G.a_component (fderiv ℝ W' (τ y)) (u (τ y)))) := by
  have var_index_eq := F_b_relation G hO h3 hD hN hτ hu hφ
  have z0 : G.b_evaluation (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 := by rw [var_index_eq.2, h0, map_zero, smul_zero]
  refine ⟨z0, fun hW hW' hH => ?_⟩
  have hj : ∀ j, eventually_differentiable (fun z => φ z * (w z - fderiv ℝ τ z (W z) + W' (τ z)) j) y := fun j =>
    (Eventually.and hφ hH).mono fun z hz => hz.1.mul (differentiableAt_pi.1 hz.2 j)
  have bu : ∀ X : E n → E n, ContDiffAt ℝ ∞ X (τ y) →
      G.b_evaluation (fun z => G.term_inv (X z) (u z)) (τ y) = G.a_component (fderiv ℝ X (τ y)) (u (τ y)) := fun X hX => by
    have e := ((hD n V G u (τ y) hu).2.2.2.2.2.2.2.2.2.2.2 X hX).1
    rwa [h0, map_zero, add_zero] at e
  have eval_multivariate_polynomial_galois_valuation_descent : ∀ j, G.b_evaluation (fun x => G.a' j (u x)) (τ y) = 0 := fun j => by
    have e := bu (fun _ => Pi.single j 1) contDiffAt_const
    rw [(hasFDerivAt_const _ _).fderiv, G_zero] at e
    exact e
  have T1 := fun j => F_b_relation G hO h3 hD hN hτ (contDiff_comp_continuous_linear (G.a' j) hu) (hj j)
  have cont_diff_pair := contDiff_G_pair G h3 hW var_index_eq.1
  have iterated_tower_bounds := ((hD n V G _ y var_index_eq.1).2.2.2.2.2.2.2.2.2.2.2 W hW).1
  rw [z0, map_zero, add_zero] at iterated_tower_bounds
  have approximation_hypotheses_valuation_definitions := F_b_relation G hO h3 hD hN hτ (contDiff_G_pair G h3 hW' hu) hφ
  rw [bu W' hW'] at approximation_hypotheses_valuation_definitions
  have ev : (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.term_inv (w z) (u (τ z)))) =ᶠ[𝓝 y] fun z =>
      ∑ j, (φ z * (w z - fderiv ℝ τ z (W z) + W' (τ z)) j) • G.Γ (fderiv ℝ τ z) (G.a' j (u (τ z))) +
        G.term_inv (W z) (φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) - φ z • G.Γ (fderiv ℝ τ z) (G.term_inv (W' (τ z)) (u (τ z))) :=
    hτ.mono fun z hz => split G h2 h3 _ (linear_map_preserves_reduction hz) _ _ _ _
  refine ⟨(((ContDiffAt.sum fun j _ => (T1 j).1).add cont_diff_pair).sub approximation_hypotheses_valuation_definitions.1).congr_of_eventuallyEq ev, ?_⟩
  obtain ⟨Φ, hΦ⟩ := G_factors_through_fderiv G
  have D := (((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => ((T1 j).1.differentiableAt (by simp)).hasFDerivAt).fun_add
    (cont_diff_pair.differentiableAt (by simp)).hasFDerivAt).fun_sub (approximation_hypotheses_valuation_definitions.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hΦ, ev.fderiv_eq, D, map_sub, map_add, map_sum, ← hΦ, ← hΦ, iterated_tower_bounds, approximation_hypotheses_valuation_definitions.2,
    Finset.sum_eq_zero fun j _ => by rw [← hΦ, (T1 j).2, eval_multivariate_polynomial_galois_valuation_descent, map_zero, smul_zero], zero_add]

end ideal_saturation_main_theorems.spectral_sl2_analytic.inverse_sq_list
