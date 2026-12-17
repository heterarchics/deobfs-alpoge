import Proofs.holomorphic_matrix_family
import Proofs.galois_span_factorization
import Proofs.bordered_matrix_killing_form

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix Complex Metric Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem injective_linear_map_index_bound {M κ : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [Fintype κ] (S : Submodule ℂ M) {e : ℕ}
    (h : Module.finrank ℂ S = e) (Λ : M →ₗ[ℂ] κ → ℂ) (inj : ∀ ξ ∈ S, Λ ξ = 0 → ξ = 0) :
    ∃ I : Fin e → κ, ∀ τ, ∃ ξ ∈ S, Λ ξ ∘ I = τ ∧ ‖Λ ξ‖ ≤ e * ‖τ‖ := by
  let b := (Module.finBasisOfFinrankEq ℂ S h).equivFun.symm
  have k : ∀ v, LinearMap.toMatrix' (Λ ∘ₗ S.subtype ∘ₗ b.toLinearMap) *ᵥ v = Λ (b v) := fun v => LinearMap.toMatrix'_mulVec _ v
  obtain ⟨I, hI⟩ := row_at_label (LinearMap.toMatrix' (Λ ∘ₗ S.subtype ∘ₗ b.toLinearMap)) fun v z =>
    b.map_eq_zero_iff.1 (Subtype.ext (inj _ (b v).2 ((k v).symm.trans z)))
  refine ⟨I, fun τ => ?_⟩
  obtain ⟨v, a⟩ := hI τ
  rw [k] at a
  exact ⟨_, (b v).2, a⟩

theorem antitone_relation_membership (c : chart_data_structure D) : ∃ (Φ : (Fin D.n → Fin D.n → ℂ) → Fin c.N → ℂ) (T : vec_2 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ) (ε K : ℝ), 0 < ε ∧ 0 < K ∧
    DifferentiableOn ℂ Φ (ball (of_Over_pair 1) ε) ∧ (∀ h ∈ ball (of_Over_pair 1) ε, ‖Φ h - c.cd D.y₀‖ ≤ K * ‖h - of_Over_pair 1‖) ∧
    (∀ Z, fderiv ℂ Φ (of_Over_pair 1) (of_Over_pair (ad D.L ℂ Z)) = T Z ∧ c.B *ᵥ T Z = D.pm D.y₀ *ᵥ Z) ∧
    ∀ h, uniformly_expressible_family D h → of_Over_pair (h.map ofReal) ∈ ball (of_Over_pair 1) ε → c.pt (Φ (of_Over_pair (h.map ofReal))) = h *ᵥ D.y₀ := by
  have m0 := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (D := D)
  obtain ⟨F, solve_linear_system, zmod_two⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.left c
  obtain ⟨Φ, phi_is_analytic, fderiv_phi_at_identity, k⟩ := galois_span D _ m0 _ m0
  replace phi_is_analytic : AnalyticAt ℂ Φ (of_Over_pair 1) := phi_is_analytic
  have matrix_right_inverse : ∀ᶠ g in 𝓝 (of_Over_pair (1 : sq_matrix D.n ℂ)), N.is_good_transform D g → ∃ y ∈ Set.univ, N.is_fixed_point_condition D g D.y₀ y ∧ D.co D.y₀ y = Φ g := k _ univ_mem
  have matrix_left_inverse : ∀ᶠ g in 𝓝 (of_Over_pair (1 : sq_matrix D.n ℂ)), ∀ h, uniformly_expressible_family D h → of_Over_pair (h.map ofReal) = g → F (Φ g) = c.cd (h *ᵥ D.y₀) := matrix_right_inverse.mono fun g a h r e => by
    subst e
    obtain ⟨y, -, bound_iterated, k_leq_R_bound⟩ := a (map_ofReal_preserves r.1)
    rw [← k_leq_R_bound, matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.real_inverse_unique bound_iterated]
    exact zmod_two _ (r.2 _ m0)
  have a2 : AnalyticAt ℂ (fun g => F (Φ g)) (of_Over_pair 1) := (group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations F _).comp phi_is_analytic
  have e1 : F (Φ (of_Over_pair 1)) = c.cd D.y₀ := (matrix_left_inverse.self_of_nhds 1 ⟨N.matrix_regularity_and_sqrt.one_is_in_domain, fun y hy => by rwa [one_mulVec]⟩
    (congrArg of_Over_pair (Matrix.map_one _ ofReal_zero ofReal_one))).trans (by rw [one_mulVec])
  obtain ⟨K, K0, hK⟩ := Asymptotics.isBigO_iff'.1 a2.differentiableAt.isBigO_sub
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (a2.eventually_analyticAt.and (hK.and matrix_left_inverse))
  refine ⟨fun g => F (Φ g), F ∘ₗ (D.pm D.y₀).mulVecLin, ε, K, ε0, K0, fun g hg => (hε g hg).1.differentiableAt.differentiableWithinAt,
    fun g hg => e1 ▸ (hε g hg).2.1, fun Z => ⟨?_, ?_⟩, fun h r hg => ?_⟩
  · have := ((LinearMap.toContinuousLinearMap F).hasFDerivAt.comp (of_Over_pair 1) phi_is_analytic.differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (· (of_Over_pair (ad D.L ℂ Z))) this).trans (congrArg F (fderiv_phi_at_identity Z rfl))
  · obtain ⟨w, hw⟩ := group_action_analytic_solution.bordered_matrix_and_killing_form.matrix_image c lie_algebra_property_instance lie_instance Z
    show c.B *ᵥ F (D.pm D.y₀ *ᵥ Z) = _
    rw [← hw, solve_linear_system]
  · exact (congrArg c.pt ((hε _ hg).2.2 h r rfl)).trans (c.bij.2 _ (r.2 _ m0)).2.1

theorem swap_sum_components {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] {n : ℕ} {δ K L ε r W : ℝ} {H A : E → sq_matrix n ℂ} (h : compatible_family_truncated_gauge_approximation δ K H 1 A) (δ0 : 0 < δ) {Φ : (Fin n → Fin n → ℂ) → F} {v : F}
    (ε0 : 0 < ε) (h_zero_smul : 0 < L) (d : DifferentiableOn ℂ Φ (ball (of_Over_pair 1) ε)) (l : ∀ g ∈ ball (of_Over_pair 1) ε, ‖Φ g - v‖ ≤ L * ‖g - of_Over_pair 1‖)
    {U : F → G} (height_zero_real : 0 < r) (u : DifferentiableOn ℂ U (ball v r)) (vanishing_propagation : 0 < W) (w_of_EE_identity : δ⁻¹ ≤ W) (w_of_WEx_identity : 2 * K / δ * ε⁻¹ ≤ W)
    (W_cubed_zero : L * (2 * K / δ) * r⁻¹ ≤ W) : (∀ z ∈ ball (0 : E) W⁻¹, ‖z‖ < δ ∧ of_Over_pair (H z) ∈ ball (of_Over_pair 1) ε ∧ Φ (of_Over_pair (H z)) ∈ ball v r) ∧
      DifferentiableOn ℂ (fun z => U (Φ (of_Over_pair (H z)))) (ball 0 W⁻¹) ∧
        ∀ w, fderiv ℂ (fun z => U (Φ (of_Over_pair (H z)))) 0 w = fderiv ℂ U v (fderiv ℂ Φ (of_Over_pair 1) (of_Over_pair (A w))) := by
  obtain ⟨f1, f2, l_fixes_vector_c⟩ := h.finite_dimensional_join δ0
  have s : ∀ {z : E} {k e : ℝ}, z ∈ ball (0 : E) W⁻¹ → 0 < e → k * e⁻¹ ≤ W → k * ‖z‖ < e := fun {z k e} hz e0 a => by
    rw [mul_inv_le_iff₀ e0] at a
    rw [mem_ball_zero_iff, ← mul_one W⁻¹, lt_inv_mul_iff₀ vanishing_propagation] at hz
    exact (mul_le_mul_of_nonneg_right a (norm_nonneg z)).trans_lt (by rw [mul_right_comm]; exact mul_lt_of_lt_one_left e0 hz)
  have m : ∀ z ∈ ball (0 : E) W⁻¹, ‖z‖ < δ ∧ of_Over_pair (H z) ∈ ball (of_Over_pair 1) ε ∧ Φ (of_Over_pair (H z)) ∈ ball v r := fun z hz => by
    have a1 : ‖z‖ < δ := (one_mul _).symm.trans_lt (s hz δ0 (by rwa [one_mul]))
    have a2 := f2 z (mem_ball_zero_iff.2 a1)
    have a3 := mem_ball_iff_norm.2 (a2.trans_lt (s hz ε0 w_of_WEx_identity))
    exact ⟨a1, a3, mem_ball_iff_norm.2 (((l _ a3).trans (mul_le_mul_of_nonneg_left a2 h_zero_smul.le)).trans_lt
      ((mul_assoc _ _ _).symm.trans_lt (s hz height_zero_real W_cubed_zero)))⟩
  refine ⟨m, u.comp (d.comp (f1.mono fun z hz => mem_ball_zero_iff.2 (m z hz).1) fun z hz => (m z hz).2.1) fun z hz => (m z hz).2.2,
    fun w => ?_⟩
  have e1 : of_Over_pair 1 = of_Over_pair (H 0) := by rw [h.zero]
  have e2 : v = Φ (of_Over_pair (H 0)) := by
    have := l _ (mem_ball_self ε0)
    rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
    rw [← e1, this]
  have d1 := (f1.differentiableAt (ball_mem_nhds _ δ0)).hasFDerivAt
  have d2 := (d.differentiableAt (ball_mem_nhds _ ε0)).hasFDerivAt
  have d3 := (u.differentiableAt (ball_mem_nhds _ height_zero_real)).hasFDerivAt
  rw [← l_fixes_vector_c]
  generalize fderiv ℂ U v = U' at d3 ⊢
  generalize fderiv ℂ Φ (of_Over_pair 1) = Φ' at d2 ⊢
  rw [e1] at d2
  rw [e2] at d3
  exact congrArg (· w) (HasFDerivAt.comp (f := fun z => Φ (of_Over_pair (H z))) 0 d3 (HasFDerivAt.comp (f := fun z => of_Over_pair (H z)) 0 d2 d1)).fderiv

theorem inverse_function_norm_lower_bound {N : ℕ} {U : (Fin N → ℂ) → Fin N → ℂ} {v : Fin N → ℂ} {E : ℝ} (A_succ2_E1 : 1 ≤ E) (u : DifferentiableOn ℂ U (ball v E⁻¹))
    (b : ∀ z ∈ ball v E⁻¹, ‖U z‖ ≤ 3) (d : E⁻¹ ≤ ‖(fderiv ℂ U v).det‖) (w : Fin N → ℂ) :
    ‖w‖ ≤ E * (N * (N.factorial * (6 * E) ^ N) * ‖fderiv ℂ U v w‖) := by
  have mu_prime_at_base : 0 < E := one_pos.trans_le A_succ2_E1
  have s := fderiv_norm_bound (inv_pos.2 mu_prime_at_base) u b
  have k := det_norm_mul_vec_bound (M := LinearMap.toMatrix' (fderiv ℂ U v).toLinearMap) (x := 6 * E) (by linarith) (fun i j =>
    (norm_le_pi_norm (fderiv ℂ U v (Pi.single j 1)) i).trans (((fderiv ℂ U v).le_opNorm _).trans (by
      rw [Pi.norm_single, norm_one, mul_one]; exact s.trans_eq (by rw [div_inv_eq_mul]; norm_num)))) w
  rw [LinearMap.det_toMatrix', LinearMap.toMatrix'_mulVec, Fintype.card_fin] at k
  rw [← inv_mul_le_iff₀ mu_prime_at_base]
  exact (mul_le_mul_of_nonneg_right d (norm_nonneg w)).trans k

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
