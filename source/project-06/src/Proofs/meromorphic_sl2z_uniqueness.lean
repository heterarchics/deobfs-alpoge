module
public import Proofs.analytic_nonvanishing_upper
public import Proofs.qexp_cusp_convergence

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

open scoped Manifold Topology in
private theorem modular_form_analytic_continuation_uniqueness {D f g : ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (hf : MDiff f) (hg : MDiff g) (hfg : ∀ τ, D τ ≠ 0 → f τ = g τ) : f = g := by
  obtain ⟨τ₀, h_tau0_nonneg⟩ := hD0
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ z in 𝓝 τ₀, (f - g) z = 0 :=
    (hD.continuous.continuousAt.eventually_ne h_tau0_nonneg).mono fun z hz =>
      sub_eq_zero.2 (hfg z hz)
  have h0 := UpperHalfPlane.eq_zero_of_frequently (hf.sub hg)
    (homogeneous_form_eval_diophantine_approximation_main_2.filter_mono nhdsWithin_le_nhds).frequently
  exact sub_eq_zero.1 h0

open scoped Manifold in
private theorem meromorphic_sl2z_invariance {f : ℍ → ℂ} (hf : MDiff f) (γ : SL(2, ℤ)) :
    MDiff fun τ => f (γ • τ) := by
  have h := hf.slash 0 (γ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ModularForm.SL_slash_def] at h
  simpa using h
theorem exists_G_under_linear_functional (hL : fourier_analytic_identities) (hW : theta_modular_covariance) (hE : existence_of_beta_sequence_valuation_height_bounds_5) (hG : galois_compatibility_of_beta_valuation_height_bounds_5) (hS : distinct_j_invariants_and_beta_pair) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (hR : eisenstein_relations) (h_gen_membership : j_invariant_surjective_equiv) (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) (hp : 37 ≤ p) {a : ℕ → ℤ} (ha : qparam_expansion_property 1 1 modular_j_invariant_ratio (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (is_homogeneous_2 : ∀ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p, lam P = 0) :
    ∃ G, eigenform_coefficient_property_def G (linear_map_coefficient_extraction lam) := by
  obtain ⟨D, G, hD, hD0, h_cast_nonneg_2, h_last_hyp_3, h_d_in_adjoin, h_log_height_7, subordinate_pair_2, h_lift_preserves_pair, y₀, hy₀⟩ :=
    main_theta_series_construction hL hW hE hG hS left_kernel_of_one_minus_eps h_gen_membership ha ha0 lam is_homogeneous_2
  obtain ⟨G', hG', hGG'⟩ :=
    extend_modular_function_smooth hL hW hE hG hS left_kernel_of_one_minus_eps hR h_gen_membership hO hp hD hD0 h_cast_nonneg_2 h_last_hyp_3 h_d_in_adjoin h_log_height_7 subordinate_pair_2 h_lift_preserves_pair
  have hT : ∀ X τ, G' X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G' X τ := by
    intro X
    refine congrFun (modular_form_analytic_continuation_uniqueness (f := fun τ => G' X (ModularGroup.T • τ))
      (g := fun τ => ZMod.stdAddChar X.det * G' X τ) hD hD0
      (meromorphic_sl2z_invariance (hG' X) _) (mdifferentiable_const.mul (hG' X)) fun τ hτ => ?_)
    rw [hGG' X _ ((h_d_in_adjoin τ).1 hτ), hGG' X τ hτ, subordinate_pair_2 X τ hτ]
  have hper : ∀ X (τ : ℍ), G' X ((p : ℝ) +ᵥ τ) = G' X τ := by
    intro X τ
    have hn : ∀ n : ℕ, G' X ((n : ℝ) +ᵥ τ) = ZMod.stdAddChar X.det ^ n * G' X τ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_comm, add_vadd, ← UpperHalfPlane.modular_T_smul, hT, ih, pow_succ]
        ring
    rw [hn p, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, one_mul]
  refine ⟨G', fun X => ?_, fun m X hm => ?_, fun X => ?_⟩
  · refine qexp_coefficient_identification (hG' X) (hper X) (y₀ := y₀) fun τ hτ => ?_
    obtain ⟨h_dual_deriv, hsum⟩ := hy₀ τ hτ
    rw [hGG' X τ h_dual_deriv]
    exact hsum X
  · have hmem : Finsupp.single (m, X) (1 : ℚ) ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p :=
      Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, hm, rfl⟩))
    simp [linear_map_coefficient_extraction, is_homogeneous_2 _ hmem]
  · open scoped Manifold in
    have hrhs : MDiff fun τ : ℍ => (τ : ℂ) ^ 2 *
        (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) * G' Y τ) := by
      refine (UpperHalfPlane.mdifferentiable_coe.pow 2).mul (mdifferentiable_const.mul ?_)
      have := MDifferentiable.sum (t := Finset.univ)
        (fun Y _ => mdifferentiable_const.mul (hG' Y) :
          ∀ Y ∈ Finset.univ, MDiff fun τ : ℍ => ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) * G' Y τ)
      convert this using 1
      funext τ
      simp
    refine congrFun (modular_form_analytic_continuation_uniqueness hD hD0 (meromorphic_sl2z_invariance (hG' X) _) hrhs
      fun τ hτ => ?_)
    rw [hGG' X _ ((h_last_hyp_3 τ).1 hτ), h_log_height_7 X τ hτ]
    congr 2
    exact Finset.sum_congr rfl fun Y _ => by rw [hGG' Y τ hτ]

end valuation_height_bounds_3
