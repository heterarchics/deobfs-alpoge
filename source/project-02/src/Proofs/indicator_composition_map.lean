import Proofs.vanishing_order_bump_functions
import Proofs.dimension_scaling_limsup

noncomputable section

open MeasureTheory Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Core.indicator_composition_linear_map
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {Y : Type} [TopologicalSpace Y] {N : ℕ}

private def indicator_composition_linear_map_2 (Ω₀ : Set Y) (e : Y → Y) : (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f := Ω₀.indicator (f ∘ e)
  map_add' f g := by
    ext y
    by_cases hy : y ∈ Ω₀ <;> simp [hy]
  map_smul' c f := by
    ext y
    by_cases hy : y ∈ Ω₀ <;> simp [hy]

omit [TopologicalSpace Y] in
private lemma indicator_composition_apply (Ω₀ : Set Y) (e : Y → Y) (f : Y → ℂ) (y : Y) :
    indicator_composition_linear_map_2 Ω₀ e f y = Ω₀.indicator (f ∘ e) y := rfl

private lemma pull_preserves_separation (V : structure_with_polynomial_data Y N) {e : Y → Y} (hc : Continuous e)
    (hp : ∀ y, V.p (e y) = V.p y) (sym_implies : ∀ y ∈ V.Ω, e y ∈ V.Ω) {O : Set (lifting_data_valuation_ring_axioms N)} {σ : lifting_data_valuation_ring_axioms N → Y}
    (h : V.local_section O σ) : V.local_section O (e ∘ σ) :=
  ⟨h.1, hc.comp_continuousOn h.2.1, fun ξ hξ => ⟨sym_implies _ (h.2.2 ξ hξ).1, by
    simp only [Function.comp_apply, hp, (h.2.2 ξ hξ).2]⟩⟩

omit [TopologicalSpace Y] in
private lemma span_vanishes_outside_set {s : Set Y} {A : Set (Y → ℂ)} (hA : ∀ f ∈ A, ∀ y ∉ s, f y = 0) :
    ∀ f ∈ Submodule.span ℂ A, ∀ y ∉ s, f y = 0 := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => intro y _; rfl
  | add x y _ _ hx hy => intro z hz; simp [hx z hz, hy z hz]
  | smul a x _ hx => intro z hz; simp [hx z hz]

section
variable (V : structure_with_polynomial_data Y N) (Ω₀ : Set Y)

private lemma indicator_composition_preserves_class {e : Y → Y} (hc : Continuous e) (hp : ∀ y, V.p (e y) = V.p y)
    (sym_implies : ∀ y ∈ Ω₀, e y ∈ V.Ω) {f : Y → ℂ} (hf : V.monodromy_around_circle f) :
    (structure_with_polynomial_data.mk Ω₀ V.p V.Δ).monodromy_around_circle (indicator_composition_linear_map_2 Ω₀ e f) := by
  intro O σ hσ
  have hs : V.local_section O (e ∘ σ) := ⟨hσ.1, hc.comp_continuousOn hσ.2.1, fun ξ hξ =>
    ⟨sym_implies _ (hσ.2.2 ξ hξ).1, by simp only [Function.comp_apply, hp]; exact (hσ.2.2 ξ hξ).2⟩⟩
  refine (hf O (e ∘ σ) hs).congr fun ξ hξ => ?_
  simp only [Function.comp_apply, indicator_composition_apply]
  rw [indicator_of_mem (hσ.2.2 ξ hξ).1]
  rfl

private lemma clopen_indicator_restriction (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClopen ((↑) ⁻¹' Ω₀ : Set V.Ω)) {g : Y → ℂ}
    (hg : (structure_with_polynomial_data.mk Ω₀ V.p V.Δ).monodromy_around_circle g) (hz : ∀ y ∉ Ω₀, g y = 0) : V.monodromy_around_circle g := by
  obtain ⟨W, hW, term_gydzxv⟩ := isOpen_induced_iff.mp nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.isOpen
  obtain ⟨W', hW', w_eq_w0⟩ := isOpen_induced_iff.mp nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.isClosed.isOpen_compl
  have threshold_max_approximation_framework : ∀ y ∈ V.Ω, y ∈ W → y ∈ Ω₀ := fun y hy hy_witness => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' W : Set V.Ω) := hy_witness
    rw [term_gydzxv] at this
    exact this
  have disjoint_from_omega : ∀ y ∈ V.Ω, y ∈ W' → y ∉ Ω₀ := fun y hy hy_witness => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' W' : Set V.Ω) := hy_witness
    rw [w_eq_w0] at this
    exact this
  have ring_homomorphism_composition_special_vectors_and_weights : ∀ y ∈ V.Ω, y ∈ Ω₀ → y ∈ W := fun y hy hy0 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' Ω₀ : Set V.Ω) := hy0
    rw [← term_gydzxv] at this
    exact this
  have h_in_w_prime : ∀ y ∈ V.Ω, y ∉ Ω₀ → y ∈ W' := fun y hy hy0 => by
    have : (⟨y, hy⟩ : V.Ω) ∈ (Subtype.val ⁻¹' Ω₀ : Set V.Ω)ᶜ := hy0
    rw [← w_eq_w0] at this
    exact this
  intro O σ hσ ξ hξ
  obtain ⟨hO, h_derivation_in, h_sigma_pow⟩ := hσ
  by_cases h0 : σ ξ ∈ Ω₀
  · have h_gaussian_2 : IsOpen (O ∩ σ ⁻¹' W) := h_derivation_in.isOpen_inter_preimage hO hW
    have h_sober_point_2 : ξ ∈ O ∩ σ ⁻¹' W := ⟨hξ, ring_homomorphism_composition_special_vectors_and_weights _ (h_sigma_pow ξ hξ).1 h0⟩
    have hs : (structure_with_polynomial_data.mk Ω₀ V.p V.Δ).local_section (O ∩ σ ⁻¹' W) σ :=
      ⟨h_gaussian_2, h_derivation_in.mono inter_subset_left, fun ζ hζ =>
        ⟨threshold_max_approximation_framework _ (h_sigma_pow ζ hζ.1).1 hζ.2, (h_sigma_pow ζ hζ.1).2⟩⟩
    exact ((hg _ σ hs ξ h_sober_point_2).differentiableAt (h_gaussian_2.mem_nhds h_sober_point_2)).differentiableWithinAt
  · have h_open_embedding : IsOpen (O ∩ σ ⁻¹' W') := h_derivation_in.isOpen_inter_preimage hO hW'
    have term_psobfq : ξ ∈ O ∩ σ ⁻¹' W' := ⟨hξ, h_in_w_prime _ (h_sigma_pow ξ hξ).1 h0⟩
    have homogeneous_form_eval_diophantine_approximation_main_2 : (g ∘ σ) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) :=
      Filter.mem_of_superset (h_open_embedding.mem_nhds term_psobfq) fun ζ hζ =>
        hz _ (disjoint_from_omega _ (h_sigma_pow ζ hζ.1).1 hζ.2)
    exact ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq homogeneous_form_eval_diophantine_approximation_main_2).differentiableWithinAt

end

theorem dimension_formula_group_action (V : structure_with_polynomial_data Y N) (Ω₀ : Set Y) {K : Type}
    [Fintype K] (E : K → Y ≃ₜ Y) (hp : ∀ k y, V.p (E k y) = V.p y) (sym_implies : ∀ k y, E k y ∈ V.Ω ↔ y ∈ V.Ω)
    (h0 : Ω₀ ⊆ V.Ω) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClopen ((↑) ⁻¹' Ω₀ : Set V.Ω))
    (hdisj : ∀ k k' y y', y ∈ Ω₀ → y' ∈ Ω₀ → E k y = E k' y' → k = k')
    (hcov : ∀ y ∈ V.Ω, ∃ k, ∃ y₀ ∈ Ω₀, E k y₀ = y) (φ : Y → ℝ) (hφ : ∀ k y, φ (E k y) = φ y) :
    dim (V.bounded_function_subalgebra φ) = Fintype.card K * dim ((structure_with_polynomial_data.mk Ω₀ V.p V.Δ).bounded_function_subalgebra φ) ∧
      dim (V.submatrix_adjugate_row φ) = Fintype.card K * dim ((structure_with_polynomial_data.mk Ω₀ V.p V.Δ).submatrix_adjugate_row φ) := by
  set V₀ : structure_with_polynomial_data Y N := structure_with_polynomial_data.mk Ω₀ V.p V.Δ with v_bound
  have hps : ∀ k y, V.p ((E k).symm y) = V.p y := fun k y => by
    simpa using (hp k ((E k).symm y)).symm
  have pow_pos_hm : ∀ k y, (E k).symm y ∈ V.Ω ↔ y ∈ V.Ω := fun k y => by
    simpa using (sym_implies k ((E k).symm y)).symm
  have phi_comp_i_eq_s : ∀ k y, φ ((E k).symm y) = φ y := fun k y => by
    simpa using (hφ k ((E k).symm y)).symm
  let T : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ) := fun k => indicator_composition_linear_map_2 Ω₀ (E k)
  let X' : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ) := fun k => LinearMap.funLeft ℂ ℂ (E k).symm
  have h_xkgy_def : ∀ k g y, X' k g y = g ((E k).symm y) := fun _ _ _ => rfl
  have h_diff_transfer : ∀ k f, V.monodromy_around_circle f → V₀.monodromy_around_circle (T k f) := fun k f hf =>
    indicator_composition_preserves_class V Ω₀ (E k).continuous (hp k) (fun y hy => (sym_implies k y).2 (h0 hy)) hf
  have h_diff_at_zero_4 : ∀ k g, V₀.monodromy_around_circle g → (∀ y ∉ Ω₀, g y = 0) → V.monodromy_around_circle (X' k g) := fun k g hg hz O σ hσ =>
    clopen_indicator_restriction V Ω₀ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hg hz O ((E k).symm ∘ σ)
      (pull_preserves_separation V (E k).symm.continuous (hps k) (fun y hy => (pow_pos_hm k y).2 hy) hσ)
  have h_zero_outside_2 : ∀ k f y, y ∉ Ω₀ → T k f y = 0 := fun k f y hy => indicator_of_notMem hy _
  have zeroX : ∀ k g, (∀ y ∉ Ω₀, g y = 0) → ∀ y ∉ V.Ω, X' k g y = 0 := fun k g hz y hy =>
    hz _ fun h => hy ((pow_pos_hm k y).1 (h0 h))
  have compose_finite_morphism_finite_family : ∀ k f y, y ∈ Ω₀ → T k f y = f (E k y) := fun k f y hy => indicator_of_mem hy _
  have h_vanishing_8 : ∀ A : Set (Y → ℂ), (∀ f ∈ A, ∀ y ∉ V.Ω, f y = 0) →
      ∀ f ∈ Submodule.span ℂ A, (∀ k, T k f = 0) → f = 0 := fun A hA f hf hT => by
    funext y
    by_cases hy : y ∈ V.Ω
    · obtain ⟨k, y₀, hy₀, rfl⟩ := hcov y hy
      have := congrFun (hT k) y₀
      rwa [compose_finite_morphism_finite_family k f y₀ hy₀] at this
    · exact span_vanishes_outside_set hA f hf y hy
  have h_x_injective : ∀ A : Set (Y → ℂ), (∀ f ∈ A, ∀ y ∉ Ω₀, f y = 0) →
      ∀ g : K → Y → ℂ, (∀ k, g k ∈ Submodule.span ℂ A) → ∑ k, X' k (g k) = 0 → ∀ k, g k = 0 := by
    intro A hA g hg hsum k
    funext y
    by_cases hy : y ∈ Ω₀
    · have := congrFun hsum (E k y)
      rw [Finset.sum_apply, Finset.sum_eq_single k] at this
      · simpa [h_xkgy_def] using this
      · intro k' _ hk'
        rw [h_xkgy_def]
        refine span_vanishes_outside_set hA (g k') (hg k') _ fun hm => hk' ?_
        exact hdisj k' k _ y hm hy (by simp)
      · intro h; exact absurd (Finset.mem_univ k) h
    · exact span_vanishes_outside_set hA (g k) (hg k) y hy
  refine ⟨dimension_scaling_and_limsup.dim_relation_from_injection_surjection _ _ T X' ?_ ?_ (h_vanishing_8 _ fun f hf => hf.2.1) (h_x_injective _ fun f hf => hf.2.1),
    dimension_scaling_and_limsup.dim_relation_from_injection_surjection _ _ T X' ?_ ?_ (h_vanishing_8 _ fun f hf => hf.2.1) (h_x_injective _ fun f hf => hf.2.1)⟩
  ·
    rintro k f ⟨hf, -, C, hC⟩
    refine ⟨h_diff_transfer k f hf, h_zero_outside_2 k f, C, fun y hy => ?_⟩
    have hy' : y ∈ Ω₀ := hy
    rw [compose_finite_morphism_finite_family k f y hy', ← hφ k y]
    exact hC _ ((sym_implies k y).2 (h0 hy'))
  ·
    rintro k g ⟨hg, hz, C, hC⟩
    refine ⟨h_diff_at_zero_4 k g hg hz, zeroX k g hz, max C 0, fun y hy => ?_⟩
    rw [h_xkgy_def]
    by_cases hs : (E k).symm y ∈ Ω₀
    · calc ‖g ((E k).symm y)‖ ^ 2 ≤ C * Real.exp (φ ((E k).symm y)) := hC _ hs
        _ ≤ max C 0 * Real.exp (φ y) := by
          rw [phi_comp_i_eq_s]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · rw [hz _ hs]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  ·
    rintro k f ⟨hf, -, hm⟩
    refine ⟨h_diff_transfer k f hf, h_zero_outside_2 k f, lt_of_le_of_lt ?_ hm⟩
    refine lintegral_mono fun ξ => ?_
    beta_reduce
    rw [tsum_subtype (V₀.fiber_of_p ξ) (fun x => ‖T k f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))),
      tsum_subtype (V.fiber_of_p ξ) (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))]
    conv_rhs => rw [← (E k).toEquiv.tsum_eq]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ V₀.fiber_of_p ξ
    · have hy0 : y ∈ Ω₀ := hy.1
      have hE : (E k).toEquiv y ∈ V.fiber_of_p ξ :=
        ⟨(sym_implies k y).2 (h0 hy0), by simpa [hp] using hy.2⟩
      rw [indicator_of_mem hy, indicator_of_mem hE, compose_finite_morphism_finite_family k f y hy0]
      simp [hφ]
    · rw [indicator_of_notMem hy]; exact bot_le
  ·
    rintro k g ⟨hg, hz, hm⟩
    refine ⟨h_diff_at_zero_4 k g hg hz, zeroX k g hz, lt_of_le_of_lt ?_ hm⟩
    refine lintegral_mono fun ξ => ?_
    beta_reduce
    rw [tsum_subtype (V.fiber_of_p ξ) (fun x => ‖X' k g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))),
      tsum_subtype (V₀.fiber_of_p ξ) (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)))]
    conv_lhs => rw [← (E k).toEquiv.tsum_eq]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : (E k).toEquiv y ∈ V.fiber_of_p ξ
    · rw [indicator_of_mem hy]
      simp only [Homeomorph.coe_toEquiv, h_xkgy_def, Homeomorph.symm_apply_apply]
      by_cases hy0 : y ∈ Ω₀
      · have hy' : y ∈ V₀.fiber_of_p ξ := ⟨hy0, by simpa [hp] using hy.2⟩
        rw [indicator_of_mem hy']
        simp [hφ]
      · simp [hz y hy0]
    · rw [indicator_of_notMem hy]; exact bot_le

end bounded_height_framework.height_bound_conjectures_2.Core.indicator_composition_linear_map
