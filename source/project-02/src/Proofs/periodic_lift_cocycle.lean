import Proofs.box_twist_implication_chain

noncomputable section

open Set
open scoped Classical

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open _root_.bounded_height_framework.height_bound_conjectures_2.Order

section Lifts

variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  {π : Z → X} {Ω : Set X}

private theorem eq_on_of_proj_eq_on_preconnected (hπ : valid_polarization_structure G π Ω) {s : Set ℝ} (hs : IsPreconnected s)
    {γ₁ γ₂ : ℝ → Z} (h₁ : ContinuousOn γ₁ s) (h₂ : ContinuousOn γ₂ s) (sym_implies : ∀ θ ∈ s, π (γ₁ θ) ∈ Ω)
    (he : ∀ θ ∈ s, π (γ₁ θ) = π (γ₂ θ)) {lattice_height_bound_2 : ℝ} (h₀ : lattice_height_bound_2 ∈ s) (h : γ₁ lattice_height_bound_2 = γ₂ lattice_height_bound_2) :
    EqOn γ₁ γ₂ s := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have block_to_move_alt := hπ.covering.isCoveringMap_restrictPreimage
  let f₁ : s → π ⁻¹' Ω := fun θ => ⟨γ₁ θ, sym_implies θ θ.2⟩
  let f₂ : s → π ⁻¹' Ω := fun θ => ⟨γ₂ θ, by
    show π (γ₂ θ) ∈ Ω
    rw [← he θ θ.2]; exact sym_implies θ θ.2⟩
  have hf₁ : Continuous f₁ := h₁.domRestrict.subtype_mk _
  have hf₂ : Continuous f₂ := h₂.domRestrict.subtype_mk _
  have hcomp : Ω.restrictPreimage π ∘ f₁ = Ω.restrictPreimage π ∘ f₂ := by
    funext θ
    exact Subtype.ext (he θ θ.2)
  have := block_to_move_alt.eq_of_comp_eq hf₁ hf₂ hcomp ⟨lattice_height_bound_2, h₀⟩ (Subtype.ext h)
  intro θ hθ
  exact congrArg Subtype.val (congrFun this ⟨θ, hθ⟩)

private theorem lift_periodic_to_equivariant (hπ : valid_polarization_structure G π Ω) {x : ℝ → X} (hx : Continuous x)
    (h_sub_eq : ∀ θ, x θ ∈ Ω) {l : ℝ} (hper : Function.Periodic x l) :
    ∃ (γ : ℝ → Z) (g : G), Continuous γ ∧ (∀ θ, π (γ θ) = x θ) ∧ ∀ θ, γ (θ + l) = g • γ θ := by
  obtain ⟨z₀, hz₀⟩ := hπ.surj (x 0) (h_sub_eq 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    hπ.covering.existsUnique_continuousMap_lifts (⟨x, hx⟩ : C(ℝ, X)) (a₀ := 0) hz₀ h_sub_eq
  have h_pi_f_eq_x : ∀ θ, π (F θ) = x θ := fun θ => congrFun hF θ
  obtain ⟨g, hg, -⟩ := hπ.trans (F 0) (F l) (by rw [h_pi_f_eq_x]; exact h_sub_eq 0)
    (by rw [h_pi_f_eq_x, h_pi_f_eq_x, hper.eq])
  refine ⟨F, g, F.continuous, h_pi_f_eq_x, fun θ => ?_⟩
  have := eq_on_of_proj_eq_on_preconnected (s := univ) hπ isPreconnected_univ
    (γ₁ := fun θ => F (θ + l)) (γ₂ := fun θ => g • F θ)
    (F.continuous.comp (continuous_id.add continuous_const)).continuousOn
    ((hπ.cont g).comp F.continuous).continuousOn
    (fun θ _ => by simp only [h_pi_f_eq_x]; exact h_sub_eq _)
    (fun θ _ => by simp only [h_pi_f_eq_x, hπ.inv, hper θ]) (mem_univ 0) (by simp [hg])
  exact this (mem_univ θ)

end Lifts

private theorem iterate_periodic_action {Z G : Type} [Group G] [MulAction G Z] {γ : ℝ → Z} {g : G} {l : ℝ} (h : ∀ θ, γ (θ + l) = g • γ θ) (n : ℕ)
    (θ : ℝ) : γ (θ + n * l) = g ^ n • γ θ := by
  induction n generalizing θ with
  | zero => simp
  | succ n ih =>
    have : θ + ((n + 1 : ℕ) : ℝ) * l = (θ + n * l) + l := by push_cast; ring
    rw [this, h, ih, ← mul_smul, ← pow_succ']

section Gauge

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] {C : structure_with_polynomial_data X 1} {π : Z → X} {c : T → T → ℝ} {w μ : X → ℝ} {a : X → ℂ →L[ℝ] ℝ}
  {u : Z → T → ℝ}

private theorem conjugate_invariance_of_additive_constant (hπ : valid_polarization_structure G π C.Ω) (hc : derivative_bound_structure G C π c w μ a u) {g : G}
    {b : T} {M : ℝ} (hb : ∀ z, π z ∈ C.Ω → u z (g • b) = u z b + M) (h : G) (z : Z)
    (hz : π z ∈ C.Ω) : u z ((h * g * h⁻¹) • h • b) = u z (h • b) + M := by
  have hz' : π (h⁻¹ • z) ∈ C.Ω := by rw [hπ.inv]; exact hz
  have key : ∀ y : T, u z (h • y) = u (h⁻¹ • z) y := fun y => by
    have := hc.inv h (h⁻¹ • z) y hz'
    rwa [smul_inv_smul] at this
  rw [mul_smul, mul_smul, inv_smul_smul, key, key, hb _ hz']

omit [TopologicalSpace X] in
private theorem restrict_cocycle_to_subgroup (hc : derivative_bound_structure G C π c w μ a u) (z₀ : Z) :
    derivative_bound_structure G C π (fun t b : Z × T => u (if π t.1 ∈ C.Ω then t.1 else z₀) b.2) w μ a
      (fun z b => u z b.2) where
  inv g z b hz := hc.inv g z b.2 hz
  shift z b b' M hz h := by
    have := h (z, b.2)
    simpa [hz] using this
  leaf O τ hτ := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hc.leaf O τ hτ
    exact ⟨h₁, h₂, fun b => h₃ b.2, fun t ht => ⟨(h₄ t ht).1, (h₄ t ht).2.1, fun b => (h₄ t ht).2.2 b.2⟩⟩

end Gauge

private theorem integral_periodic_over_periods {f : ℝ → ℝ} {l : ℝ} (hf : Function.Periodic f l)
    (hc : Continuous f) (n : ℕ) : ∫ θ in (0 : ℝ)..n * l, f θ = n * ∫ θ in (0 : ℝ)..l, f θ := by
  have := hf.intervalIntegral_add_zsmul_eq (n : ℤ) 0 fun t₁ t₂ => hc.intervalIntegrable t₁ t₂
  simpa [zsmul_eq_mul] using this

theorem implication_prop_2_instance : implication_box_twist_to_periodic_integral := by
  intro trace_var trace bound X Z G T _ _ _ _ _ C π c w μ a u x η l m hC hπ hconn hl hx hη h_point_lift hper norm_bound_exp
  have h_sub_eq : ∀ θ, x θ ∈ C.Ω := fun θ => (h_point_lift θ).1
  obtain ⟨γ, g, h_continuous_2, h_gamma_prop, h_lift⟩ := lift_periodic_to_equivariant hπ hx h_sub_eq hper
  obtain ⟨n, hn, b, hb⟩ := norm_bound_exp γ h_continuous_2.continuousOn (fun θ _ => h_gamma_prop θ) g (by simpa using h_lift 0)
  have hbu : ∀ z, π z ∈ C.Ω → u z (g ^ n • b) = u z b + n * m := fun z hz =>
    hconn.shift z b (g ^ n • b) (n * m) hz hb
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h_nat_degree_bound_3 : ∀ γ' : ℝ → Z, ContinuousOn γ' (Icc 0 (n * l)) → (∀ θ ∈ Icc 0 (n * l), π (γ' θ) = x θ) →
      ∀ g' : G, γ' (n * l) = g' • γ' 0 → ∃ b' : Z × T, ∀ t' : Z × T,
        u (if π t'.1 ∈ C.Ω then t'.1 else γ 0) (g' • b').2 =
          u (if π t'.1 ∈ C.Ω then t'.1 else γ 0) b'.2 + n * m := by
    intro γ' h_gamma_cond_2 h_gamma_intro g' hg'
    have h0 : (0 : ℝ) ∈ Icc 0 (n * l) := ⟨le_rfl, by positivity⟩
    have hnl : (n * l : ℝ) ∈ Icc 0 (n * l) := ⟨by positivity, le_rfl⟩
    obtain ⟨h, hh, -⟩ := hπ.trans (γ 0) (γ' 0) (by rw [h_gamma_prop]; exact h_sub_eq 0) (by rw [h_gamma_prop, h_gamma_intro 0 h0])
    have heq := eq_on_of_proj_eq_on_preconnected hπ isPreconnected_Icc (γ₁ := fun θ => h • γ θ) (γ₂ := γ')
      ((hπ.cont h).comp h_continuous_2).continuousOn h_gamma_cond_2 (fun θ _ => by rw [hπ.inv, h_gamma_prop]; exact h_sub_eq θ)
      (fun θ hθ => by rw [hπ.inv, h_gamma_prop, h_gamma_intro θ hθ]) h0 hh
    have multi_index_state_construction : γ' (n * l) = (h * g ^ n * h⁻¹) • γ' 0 := by
      rw [← heq hnl]
      have := iterate_periodic_action h_lift n 0
      rw [zero_add] at this
      simp only [this, ← hh, mul_smul, inv_smul_smul]
    have g_conj_eq : g' = h * g ^ n * h⁻¹ := by
      have hz : π (γ' 0) ∈ C.Ω := by rw [h_gamma_intro 0 h0]; exact h_sub_eq 0
      have h_valuation_eq_3 : π (γ' (n * l)) = π (γ' 0) := by
        rw [h_gamma_intro _ hnl, h_gamma_intro 0 h0, (hper.nat_mul n).eq]
      exact (hπ.trans (γ' 0) (γ' (n * l)) hz h_valuation_eq_3).unique hg'.symm multi_index_state_construction.symm
    refine ⟨(γ' 0, h • b), fun t' => ?_⟩
    have hρ : π (if π t'.1 ∈ C.Ω then t'.1 else γ 0) ∈ C.Ω := by
      split_ifs with ht
      · exact ht
      · rw [h_gamma_prop]; exact h_sub_eq 0
    rw [g_conj_eq]
    exact conjugate_invariance_of_additive_constant hπ hconn hbu h _ hρ
  have key := bound X Z G (Z × T) C π (fun t b : Z × T => u (if π t.1 ∈ C.Ω then t.1 else γ 0) b.2)
    w μ a (fun z b => u z b.2) x η (n * l) (n * m) hC hπ (restrict_cocycle_to_subgroup hconn (γ 0))
    (by positivity) hx.continuousOn hη (fun θ _ => h_point_lift θ) ((hper.nat_mul n).eq) h_nat_degree_bound_3
  have eta_periodic : Function.Periodic η l := fun θ => by rw [← (h_point_lift θ).2, ← (h_point_lift (θ + l)).2, hper θ]
  have deriv_eta_periodic : Function.Periodic (deriv η) l := fun θ => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f θ) (funext eta_periodic)
  obtain ⟨ha, hμ, -⟩ := trace X Z G T C π c w μ a u hC hπ hconn
  have hd : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hax : Continuous fun θ => a (x θ) := ha.comp_continuous hx h_sub_eq
  have h_aeval_nonzero_3 : Continuous fun θ => μ (x θ) := hμ.comp_continuous hx h_sub_eq
  have h₁ : Continuous fun θ => a (x θ) (deriv η θ) := hax.clm_apply hd
  have h₂ : Continuous fun θ => √(μ (x θ)) * ‖deriv η θ‖ := h_aeval_nonzero_3.sqrt.mul hd.norm
  have p₁ : Function.Periodic (fun θ => a (x θ) (deriv η θ)) l := fun θ => by
    simp only [hper θ, deriv_eta_periodic θ]
  have p₂ : Function.Periodic (fun θ => √(μ (x θ)) * ‖deriv η θ‖) l := fun θ => by
    simp only [hper θ, deriv_eta_periodic θ]
  rw [integral_periodic_over_periods p₁ h₁, integral_periodic_over_periods p₂ h₂,
    ← mul_sub, abs_mul, abs_of_pos hnpos] at key
  exact le_of_mul_le_mul_left key hnpos

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
