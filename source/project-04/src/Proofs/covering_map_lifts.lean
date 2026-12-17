import Proofs.discriminant_height_main

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

variable {n : ℕ}

private theorem covering_map_local_section_exists {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    {s : Set B} (hp : IsCoveringMapOn p s) {O : Set (complex_vector_main_multivariable_approximation n)} (hO : Convex ℝ O) {f : complex_vector_main_multivariable_approximation n → B}
    (hf : ContinuousOn f O) (bilinear_form_sub_left : MapsTo f O s) {h_q : complex_vector_main_multivariable_approximation n} (h₀ : h_q ∈ O) {e₀ : E} (he : p e₀ = f h_q) :
    ∃ g : complex_vector_main_multivariable_approximation n → E, ContinuousOn g O ∧ g h_q = e₀ ∧ ∀ ζ ∈ O, p (g ζ) = f ζ := by
  have : ContractibleSpace O := hO.contractibleSpace ⟨h_q, h₀⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts (A := O)
    ⟨O.domRestrict f, hf.domRestrict⟩ (a₀ := ⟨h_q, h₀⟩) he (fun a => bilinear_form_sub_left a.2)
  classical
  refine ⟨fun ζ => if h : ζ ∈ O then F ⟨ζ, h⟩ else e₀, ?_, by simp [h₀, hF₀], fun ζ hζ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    ext ⟨ζ, h⟩
    simp [h]
  · dsimp only
    split_ifs
    exact congrFun hF ⟨ζ, hζ⟩

private theorem covering_map_lift_uniqueness_discriminant_height_main {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    {s : Set B} (hp : IsCoveringMapOn p s) {O : Set (complex_vector_main_multivariable_approximation n)} (hO : Convex ℝ O) {g₁ g₂ : complex_vector_main_multivariable_approximation n → E}
    (h₁ : ContinuousOn g₁ O) (h₂ : ContinuousOn g₂ O) (hs : ∀ ζ ∈ O, p (g₁ ζ) ∈ s)
    (hp₁₂ : ∀ ζ ∈ O, p (g₁ ζ) = p (g₂ ζ)) {ζ₁ : complex_vector_main_multivariable_approximation n} (hζ₁ : ζ₁ ∈ O) (h : g₁ ζ₁ = g₂ ζ₁) :
    EqOn g₁ g₂ O := by
  have : ContractibleSpace O := hO.contractibleSpace ⟨ζ₁, hζ₁⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  have hf : ContinuousOn (fun ζ => p (g₁ ζ)) O := hp.continuousOn.comp h₁ (fun ζ hζ => hs ζ hζ)
  obtain ⟨F, -, hF⟩ := hp.existsUnique_continuousMap_lifts (A := O)
    ⟨O.domRestrict fun ζ => p (g₁ ζ), hf.domRestrict⟩ (a₀ := ⟨ζ₁, hζ₁⟩) (e₀ := g₁ ζ₁) rfl (fun a => hs a.1 a.2)
  have e₁ := hF ⟨O.domRestrict g₁, h₁.domRestrict⟩ ⟨rfl, rfl⟩
  have e₂ := hF ⟨O.domRestrict g₂, h₂.domRestrict⟩ ⟨h.symm, funext fun a => (hp₁₂ a.1 a.2).symm⟩
  intro ζ hζ
  exact congrArg (fun F : C(O, E) => F ⟨ζ, hζ⟩) (e₁.trans e₂.symm)

theorem connected_implies_opaque_2 : connected_implies_opaque := by
  intro hconn n d e X X' _ _ V y π O ι Y h_q z₀ hcov hlift hO hconv threshold_bound_2 hY h_extra_17 h_30 h_aeval_witt_jacobian hz₀
  obtain ⟨E, κ, hκ, h_kappa_exists, hinj⟩ := hlift
  set O' := {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0}
  have h_comap_bound : IsOpen O' := threshold_bound_2.1
  have ho_prime_exists : O' ⊆ O := fun ζ h => h.1
  have hΔ : V.Δ ≠ 0 := fun h => h_aeval_witt_jacobian (by simp [h])
  have hpre : IsPreconnected O' := (hconn n O V.Δ hO hΔ).2.2 hconv
  have h₀' : h_q ∈ O' := ⟨h_30, h_aeval_witt_jacobian⟩
  have h_compat_bounded : ∀ ζ ∈ O', Y ζ = y (ι ζ) := fun ζ h => (h_extra_17 ζ h.1).2 h.2
  obtain ⟨Ŷ, h_covering_section_2, h_covering_section, h_local_section_2⟩ := covering_map_local_section_exists E.covering hconv hY (fun ζ hζ => (h_extra_17 ζ hζ).1) h_30
    (e₀ := κ z₀) (by rw [h_kappa_exists, hz₀, h_compat_bounded h_q h₀'])
  have key : ∀ ζ₁ ∈ O', ∃ r > 0, ball ζ₁ r ⊆ O' ∧ ∀ ζ₂ ∈ ball ζ₁ r, ∀ z₂, π z₂ = ι ζ₂ → κ z₂ = Ŷ ζ₂ →
      ∃ σ : complex_vector_main_multivariable_approximation n → X', ContinuousOn σ (ball ζ₁ r) ∧ ∀ ζ ∈ ball ζ₁ r, π (σ ζ) = ι ζ ∧ κ (σ ζ) = Ŷ ζ := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, h_inv_two_real_le_one⟩ := Metric.isOpen_iff.1 h_comap_bound ζ₁ hζ₁
    refine ⟨r, hr, h_inv_two_real_le_one, fun ζ₂ hζ₂ z₂ hπ hκ₂ => ?_⟩
    obtain ⟨σ, h_derivation_in, h_sigma_14, hσ⟩ := covering_map_local_section_exists hcov.1 (convex_ball ζ₁ r) (threshold_bound_2.2.1.mono h_inv_two_real_le_one)
      (fun ζ hζ => (threshold_bound_2.2.2 ζ (h_inv_two_real_le_one hζ)).1) hζ₂ hπ
    have heq : EqOn (fun ζ => κ (σ ζ)) Ŷ (ball ζ₁ r) := by
      refine covering_map_lift_uniqueness_discriminant_height_main E.covering (convex_ball ζ₁ r) (hκ.comp_continuousOn h_derivation_in)
        (h_covering_section_2.mono (h_inv_two_real_le_one.trans ho_prime_exists)) (fun ζ hζ => ?_) (fun ζ hζ => ?_) hζ₂ (by simp [h_sigma_14, hκ₂])
      · rw [h_kappa_exists, hσ ζ hζ, ← h_compat_bounded ζ (h_inv_two_real_le_one hζ)]
        exact (h_extra_17 ζ (ho_prime_exists (h_inv_two_real_le_one hζ))).1
      · rw [h_kappa_exists, hσ ζ hζ, h_local_section_2 ζ (ho_prime_exists (h_inv_two_real_le_one hζ)), h_compat_bounded ζ (h_inv_two_real_le_one hζ)]
    exact ⟨σ, h_derivation_in, fun ζ hζ => ⟨hσ ζ hζ, heq hζ⟩⟩
  set S := {ζ | ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ}
  have size_bound_2 : ∀ ζ₁ ∈ O', ∃ r > 0, (ball ζ₁ r ∩ S).Nonempty → ζ₁ ∈ interior S := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, -, hσ⟩ := key ζ₁ hζ₁
    refine ⟨r, hr, fun ⟨ζ₂, hζ₂, z₂, hπ, hκ₂⟩ => ?_⟩
    obtain ⟨σ, -, hσ'⟩ := hσ ζ₂ hζ₂ z₂ hπ hκ₂
    exact mem_interior.2 ⟨ball ζ₁ r, fun ζ hζ => ⟨σ ζ, hσ' ζ hζ⟩, isOpen_ball, mem_ball_self hr⟩
  have comap_witness : O' ⊆ interior S := by
    refine hpre.subset_of_closure_inter_subset isOpen_interior ⟨h_q, h₀', ?_⟩ ?_
    · obtain ⟨r, hr, h⟩ := size_bound_2 h_q h₀'
      exact h ⟨h_q, mem_ball_self hr, z₀, hz₀, h_covering_section.symm⟩
    · rintro ζ ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hζ⟩
      obtain ⟨r, hr, h⟩ := size_bound_2 ζ hζ
      obtain ⟨ζ₂, h_zeta_two, hζ₂⟩ := Metric.mem_closure_iff.1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat r hr
      exact h ⟨ζ₂, by rw [mem_ball, dist_comm]; exact hζ₂, interior_subset h_zeta_two⟩
  have hS : ∀ ζ ∈ O', ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ := fun ζ h => (interior_subset : interior S ⊆ S) (comap_witness h)
  have huniq : ∀ ζ z z', π z = ι ζ → κ z = Ŷ ζ → π z' = ι ζ → κ z' = Ŷ ζ → z = z' :=
    fun ζ z z' h₁ h₂ h₁' h₂' => hinj (Prod.ext (h₁.trans h₁'.symm) (h₂.trans h₂'.symm))
  classical
  let τ : complex_vector_main_multivariable_approximation n → X' := fun ζ => if h : ∃ z, π z = ι ζ ∧ κ z = Ŷ ζ then h.choose else z₀
  have hτ : ∀ ζ ∈ O', π (τ ζ) = ι ζ ∧ κ (τ ζ) = Ŷ ζ := fun ζ h => by
    simp only [τ]
    split_ifs with hh
    · exact hh.choose_spec
    · exact absurd (hS ζ h) hh
  have h_scaling_factor : ContinuousOn τ O' := by
    intro ζ₁ hζ₁
    obtain ⟨r, hr, h_inv_two_real_le_one, hσ⟩ := key ζ₁ hζ₁
    obtain ⟨σ, h_derivation_in, hσ'⟩ := hσ ζ₁ (mem_ball_self hr) (τ ζ₁) (hτ ζ₁ hζ₁).1 (hτ ζ₁ hζ₁).2
    have aeval_height_bound_height_valuation_bounds : σ =ᶠ[𝓝 ζ₁] τ := by
      filter_upwards [ball_mem_nhds ζ₁ hr] with ζ hζ
      exact huniq ζ _ _ (hσ' ζ hζ).1 (hσ' ζ hζ).2 (hτ ζ (h_inv_two_real_le_one hζ)).1 (hτ ζ (h_inv_two_real_le_one hζ)).2
    exact ((h_derivation_in.continuousAt (ball_mem_nhds ζ₁ hr)).congr aeval_height_bound_height_valuation_bounds).continuousWithinAt
  refine ⟨τ, ⟨h_comap_bound, h_scaling_factor, fun ξ hξ => ?_⟩, ?_, fun ζ hζ₁ hζ₂ => (hτ ζ ⟨hζ₁, hζ₂⟩).1⟩
  · have h_tau_first := (hτ ξ hξ).1
    refine ⟨?_, ?_⟩
    · show π (τ ξ) ∈ V.Ω
      rw [h_tau_first]
      exact (threshold_bound_2.2.2 ξ hξ).1
    · show V.p (π (τ ξ)) = ξ
      rw [h_tau_first]
      exact (threshold_bound_2.2.2 ξ hξ).2
  · exact huniq h_q _ _ (hτ h_q h₀').1 (hτ h_q h₀').2 hz₀ h_covering_section.symm

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
