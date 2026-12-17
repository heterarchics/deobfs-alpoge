module
public import Proofs.smooth_adelic_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
open NumberField

private lemma nonvanishing_monotone_in_set {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {s t : Set K} (h : s ⊆ t)
    {ω : ⋀[K]^g Ω[K⁄L]} (hω : differential_form_generated_by L s ω) : differential_form_generated_by L t ω := by
  obtain ⟨n, a, f, hm, rfl⟩ := hω
  exact ⟨n, a, f, fun j => ⟨h (hm j).1, fun i => h ((hm j).2 i)⟩, rfl⟩

public theorem nonvanishing_implication_chain : theorem_chain_one_smooth_frame_approximation_height_bounds := by
  intro hN hP hL hR L R _ _ _ _ _ _ S _ A 𝒩 h_up_result g hg ω
  ext c
  constructor
  · intro hc O hO h_o_exists
    obtain ⟨z, hz⟩ : ∃ z, 𝒩.germ_image_set z ⊆ O := by
      rcases h_up_result with h | h
      · exact hN L R S A 𝒩 h O hO h_o_exists
      · exact hP L R S A 𝒩 h { O.toSubring with mem_or_inv_mem' := hO.1 } h_o_exists
    exact nonvanishing_monotone_in_set hz (hc z)
  · intro hc z
    obtain ⟨O, hO, h_xj_in_o, h_o_exists⟩ := hL L R S A 𝒩 z
    have h := hR L A.functionField_abelian_scheme_morphisms g O (algebraMap L A.functionField_abelian_scheme_morphisms c • ω) hg hO
      fun O' h_comap_bound hle => hc O' h_comap_bound fun r => hle (h_o_exists r)
    rw [← h_xj_in_o] at h
    exact h

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
