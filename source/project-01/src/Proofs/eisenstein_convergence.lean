module

public import Proofs.theta_transform_local_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open height_discriminant_degree_bounds

theorem eisenstein_series_convergence_placeholder : conjecture_b := by
  intro h_intro_101 g M h_top_val_eq_one hb hc τ z₀ hτ hz ε hε
  obtain ⟨K, hK, hKs, O, hO, h_k_prop⟩ := hb τ z₀ hτ hz
  have hcc := hc τ z₀ hτ hz
  let W : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) :=
    {p | ∀ᶠ q in nhds p, symmetric_positive_definite_complex_matrix q.1 →
      ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), symmetric_positive_definite_complex_matrix τ'' ∧
        sum_elim_linear_map_gaussian_theta_transformations_3 M τ'' z' s' r' = sum_elim_linear_map_gaussian_theta_transformations_3 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
        ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε}
  have h_is_open_w : IsOpen W := isOpen_setOfPred_eventually_nhds
  have h_zero_locus_prop : IsCompact ((fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      sum_elim_linear_map_gaussian_theta_transformations_3 M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W)) :=
    (hK.diff h_is_open_w).image_of_continuousOn ((h_intro_101 g M).mono fun p hp => hKs p hp.1)
  have hp0 : theta_function_gaussian_theta_transformations_2 M τ z₀ ∉ (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      sum_elim_linear_map_gaussian_theta_transformations_3 M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W) := by
    rintro ⟨p, ⟨hp_w, hpW⟩, hfp⟩
    exact hpW (hcc p (hKs p hp_w) hfp ε hε)
  refine ⟨O ∩ _, Filter.inter_mem hO (h_zero_locus_prop.isClosed.isOpen_compl.mem_nhds hp0), ?_⟩
  rintro τ' z s r hτ' ⟨h_x_ne_zero, hxW⟩
  obtain ⟨p, hp_w, hfp⟩ := h_k_prop τ' z s r hτ' h_x_ne_zero
  have hpW : p ∈ W := by
    by_contra h
    exact hxW ⟨p, ⟨hp_w, h⟩, hfp⟩
  obtain ⟨τ'', z', s', r', h₁, h₂, h₃⟩ := Filter.Eventually.self_of_nhds hpW (hKs p hp_w)
  exact ⟨τ'', z', s', r', h₁, h₂.trans hfp, h₃⟩

end bounded_height_framework_2.gaussian_theta_transformations
