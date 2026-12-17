import Proofs.graded_support_derivations

open MvPolynomial Finsupp entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
noncomputable section
namespace bounded_height_framework.weighted_degree_support

theorem el_implies_main_conjecture : homogeneous_component_existence_implies_main_conjecture := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := nonzero_element_has_homogeneous_component hP hP0
  have h_log_deriv_mem : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_closed_sublevel_iff.1 (weighted_poly_set_bound_by_height h1) a ha
    rw [mem_gr_bner_basis_criterion.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ h_log_deriv_mem
  refine ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (weighted_degree_span_characterization hγ (frobenius_preserves_homogeneity (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := derivative_in_weighted_poly_set h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end bounded_height_framework.weighted_degree_support
