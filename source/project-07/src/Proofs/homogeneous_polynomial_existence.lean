module
public import Proofs.nonzero_poly_existence
public import Proofs.frobenius_lift_filtration

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

theorem existence_of_homogeneous_polynomial_in_filtration : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      map_stab p _ K h ∈ span_product_submodule p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s₀, hs⟩ := witt_vector_matrix_bound
  refine ⟨s₀ + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  obtain ⟨κ, hκ⟩ := main_degree_bound_existence_graded_ideal_witt_constructions (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s₀)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr hp => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := exists_nonzero_in_gamma_set hP hP0
  have h_log_deriv_mem : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s₀)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_closed_sublevel_iff.1 (polynomial_degree_bound_graded_ideal_witt_constructions h1) a ha
    rw [mem_valuation_set_iff_val_eq.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (const_fin_fun 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ h_log_deriv_mem
  refine ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (filtration_membership_span_decomposition hγ (algebra_map_homogeneous_degree_bound (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := mem_derivative_graded_ideal_witt_constructions_3 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
