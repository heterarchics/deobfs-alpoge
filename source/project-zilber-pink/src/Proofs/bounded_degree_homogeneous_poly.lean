module
public import Proofs.nonzero_poly_existence
public import Proofs.frobenius_weighted_degree

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

theorem existence_bounded_degree_homogeneous_polynomial : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ),
      h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      conjugate_tau p _ K h ∈ span_product_submodule p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s, hs⟩ := existence_witt_vector_property
  refine ⟨s + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  have not_indep_x : ∀ i : Fin 2, 1 ≤ const_fin_fun 2 (m + 1) i := fun _ => Nat.succ_pos m
  obtain ⟨κ, hκ⟩ := bounded_degree_frobenius_approximation (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr h_field_prop => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨Q, γ, h_log_height_nonneg_2, hQ, h_one_minus_eps⟩ := nonzero_element_has_homogeneous_component hP hP0
  have hγ : γ ≤ ((2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h_log_height_nonneg_2
    have hle := mem_closed_sublevel_iff.1 (weighted_poly_set_bound_by_height hQ) a ha
    have heq := mem_gr_bner_basis_criterion.1 h_one_minus_eps a ha
    push_cast at hle ⊢
    linarith
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, hI⟩ :=
    hκ p h_field_prop K (Fin 2) (const_fin_fun 2 (m + 1)) Q γ not_indep_x (by simp) h_log_height_nonneg_2 h_one_minus_eps hγ
  refine ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, Submodule.span_mono ?_ (weighted_degree_span_characterization h_one_minus_eps (frobenius_preserves_homogeneity not_indep_x hh) hI)⟩
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  have hI' : 2 * (m + 1) * degree_2 p 1 I ≤ ((8 * (m + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast at hIc ⊢
    have hm0 : (0 : ℝ) ≤ 2 * (m + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hIc hm0]
  have hD := derivative_in_weighted_poly_set hQ hI'
  exact ⟨_, by exact_mod_cast hD, A, hA, rfl⟩

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
