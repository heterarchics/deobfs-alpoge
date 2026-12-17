module
public import Proofs.ideal_membership_factorization
public import Proofs.total_degree_preservation

@[expose] public section

noncomputable section

open entropy_decomposition_determinant valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module bounded_height_framework.linear_recurrence_and_polynomial_bounds.witt_vector_length_two
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

theorem full_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.coefficient_valuation_property {s : graph_data_with_weight_condition} {ψ φ A : Type} [Finite ψ] [Finite φ] [CommRing A]
    {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ A} {c : extended_structure_with_pivot s ψ φ} (h : t.validity_conditions_ring_homomorphism_compatibility c) (hT : combined_properties_bundle_structure) :
    def_approximation_property_linear_recurrence_and_polynomial_bounds (t.curry_at_pair c) (t.summand_weight c) := by
  classical
  have hP : ∀ f, ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (i j : fiber_index_type s.σ.g) (m : ℕ), i.1.1 * m + j.1.1 = p + 1 →
      ∃ r ∈ witt_filter_submodule p ((t.pair f).curry_at_pair t.base (c.first f) c.power) (k * p), ∀ (x : witt_vector_ring_hom p A)
        (C : core_data_structure t.base x), C.core_family_coeff i j m = r x := fun f => (h.pair f).zmodq_module_extension c.power_pos
  choose bound_upper_root_height_bounds_3 build_W_prime_M_F_from_E using hP
  obtain ⟨khatri_rao_transpose, h_length_bound_5⟩ := h.ideal_membership_factorization hT
  let _ : Fintype ψ := Fintype.ofFinite ψ
  have hg := s.σ.two_le
  refine ⟨max s.σ.degree_param_map_ring_hom_group (max (4 * (8 * s.σ.g - 8) + 2) (max khatri_rao_transpose (Finset.univ.sup bound_upper_root_height_bounds_3 + 1))), ?_⟩
  intro p _ hp x₀
  have hpd : s.σ.degree_param_map_ring_hom_group < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpn : 4 * (8 * s.σ.g - 8) + 2 < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hp
  have hpT : khatri_rao_transpose < p := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp
  have hpP : Finset.univ.sup bound_upper_root_height_bounds_3 + 1 < p :=
    lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hp
  set K := max s.σ.degree_param_map_ring_hom_group (max (4 * (8 * s.σ.g - 8) + 2) (max khatri_rao_transpose (Finset.univ.sup bound_upper_root_height_bounds_3 + 1))) with hK
  obtain ⟨m, j, h1, h2, h3, h4⟩ :=
    decompose_p_as_linear (n := 4 * (8 * s.σ.g - 8)) (p := p) (by omega) (by omega)
  let w : valuation_subring_structure s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  let C : ∀ x : witt_vector_ring_hom p A, core_data_structure t.base x := fun x => Classical.choice (h.base.core_data_nonempty hpd x)
  obtain ⟨a, ha⟩ := (C x₀).core_family_coeff_nonzero h.base c.pivot_to_indexed_pair w (m := m) h1 h2
  refine ⟨fun x => (C x).core_family_coeff c.pivot_to_indexed_pair ⟨w, a⟩ m, ha, ?_⟩
  rintro (f | f)
  · obtain ⟨r, hr, hrx⟩ := build_W_prime_M_F_from_E f p c.pivot_to_indexed_pair ⟨w, a⟩ m h2
    refine ⟨lift_to_power_ring p t.base.U ^ p * r, ?_, ?_⟩
    · have hU : t.base.U ∈ t.curry_at_pair c (.inl f) := Set.mem_insert _ _
      have hmem := mul_mem_filtration (pow_mem_filtration (generator_mem_filtration_one (p := p) hU) p) hr
      refine monotone_in_subset_and_degree subset_rfl ?_ hmem
      have hf : bound_upper_root_height_bounds_3 f ≤ Finset.univ.sup bound_upper_root_height_bounds_3 := Finset.le_sup (Finset.mem_univ f)
      have hk : bound_upper_root_height_bounds_3 f + 1 ≤ K := by
        rw [hK]
        exact (Nat.add_le_add_right hf 1).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      calc p * 1 + bound_upper_root_height_bounds_3 f * p = (bound_upper_root_height_bounds_3 f + 1) * p := by ring
        _ ≤ K * p := Nat.mul_le_mul_right p hk
    · rw [show t.summand_weight c (.inl f) = t.base.h_coefficient_2 from rfl, ← mul_assoc, ← mul_pow, ← map_mul,
        mul_comm t.base.h_coefficient_2 t.base.U, h.base.h_inv_2, map_one, one_pow, one_mul]
      funext x
      exact hrx x (C x)
  · obtain ⟨r, hr, hrx⟩ := h_length_bound_5 p hpT f ⟨w, a⟩ m (show 4 * (8 * s.σ.g - 8) < j by omega) h2 C
    have hk : khatri_rao_transpose ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨r, monotone_in_subset_and_degree subset_rfl (Nat.mul_le_mul_right p hk) hr, hrx⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
