module
public import Proofs.padic_coprime_factorization
public import Proofs.iterated_growth_size_bounds
public import Proofs.p_divisibility_property
public import Proofs.spectral_sequence_convergence

@[expose] public section

noncomputable section

open entropy_decomposition_determinant valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module bounded_height_framework.linear_recurrence_and_polynomial_bounds.witt_vector_length_two bounded_height_framework.V.algebraic_independence_bounding
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

theorem full_data_linear_recurrence_and_polynomial_bounds.validity_conditions_ring_homomorphism_compatibility.iterate_shift_property {s : graph_data_with_weight_condition} {ψ φ A : Type} [CommRing A] {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ A}
    {c : extended_structure_with_pivot s ψ φ} {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} (h : t.validity_conditions_ring_homomorphism_compatibility c) (hT : combined_properties_bundle_structure)
    (hs : s.model_bounded (G^[i] b)) (hc : c.model_bounded (G^[i] b)) (total_coeff_degree : t.model_bounded (trivial_size_measure A) (G^[i] b)) :
    has_p_divisibility_property (G^[i + 60] b) (t.curry_at_pair c) (t.summand_weight c) := by
  classical
  have hP : ∀ f, ∃ k ≤ G^[i + 50] b, ∀ (p : ℕ) [Fact p.Prime] (j j' : fiber_index_type s.σ.g) (m : ℕ),
      j.1.1 * m + j'.1.1 = p + 1 → ∃ r ∈ witt_filter_submodule p ((t.pair f).curry_at_pair t.base (c.first f) c.power) (k * p),
        ∀ (x : witt_vector_ring_hom p A) (C : core_data_structure t.base x), C.core_family_coeff j j' m = r x := fun f =>
    (h.pair f).prime_existence_with_valuation_bound hG c.power_pos hc.power hs total_coeff_degree.base (total_coeff_degree.pair f)
  choose bound_upper_root_height_bounds_3 root_height_bound build_W_prime_M_F_from_E using hP
  obtain ⟨khatri_rao_transpose, h_transpose, h_length_bound_4⟩ := h.p_adic_factorization_existence hG hT hs hc total_coeff_degree
  have hg := s.σ.two_le
  have h_compact_covering : s.σ.degree_param_map_ring_hom_group ≤ G^[i + 60] b := hG.up (hs.model.degree_param_bound hG) (by omega)
  have is_min_on_point : 4 * (8 * s.σ.g - 8) + 2 ≤ G^[i + 60] b := by
    have e1 : 4 * (8 * s.σ.g - 8) ≤ G^[i + 4] b :=
      hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 1) (by norm_num)) (eight_g_minus_eight_bound hG hs.model.genus_2)
    have e2 : 2 ≤ G^[i + 4] b := hG.iterate_bound_1000 (i := i + 2) (by norm_num)
    exact hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings e1 e2) (by omega)
  have opaque_proposition_trivial_proof : khatri_rao_transpose ≤ G^[i + 60] b := hG.up h_transpose (by omega)
  have hKP : ∀ f, bound_upper_root_height_bounds_3 f + 1 ≤ G^[i + 60] b := fun f => hG.up (hG.iterate_succ_strict_growth (root_height_bound f)) (by omega)
  intro p _ hp x₀
  have hpd : s.σ.degree_param_map_ring_hom_group < p := lt_of_le_of_lt h_compact_covering hp
  have hpn : 4 * (8 * s.σ.g - 8) + 2 < p := lt_of_le_of_lt is_min_on_point hp
  have hpT : khatri_rao_transpose < p := lt_of_le_of_lt opaque_proposition_trivial_proof hp
  obtain ⟨m, j, h1, h2, h3, h4⟩ :=
    decompose_p_as_linear (n := 4 * (8 * s.σ.g - 8)) (p := p) (by omega) (by omega)
  let w : valuation_subring_structure s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  let C : ∀ x : witt_vector_ring_hom p A, core_data_structure t.base x := fun x => Classical.choice (h.base.core_data_nonempty hpd x)
  obtain ⟨a, ha⟩ := (C x₀).core_family_coeff_nonzero h.base c.pivot_to_indexed_pair w (m := m) h1 h2
  refine ⟨fun x => (C x).core_family_coeff c.pivot_to_indexed_pair ⟨w, a⟩ m, ha, ?_⟩
  rintro (f | f)
  · obtain ⟨r, hr, hrx⟩ := build_W_prime_M_F_from_E f p c.pivot_to_indexed_pair ⟨w, a⟩ m h2
    refine ⟨ghost_var_zero p t.base.U ^ p * r, ?_, ?_⟩
    · have hU : t.base.U ∈ t.curry_at_pair c (.inl f) := Set.mem_insert _ _
      have hmem := mul_mem_filtration (pow_mem_filtration (generator_mem_filtration_one (p := p) hU) p) hr
      refine monotone_in_subset_and_degree subset_rfl ?_ hmem
      calc p * 1 + bound_upper_root_height_bounds_3 f * p = (bound_upper_root_height_bounds_3 f + 1) * p := by ring
        _ ≤ G^[i + 60] b * p := Nat.mul_le_mul_right          p (hKP f)
    · rw [show t.summand_weight c (.inl f) = t.base.h_coefficient_2 from rfl, ← mul_assoc, ← mul_pow, ← map_mul,
        mul_comm t.base.h_coefficient_2 t.base.U, h.base.h_inv, map_one, one_pow, one_mul]
      funext x
      exact hrx x (C x)
  · obtain ⟨r, hr, hrx⟩ := h_length_bound_4 p hpT f ⟨w, a⟩ m (show 4 * (8 * s.σ.g - 8) < j by omega) h2 C
    exact ⟨r, monotone_in_subset_and_degree subset_rfl (Nat.mul_le_mul_right p opaque_proposition_trivial_proof) hr, hrx⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
