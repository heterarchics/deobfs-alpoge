import Proofs.valuation_derivation_counterexample

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.full_equivalence_data

open smooth_proper_integral_curve AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

theorem reverse_commutes_with_injective_map {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) (p : R[X]) : (p.map f).reverse = p.reverse.map f := by
  unfold Polynomial.reverse
  rw [natDegree_map_eq_of_injective hf, reflect_map]

theorem formally_unramified_quotient_by_separable_poly {O : Type} [CommRing O] (b : O[X])
    (h : IsCoprime b (derivative b)) :
    Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {b, derivative b}) := by
  have htop : Ideal.span {b, derivative b} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    obtain ⟨u, v, huv⟩ := h
    rw [← huv]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have : Subsingleton (O[X] ⧸ Ideal.span {b, derivative b}) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  exact ⟨Module.subsingleton (O[X] ⧸ Ideal.span {b, derivative b}) _⟩

theorem rank_bound_for_differentials (hb : extended_structure_field_extension_valuation) (C : smooth_proper_integral_curve ℚ) (K : Type) [Field K] [Algebra ℚ K]
    (e : C.field ≃ₐ[ℚ] K) (hK : purely_transcendental ℚ K) (ω : Fin 3 → Ω[K⁄ℚ])
    (hli : LinearIndependent ℚ ω) (hω : ∀ i, ω i ∈ intermediate_submodule_field_extension_valuation ℚ K) : 3 ≤ C.genus_2 := by
  have hfg := hb.field_valuation_2
  have : FiniteDimensional ℚ (intermediate_submodule_field_extension_valuation ℚ K) := ((hfg ℚ K).2 hK).1
  have h3 : 3 ≤ Module.finrank ℚ (intermediate_submodule_field_extension_valuation ℚ K) := by
    have hl : LinearIndependent ℚ (fun i => (⟨ω i, hω i⟩ : intermediate_submodule_field_extension_valuation ℚ K)) :=
      LinearIndependent.of_comp (intermediate_submodule_field_extension_valuation ℚ K).subtype hli
    simpa using hl.fintype_card_le_finrank
  have hK' := ((hfg ℚ K).1 (Module.finrank ℚ (intermediate_submodule_field_extension_valuation ℚ K))).2 ⟨hK, rfl⟩
  have hC := (hb.matrix_power_relation_2 ℚ C.field K e _).1 hK'
  have strong_kernel_prop := ((hfg ℚ C.field).1 _).1 hC
  have hw := (hb.words' ℚ C).2.1
  unfold smooth_proper_integral_curve.genus_2
  rw [hw, strong_kernel_prop.2]
  exact h3

theorem main_theorem_alias_2 : five_hypothesis_implication_main_implication_chain_3 := by
  intro hb eventually_near_zero_2 subfield_membership h_intro_var_37 h_last_23
  obtain ⟨O, h_discrete_val_ring, a, hO, h2, h_nat_degree_bound_3, total_coeff_degree, h_degree_5, hsq, hom_app_property, hunr, hcop, bounded_integral_power_and_root, hc0, hc1⟩ := h_intro_var_37
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    subfield_membership (a.map O.subtype) h_degree_5 (by rw [h_nat_degree_bound_3.natDegree_map, total_coeff_degree])
  have hn1 : derivation_structure_main_implication_chain_3 O x a := eventually_near_zero_2 ℚ K O x y a h2 hd hsq
    ⟨a.natDegree, by rw [h_nat_degree_bound_3.coeff_natDegree]; exact isUnit_one⟩ hunr
  have hn2 : derivation_structure_main_implication_chain_3 O x⁻¹ a.reverse := eventually_near_zero_2 ℚ K O x⁻¹ (y / x ^ 4) a.reverse h2
    (by rw [← reverse_commutes_with_injective_map hinj]; exact hdr) hom_app_property
    ⟨0, by rw [coeff_zero_reverse, h_nat_degree_bound_3.leadingCoeff]; exact isUnit_one⟩
    (formally_unramified_quotient_by_separable_poly _ hcop)
  obtain ⟨C, 𝒳, h_coset_not_subset, t, i, ⟨e⟩, hiff⟩ := h_last_23 ℚ K O x a a.reverse hK hd.1 hn1 hn2 hcop
  refine ⟨C, O, 𝒳, h_coset_not_subset, t, i, hO, rank_bound_for_differentials hb C K e hK _ hli hreg, ?_, ?_⟩
  · rw [hiff]
    intro k _ _
    rw [Nat.cast_one, Set.encard_le_one_iff]
    rintro c d ⟨h_geom_decay_ne_zero, h_c_sq_bound_2⟩ ⟨h_mul_le_mul_16, h_norm_bound_26⟩
    rw [bounded_integral_power_and_root k c h_geom_decay_ne_zero h_c_sq_bound_2, bounded_integral_power_and_root k d h_mul_le_mul_16 h_norm_bound_26]
  · rw [hiff]
    intro h
    have h0 : (0 : IsLocalRing.ResidueField O) ∈
        {c : IsLocalRing.ResidueField O | aeval c a = 0 ∧ aeval c (derivative a) = 0} := by
      constructor
      · rw [← coeff_zero_eq_aeval_zero', IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.residue_eq_zero_iff]
        exact hc0
      · rw [← coeff_zero_eq_aeval_zero', IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.residue_eq_zero_iff, coeff_derivative]
        exact Ideal.mul_mem_right _ _ (by simpa using hc1)
    have hle := h (IsLocalRing.ResidueField O)
    have hempty := Set.encard_eq_zero.1 (nonpos_iff_eq_zero.1 (by simpa using hle))
    rw [hempty] at h0
    exact h0

end bounded_height_framework.scheme_height_bounds.full_equivalence_data
