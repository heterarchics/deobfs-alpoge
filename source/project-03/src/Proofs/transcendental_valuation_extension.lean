module
public import Proofs.transcendental_spanning
public import Proofs.adjoin_polynomial_decomposition
public import Proofs.bivariate_expansion_degree
public import Proofs.transcendental_irreducible_poly
public import Proofs.monic_irreducible_transcendental
public import Proofs.transcendental_poly_relation
public import Proofs.valuation_subring_height_one
public import Proofs.derivation_valuation_transfer

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial
open scoped Polynomial.Bivariate
open NumberField IsDedekindDomain

section
variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [CharZero k]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [CharZero k] in
private theorem transcendental_pair_structure.power_basis_span_top {x y : L} {G : k[X][Y]} (h : transcendental_pair_structure x y G) :
    Submodule.span k⟮x⟯ (Set.range fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ)) = ⊤ := by
  obtain ⟨pb, hgen, hdim⟩ := h.power_basis_exists_linear_recurrence_and_polynomial_bounds
  have e : pb.dim = finrank k⟮x⟯ L := hdim.trans h.natDegree_eq
  have hs := pb.basis.span_eq
  rw [PowerBasis.coe_basis, hgen] at hs
  rw [← hs]
  congr 1
  ext f
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast e.symm j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast e j, rfl⟩

theorem transcendental_pair_structure.valuation_extension_existence_linear_recurrence_and_polynomial_bounds {x y : L} {G : k[X][Y]} (h : transcendental_pair_structure x y G) :
    ∃ T : Finset k, ∀ V : ValuationSubring k, (∀ a ∈ T, a ∈ V) →
      ∃ (index_degree sum_type_with_bool_pair : Type) (_ : Field index_degree) (_ : Field sum_type_with_bool_pair) (_ : Algebra index_degree sum_type_with_bool_pair) (_ : IsAlgClosed index_degree) (_ : transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair)
        (R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair), R.base_valuation_subring = V ∧
        (R.base_change_fiber_data x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ)) ∧ R.separating_element_data x ∧
        adjoin index_degree {R.reduce_element x, R.reduce_element y} = ⊤ ∧ genus_2 k L = genus_2 index_degree sum_type_with_bool_pair := by
  classical
  have quadratic_form_real_part_nonnegativity : 0 < G.natDegree := h.power_basis_setup_degree_positive
  have hnk : (G.natDegree : k) ≠ 0 := Nat.cast_ne_zero.2 quadratic_form_real_part_nonnegativity.ne'
  have hxs : dual_separation_condition k x :=
    finite_dim_implies_predicate h.transcendental h.adjoin_conjugate_ranges_is_top (by rw [← h.natDegree_eq]; exact hnk)
  have h_deformation := h.power_basis_span_top
  obtain ⟨T₁, hT₁⟩ := irreducible_preserved_over_subring h.monic h.irreducible
  obtain ⟨T₂, hT₂⟩ := extension_data_valuation_ring_integral_closure.transcendental_spanning_finite_set_equality hxs h_deformation
  let T₀ : Finset k := G.support.biUnion fun j => (G.coeff j).support.image (G.coeff j).coeff
  refine ⟨T₀ ∪ T₁ ∪ T₂ ∪ {(G.natDegree : k)⁻¹}, fun V hV => ?_⟩
  have hc : ∀ j i, (G.coeff j).coeff i ∈ V := by
    intro j i
    by_cases hj : j ∈ G.support
    · by_cases hi : i ∈ (G.coeff j).support
      · exact hV _ (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
          (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_image_of_mem _ hi⟩))))
      · rw [Polynomial.notMem_support_iff.1 hi]
        exact V.zero_mem
    · rw [Polynomial.notMem_support_iff.1 hj, Polynomial.coeff_zero]
      exact V.zero_mem
  have hinv : (G.natDegree : k)⁻¹ ∈ V := hV _ (by simp)
  let index_degree := IsLocalRing.ResidueField V
  have diophantine_approximation_property_holds_integral_extension_auto : IsAlgClosed index_degree := residue_field_alg_closed_dual_hensel_bounded_subring V
  let r : V →+* index_degree := IsLocalRing.residue V
  have hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1 := fun a => by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hl : G ∈ lifts (mapRingHom (algebraMap V k)) := (lifts_iff_coeff_lifts G).2 fun j => by
    obtain ⟨q, hq⟩ := (mem_lifts (G.coeff j)).1 ((lifts_iff_coeff_lifts (f := algebraMap V k) _).2 fun i => ⟨⟨_, hc j i⟩, rfl⟩)
    exact ⟨q, by rw [coe_mapRingHom, hq]⟩
  obtain ⟨G', hG', h_le_mul_2, h_g_2⟩ := lifts_and_natDegree_eq_and_monic hl h.monic
  have hirr : Irreducible (G'.map (mapRingHom r)) :=
    hT₁ V.toSubring (fun a ha => hV a (by simp [ha])) G' hG' index_degree r
  obtain ⟨sum_type_with_bool_pair, _, _, _, ξ, υ, hb⟩ := monic_irreducible_has_transcendental_pair_root (h_g_2.map (mapRingHom r)) hirr
  have h' : transcendental_pair_structure x y (G'.map (mapRingHom (algebraMap V k))) := by rw [hG']; exact h
  obtain ⟨R, h_vars_subset, -, hy_witness, hxr, hyr, factorial_divisibility_preservation⟩ :=
    valuation_extension_from_surjective_ring_map V r IsLocalRing.residue_surjective hr₀ h' hb
  have hgen : adjoin index_degree {R.reduce_element x, R.reduce_element y} = ⊤ := by
    rw [hxr, hyr]
    exact hb.adjoin_conjugate_ranges_is_top
  have hfr := factorial_divisibility_preservation.algebraic_power_basis_from_generator hy_witness hgen
  have hnb : (G.natDegree : index_degree) ≠ 0 := by
    intro h0
    have hu : (G.natDegree : V) * ⟨_, hinv⟩ = 1 :=
      Subtype.ext (by push_cast; exact mul_inv_cancel₀ hnk)
    have := congrArg r hu
    rw [map_mul, map_natCast, map_one] at this
    change (G.natDegree : index_degree) * _ = 1 at this
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have quadratic_form_bound_by_rank : dual_separation_condition index_degree (R.reduce_element x) := by
    rw [hxr]
    refine finite_dim_implies_predicate hb.transcendental hb.adjoin_conjugate_ranges_is_top ?_
    rw [← hb.natDegree_eq, h_g_2.natDegree_map, h_le_mul_2]
    exact hnb
  have hprim := factorial_divisibility_preservation.seminorm_transfer hxs quadratic_form_bound_by_rank
  have gen_bound : genus_2 k L = genus_2 index_degree sum_type_with_bool_pair :=
    hT₂ index_degree sum_type_with_bool_pair R hfr (fun a ha => by rw [h_vars_subset]; exact hV a (by simp [ha])) hprim
  exact ⟨index_degree, sum_type_with_bool_pair, inferInstance, inferInstance, inferInstance, diophantine_approximation_property_holds_integral_extension_auto, inferInstance, R, h_vars_subset, hfr, hprim, hgen,
    gen_bound⟩

end

variable {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsGalois F k]

variable (k L) in
theorem transcendental_valuation_extension_linear_recurrence_and_polynomial_bounds {x : K} (hx : Transcendental F x) {I : Type} [Finite I] {κ : I → Type}
    [∀ i, Finite (κ i)] {u : ∀ i, κ i → K} (hu : ∀ i, LinearIndependent F (u i)) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ l ∉ S,
      ∃ (index_degree sum_type_with_bool_pair : Type) (_ : Field index_degree) (_ : Field sum_type_with_bool_pair) (_ : Algebra index_degree sum_type_with_bool_pair) (_ : IsAlgClosed index_degree) (_ : transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair)
        (R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair), R.place_compatible l ∧ R.full_degree_preservation_over_subfield K ∧ R.separating_element_data (algebraMap K L x) ∧
        ∀ i, R.linear_independent_reductions fun a => algebraMap K L (u i a) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : Fintype I := Fintype.ofFinite I
  obtain ⟨y, G, hG⟩ := transcendental_pair_polynomial_relation k L hx
  obtain ⟨T, hT⟩ := hG.valuation_extension_existence_linear_recurrence_and_polynomial_bounds
  have h_deformation := hG.power_basis_span_top
  choose flow_relation h_mem_filter using fun i =>
    extension_data_valuation_ring_integral_closure.exists_finite_integral_set_linear_independent h_deformation (linear_independent_preserved_under_algebraMap k L (hu i))
  obtain ⟨S, hS⟩ := finite_set_in_valuation_subring F (T ∪ Finset.univ.biUnion flow_relation)
  refine ⟨S, fun l hl => ?_⟩
  obtain ⟨V, hV⟩ := height_one_gives_valuation_subring k l
  have hmem := hS l hl V hV
  obtain ⟨index_degree, sum_type_with_bool_pair, _, _, _, diophantine_approximation_property_holds_integral_extension_auto, _, R, h_vars_subset, hfr, hprim, hgen, gen_bound⟩ :=
    hT V fun a ha => hmem a (Finset.mem_union_left _ ha)
  refine ⟨index_degree, sum_type_with_bool_pair, inferInstance, inferInstance, inferInstance, diophantine_approximation_property_holds_integral_extension_auto, inferInstance, R, fun a => ?_,
    ⟨⟨x, hfr.transcendental_element⟩, gen_bound, ?_⟩, hprim, fun i => ?_⟩
  · rw [IsScalarTower.algebraMap_apply F k L, ← hV, ← h_vars_subset]
    rfl
  · rw [eq_top_iff, ← hgen]
    refine adjoin.mono _ _ _ ?_
    rintro _ (rfl | rfl)
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
  · refine h_mem_filter i index_degree sum_type_with_bool_pair R hfr fun a ha => ?_
    rw [h_vars_subset]
    exact hmem a (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
