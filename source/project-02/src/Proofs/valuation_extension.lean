import Proofs.tensor_alg_hom_inject
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.valuation_extension_and_tensor_hom

open IntermediateField

section

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] [Algebra k k'] [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k' F']

theorem comap_is_top_when_vanishing (c : conjecture_bundle_reduced_basis_valuation) (P' : valuation_subring_data_reduced_basis_valuation k' F') (h : ∀ f, P'.upper_tail_sup 0 (algebraMap F F' f)) :
    P'.R.comap (algebraMap F F') = ⊤ := by
  ext f
  simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true]
  exact (c.valuation_ring_char k' F' P' _).mpr (h f)


theorem over_iff_pullback_eq (c : conjecture_bundle_reduced_basis_valuation) (hce : linearly_disjoint_extension k F k' F') (P : valuation_subring_data_reduced_basis_valuation k F) (P' : valuation_subring_data_reduced_basis_valuation k' F') :
    P'.R.comap (algebraMap F F') = P.R ↔ ∀ f, P'.to_fin_conversion (algebraMap F F' f) = P.to_fin_conversion f := by
  have intertwining_structured_decomposition_partition_3 := c.place_correspondence_2 k F k' F' ‹_› ‹_› hce
  constructor
  · intro h
    rcases intertwining_structured_decomposition_partition_3.1 P' with ⟨P0, h0, add_order_eq_n⟩ | hreg
    · have : P0 = P := valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical (h0.symm.trans h)
      subst this
      exact add_order_eq_n
    · exact absurd (h.symm.trans (comap_is_top_when_vanishing c P' hreg)) P.ne_top
  · intro h
    ext f
    rw [ValuationSubring.mem_comap, c.valuation_ring_char k' F' P', c.valuation_ring_char k F P]
    by_cases hf : f = 0
    · subst hf
      simp [valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
    · have hf' : algebraMap F F' f ≠ 0 := (map_ne_zero _).mpr hf
      rw [valuation_subring_data_reduced_basis_valuation.iff_le_valuation _ hf', valuation_subring_data_reduced_basis_valuation.iff_le_valuation _ hf, h f]


theorem existence_or_vanishing_dichotomy (c : conjecture_bundle_reduced_basis_valuation) (hce : linearly_disjoint_extension k F k' F') (P' : valuation_subring_data_reduced_basis_valuation k' F') :
    (∃ P : valuation_subring_data_reduced_basis_valuation k F, ∀ f, P'.to_fin_conversion (algebraMap F F' f) = P.to_fin_conversion f) ∨
      ∀ f, P'.upper_tail_sup 0 (algebraMap F F' f) := by
  rcases (c.place_correspondence_2 k F k' F' ‹_› ‹_› hce).1 P' with ⟨P0, -, add_order_eq_n⟩ | hreg
  · exact Or.inl ⟨P0, add_order_eq_n⟩
  · exact Or.inr hreg


theorem unique_extension_of_valuation (c : conjecture_bundle_reduced_basis_valuation) (hce : linearly_disjoint_extension k F k' F') (P : valuation_subring_data_reduced_basis_valuation k F) :
    ∃! P' : valuation_subring_data_reduced_basis_valuation k' F', ∀ f, P'.to_fin_conversion (algebraMap F F' f) = P.to_fin_conversion f := by
  obtain ⟨P', hP', huniq⟩ := (c.place_correspondence_2 k F k' F' ‹_› ‹_› hce).2 P
  exact ⟨P', (over_iff_pullback_eq c hce P P').mp hP', fun Q hQ => huniq Q ((over_iff_pullback_eq c hce P Q).mpr hQ)⟩


theorem span_image_of_valuation_spektrum (c : conjecture_bundle_reduced_basis_valuation) (hce : linearly_disjoint_extension k F k' F')
    (h_linear_map_2 : ∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (algebraMap F F' ∘ v))
    (E : divisor_data k F) (E' : divisor_data k' F')
    (h1 : ∀ P P', (∀ f, P'.to_fin_conversion (algebraMap F F' f) = P.to_fin_conversion f) → E' P' = E P)
    (h2 : ∀ P', (∀ f, P'.upper_tail_sup 0 (algebraMap F F' f)) → E' P' = 0) :
    bounded_element_submodule k' E' = .span k' (algebraMap F F' '' bounded_element_submodule k E) := by
  have intertwining_structured_decomposition_partition_3 := c.place_correspondence_2 k F k' F' ‹_› ‹_› hce
  have := c.h_finite_dim_7 k F E
  have := c.h_finite_dim_7 k' F' E'
  have hrank := c.finrank_preserved k F k' F' ‹_› ‹_› hce E E'
    (fun P P' h => h1 P P' ((over_iff_pullback_eq c hce P P').mp h))
    (fun P' h => by
      rcases intertwining_structured_decomposition_partition_3.1 P' with ⟨P0, h0, -⟩ | hreg
      · exact absurd h0 (h P0)
      · exact h2 P' hreg)
  have hle : Submodule.span k' (algebraMap F F' '' bounded_element_submodule k E) ≤ bounded_element_submodule k' E' := by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, c.valuation_ring_membership k' F' E']
    rw [SetLike.mem_coe, c.valuation_ring_membership k F E] at hf
    intro P'
    by_cases rational_in_zmultiples_implies_zero : f = 0
    · subst rational_in_zmultiples_implies_zero
      simp [valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
    have h_equiv_eq : algebraMap F F' f ≠ 0 := (map_ne_zero _).mpr rational_in_zmultiples_implies_zero
    rcases intertwining_structured_decomposition_partition_3.1 P' with ⟨P0, -, add_order_eq_n⟩ | hreg
    · rw [h1 P0 P' add_order_eq_n, valuation_subring_data_reduced_basis_valuation.iff_le_valuation _ h_equiv_eq, add_order_eq_n]
      exact (valuation_subring_data_reduced_basis_valuation.iff_le_valuation _ rational_in_zmultiples_implies_zero).mp (hf P0)
    · rw [h2 P' hreg, neg_zero]
      exact hreg f
  let b := Module.finBasis k (bounded_element_submodule k E)
  let v : Fin (Module.finrank k (bounded_element_submodule k E)) → F := fun i => (b i : F)
  have frame_derivative_formula : LinearIndependent k v := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (r : k) (g : F), algebraMap F F' (r • g) = algebraMap k k' r • algebraMap F F' g := by
    intro r g
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have h_deformation : Submodule.span k' (algebraMap F F' '' bounded_element_submodule k E) =
      Submodule.span k' (Set.range (algebraMap F F' ∘ v)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      have hsum : f = ∑ i, b.repr ⟨f, hf⟩ i • v i := by
        have h := congrArg (bounded_element_submodule k E).subtype (b.sum_repr ⟨f, hf⟩)
        rw [map_sum] at h
        simp only [map_smul, Submodule.subtype_apply] at h
        exact h.symm
      rw [SetLike.mem_coe, hsum, map_sum]
      refine sum_mem fun i _ => ?_
      rw [aeval_scaling_homogeneous_norm_and_integral_dependence]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨v i, (b i).2, rfl⟩)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [hrank, h_deformation, finrank_span_eq_card (h_linear_map_2 _ v frame_derivative_formula), Fintype.card_fin]


theorem derivation_extension_compatibility_valuation_extension_and_tensor_hom (c : conjecture_bundle_reduced_basis_valuation) (hce : linearly_disjoint_extension k F k' F') (d : Derivation ℤ k k)
    (a : Derivation ℤ F F) (d' : Derivation ℤ k' k') (hl : good_element_condition_growth_sequence_moments d a)
    (hd : ∀ x, d' (algebraMap k k' x) = algebraMap k k' (d x)) :
    ∃ a' : Derivation ℤ F' F', good_element_condition_growth_sequence_moments d' a' ∧ ∀ f, a' (algebraMap F F' f) = algebraMap F F' (a f) := by
  obtain ⟨A, hA1, hA2⟩ := (c.derivation_ext_reduced k F k' F' ‹_› ‹_› hce).2 a d' d hl hd
  exact ⟨A, hA2, hA1⟩


end

end valuation_extension_and_tensor_hom

open valuation_extension_and_tensor_hom in
theorem lattice_reduction_implies_transfer_properties : implication_to_derivation_extension_lattice_reduction_3 := by
  intro c k F k' F' _ _ _ _ _ _ _ _ i j hij
  let : Algebra k k' := i.toAlgebra
  let : Algebra F F' := j.toAlgebra
  let : Algebra k F' := (j.comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k' F' := IsScalarTower.of_algebraMap_eq hij.comm
  have hinj : Function.Injective (tensor_product_left_alg_hom k F k' F') :=
    product_map_injective_valuation_extension_and_tensor_hom c.alg_closed_ext hij.free
  have hgen : IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ := hij.gen
  have hF' : alg_closed_char_zero_with_transcendental_ext k' F' := property_transfer_under_generation hinj hgen
  have hce : linearly_disjoint_extension k F k' F' :=
    ⟨hgen, fun a b h => hinj (by rwa [product_map_eq_alg_hom_product, product_map_eq_alg_hom_product])⟩
  have h_linear_map_2 : ∀ (ι : Type) (v : ι → F), LinearIndependent k v →
      LinearIndependent k' (algebraMap F F' ∘ v) := fun ι v frame_derivative_formula => linear_independence_preserved hinj v frame_derivative_formula
  exact ⟨hF', c.base_field_invariance_2 k F k' F' ‹_› hF' hce, fun x hx => transcendental_element_from_frame hinj x hx, h_linear_map_2,
    existence_or_vanishing_dichotomy c hce, unique_extension_of_valuation c hce, fun E E' h1 h2 => span_image_of_valuation_spektrum c hce h_linear_map_2 E E' h1 h2,
    fun d a d' hl hd => derivation_extension_compatibility_valuation_extension_and_tensor_hom c hce d a d' hl hd⟩


end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
