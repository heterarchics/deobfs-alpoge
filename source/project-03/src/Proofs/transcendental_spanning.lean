module
public import Proofs.integral_closure_spanning
public import Proofs.polynomial_bound_transcendental
public import Proofs.transcendence_degree_valuation
public import Proofs.minimal_poly_frobenius_degree

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L : Type} [Field k] [Field L] [Algebra k L] {ι : Type} [Fintype ι] {x : L} {y : ι → L}

theorem valuation_bound_on_linear_combination [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] {index_degree sum_type_with_bool_pair : Type} [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
    [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair} (hP : R.separating_element_data x) {t : L} (ht : R.transcendental_reduction_element t) {n : ℕ}
    {a b : Fin n → L} (ha : ∀ i, a i ∈ bounded_lift_subalgebra k t) (hb : ∀ i, b i ∈ bounded_lift_subalgebra k t)
    (a_not_mem_w : ∀ i, a i ∈ R.W) (h_presheaf_map : ∀ i, b i ∈ R.W) {Q : place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair} (hQ : Q.1 (R.reduce_element t) ≤ 1) :
    Q.1 (R.reduce_element (∑ i, a i * dual_derivation k x (b i))) ≤ WithZero.exp (finsupp_valuation index_degree (R.reduce_element x) Q) := by
  rw [coeff_finset_sum_derivation_preserves_valuation_lt_one_group fun i _ => mul_mem (a_not_mem_w i) (hP.h_derivative_in_w _ (h_presheaf_map i))]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [coeff_mul_2 (a_not_mem_w i) (hP.h_derivative_in_w _ (h_presheaf_map i)), hP.witte_deriv_comm _ (h_presheaf_map i), map_mul]
  exact mul_le_of_le_one_of_le (ht.ring_hom_preserves_membership (ha i) Q hQ)
    (polynomial_bound_via_exponential hP.frobenius_coeffs (ht.ring_hom_preserves_membership (hb i) Q hQ))

theorem transcendental_spanning_finite_set_equality [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] (hx : dual_separation_condition k x)
    (hy : Submodule.span k⟮x⟯ (Set.range y) = ⊤) :
    ∃ T : Finset k, ∀ (index_degree sum_type_with_bool_pair : Type) [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair]
      (R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair), R.base_change_fiber_data x y → (∀ a ∈ T, a ∈ R.base_valuation_subring) → R.separating_element_data x →
        genus_2 k L = genus_2 index_degree sum_type_with_bool_pair := by
  classical
  let e := Module.finBasis k (bounded_element_submodule (finsupp_valuation k x))
  let u : Fin (finrank k (bounded_element_submodule (finsupp_valuation k x))) → L := fun i => (e i : L)
  have hu : LinearIndependent k u := e.linearIndependent.map' _ (bounded_element_submodule (finsupp_valuation k x)).ker_subtype
  have hmem : ∀ i, u i ∈ bounded_element_submodule (finsupp_valuation k x) := fun i => (e i).2
  have hxi : Transcendental k x⁻¹ := fun h => hx.1 (IsAlgebraic.inv_iff.1 h)
  choose n a b ha hb hab using fun i => ideal_element_finite_sum hx hx.1 (hmem i)
  choose n' a' b' ha' hb' hab' using fun i => ideal_element_finite_sum hx hxi (hmem i)
  obtain ⟨T₁, hT₁⟩ := exists_finite_integral_set_linear_independent hy hu
  let s : Finset L := Finset.univ.biUnion fun i =>
    (Finset.univ.image (a i) ∪ Finset.univ.image (b i)) ∪ (Finset.univ.image (a' i) ∪ Finset.univ.image (b' i))
  obtain ⟨T₂, hT₂⟩ := exists_finite_integral_set_spanning hy s
  refine ⟨T₁ ∪ T₂, fun index_degree sum_type_with_bool_pair _ _ _ _ _ R hF hT hP => le_antisymm ?_ hF.transcendental_element.transcendence_degree_le⟩
  have hO := hT₁ index_degree sum_type_with_bool_pair R hF fun c hc => hT c (Finset.mem_union_left _ hc)
  have hW := hT₂ index_degree sum_type_with_bool_pair R hF fun c hc => hT c (Finset.mem_union_right _ hc)
  have h_sym_in_implies : ∀ i, ∀ {f : L}, f ∈ (Finset.univ.image (a i) ∪ Finset.univ.image (b i)) ∪
      (Finset.univ.image (a' i) ∪ Finset.univ.image (b' i)) → f ∈ s :=
    fun i _ hf => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hf⟩
  have hasFDeriv_im_of_hasDerivAt : ∀ {m : ℕ} {g : Fin m → L} (j : Fin m), g j ∈ Finset.univ.image g :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hs : ∀ i, (∀ j, a i j ∈ R.W) ∧ (∀ j, b i j ∈ R.W) ∧ (∀ j, a' i j ∈ R.W) ∧ (∀ j, b' i j ∈ R.W) :=
    fun i => ⟨fun j => hW _ (h_sym_in_implies i (Finset.mem_union_left _ (Finset.mem_union_left _ (hasFDeriv_im_of_hasDerivAt j)))),
      fun j => hW _ (h_sym_in_implies i (Finset.mem_union_left _ (Finset.mem_union_right _ (hasFDeriv_im_of_hasDerivAt j)))),
      fun j => hW _ (h_sym_in_implies i (Finset.mem_union_right _ (Finset.mem_union_left _ (hasFDeriv_im_of_hasDerivAt j)))),
      fun j => hW _ (h_sym_in_implies i (Finset.mem_union_right _ (Finset.mem_union_right _ (hasFDeriv_im_of_hasDerivAt j))))⟩
  have hres : ∀ i, R.reduce_element (u i) ∈ bounded_element_submodule (finsupp_valuation index_degree (R.reduce_element x)) := by
    intro i Q
    by_cases hQ : Q.1 (R.reduce_element x) ≤ 1
    · rw [hab i]
      exact valuation_bound_on_linear_combination hP hF.transcendental_element (ha i) (hb i) (hs i).1 (hs i).2.1 hQ
    · have hQ' : Q.1 (R.reduce_element x⁻¹) ≤ 1 := by
        rw [valuation_of_inverse_derivation_preserves_valuation_lt_one_group, map_inv₀]
        exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hQ))
      rw [hab' i]
      exact valuation_bound_on_linear_combination hP hF.transcendental_element.inv_2 (ha' i) (hb' i) (hs i).2.2.1 (hs i).2.2.2 hQ'
  have hli : LinearIndependent index_degree fun i => (⟨R.reduce_element (u i), hres i⟩ : bounded_element_submodule (finsupp_valuation index_degree (R.reduce_element x))) :=
    LinearIndependent.of_comp (bounded_element_submodule (finsupp_valuation index_degree (R.reduce_element x))).subtype hO.linearIndependent
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have h1 := (minimal_polynomial_degree_and_separability hx).2
  have h2 := (minimal_polynomial_degree_and_separability hP.frobenius_coeffs).2
  unfold bounded_dimension at h1 h2
  omega

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
