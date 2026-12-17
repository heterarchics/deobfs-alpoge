module
public import Proofs.valuation_heights_kahler
public import Proofs.poly_fraction_ring_map
public import Proofs.adjoin_eval_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Polynomial IntermediateField bounded_height_framework.valuation_transcendence_main bounded_height_framework.V

namespace valuation_specialization_lift

section Point
variable {k F : Type} [Field k] [Field F] (z : valuation_data_diophantine_approximation_framework_2 k F)

theorem val_coe_eq_phi (u : z.A) : z.val u = z.φ u := by
  simp [valuation_data_diophantine_approximation_framework_2.val]

theorem spec_map_poly_compat (B : z.A[X]) : lift_polynomial_heights_valuations_kahler z (B.map z.A.subtype) = B.map z.φ := by
  ext j
  simp only [lift_polynomial_heights_valuations_kahler, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, coeff_map]
  split_ifs with h
  · exact val_coe_eq_phi z _
  · have h0 : B.coeff j = 0 := Subtype.val_injective (by simpa using h)
    rw [h0, map_zero]

theorem spec_map_bivariate_poly_compat (T : z.A[X][X]) : spec z (T.map (mapRingHom z.A.subtype)) = T.map (mapRingHom z.φ) := by
  ext1 j
  simp only [spec, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, coeff_map,
    coe_mapRingHom]
  split_ifs with h
  · exact spec_map_poly_compat z _
  · have h0 : T.coeff j = 0 := map_injective _ Subtype.val_injective (by simpa using h)
    rw [h0, Polynomial.map_zero]

theorem spec_nat_degree_le (G : k[X][X]) : (spec z G).natDegree ≤ G.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp i hi)

variable {z} {S : Finset k} (hS : ∀ s ∈ S, s ≠ 0) (hA : ∀ s ∈ S, s ∈ z.A) (hinv : ∀ s ∈ S, s⁻¹ ∈ z.A)

include hA in
theorem exists_lift_poly_from_support [DecidableEq k] {T : k[X][X]} (hT : adjoin_eval_coefficients.coeff_support_finset T ⊆ S) :
    ∃ T' : z.A[X][X], T'.map (mapRingHom z.A.subtype) = T :=
  adjoin_eval_coefficients.exists_lift_poly_from_support _ T fun j i => by
    by_cases h0 : (T.coeff j).coeff i = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · exact ⟨⟨_, hA _ (hT (adjoin_eval_coefficients.nonzero_coefficient_in_finset h0))⟩, rfl⟩

include hA in
theorem lifting_additive_map [DecidableEq k] {p : k[X]} (hp : adjoin_eval_coefficients.coeff_support_finset (C p) ⊆ S) :
    ∃ p' : z.A[X], p'.map z.A.subtype = p := by
  obtain ⟨T, hT⟩ := exists_lift_poly_from_support hA hp
  refine ⟨T.coeff 0, ?_⟩
  have := congrArg (fun T => T.coeff 0) hT
  simpa [coeff_map] using this

include hS hinv in
theorem phi_nonzero_on_S {u : z.A} (hu : (u : k) ∈ S) : z.φ u ≠ 0 := by
  have h1 : u * ⟨_, hinv _ hu⟩ = 1 := Subtype.ext (by simpa using mul_inv_cancel₀ (hS _ hu))
  intro h0
  have := congrArg z.φ h1
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

include hS hinv in
theorem leading_coeff_phi_nonzero_poly [DecidableEq k] {p : k[X]} {p' : z.A[X]} (h : p'.map z.A.subtype = p) (hp : p ≠ 0)
    (hsub : adjoin_eval_coefficients.coeff_support_finset (C p) ⊆ S) : z.φ p'.leadingCoeff ≠ 0 := by
  apply phi_nonzero_on_S hS hinv
  have hl : (p'.leadingCoeff : k) = p.leadingCoeff := by
    rw [← h, leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  rw [hl]
  have hmem := adjoin_eval_coefficients.nonzero_coefficient_in_finset (P := C p) (j := 0) (i := p.natDegree)
    (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hp)
  rw [coeff_C_zero] at hmem
  exact hsub hmem

include hS hinv in
theorem leading_coeff_phi_nonzero_bivariate [DecidableEq k] {T : k[X][X]} {T' : z.A[X][X]}
    (h : T'.map (mapRingHom z.A.subtype) = T) (hT : T ≠ 0) (hsub : adjoin_eval_coefficients.coeff_support_finset T ⊆ S) :
    z.φ T'.leadingCoeff.leadingCoeff ≠ 0 := by
  apply phi_nonzero_on_S hS hinv
  have hl : (T'.leadingCoeff.leadingCoeff : k) = T.leadingCoeff.leadingCoeff := by
    rw [← h, leadingCoeff_map_of_injective (map_injective _ Subtype.val_injective), coe_mapRingHom,
      leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  rw [hl]
  exact hsub (adjoin_eval_coefficients.nonzero_coefficient_in_finset (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hT)))

end Point

theorem map_poly_nonzero_of_leading_coeff {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) {p : R[X]}
    (h : f p.leadingCoeff ≠ 0) : p.map f ≠ 0 := fun h0 => h (by rw [leadingCoeff, ← coeff_map, h0, coeff_zero])

theorem valuation_admits_inverses {k F : Type} [Field k] [Field F] [DecidableEq k] {z : valuation_data_diophantine_approximation_framework_2 k F} {S : Finset k}
    (h : has_basis_decomposition z (S ∪ S.image (·⁻¹))) : (∀ s ∈ S, s ∈ z.A) ∧ ∀ s ∈ S, s⁻¹ ∈ z.A :=
  ⟨fun s hs => h.1 s (Finset.mem_union_left _ hs),
    fun _ hs => h.1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))⟩

theorem sl2_bruhat_decomposition {k : Type} [Field k] (G : k[X][X]) (hpos : 0 < G.natDegree)
    (hirr : ¬ Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))) :
    ∃ (A B : k[X][X]) (d : k[X]), d ≠ 0 ∧ 0 < A.natDegree ∧ 0 < B.natDegree ∧ A * B = C d * G := by
  set ψ := algebraMap k[X] (FractionRing k[X]) with hψ
  have hinj : Function.Injective ψ := IsFractionRing.injective _ _
  have hS : ∀ s : FractionRing k[X], ∃ m ∈ nonZeroDivisors k[X], ψ m * s ∈ Set.range ψ := by
    intro s
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors k[X]) s
    exact ⟨b, b.2, a, by rw [mul_comm]; exact hab.symm⟩
  have total_coeff_degree : (G.map ψ).natDegree = G.natDegree := natDegree_map_eq_of_injective hinj G
  have hunit : ¬ IsUnit (G.map ψ) := fun h => by
    rw [natDegree_eq_zero_of_isUnit h] at total_coeff_degree; omega
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, G.map ψ = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
    rw [irreducible_iff] at hirr; push Not at hirr; exact hirr hunit
  have hP0 : G.map ψ ≠ 0 := fun h => by rw [h, natDegree_zero] at total_coeff_degree; omega
  have ha0 : a ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, zero_mul])
  have corollary_Q : b ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, mul_zero])
  obtain ⟨α, hα, hA⟩ := fraction_ring_polynomial_maps.exists_mul_mem_lifts_of_submonoid_condition _ _ hS a
  obtain ⟨β, hβ, hB⟩ := fraction_ring_polynomial_maps.exists_mul_mem_lifts_of_submonoid_condition _ _ hS b
  obtain ⟨A, hA⟩ := (mem_lifts _).1 hA
  obtain ⟨B, hB⟩ := (mem_lifts _).1 hB
  have h_minus_endo_mem : A.natDegree = a.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj A, hA,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hα))]
  have pairing_eq_n : B.natDegree = b.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj B, hB,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hβ))]
  refine ⟨A, B, α * β, mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ),
    h_minus_endo_mem ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit ha0 ha),
    pairing_eq_n ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit corollary_Q hb), ?_⟩
  apply map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, hA, hB, Polynomial.map_C, hab, map_mul, C_mul]
  ring

open adjoin_eval_coefficients in
theorem no_specialization_to_algebraically_independent {k : Type} [Field k] {G A B : k[X][X]} {d : k[X]} (hd : d ≠ 0) (hA : 0 < A.natDegree)
    (hB : 0 < B.natDegree) (hAB : A * B = C d * G) : ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F]
      (z : valuation_data_diophantine_approximation_framework_2 k F), has_basis_decomposition z Γ → ∀ (K : Type) [Field K] [Algebra F K] (t y : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K →
        ¬ entropy_axioms_full (spec z G) t y := by
  classical
  set S := coeff_support_finset A ∪ coeff_support_finset B ∪ coeff_support_finset (C d) ∪ coeff_support_finset G with h_s_def_2
  have hS : ∀ s ∈ S, s ≠ 0 := by
    intro s hs
    simp only [h_s_def_2, Finset.mem_union] at hs
    rcases hs with ((h | h) | h) | h <;> exact coefficients_in_finset_are_nonzero h
  refine ⟨S ∪ S.image (·⁻¹), fun F _ _ z hz K _ _ t y _ hM => ?_⟩
  obtain ⟨h_det_eq, hinv⟩ := valuation_admits_inverses hz
  have hsA : coeff_support_finset A ⊆ S := fun s hs => by simp [h_s_def_2, hs]
  have hsB : coeff_support_finset B ⊆ S := fun s hs => by simp [h_s_def_2, hs]
  have theorem_aux : coeff_support_finset (C d) ⊆ S := fun s hs => by simp [h_s_def_2, hs]
  have hsG : coeff_support_finset G ⊆ S := fun s hs => by simp [h_s_def_2, hs]
  obtain ⟨A', hA'⟩ := exists_lift_poly_from_support h_det_eq hsA
  obtain ⟨B', hB'⟩ := exists_lift_poly_from_support h_det_eq hsB
  obtain ⟨d', hd'⟩ := lifting_additive_map h_det_eq theorem_aux
  obtain ⟨G', hG'⟩ := exists_lift_poly_from_support h_det_eq hsG
  have gaussian_embedding_property : Function.Injective (Polynomial.map z.A.subtype) := map_injective _ Subtype.val_injective
  have hinj : Function.Injective (Polynomial.map (mapRingHom z.A.subtype)) := map_injective _ gaussian_embedding_property
  have fiber_product_construction : A' * B' = C d' * G' := hinj (by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, hA', hB', hd', hG', hAB])
  rw [← hG', spec_map_bivariate_poly_compat] at hM
  have h_val_nonneg : A'.natDegree = A.natDegree := by rw [← hA', natDegree_map_eq_of_injective gaussian_embedding_property]
  have d_le_b : B'.natDegree = B.natDegree := by rw [← hB', natDegree_map_eq_of_injective gaussian_embedding_property]
  exact fraction_ring_polynomial_maps.no_common_root_after_factorization z.φ fiber_product_construction (h_val_nonneg ▸ hA) (d_le_b ▸ hB)
    (leading_coeff_phi_nonzero_poly hS hinv hd' hd theorem_aux)
    (leading_coeff_phi_nonzero_bivariate hS hinv hA' (ne_zero_of_natDegree_gt hA) hsA)
    (leading_coeff_phi_nonzero_bivariate hS hinv hB' (ne_zero_of_natDegree_gt hB) hsB) t y hM

open adjoin_eval_coefficients in
theorem no_specialization_from_non_trivial_extension {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}
    (hM : entropy_axioms_full G t y) (hnc : ¬ transcendental_extension_with_trivial_residues_heights_valuations_kahler k K) : ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F]
      (z : valuation_data_diophantine_approximation_framework_2 k F), has_basis_decomposition z Γ → ∀ (K' : Type) [Field K'] [Algebra F K'] (t' y' : K'), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K' →
        ¬ entropy_axioms_full (spec z G) t' y' := by
  classical
  obtain ⟨x, gen_is_alg, not_in_vanishing⟩ : ∃ x : K, IsAlgebraic k x ∧ ∀ c, algebraMap k K c ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨t, hM.transcendental, finite_dimensional_extension_adjoin_eval_coefficients hM⟩, hcon⟩
  obtain ⟨μ, hμ0, h_aeval_nonzero⟩ := gen_is_alg
  obtain ⟨P, b, corollary_Q, hPdeg, hPx⟩ := exists_low_degree_representing_element hM x
  obtain ⟨E, Q, h_e_eq_zero, h_adjoin_le_q⟩ := vanishing_poly_divides_minimal_up_to_scalar hM (H := of_level_set_bound μ P b μ.natDegree)
    (by rw [homogenize_eval_scales μ P b le_rfl hPx, h_aeval_nonzero, mul_zero])
  have hPb : ∀ c, P ≠ C (C c * b) := by
    rintro c rfl
    apply not_in_vanishing c
    have hb' := aeval_t_nonzero hM.transcendental corollary_Q
    rw [eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C] at hPx
    exact mul_right_cancel₀ hb' (hPx.trans (mul_comm _ _))
  obtain ⟨j, i, hw⟩ := nonconstant_coefficient_existence corollary_Q hPb
  set S := coeff_support_finset P ∪ coeff_support_finset (C b) ∪ coeff_support_finset (C μ) ∪ coeff_support_finset (C E) ∪ coeff_support_finset Q ∪ coeff_support_finset G ∪
    {cross_coefficient_expression P b j i b.natDegree} with h_s_def_2
  have hS : ∀ s ∈ S, s ≠ 0 := by
    intro s hs
    simp only [h_s_def_2, Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with (((((h | h) | h) | h) | h) | h) | h
    all_goals first
      | exact coefficients_in_finset_are_nonzero h
      | (subst h; exact hw)
  refine ⟨S ∪ S.image (·⁻¹), fun F _ _ z hz K' _ _ t' y' h_separation hM' => ?_⟩
  obtain ⟨h_det_eq, hinv⟩ := valuation_admits_inverses hz
  have hsP : coeff_support_finset P ⊆ S := fun s hs => by simp [h_s_def_2, hs]
  have quadratic_form_bound_by_rank : coeff_support_finset (C b) ⊆ S := fun s hs => by simp [h_s_def_2, hs]
  have hsμ : coeff_support_finset (C μ) ⊆ S := fun s hs => by simp [h_s_def_2, hs]
  have h_witness : coeff_support_finset (C E) ⊆ S := fun s hs => by simp [h_s_def_2, hs]
  have h_s_q_le_eta : coeff_support_finset Q ⊆ S := fun s hs => by simp [h_s_def_2, hs]
  have hsG : coeff_support_finset G ⊆ S := fun s hs => by simp [h_s_def_2, hs]
  obtain ⟨P', hP'⟩ := exists_lift_poly_from_support h_det_eq hsP
  obtain ⟨Q', hQ'⟩ := exists_lift_poly_from_support h_det_eq h_s_q_le_eta
  obtain ⟨G', hG'⟩ := exists_lift_poly_from_support h_det_eq hsG
  obtain ⟨b', hb'⟩ := lifting_additive_map h_det_eq quadratic_form_bound_by_rank
  obtain ⟨μ', hμ'⟩ := lifting_additive_map h_det_eq hsμ
  obtain ⟨E', h_k_exists_2⟩ := lifting_additive_map h_det_eq h_witness
  have gaussian_embedding_property : Function.Injective (Polynomial.map z.A.subtype) := map_injective _ Subtype.val_injective
  have hinj : Function.Injective (Polynomial.map (mapRingHom z.A.subtype)) := map_injective _ gaussian_embedding_property
  have fiber_product_construction : C E' * of_level_set_bound μ' P' b' μ.natDegree = G' * Q' := by
    apply hinj
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, weighted_polynomial_sum_map_commutes, coe_mapRingHom, h_k_exists_2, hμ', hP', hb', hG', hQ',
      h_adjoin_le_q]
  rw [← hG', spec_map_bivariate_poly_compat] at hM'
  have h_lift_compat := map_poly_nonzero_of_leading_coeff _ (leading_coeff_phi_nonzero_poly hS hinv h_k_exists_2 h_e_eq_zero h_witness)
  have h_second_component := map_poly_nonzero_of_leading_coeff _ (leading_coeff_phi_nonzero_poly hS hinv hb' corollary_Q quadratic_form_bound_by_rank)
  have h_intro_18 := map_poly_nonzero_of_leading_coeff _ (leading_coeff_phi_nonzero_poly hS hinv hμ' hμ0 hsμ)
  have map_is_unit := map_poly_nonzero_of_leading_coeff _
    (leading_coeff_phi_nonzero_bivariate hS hinv hG' (ne_zero_of_natDegree_gt hM.natDegree_pos) hsG)
  have find_spec_prop : (G'.map (mapRingHom z.φ)).natDegree = G.natDegree := by
    rw [natDegree_map_of_leadingCoeff_ne_zero _ map_is_unit, ← hG',
      natDegree_map_eq_of_injective (by rw [coe_mapRingHom]; exact gaussian_embedding_property)]
  have h_level_set : C (E'.map z.φ) * of_level_set_bound (μ'.map z.φ) (P'.map (mapRingHom z.φ)) (b'.map z.φ) μ.natDegree =
      G'.map (mapRingHom z.φ) * Q'.map (mapRingHom z.φ) := by
    have := congrArg (Polynomial.map (mapRingHom z.φ)) fiber_product_construction
    rwa [Polynomial.map_mul, Polynomial.map_mul, map_C, weighted_polynomial_sum_map_commutes, coe_mapRingHom] at this
  have homogeneous_form_eval_diophantine_approximation_main_2 := congrArg (fun T => T.eval₂ (aeval t').toRingHom y') h_level_set
  simp only [eval₂_mul, eval₂_C, hM'.root, zero_mul] at homogeneous_form_eval_diophantine_approximation_main_2
  have hbt := aeval_t_nonzero hM'.transcendental h_second_component
  set x' := (P'.map (mapRingHom z.φ)).eval₂ (aeval t').toRingHom y' / aeval t' (b'.map z.φ)
  have hx' : (P'.map (mapRingHom z.φ)).eval₂ (aeval t').toRingHom y' = aeval t' (b'.map z.φ) * x' :=
    (mul_div_cancel₀ _ hbt).symm
  have h_measure : (μ'.map z.φ).natDegree ≤ μ.natDegree :=
    natDegree_map_le.trans (by rw [← hμ', natDegree_map_eq_of_injective Subtype.val_injective])
  rw [homogenize_eval_scales _ _ _ h_measure hx'] at homogeneous_form_eval_diophantine_approximation_main_2
  have bounded_integral_power_and_root : aeval x' (μ'.map z.φ) = 0 := by
    rcases mul_eq_zero.mp homogeneous_form_eval_diophantine_approximation_main_2 with h | h
    · exact absurd h (aeval_t_nonzero hM'.transcendental h_lift_compat)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ hbt)
      · exact h
  obtain ⟨c, hc⟩ := h_separation.2 x' ⟨μ'.map z.φ, h_intro_18, bounded_integral_power_and_root⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : P'.map (mapRingHom z.φ) - C (C c * b'.map z.φ) = 0 := by
    apply eval_X_zero_implies_zero hM'
    · calc (P'.map (mapRingHom z.φ) - C (C c * b'.map z.φ)).natDegree
          ≤ max (P'.map (mapRingHom z.φ)).natDegree (C (C c * b'.map z.φ)).natDegree := natDegree_sub_le _ _
        _ = (P'.map (mapRingHom z.φ)).natDegree := by rw [natDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ P'.natDegree := natDegree_map_le
        _ = P.natDegree := by rw [← hP', natDegree_map_eq_of_injective gaussian_embedding_property]
        _ < G.natDegree := hPdeg
        _ = (G'.map (mapRingHom z.φ)).natDegree := find_spec_prop.symm
    · rw [eval₂_sub, eval₂_C, hx', ← hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
      ring
  have hmem : ((cross_coefficient_expression P' b' j i b.natDegree : z.A) : k) ∈ S := by
    rw [show ((cross_coefficient_expression P' b' j i b.natDegree : z.A) : k) = z.A.subtype (cross_coefficient_expression P' b' j i b.natDegree) from rfl,
      ← cross_coefficient_map_commutes, hP', hb']
    simp [h_s_def_2]
  apply phi_nonzero_on_S hS hinv hmem
  rw [← cross_coefficient_map_commutes, sub_eq_zero.mp house_zero_eq_zero_house_function_and_theta_polynomials, cross_coefficient_of_constant_times_poly_vanishes]

end valuation_specialization_lift

open valuation_specialization_lift in
theorem main_theorem_24 : valuation_specialization_lift := by
  intro _ k _ _ G
  by_cases hc : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler k K ∧ entropy_axioms_full G t y
  · exact Or.inl hc
  refine Or.inr ?_
  rcases Nat.eq_zero_or_pos G.natDegree with h0 | hpos
  · refine ⟨∅, fun F _ _ z _ K _ _ t y _ hM => ?_⟩
    have := spec_nat_degree_le z G
    have := hM.natDegree_pos
    omega
  by_cases hirr : Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))
  · obtain ⟨K, _, _, t, y, hM⟩ := fraction_ring_polynomial_maps.existence_of_field_extension_for_irreducible_poly_instance G hpos hirr
    exact no_specialization_from_non_trivial_extension hM fun hC => hc ⟨K, _, _, t, y, hC, hM⟩
  · obtain ⟨A, B, d, hd, hA, hB, hAB⟩ := sl2_bruhat_decomposition G hpos hirr
    exact no_specialization_to_algebraically_independent hd hA hB hAB

end valuation_height_bounds_4.heights_valuations_kahler
