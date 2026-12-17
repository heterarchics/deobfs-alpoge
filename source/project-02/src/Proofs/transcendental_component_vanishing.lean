import Proofs.submodule_rank_pair_property
import Proofs.laurent_series_valuation_3
import Proofs.alg_closed_finite_dim_image
import Proofs.saturation_ratio_subalgebra

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module Polynomial

namespace pair_saturation_and_ratio_subalgebra

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem pair_transcendental_component_vanishes
    (hfin : ∀ y : F', (∀ c : k, y ≠ algebraMap k F' c) →
      FiniteDimensional (IntermediateField.adjoin k {y}) F')
    {U : Submodule k (F × F')} (hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0)
    {s : F × F'} (hs : s ∈ U) (hs1 : s.1 ≠ 0) {x : F × F'} (hx : x ∈ saturation_along U hs)
    (hx1 : Transcendental k x.1) {t : F × F'} (ht : t ∈ saturation_along U hs) (h1 : t.1 = 0) :
    t.2 = 0 := by
  have coefficients_realizable_as_mvpolynomials : ∀ r : k[X], aeval x r ∈ saturation_along U hs := fun r =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx) (aeval_mem_adjoin_singleton k x)
  have hfst : ∀ w : F × F', w.1 = AlgHom.fst k F F' w := fun _ => rfl
  have hsnd : ∀ w : F × F', w.2 = AlgHom.snd k F F' w := fun _ => rfl
  have hx2 : Transcendental k x.2 := by
    rintro ⟨r, hr0, hr⟩
    refine hx1 ⟨r, hr0, ?_⟩
    have h := Pair_saturation_separated hsep hs hs1 (coefficients_realizable_as_mvpolynomials r)
      (by rw [hsnd, ← aeval_algHom_apply]; exact hr)
    rwa [hfst, ← aeval_algHom_apply] at h
  by_contra height_of_pair_u_one
  have hnc : ∀ c : k, x.2 ≠ algebraMap k F' c := fun c h => hx2 (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨d, c, hd, hc0, hsum⟩ := algebraic_element_satisfies_polynomial (hfin x.2 hnc) height_of_pair_u_one
  let z : F × F' := ∑ i ∈ Finset.range d, aeval x (c i) * t ^ i
  have hz : z ∈ saturation_along U hs :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (coefficients_realizable_as_mvpolynomials _) (Subalgebra.pow_mem _ ht _)
  have hz2 : z.2 = 0 := by
    rw [← hsum, hsnd, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ← aeval_algHom_apply]
    rfl
  have coordinate_satisfies_H : z.1 = aeval x.1 (c 0) := by
    rw [hfst, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
    · rw [map_mul, map_pow, pow_zero, mul_one, ← aeval_algHom_apply]
      rfl
    · intro i _ hi
      rw [map_mul, map_pow]
      change _ * t.1 ^ i = 0
      rw [h1, zero_pow hi, mul_zero]
  have h := Pair_saturation_separated hsep hs hs1 hz hz2
  rw [coordinate_satisfies_H] at h
  exact hx1 ⟨c 0, hc0, h⟩

end pair_saturation_and_ratio_subalgebra

open pair_saturation_and_ratio_subalgebra in
theorem opaque_implication_chain_3 : prop_separation := by
  intro hC hB k F F' _ _ _ _ _ _ _ X X' g U left_kernel_of_one_minus_eps hdim
  by_contra kernel_nonzero
  have hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0 := fun n p hp h2 =>
    by_contra fun h1 => kernel_nonzero ⟨n, p, hp, h1, h2⟩
  have : IsAlgClosed k := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (k := k) (F := F)
  have hpos : 0 < finrank k U := by omega
  have h_injective_2 : ∀ u ∈ U, u.1 = 0 → u = 0 := fun u hu h => left_kernel_of_one_minus_eps.inj u hu (Or.inl h)
  have inj_on_pt : ∀ u ∈ U, u.2 = 0 → u = 0 := fun u hu h => left_kernel_of_one_minus_eps.inj u hu (Or.inr h)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) (by
    rintro rfl
    rw [finrank_bot] at hpos
    exact lt_irrefl 0 hpos)
  have hs1 : s.1 ≠ 0 := fun h => hs0 (h_injective_2 s hs h)
  have pfaffian_as_determinant_of_submatrix : s.2 ≠ 0 := fun h => hs0 (inj_on_pt s hs h)
  have hx : ∃ x ∈ U, Transcendental k (x * s⁻¹).1 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    have hle : U ≤ Submodule.span k {s} := by
      intro u hu
      have halg : IsAlgebraic k (u * s⁻¹).1 := not_not.mp fun h => cubic_diophantine_bound_for_helper_fn ⟨u, hu, h⟩
      obtain ⟨c, hc⟩ := alg_closed_algebraic_in_image halg
      have h0 : u - c • s = 0 := h_injective_2 _ (U.sub_mem hu (U.smul_mem c hs)) (by
        rw [Prod.fst_sub, Prod.smul_fst, Algebra.smul_def, ← hc, Prod.fst_mul, Prod.fst_inv,
          inv_mul_cancel_right₀ hs1, sub_self])
      rw [sub_eq_zero.mp h0]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self s)
    have h := Submodule.finrank_mono hle
    rw [finrank_span_singleton hs0] at h
    omega
  obtain ⟨x, hxU, hxt⟩ := hx
  have hfin : ∀ y : F', (∀ c : k, y ≠ algebraMap k F' c) →
      FiniteDimensional (IntermediateField.adjoin k {y}) F' := fun y hy =>
    (hC.derivation_negativity_degree k F' y hy).1
  have hiff : ∀ n : ℕ, ∀ a ∈ U ^ n, a.1 = 0 ↔ a.2 = 0 := by
    intro n a ha
    refine ⟨fun h1 => ?_, hsep n a ha⟩
    have hx' : x * s⁻¹ ^ 1 ∈ saturation_along U hs :=
      Pair_pow_inv_in_saturation hs hs1 pfaffian_as_determinant_of_submatrix (by rwa [pow_one])
    rw [pow_one] at hx'
    have h := pair_transcendental_component_vanishes hfin hsep hs hs1 hx' hxt
      (Pair_pow_inv_in_saturation hs hs1 pfaffian_as_determinant_of_submatrix ha) (by rw [Prod.fst_mul, h1, zero_mul])
    rw [Prod.snd_mul, Prod.pow_snd, Prod.snd_inv] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (inv_ne_zero pfaffian_as_determinant_of_submatrix))
  have obtained_pair : finrank k (U.map (LinearMap.fst k F F')) = finrank k U := by
    have h := LinearMap.finrank_range_of_inj (f := (LinearMap.fst k F F').comp U.subtype)
      fun a b hab => Subtype.ext (sub_eq_zero.mp (h_injective_2 _ (U.sub_mem a.2 b.2)
        (by rw [Prod.fst_sub]; exact sub_eq_zero.mpr hab)))
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have h_torsion_2 : finrank k (U.map (LinearMap.snd k F F')) = finrank k U := by
    have h := LinearMap.finrank_range_of_inj (f := (LinearMap.snd k F F').comp U.subtype)
      fun a b hab => Subtype.ext (sub_eq_zero.mp (inj_on_pt _ (U.sub_mem a.2 b.2)
        (by rw [Prod.snd_sub]; exact sub_eq_zero.mpr hab)))
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have h_last_component_33 : ((2 : ℤ) • X.K + 0).degree_2 = 4 * (g : ℤ) - 4 := by
    rw [add_zero, divisor_data.divisor_smul_coeff, hC.rank_formula_3 k F X, left_kernel_of_one_minus_eps.genus_2.1]
    ring
  have group_prop_last : ((2 : ℤ) • X'.K + 0).degree_2 = 4 * (g : ℤ) - 4 := by
    rw [add_zero, divisor_data.divisor_smul_coeff, hC.rank_formula_3 k F' X', left_kernel_of_one_minus_eps.genus_2.2]
    ring
  have padic_val_bound : U.map (LinearMap.fst k F F') ≤ bounded_element_submodule k ((2 : ℤ) • X.K + 0) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.mem_prod.mp (left_kernel_of_one_minus_eps.le hu)).1
  have h_card_sum_2 : U.map (LinearMap.snd k F F') ≤ bounded_element_submodule k ((2 : ℤ) • X'.K + 0) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.mem_prod.mp (left_kernel_of_one_minus_eps.le hu)).2
  have h_span_relation_cone := hB k F _ _ padic_val_bound (by rw [h_last_component_33, obtained_pair]; omega) (by rw [obtained_pair]; omega)
  have h_sober := hB k F' _ _ h_card_sum_2 (by rw [group_prop_last, h_torsion_2]; omega) (by rw [h_torsion_2]; omega)
  have hG : ∀ {p : F × F'}, p ∈ ratio_subalgebra U → (p.1 = 0 ↔ p.2 = 0) := fun hp =>
    Pair_ratio_subalgebra_separated hiff hp
  have alg_hom_surj : Function.Surjective ((AlgHom.fst k F F').comp (ratio_subalgebra U).val) := by
    refine surjective_composition_from_invertible_subalgebra _ _ ?_ h_span_relation_cone ?_
    · intro p hp hp1
      have hp2 : p.2 ≠ 0 := fun h => hp1 ((hG hp).mpr h)
      exact ⟨p⁻¹, Pair_ratio_subalgebra_inv hp hp1 hp2, rfl⟩
    · rintro f ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
      by_cases h : u'.1 = 0
      · exact ⟨0, (ratio_subalgebra U).zero_mem, by simp [h]⟩
      · have h2 : u'.2 ≠ 0 := fun h2 => h (by rw [inj_on_pt u' hu' h2]; rfl)
        exact ⟨_, Pair_componentwise_ratio_in_subalgebra hu hu' h h2, rfl⟩
  have snd_comp_surj : Function.Surjective ((AlgHom.snd k F F').comp (ratio_subalgebra U).val) := by
    refine surjective_composition_from_invertible_subalgebra _ _ ?_ h_sober ?_
    · intro p hp hp2
      have hp1 : p.1 ≠ 0 := fun h => hp2 ((hG hp).mp h)
      exact ⟨p⁻¹, Pair_ratio_subalgebra_inv hp hp1 hp2, rfl⟩
    · rintro f ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
      by_cases h : u'.2 = 0
      · exact ⟨0, (ratio_subalgebra U).zero_mem, by simp [h]⟩
      · have h1 : u'.1 ≠ 0 := fun h1 => h (by rw [h_injective_2 u' hu' h1]; rfl)
        exact ⟨_, Pair_componentwise_ratio_in_subalgebra hu hu' h1 h, rfl⟩
  have injective_comp_2 : Function.Injective ((AlgHom.fst k F F').comp (ratio_subalgebra U).val) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    change (p : F × F').1 = 0 at hp
    exact Subtype.ext (Prod.ext hp ((hG p.2).mp hp))
  have closure_under_extension_instance : Function.Injective ((AlgHom.snd k F F').comp (ratio_subalgebra U).val) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    change (p : F × F').2 = 0 at hp
    exact Subtype.ext (Prod.ext ((hG p.2).mpr hp) hp)
  exact left_kernel_of_one_minus_eps.union_translated_tiles.false
    ((AlgEquiv.ofBijective _ ⟨injective_comp_2, alg_hom_surj⟩).symm.trans (AlgEquiv.ofBijective _ ⟨closure_under_extension_instance, snd_comp_surj⟩))

end bounded_height_framework.reduced_basis_valuation.Pair
