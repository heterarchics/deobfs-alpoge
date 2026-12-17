module
public import Proofs.degree6_transcendental
public import Proofs.transcendental_adjoin_pir

@[expose] public section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open Polynomial IntermediateField valuation_height_bounds_3.heights_valuations_kahler
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem integral_element_is_polynomial_eval {t : K} (ht : Transcendental k t) {u : k⟮t⟯}
    (hu : IsIntegral (Algebra.adjoin k {t}) u) : ∃ p : k[X], (u : K) = aeval t p := by
  have := integral_closure_valuation_3.adjoin_singleton_is_principal ht
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hu
  obtain ⟨p, hp⟩ := integral_closure_valuation_3.adjoin_single_element_is_aeval r.2
  exact ⟨p, by rw [← hr, ← hp]; rfl⟩

private theorem integral_over_base_implies_in_base {t : K} (ht : Transcendental k t) {u : k⟮t⟯}
    (hu : IsIntegral k u) : ∃ c : k, algebraMap k k⟮t⟯ c = u := by
  obtain ⟨p, hp⟩ := integral_element_is_polynomial_eval ht hu.tower_top
  have hK : IsAlgebraic k (aeval t p) := hp ▸ (hu.map (IntermediateField.val k⟮t⟯)).isAlgebraic
  have total_coeff_degree : p.natDegree = 0 := by
    by_contra h
    have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero h)
    exact ht.aeval p h (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 hp0)) hK
  obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, eq_C_of_natDegree_eq_zero total_coeff_degree⟩
  exact ⟨c, Subtype.ext (by rw [hp, aeval_C]; rfl)⟩

theorem squarefree_degree2_hyp_prop_main : squarefree_degree2_transcendental_extension := by
  intro k K _ _ _ _ f t y hf total_coeff_degree hM
  have ht := hM.transcendental
  have h2 : Module.finrank k⟮t⟯ K = 2 := by
    rw [← hM.natDegree_eq, natDegree_X_pow_sub_C]
  have : FiniteDimensional k⟮t⟯ K := Module.finite_of_finrank_pos (by omega)
  refine ⟨⟨t, ht, this⟩, fun x hx => ?_⟩
  have hy : y ^ 2 = aeval t f := by
    have := hM.root
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.1 this
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  let amf_construction : k⟮t⟯ := aeval (AdjoinSimple.gen k t) f
  have hft : (amf_construction : K) = aeval t f := AdjoinSimple.coe_aeval_gen_apply ..
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at total_coeff_degree
  have primitive_recursive_primitive_recursive_approximation_3 : y ∉ (algebraMap k⟮t⟯ K).range := by
    rintro ⟨c, hc⟩
    have htop : k⟮t⟯ = ⊤ := by
      rw [eq_top_iff, ← hM.adjoin_eq, adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact mem_adjoin_simple_self k z
      · rw [← hc]
        exact c.2
    have h1 := IntermediateField.finrank_top (F := k) (E := K)
    rw [← htop] at h1
    omega
  have hint : IsIntegral k⟮t⟯ y := .of_finite _ _
  have bounded_integral_power_and_root : aeval y (X ^ 2 - C amf_construction) = 0 := by
    simp [hft, hy]
  have exists_orthogonal_nilpotent_element : minpoly k⟮t⟯ y = X ^ 2 - C amf_construction := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (monic_X_pow_sub_C _ two_ne_zero) (minpoly.dvd _ _ bounded_integral_power_and_root) ?_).symm
    rw [natDegree_X_pow_sub_C]
    exact (minpoly.two_le_natDegree_iff hint).2 primitive_recursive_primitive_recursive_approximation_3
  have pred_trace : Algebra.trace k⟮t⟯ K y = 0 := by
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, exists_orthogonal_nilpotent_element]
    simp [nextCoeff]
  have hli : LinearIndependent k⟮t⟯ ![1, y] := by
    rw [LinearIndependent.pair_iff]
    intro s r h
    by_cases hr : r = 0
    · subst hr
      simpa using h
    · refine absurd ⟨-s / r, ?_⟩ primitive_recursive_primitive_recursive_approximation_3
      have h' : (s : K) + r * y = 0 := by simpa [Algebra.smul_def] using h
      have hr' : (r : K) ≠ 0 := by simpa using hr
      rw [IntermediateField.algebraMap_apply, IntermediateField.coe_div,
        IntermediateField.coe_neg, div_eq_iff hr']
      linear_combination -h'
  obtain ⟨a, b, hab⟩ : ∃ a b : k⟮t⟯, (a : K) + b * y = x := by
    let bs := basisOfLinearIndependentOfCardEqFinrank hli (by simp [h2])
    refine ⟨bs.repr x 0, bs.repr x 1, ?_⟩
    conv_rhs => rw [← bs.sum_repr x]
    simp [bs, Fin.sum_univ_two, Algebra.smul_def]
  have hxi : IsIntegral k x := hx.isIntegral
  have h_trace_eq_3 : Algebra.trace k⟮t⟯ K x = 2 * a := by
    have e : x = algebraMap k⟮t⟯ K a + b • y := by
      rw [Algebra.smul_def, ← hab]
      rfl
    rw [e, map_add, Algebra.trace_algebraMap, LinearMap.map_smul, pred_trace, h2, smul_zero, add_zero,
      nsmul_eq_mul, Nat.cast_ofNat]
  have hai : IsIntegral k a := by
    have h := Algebra.isIntegral_trace (L := k⟮t⟯) hxi
    rw [h_trace_eq_3] at h
    convert (isIntegral_algebraMap (R := k) (A := k⟮t⟯) (x := 2⁻¹)).mul h using 1
    rw [map_inv₀, map_ofNat, inv_mul_cancel_left₀ two_ne_zero]
  obtain ⟨c, hc⟩ := integral_over_base_implies_in_base ht hai
  have hz : x - algebraMap k K c = b * y := by
    rw [← hab, ← hc]
    simp
  have main_hypothesis_chain_two_unconditional : IsIntegral k (b ^ 2 * amf_construction) := by
    refine (isIntegral_algHom_iff (IntermediateField.val k⟮t⟯) Subtype.val_injective).1 ?_
    have e : IntermediateField.val k⟮t⟯ (b ^ 2 * amf_construction) = (x - algebraMap k K c) ^ 2 := by
      simp [hz, hft, ← hy]
      ring
    rw [e]
    exact (hxi.sub isIntegral_algebraMap).pow 2
  obtain ⟨d, hd⟩ := integral_over_base_implies_in_base ht main_hypothesis_chain_two_unconditional
  by_cases hb : b = 0
  · exact ⟨c, by rw [← hab, hb, ← hc]; simp⟩
  exfalso
  have hK : (b : K) ^ 2 * aeval t f = algebraMap k K d := by
    simpa [hft] using (congrArg Subtype.val hd).symm
  have hb' : (b : K) ≠ 0 := by simpa using hb
  have h_f_ne_zero_2 : aeval t f ≠ 0 := fun h =>
    rational_in_zmultiples_implies_zero (transcendental_iff_injective.1 ht (by rw [h, map_zero]))
  have moller_character_formula : d ≠ 0 := by
    rintro rfl
    simp [hb', h_f_ne_zero_2] at hK
  have hinv : ((b : K) ^ 2)⁻¹ = (algebraMap k K d)⁻¹ * aeval t f := by
    rw [← hK, mul_inv, inv_mul_cancel_right₀ h_f_ne_zero_2]
  have h_valuation_subring_4 : IsIntegral (Algebra.adjoin k {t}) b⁻¹ := by
    refine IsIntegral.of_pow two_pos ?_
    have e : b⁻¹ ^ 2 = algebraMap (Algebra.adjoin k {t}) k⟮t⟯
        ⟨aeval t (C d⁻¹ * f), aeval_mem_adjoin_singleton k t⟩ := by
      apply Subtype.ext
      simpa using hinv
    rw [e]
    exact isIntegral_algebraMap
  obtain ⟨p, hp⟩ := integral_element_is_polynomial_eval ht h_valuation_subring_4
  have hpf : p ^ 2 = C d⁻¹ * f := transcendental_iff_injective.1 ht (by
    rw [map_pow, ← hp, map_mul, aeval_C, map_inv₀, ← hinv, IntermediateField.coe_inv,
      inv_pow])
  have hfp : f = C d * p ^ 2 := by
    rw [hpf, ← mul_assoc, ← C_mul, mul_inv_cancel₀ moller_character_formula, C_1, one_mul]
  have hp0 := natDegree_eq_zero_of_isUnit (hf p ⟨C d, by rw [hfp]; ring⟩)
  rw [hfp, natDegree_C_mul moller_character_formula, natDegree_pow, hp0] at total_coeff_degree
  omega

end valuation_height_bounds_3.quadratic_field_height_bounds
