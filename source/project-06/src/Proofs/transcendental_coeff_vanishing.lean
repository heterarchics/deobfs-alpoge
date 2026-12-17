module
public import Proofs.adjoin_valuation_char_p
public import Proofs.residue_valuation_power

@[expose] public section

noncomputable section

open valuation_derivation_degree.V IntermediateField Polynomial
open scoped WithZero

namespace char_p_frobenius_coefficients

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

private theorem coeff_support_subset_union {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (h : F) :
    {P : place_type_measure_minkowski_constructions k F | neg_det_val k x P h ≠ 0} ⊆
      Function.support (eqn_to_divisor k h) ∪ Function.support (finsupp_valuation k x) := by
  intro P hP
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  apply hP
  apply vanishing_char_p_frobenius_coefficients hx
  rw [map_mul]
  refine mul_le_one' ?_ ?_
  · rw [← place_type_measure_minkowski_constructions.height_nonneg_iff_valuation_le_one, ← valuation_of_element, hnot.1]
  · rw [← place_type_measure_minkowski_constructions.height_nonneg_iff_valuation_le_one]
    have e := eq_char_p_frobenius_coefficients hx P
    rw [hnot.2] at e
    exact le_of_eq e

theorem coeff_set_finite {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (h : F) :
    {P : place_type_measure_minkowski_constructions k F | neg_det_val k x P h ≠ 0}.Finite :=
  (Set.Finite.union (eqn_to_divisor k h).hasFiniteSupport (finsupp_valuation k x).hasFiniteSupport).subset
    (coeff_support_subset_union hx h)

private theorem coeff_additive_char_p_frobenius_coefficients {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (g h : F) :
    ∑ᶠ P : place_type_measure_minkowski_constructions k F, neg_det_val k x P (g + h) =
      ∑ᶠ P : place_type_measure_minkowski_constructions k F, neg_det_val k x P g + ∑ᶠ P : place_type_measure_minkowski_constructions k F, neg_det_val k x P h := by
  simp_rw [additive_char_p_frobenius_coefficients_3 hx]
  exact finsum_add_distrib (coeff_set_finite hx g) (coeff_set_finite hx h)

private theorem coeff_smul_char_p_frobenius_coefficients {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (a : k) (h : F) :
    ∑ᶠ P : place_type_measure_minkowski_constructions k F, neg_det_val k x P (algebraMap k F a * h) =
      a * ∑ᶠ P : place_type_measure_minkowski_constructions k F, neg_det_val k x P h := by
  simp_rw [smul_linear_char_p_frobenius_coefficients hx]
  exact (mul_finsum _ _).symm

private theorem coeff_power_vanishes {t : F} (ht : transcendental_separable_char_p_frobenius_coefficients k t) (n : ℤ) :
    ∑ᶠ P : place_type_measure_minkowski_constructions k F, neg_det_val k t P (t ^ n) = 0 := by
  have height_of_finite_family_nonneg : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
  by_cases hn : n = -1
  · subst hn
    have e : ∀ P : place_type_measure_minkowski_constructions k F, neg_det_val k t P (t ^ (-1 : ℤ)) = ((eqn_to_divisor k t P : ℤ) : k) := by
      intro P
      rw [valuation_of_element, ← valuation_of_scaled_element_char_p_frobenius_coefficients ht P height_of_finite_family_nonneg, differential_at_tangent_vector_of_unit ht, zpow_neg_one, one_div]
    simp_rw [e]
    rw [finsum_eq_sum_of_support_subset _ (s := (eqn_to_divisor k t).support), ← Int.cast_sum]
    · have := valuation_degree_zero (k := k) t
      rw [Finsupp.degree_apply] at this
      rw [this, Int.cast_zero]
    · intro P hP
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hP (by simp [h0])
  refine finsum_eq_zero_of_forall_eq_zero fun P => ?_
  rcases lt_or_ge (P.analytic_order t) 0 with hlt | independent_on_Z
  · rw [residue_of_x_power_negative_valuation ht n P hlt]
    simp [hn]
  by_cases hreg : 0 ≤ n * P.analytic_order t
  · apply vanishing_char_p_frobenius_coefficients ht
    rw [map_mul]
    refine mul_le_one' ?_ (residue_valuation_le_one P ((place_type_measure_minkowski_constructions.height_nonneg_iff_valuation_le_one P t).1 independent_on_Z))
    rw [← place_type_measure_minkowski_constructions.height_nonneg_iff_valuation_le_one, place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree]
    exact hreg
  have hpos : 0 < P.analytic_order t := by
    rcases independent_on_Z.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hreg
      exact absurd le_rfl hreg
  have hneg : n < 0 := by
    by_contra hn'
    exact hreg (mul_nonneg (not_lt.1 hn') independent_on_Z)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
  have hm : m ≠ 1 := by omega
  have e : t ^ (-(m : ℤ)) = ((t - algebraMap k F 0) ^ m)⁻¹ := by
    rw [map_zero, sub_zero, zpow_neg, zpow_natCast]
  rw [e, residue_of_inverse_power ht 0 m P (by rwa [map_zero, sub_zero])]
  simp [hm]

private theorem coeff_shifted_power_vanishes {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (c : k) (n : ℤ) :
    ∑ᶠ P : place_type_measure_minkowski_constructions k F, neg_det_val k x P ((x - algebraMap k F c) ^ n) = 0 := by
  set t := x - algebraMap k F c with h_t_def_2
  have hdt : dual_derivation k x t = 1 := by
    rw [h_t_def_2, map_sub, differential_at_tangent_vector_of_unit hx, Derivation.map_algebraMap, sub_zero]
  have ht : transcendental_separable_char_p_frobenius_coefficients k t := (tangent_vector_iff_differential_nonzero hx).2 (by rw [hdt]; exact one_ne_zero)
  have hdx : dual_derivation k t x = 1 := by
    have : x = t + algebraMap k F c := by rw [h_t_def_2, sub_add_cancel]
    rw [this, map_add, differential_at_tangent_vector_of_unit ht, Derivation.map_algebraMap, add_zero]
  have e : ∀ P : place_type_measure_minkowski_constructions k F, neg_det_val k x P (t ^ n) = neg_det_val k t P (t ^ n) := fun P => by
    rw [residue_change_of_variable ht hx P, hdx, mul_one]
  simp_rw [e]
  exact coeff_power_vanishes ht n

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem transcendental_minus_scalar_ne_zero_char_p_frobenius_coefficients {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (c : k) :
    x - algebraMap k F c ≠ 0 :=
  sub_ne_zero.2 fun e => hx.1 (by rw [e]; exact isAlgebraic_algebraMap c)

private theorem coeff_aeval_vanishes {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (B : k[X]) :
    ∑ᶠ P : place_type_measure_minkowski_constructions k F, neg_det_val k x P (aeval x B) = 0 := by
  induction B using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_additive_char_p_frobenius_coefficients hx, hp, hq, add_zero]
  | monomial j a =>
    have e : aeval x (monomial j a) = algebraMap k F a * (x - algebraMap k F 0) ^ (j : ℤ) := by
      rw [aeval_monomial, map_zero, sub_zero, zpow_natCast]
    rw [e, coeff_smul_char_p_frobenius_coefficients hx, coeff_shifted_power_vanishes hx, mul_zero]

private theorem coeff_div_power_vanishes {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (c : k) (m : ℕ) :
    ∀ B : k[X],
      ∑ᶠ P : place_type_measure_minkowski_constructions k F, neg_det_val k x P (aeval x B / (x - algebraMap k F c) ^ m) = 0 := by
  induction m with
  | zero =>
    intro B
    rw [pow_zero, div_one]
    exact coeff_aeval_vanishes hx B
  | succ m ih =>
    intro B
    have hB := modByMonic_add_div B (X - C c)
    rw [modByMonic_X_sub_C_eq_C_eval] at hB
    have kernel_nonzero := transcendental_minus_scalar_ne_zero_char_p_frobenius_coefficients hx c
    have e : aeval x B / (x - algebraMap k F c) ^ (m + 1) =
        aeval x (B /ₘ (X - C c)) / (x - algebraMap k F c) ^ m +
          algebraMap k F (B.eval c) * (x - algebraMap k F c) ^ (-((m + 1 : ℕ) : ℤ)) := by
      conv_lhs => rw [← hB]
      rw [map_add, map_mul, aeval_C, map_sub, aeval_X, aeval_C, zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [e, coeff_additive_char_p_frobenius_coefficients hx, ih, coeff_smul_char_p_frobenius_coefficients hx, coeff_shifted_power_vanishes hx,
      mul_zero, add_zero]

private theorem coeff_ratio_vanishes {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (n : ℕ) :
    ∀ q : k[X], q.natDegree ≤ n → ∀ p : k[X],
      ∑ᶠ P : place_type_measure_minkowski_constructions k F, neg_det_val k x P (aeval x p / aeval x q) = 0 := by
  induction n with
  | zero =>
    intro q hq p
    rw [eq_C_of_natDegree_le_zero hq, aeval_C, div_eq_mul_inv, ← map_inv₀, mul_comm,
      coeff_smul_char_p_frobenius_coefficients hx, coeff_aeval_vanishes hx, mul_zero]
  | succ n ih =>
    intro q hq p
    by_cases zero_character_bounded_denominator : q.natDegree = 0
    · exact ih q (by omega) p
    have h_res_eq_zero : q ≠ 0 := by
      rintro rfl
      exact zero_character_bounded_denominator natDegree_zero
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q fun h => zero_character_bounded_denominator (natDegree_eq_of_degree_eq_some h)
    obtain ⟨R, q_ne_zero_x, product_rule_arg⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q h_res_eq_zero c
    have hm : 0 < rootMultiplicity c q := (rootMultiplicity_pos h_res_eq_zero).2 hc
    have r_nonneg : R ≠ 0 := by
      rintro rfl
      rw [mul_zero] at q_ne_zero_x
      exact h_res_eq_zero q_ne_zero_x
    have h_sign_order_bounds : R.natDegree ≤ n := by
      have total_coeff_degree := congrArg natDegree q_ne_zero_x
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) r_nonneg, natDegree_pow,
        natDegree_X_sub_C] at total_coeff_degree
      omega
    obtain ⟨A, B, hAB⟩ :=
      ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 product_rule_arg).pow_left (m := rootMultiplicity c q)
    have hAB' := congrArg (aeval x) hAB
    rw [map_add, map_mul, map_mul, map_one, map_pow, map_sub, aeval_X, aeval_C] at hAB'
    have kernel_nonzero := pow_ne_zero (rootMultiplicity c q) (transcendental_minus_scalar_ne_zero_char_p_frobenius_coefficients hx c)
    have r_exists : aeval x R ≠ 0 := fun e => hx.1 ⟨R, r_nonneg, e⟩
    have e : aeval x p / aeval x q = aeval x (p * A) / aeval x R +
        aeval x (p * B) / (x - algebraMap k F c) ^ rootMultiplicity c q := by
      conv_lhs => rw [q_ne_zero_x]
      rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_mul,
        div_add_div _ _ r_exists kernel_nonzero, div_eq_div_iff (mul_ne_zero kernel_nonzero r_exists) (mul_ne_zero r_exists kernel_nonzero)]
      linear_combination
        (-(aeval x p * aeval x R * (x - algebraMap k F c) ^ rootMultiplicity c q)) * hAB'
    rw [e, coeff_additive_char_p_frobenius_coefficients hx, ih R h_sign_order_bounds, coeff_div_power_vanishes hx, add_zero]

private theorem coeff_on_formal_power_series {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (g : k⟮x⟯) :
    let _ : transcendental_extension_class_valuation_derivation_degree k k⟮x⟯ := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
    ∑ᶠ b : place_type_measure_minkowski_constructions k k⟮x⟯, neg_det_val k (AdjoinSimple.gen k x) b g = 0 := by
  let _ : transcendental_extension_class_valuation_derivation_degree k k⟮x⟯ := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) g.1).1 g.2
  have e : g = aeval (AdjoinSimple.gen k x) r / aeval (AdjoinSimple.gen k x) s := by
    apply Subtype.ext
    rw [hrs]
    simp
  rw [e]
  exact coeff_ratio_vanishes (adjoin_simple_gen_transcendental_separable hx) _ s le_rfl r

private theorem tsum_finite_reindex_by_map {α β M : Type} [AddCommMonoid M] (f : α → M)
    (g : α → β) (hf : (Function.support f).Finite) :
    ∑ᶠ a, f a = ∑ᶠ (b : β), ∑ᶠ (a : α) (_ : g a = b), f a := by
  classical
  have hs : Function.support f ⊆ hf.toFinset := by simp
  have fib : ∀ b, ∑ᶠ (a : α) (_ : g a = b), f a = ∑ a ∈ hf.toFinset with g a = b, f a :=
    fun b => finsum_cond_eq_sum_of_cond_iff f fun {a} ha => by simp [ha]
  simp_rw [fib]
  rw [finsum_eq_sum_of_support_subset _ hs,
    finsum_eq_sum_of_support_subset _ (hf.toFinset.support_of_fiberwise_sum_subset_image f g),
    Finset.sum_fiberwise_of_maps_to fun a ha => Finset.mem_image_of_mem g ha]

theorem sum_partitions_witt_coeff_vanish {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (h : F) :
    ∑ᶠ P : place_type_measure_minkowski_constructions k F, neg_det_val k x P h = 0 := by
  let _ : transcendental_extension_class_valuation_derivation_degree k k⟮x⟯ := transcendental_restrict_scalars_finite_dim_applied (k := k) hx
  rw [tsum_finite_reindex_by_map _ (adjoin_simple_to_algebraic_closure x).project_x (coeff_set_finite hx h)]
  refine (finsum_congr fun b => trivial_instance_under_hypothesis hx h b).trans ?_
  exact coeff_on_formal_power_series hx _

end char_p_frobenius_coefficients
