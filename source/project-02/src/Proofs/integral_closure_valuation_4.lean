import Proofs.adic_valuation_chain

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure

open Polynomial

section Lemmas

variable {K₁ K : Type} [Field K₁] [Field K] [Algebra K₁ K]

private lemma integral_from_polynomial_relation_adic_valuation_main_theorems {R : Type} [CommRing R] [Algebra R K] {h z : K} {M j : ℕ}
    (a b : ℕ → R) (hz : z = ∑ i ∈ Finset.range M, algebraMap R K (a i) * h ^ i)
    (h_val_cj_eq_cprime : z * h ^ j = ∑ i ∈ Finset.range (j + 1), algebraMap R K (b i) * h ^ i) : IsIntegral R z := by
  set N : Submodule R K := Submodule.span R (Set.range fun k : Fin (M + j + 1) => h ^ (k : ℕ)) with hN
  have house_pow_le_pow_house : ∀ k, k < M + j + 1 → h ^ k ∈ N := fun k hk => Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
  have log_height_bound : ∀ (r : R) k, k < M + j + 1 → algebraMap R K r * h ^ k ∈ N := by
    intro r k hk
    rw [← Algebra.smul_def]
    exact N.smul_mem r (house_pow_le_pow_house k hk)
  have hgen : ∀ k, k < M + j + 1 → z * h ^ k ∈ N := by
    intro k hk
    by_cases hkj : k < j
    · rw [hz, Finset.sum_mul]
      refine N.sum_mem fun i hi => ?_
      rw [mul_assoc, ← pow_add]
      exact log_height_bound _ _ (by simp at hi; omega)
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hkj)
      rw [pow_add, ← mul_assoc, h_val_cj_eq_cprime, Finset.sum_mul]
      refine N.sum_mem fun i hi => ?_
      rw [mul_assoc, ← pow_add]
      exact log_height_bound _ _ (by simp at hi; omega)
  have hle : N ≤ N.comap (LinearMap.mulLeft R z) := by
    rw [hN, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hgen k k.2
  refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range _)) z
    fun n hn => by simpa using hle hn
  rw [Submodule.ne_bot_iff]
  exact ⟨1, by simpa using house_pow_le_pow_house 0 (by omega), one_ne_zero⟩

private lemma integral_denominator_with_unit_valuation (A : Type) [CommRing A] [Algebra A K₁] [Algebra A K]
    [IsScalarTower A K₁ K] (V : ValuationSubring K)
    (hA : ∀ x : K₁, V.valuation (algebraMap K₁ K x) ≤ 1 → ∃ a : A, algebraMap A K₁ a = x)
    [Algebra.IsAlgebraic K₁ K] {h : K} (hh : V.valuation h ≤ 1) :
    ∃ d : K, IsIntegral A d ∧ IsIntegral A (d * h) ∧ V.valuation d = 1 := by
  set P := minpoly K₁ h with hP
  set n := P.natDegree with hn
  have p_eq_maximal_ideal : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral h)
  set w : ℕ → _ := fun i => V.valuation (algebraMap K₁ K (P.coeff i)) with hw
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1)) w ⟨n, by simp⟩
  have hwn : w n = 1 := by simp [hw, hn, p_eq_maximal_ideal.coeff_natDegree]
  set c := algebraMap K₁ K (P.coeff i₀) with hc
  have hc0 : c ≠ 0 := by
    intro h0
    have := hmax n (by simp)
    rw [hwn] at this
    simp [hw, ← hc, h0] at this
  have hq : ∀ i, V.valuation (algebraMap K₁ K (P.coeff i / P.coeff i₀)) ≤ 1 := by
    intro i
    rw [map_div₀, map_div₀, ← hc]
    by_cases hi : i ≤ n
    · exact div_le_one_of_le₀ (hmax i (by simp; omega)) zero_le
    · rw [P.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  choose semiconj_map hqa using fun i => hA _ (hq i)
  set Q : ℕ → K := fun i => algebraMap A K (semiconj_map i) with hQ
  have hQ' : ∀ i, Q i = algebraMap K₁ K (P.coeff i) * c⁻¹ := by
    intro i
    simp only [hQ, IsScalarTower.algebraMap_apply A K₁ K, hqa, hc]
    rw [map_div₀, div_eq_mul_inv]
  have h_q_exists_8 : ∀ i, V.valuation (Q i) ≤ 1 := fun i => by
    simp only [hQ, IsScalarTower.algebraMap_apply A K₁ K, hqa]
    exact hq i
  set T := (Finset.range (n + 1)).filter (fun i => V.valuation (Q i) = 1) with hT
  have mem_t : i₀ ∈ T := by
    refine Finset.mem_filter.2 ⟨hi₀, ?_⟩
    rw [hQ', ← hc, mul_inv_cancel₀ hc0, map_one]
  set j := T.max' ⟨i₀, mem_t⟩ with hj
  have h_j_not_mem_t : j ∈ T := T.max'_mem _
  have h_good_pair : V.valuation (Q j) = 1 := (Finset.mem_filter.1 h_j_not_mem_t).2
  have hjn : j ≤ n := by
    have := (Finset.mem_filter.1 h_j_not_mem_t).1
    simp at this
    omega
  have hgt : ∀ i, j < i → V.valuation (Q i) < 1 := by
    intro i hi
    by_cases opaque_X_property_from_group_data : i ≤ n
    · refine lt_of_le_of_ne (h_q_exists_8 i) fun he => ?_
      have : i ∈ T := Finset.mem_filter.2 ⟨by simp; omega, he⟩
      exact absurd (T.le_max' i this) (by omega)
    · rw [hQ', P.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hsum : ∑ l ∈ Finset.range (j + (n + 1)), Q l * h ^ l = 0 := by
    calc ∑ l ∈ Finset.range (j + (n + 1)), Q l * h ^ l
        = (∑ l ∈ Finset.range (j + (n + 1)), P.coeff l • h ^ l) * c⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hQ', Algebra.smul_def]
          ring
      _ = 0 := by
          rw [← aeval_eq_sum_range' (by omega), hP, minpoly.aeval, zero_mul]
  rw [Finset.sum_range_add] at hsum
  set d := ∑ i ∈ Finset.range (n + 1), Q (j + i) * h ^ i with hd
  have hdj : d * h ^ j = -∑ l ∈ Finset.range j, Q l * h ^ l := by
    refine eq_neg_of_add_eq_zero_right (Eq.trans ?_ hsum)
    congr 1
    rw [hd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add]
    ring
  refine ⟨d, ?_, ?_, ?_⟩
  · refine integral_from_polynomial_relation_adic_valuation_main_theorems (h := h) (M := n + 1) (j := j) (fun i => semiconj_map (j + i))
      (fun i => if i < j then -semiconj_map i else 0) rfl ?_
    rw [hdj, Finset.sum_range_succ, ite_eq_right (lt_irrefl j), map_zero, zero_mul, add_zero,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (Finset.mem_range.1 hi), map_neg, neg_mul]
  · refine integral_from_polynomial_relation_adic_valuation_main_theorems (h := h) (M := n + 1 + 1) (j := j)
      (fun i => if i = 0 then 0 else semiconj_map (j + (i - 1)))
      (fun i => if i = 0 then 0 else -semiconj_map (i - 1)) ?_ ?_
    · rw [Finset.sum_range_succ', ite_eq_left rfl, map_zero, zero_mul, add_zero, hd, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, pow_succ]
      ring
    · rw [mul_right_comm, hdj, Finset.sum_range_succ', ite_eq_left rfl, map_zero, zero_mul, add_zero,
        neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, map_neg, pow_succ]
      ring
  · rw [hd, Finset.sum_range_succ', add_zero, pow_zero, mul_one, add_comm]
    rw [Valuation.map_add_eq_of_lt_left _ ?_, h_good_pair]
    rw [h_good_pair]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [map_mul]
    calc V.valuation (Q (j + (i + 1))) * V.valuation (h ^ (i + 1))
        ≤ V.valuation (Q (j + (i + 1))) * 1 := by
          gcongr
          rw [map_pow]
          exact pow_le_one' hh _
      _ < 1 := by rw [mul_one]; exact hgt _ (by omega)

private lemma derivative_minpoly_times_integral_in_adjoin_adic_valuation_main_theorems (A : Type) [CommRing A] [IsDomain A]
    [Algebra A K₁] [IsFractionRing A K₁] [IsIntegrallyClosed A] [Algebra A K] [IsScalarTower A K₁ K]
    [FiniteDimensional K₁ K] [Algebra.IsSeparable K₁ K] {y : K} (hy : Algebra.adjoin K₁ {y} = ⊤)
    (is_integral_y : IsIntegral A y) {c : K} (hc : IsIntegral A c) :
    aeval y (derivative (minpoly K₁ y)) * c ∈ Algebra.adjoin A {y} := by
  have hmem : c ∈ (Algebra.traceForm K₁ K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro b hb
    have hle : Algebra.adjoin A {y} ≤ integralClosure A K :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 is_integral_y)
    have h_linear_comb_integral : IsIntegral A b := hle hb
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (L := K₁) (hc.mul h_linear_comb_integral))
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨a, ha⟩
  rw [traceForm_dualSubmodule_adjoin A K₁ hy is_integral_y, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨b, hb, hbc⟩ := hmem
  rw [← hbc, smul_eq_mul]
  by_cases hu : aeval y (derivative (minpoly K₁ y)) = 0
  · rw [hu, zero_mul]
    exact zero_mem _
  · rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    exact hb

private lemma derivative_minpoly_valuation_one (A : Type) [CommRing A] [IsDomain A]
    [Algebra A K₁] [IsFractionRing A K₁] [IsIntegrallyClosed A] [Algebra A K] [IsScalarTower A K₁ K]
    (V : ValuationSubring K) (hA : ∀ a : A, V.valuation (algebraMap A K a) ≤ 1) {y : K}
    (hyV : V.valuation y ≤ 1) (G : A[X]) (hG : G.Monic) (bounded_integral_power_and_root : aeval y G = 0)
    (homogeneous_poly_deriv_at_zero : V.valuation (aeval y (derivative G)) = 1) :
    V.valuation (aeval y (derivative (minpoly K₁ y))) = 1 := by
  have hle : ∀ p : A[X], V.valuation (aeval y p) ≤ 1 := by
    intro p
    rw [aeval_eq_sum_range]
    refine V.valuation.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    exact mul_le_one' (hA _) (pow_le_one' hyV _)
  have is_integral_y : IsIntegral A y := ⟨G, hG, by rwa [← aeval_def]⟩
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2 <| by
    rw [IsScalarTower.algebraMap_eq A K₁ K]
    exact (algebraMap K₁ K).injective.comp (IsFractionRing.injective A K₁)
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd is_integral_y bounded_integral_power_and_root
  have has_deriv_at_g : aeval y (derivative G) = aeval y (derivative (minpoly A y)) * aeval y Q := by
    rw [hQ, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  have exists_orthogonal_nilpotent_element : aeval y (derivative (minpoly K₁ y)) = aeval y (derivative (minpoly A y)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K₁ is_integral_y, derivative_map, aeval_map_algebraMap]
  rw [exists_orthogonal_nilpotent_element]
  refine le_antisymm (hle _) ?_
  calc (1 : _) = V.valuation (aeval y (derivative (minpoly A y))) * V.valuation (aeval y Q) := by
        rw [← map_mul, ← has_deriv_at_g, homogeneous_poly_deriv_at_zero]
    _ ≤ V.valuation (aeval y (derivative (minpoly A y))) * 1 := by gcongr; exact hle Q
    _ = V.valuation (aeval y (derivative (minpoly A y))) := mul_one _

private lemma separable_from_primitive_element {y : K} (hgen : IntermediateField.adjoin K₁ {y} = ⊤)
    (G : K₁[X]) (hG : G.Monic) (bounded_integral_power_and_root : aeval y G = 0) (homogeneous_poly_deriv_at_zero : aeval y (derivative (minpoly K₁ y)) ≠ 0) :
    FiniteDimensional K₁ K ∧ Algebra.IsSeparable K₁ K ∧ Algebra.adjoin K₁ {y} = ⊤ := by
  have hint : IsIntegral K₁ y := ⟨G, hG, by rwa [← aeval_def]⟩
  let e : IntermediateField.adjoin K₁ {y} ≃ₐ[K₁] K :=
    (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  have hfd : FiniteDimensional K₁ (IntermediateField.adjoin K₁ {y}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h_is_separable_2 : IsSeparable K₁ y := by
    rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro h0
    rw [h0, map_zero] at homogeneous_poly_deriv_at_zero
    exact homogeneous_poly_deriv_at_zero rfl
  have hsep : Algebra.IsSeparable K₁ (IntermediateField.adjoin K₁ {y}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K₁ K).2 h_is_separable_2
  refine ⟨e.toLinearEquiv.finiteDimensional, AlgEquiv.Algebra.isSeparable e, ?_⟩
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hgen,
    IntermediateField.top_toSubalgebra]

private lemma valuation_approximation_in_adjoin (A : Type) [CommRing A] [Algebra A K] (V : ValuationSubring K)
    (hA : ∀ a : A, V.valuation (algebraMap A K a) ≤ 1) {y : K} (hy1 : V.valuation (y - 1) < 1) {s : K}
    (hs : s ∈ Algebra.adjoin A {y}) :
    V.valuation s ≤ 1 ∧ ∃ a : A, V.valuation (s - algebraMap A K a) < 1 := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨?_, 1, by rwa [map_one]⟩
    have : x = (x - 1) + 1 := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le hy1.le (by simp))
  | algebraMap a => exact ⟨hA a, a, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨hx1, a, ha⟩ := hx
    obtain ⟨coordinate_satisfies_H, b, hb⟩ := hz
    refine ⟨(Valuation.map_add _ _ _).trans (max_le hx1 coordinate_satisfies_H), a + b, ?_⟩
    have : x + z - algebraMap A K (a + b) = (x - algebraMap A K a) + (z - algebraMap A K b) := by
      rw [map_add]
      ring
    rw [this]
    exact Valuation.map_add_lt _ ha hb
  | mul x z _ _ hx hz =>
    obtain ⟨hx1, a, ha⟩ := hx
    obtain ⟨coordinate_satisfies_H, b, hb⟩ := hz
    refine ⟨by rw [map_mul]; exact mul_le_one' hx1 coordinate_satisfies_H, a * b, ?_⟩
    have : x * z - algebraMap A K (a * b) =
        (x - algebraMap A K a) * z + algebraMap A K a * (z - algebraMap A K b) := by
      rw [map_mul]
      ring
    rw [this]
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc _ ≤ V.valuation (x - algebraMap A K a) * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact ha
    · rw [map_mul]
      calc _ ≤ 1 * V.valuation (z - algebraMap A K b) := by gcongr; exact hA a
        _ < 1 := by rw [one_mul]; exact hb

end Lemmas

theorem integral_closure_valuation_main : integral_closure_property_integral_covering_and_lifting := by
  intro K₁ K _ _ _ V y F hgen h_nat_degree_bound_3 h_deg bounded_integral_power_and_root homogeneous_poly_deriv_at_zero hy1 h hh
  set A := V.comap (algebraMap K₁ K) with ha_def_2
  let _ : Algebra A K := ((algebraMap K₁ K).comp A.subtype).toAlgebra
  have : IsScalarTower A K₁ K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h_single_le_sum : ∀ a : A, V.valuation (algebraMap A K a) ≤ 1 := fun a =>
    (V.valuation_le_one_iff _).2 a.2
  have valuation_surj_2 : ∀ x : K₁, V.valuation (algebraMap K₁ K x) ≤ 1 → ∃ a : A, algebraMap A K₁ a = x :=
    fun x hx => ⟨⟨x, (V.valuation_le_one_iff _).1 hx⟩, rfl⟩
  have hlift : F ∈ Polynomial.lifts (algebraMap A K₁) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨a, ha⟩ := valuation_surj_2 _ ((V.valuation_le_one_iff _).2 (h_deg n))
    exact ⟨a, ha⟩
  obtain ⟨G, h_option_equiv_eq, -, measurable_g⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift h_nat_degree_bound_3
  have h_g_exists_2 : aeval y G = 0 := by rw [← bounded_integral_power_and_root, ← h_option_equiv_eq, aeval_map_algebraMap]
  have has_deriv_at_g : V.valuation (aeval y (derivative G)) = 1 := by
    rw [← homogeneous_poly_deriv_at_zero, ← h_option_equiv_eq, derivative_map, aeval_map_algebraMap]
  have is_integral_y : IsIntegral A y := ⟨G, measurable_g, by rwa [← aeval_def]⟩
  have hyV : V.valuation y ≤ 1 := by
    have : y = (y - 1) + 1 := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le hy1.le (by simp))
  have deriv_eval := derivative_minpoly_valuation_one (K₁ := K₁) A V h_single_le_sum hyV G measurable_g h_g_exists_2 has_deriv_at_g
  set u := aeval y (derivative (minpoly K₁ y)) with hu
  have h_ideal_neq : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at deriv_eval
    exact zero_ne_one deriv_eval
  obtain ⟨hfd, hsep, hadj⟩ := separable_from_primitive_element hgen F h_nat_degree_bound_3 bounded_integral_power_and_root h_ideal_neq
  have := hfd
  have := hsep
  have h_log_height_eq_3 : V.valuation h ≤ 1 := (V.valuation_le_one_iff h).2 hh
  obtain ⟨d, hd, h_is_unit_diff, h_forall_k_j⟩ := integral_denominator_with_unit_valuation (K₁ := K₁) A V valuation_surj_2 h_log_height_eq_3
  obtain ⟨hs1, a1, imaginary_part_inequality⟩ :=
    valuation_approximation_in_adjoin A V h_single_le_sum hy1 (derivative_minpoly_times_integral_in_adjoin_adic_valuation_main_theorems (K₁ := K₁) A hadj is_integral_y hd)
  obtain ⟨-, a2, main_implication_one_holds_number_theoretic_transfer⟩ :=
    valuation_approximation_in_adjoin A V h_single_le_sum hy1 (derivative_minpoly_times_integral_in_adjoin_adic_valuation_main_theorems (K₁ := K₁) A hadj is_integral_y h_is_unit_diff)
  have hud : V.valuation (u * d) = 1 := by rw [map_mul, deriv_eval, h_forall_k_j, one_mul]
  have valuation_of_a1_eq_one : V.valuation (algebraMap A K a1) = 1 := by
    rw [← hud]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hud]
    exact imaginary_part_inequality
  have h_alg_map_ne_zero_3 : algebraMap A K a1 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at valuation_of_a1_eq_one
    exact zero_ne_one valuation_of_a1_eq_one
  refine ⟨algebraMap A K₁ a2 / algebraMap A K₁ a1, ?_⟩
  have v_le_bound_expr : h - algebraMap K₁ K (algebraMap A K₁ a2 / algebraMap A K₁ a1) =
      ((algebraMap A K a1 - u * d) * h + (u * (d * h) - algebraMap A K a2)) / algebraMap A K a1 := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    field_simp
    ring
  rw [v_le_bound_expr, map_div₀, valuation_of_a1_eq_one, div_one]
  apply Valuation.map_add_lt
  · rw [map_mul]
    calc V.valuation (algebraMap A K a1 - u * d) * V.valuation h
        ≤ V.valuation (algebraMap A K a1 - u * d) * 1 := by gcongr
      _ < 1 := by rw [mul_one, Valuation.map_sub_swap]; exact imaginary_part_inequality
  · exact main_implication_one_holds_number_theoretic_transfer

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure
