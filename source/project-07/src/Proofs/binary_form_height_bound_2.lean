module
public import Proofs.elliptic_integral_points

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_4.heights_valuations_kahler

theorem homogeneous_form_bound (n : ℕ) (φ : ℤ[X]) (H : ℤ) (hH : ∀ i, |φ.coeff i| ≤ H) (x y : ℤ) :
    |homogeneous_form_eval_integral_point_heights n φ x y| ≤ (n + 1) * H * max |x| |y| ^ n := by
  have h_alg_indep_apply : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  unfold homogeneous_form_eval_integral_point_heights
  calc |∑ i ∈ Finset.range (n + 1), φ.coeff i * x ^ i * y ^ (n - i)|
      ≤ ∑ i ∈ Finset.range (n + 1), |φ.coeff i * x ^ i * y ^ (n - i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), H * max |x| |y| ^ n := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |φ.coeff i| * |x| ^ i * |y| ^ (n - i) ≤ H * max |x| |y| ^ i * max |x| |y| ^ (n - i) := by
            gcongr
            · exact hH i
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = H * max |x| |y| ^ n := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi']
    _ = (n + 1) * H * max |x| |y| ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem homogeneous_form_rational_identity (n : ℕ) (φ : ℤ[X]) (total_coeff_degree : (φ.map (Int.castRingHom ℚ)).natDegree ≤ n)
    (x y : ℤ) (hy : y ≠ 0) :
    ((homogeneous_form_eval_integral_point_heights n φ x y : ℤ) : ℚ) = (y : ℚ) ^ n * (φ.map (Int.castRingHom ℚ)).eval ((x : ℚ) / y) := by
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le total_coeff_degree), Finset.mul_sum]
  unfold homogeneous_form_eval_integral_point_heights
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.add_sub_cancel' hi', pow_add]
  field_simp

theorem coprime_zero_set_cardinality_bound (n : ℕ) (φ : ℤ[X]) (hsq : squarefree_degree_n_or_n_minus_one n (φ.map (Int.castRingHom ℚ))) :
    {p : ℤ × ℤ | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = 0 ∧ IsCoprime p.1 p.2}.encard ≤ ((2 * n + 2 : ℕ) : ℕ∞) := by
  have kernel_nonzero : φ.map (Int.castRingHom ℚ) ≠ 0 := fun h => not_squarefree_zero (h ▸ hsq.1)
  have total_coeff_degree : (φ.map (Int.castRingHom ℚ)).natDegree ≤ n := by rcases hsq.2 with h | h <;> omega
  let R : Finset (ℤ × ℤ) := {(1, 0), (-1, 0)} ∪ (φ.map (Int.castRingHom ℚ)).roots.toFinset.biUnion
    fun q => {(q.num, (q.den : ℤ)), (-q.num, -(q.den : ℤ))}
  have hsub : {p : ℤ × ℤ | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = 0 ∧ IsCoprime p.1 p.2} ⊆ (R : Set (ℤ × ℤ)) := by
    rintro ⟨x, y⟩ ⟨boolean_component_weight, hc⟩
    simp only [R, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion, Multiset.mem_toFinset]
    rcases eq_or_ne y 0 with rfl | hy
    · left
      rcases Int.isUnit_iff.mp (isCoprime_zero_right.mp hc) with rfl | rfl <;> simp
    · right
      have bounded_integral_power_and_root : ((x : ℚ) / y) ∈ (φ.map (Int.castRingHom ℚ)).roots := by
        rw [mem_roots kernel_nonzero, IsRoot.def]
        have h := homogeneous_form_rational_identity n φ total_coeff_degree x y hy
        simp only at boolean_component_weight
        rw [boolean_component_weight, Int.cast_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hy))
      refine ⟨(x : ℚ) / y, bounded_integral_power_and_root, ?_⟩
      have hcop : Nat.Coprime x.natAbs y.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hc
      rcases hy.lt_or_gt with hneg | hpos
      · have hq : ((x : ℚ) / y) = ((-x : ℤ) : ℚ) / ((-y : ℤ) : ℚ) := by push_cast; rw [neg_div_neg_eq]
        have h2 : Nat.Coprime (-x).natAbs (-y).natAbs := by simpa only [Int.natAbs_neg] using hcop
        have hnum := Rat.num_div_eq_of_coprime (by omega) h2
        have hden := Rat.den_div_eq_of_coprime (by omega) h2
        rw [hq, hnum, hden]
        simp
      · rw [Rat.num_div_eq_of_coprime hpos hcop, Rat.den_div_eq_of_coprime hpos hcop]
        simp
  have hcard : R.card ≤ 2 * n + 2 := by
    have h1 : ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)).card ≤ 2 := Finset.card_le_two
    have h2 : ((φ.map (Int.castRingHom ℚ)).roots.toFinset.biUnion
        fun q => ({(q.num, (q.den : ℤ)), (-q.num, -(q.den : ℤ))} : Finset (ℤ × ℤ))).card ≤ 2 * n := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun q _ => Finset.card_le_two).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      have := (Multiset.toFinset_card_le (φ.map (Int.castRingHom ℚ)).roots).trans
        ((card_roots' _).trans total_coeff_degree)
      omega
    exact (Finset.card_union_le _ _).trans (by omega)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hcard

private lemma coprime_zero_set_finite (n : ℕ) (φ : ℤ[X]) (hsq : squarefree_degree_n_or_n_minus_one n (φ.map (Int.castRingHom ℚ))) :
    {p : ℤ × ℤ | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = 0 ∧ IsCoprime p.1 p.2}.Finite :=
  Set.finite_of_encard_le_coe (coprime_zero_set_cardinality_bound n φ hsq)

private lemma height_bound_implies_bounded_coprime_representations (hsum : height_bound_for_fixed_value_solutions) : bounded_coprime_representations := by
  intro n hn
  obtain ⟨N₀, hN₀⟩ := hsum n hn (2 * n)
  refine ⟨N₀, (n + 1) ^ 2 * N₀ + N₀ + 2, fun φ H m hsq hH hC => ?_⟩
  set C := (n + 1) ^ 2 * N₀ + N₀ + 2 with h_c_def_3
  by_contra hlt
  rw [not_le] at hlt
  have hm : m ≠ 0 := by
    rintro rfl
    simp only [abs_zero] at hC
    exact (hC.trans_le' (by positivity)).false
  obtain ⟨p, hp, h_j_bound_2⟩ := hN₀ φ H m _ hsq hH hm (fun p hp => hp) hlt
  obtain ⟨boolean_component_weight, -⟩ := hp
  set M := max |p.1| |p.2|
  have hbound := homogeneous_form_bound n φ H hH p.1 p.2
  rw [boolean_component_weight] at hbound
  have hpos : 0 < |m| := abs_pos.mpr hm
  have h_alg_indep_apply : (0 : ℤ) ≤ H := by positivity
  have omega1_relation : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have v_le_bound_expr : |m| ≤ (((n + 1) ^ 2 * N₀ * H ^ (N₀ + 2) : ℕ) : ℤ) := by
    have h1 : |m| * |m| ≤ ((n + 1) * H * M ^ n) * ((n + 1) * H * M ^ n) :=
      mul_le_mul hbound hbound hpos.le (hpos.le.trans hbound)
    have h2 : ((n + 1) * H * M ^ n) * ((n + 1) * H * M ^ n) = (n + 1) ^ 2 * H ^ 2 * M ^ (2 * n) := by
      rw [mul_comm 2 n, pow_mul]; ring
    have h3 : (n + 1 : ℤ) ^ 2 * H ^ 2 * M ^ (2 * n) ≤ (n + 1) ^ 2 * H ^ 2 * (N₀ * H ^ N₀ * |m|) := by
      gcongr
    refine le_of_mul_le_mul_right ?_ hpos
    calc |m| * |m| ≤ (n + 1 : ℤ) ^ 2 * H ^ 2 * (N₀ * H ^ N₀ * |m|) := h1.trans (h2 ▸ h3)
      _ = (((n + 1) ^ 2 * N₀ * H ^ (N₀ + 2) : ℕ) : ℤ) * |m| := by push_cast; ring
  have logHeight_nat_bound : (n + 1) ^ 2 * N₀ * H ^ (N₀ + 2) ≤ C * H ^ C := by
    rcases Nat.eq_zero_or_pos H with rfl | h_h_pos
    · simp [h_c_def_3]
    · gcongr <;> omega
  have : |m| ≤ ((C * H ^ C : ℕ) : ℤ) := v_le_bound_expr.trans (by exact_mod_cast logHeight_nat_bound)
  push_cast at this
  exact absurd hC (not_lt.mpr this)

private lemma coprime_nonzero_value_set_finite (hsum : height_bound_for_fixed_value_solutions) (n : ℕ) (hn : 3 ≤ n) (φ : ℤ[X]) (H : ℕ)
    (hsq : squarefree_degree_n_or_n_minus_one n (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H) (m : ℤ) (hm : m ≠ 0) :
    {p : ℤ × ℤ | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}.Finite := by
  obtain ⟨N₁, hN₁⟩ := hsum n hn 1
  set S := {p : ℤ × ℤ | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}
  set B : ℤ := N₁ * H ^ N₁ * |m|
  have h_vanishing_graded : (S ∩ {p | B < max |p.1| |p.2|}).Finite := by
    refine Set.finite_of_encard_le_coe (k := N₁) ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨p, hp, h_j_bound_2⟩ := hN₁ φ H m _ hsq hH hm (fun p hp => hp.1) hlt
    rw [pow_one] at h_j_bound_2
    exact absurd hp.2 (not_lt.mpr h_j_bound_2)
  refine (h_vanishing_graded.union ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B))).subset ?_
  rintro ⟨x, y⟩ hp
  by_cases hb : B < max |x| |y|
  · exact Or.inl ⟨hp, hb⟩
  · rw [not_lt, max_le_iff, abs_le, abs_le] at hb
    exact Or.inr ⟨⟨hb.1.1, hb.1.2⟩, ⟨hb.2.1, hb.2.2⟩⟩

theorem parametrization_bound_implies_binary_form_height_bound : height_bound_implies_two_properties := by
  intro hsum
  have hL := height_bound_implies_bounded_coprime_representations hsum
  refine ⟨hL, fun n hn φ hsq => ?_⟩
  obtain ⟨commute_p_n_p_l, C, h_intro_15⟩ := hL n hn
  set H : ℕ := ∑ i ∈ Finset.range (φ.natDegree + 1), (φ.coeff i).natAbs
  have hH : ∀ i, |φ.coeff i| ≤ H := by
    intro i
    by_cases hi : i ≤ φ.natDegree
    · rw [← Int.natCast_natAbs]
      exact_mod_cast Finset.single_le_sum (f := fun j => (φ.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi), abs_zero]
      positivity
  set S : ℤ → Set (ℤ × ℤ) := fun m => {p : ℤ × ℤ | homogeneous_form_eval_integral_point_heights n φ p.1 p.2 = m ∧ IsCoprime p.1 p.2}
  have hfin : ∀ m, (S m).Finite := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · exact coprime_zero_set_finite n φ hsq
    · exact coprime_nonzero_value_set_finite hsum n hn φ H hsq hH m hm
  set K : ℤ := ((C * H ^ C : ℕ) : ℤ)
  refine ⟨commute_p_n_p_l + ∑ m ∈ Finset.Icc (-K) K, (S m).ncard, fun m => ?_⟩
  by_cases hm : K < |m|
  · refine (h_intro_15 φ H m hsq hH (by simpa [K] using hm)).trans ?_
    exact_mod_cast Nat.le_add_right _ _
  · rw [not_lt, abs_le] at hm
    change (S m).encard ≤ _
    rw [← (hfin m).cast_ncard_eq]
    have hmem : m ∈ Finset.Icc (-K) K := Finset.mem_Icc.mpr hm
    have := Finset.single_le_sum (f := fun m => (S m).ncard) (fun _ _ => Nat.zero_le _) hmem
    exact_mod_cast this.trans (Nat.le_add_left _ _)

end valuation_height_bounds_4.Integral
