module

public import Proofs.abc_quality_growth_bound

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

private theorem discriminant_gcd_positive {A : ℤ} (B : ℤ) (hA : A ≠ 0) : 0 < discriminant_gcd A B :=
  Nat.gcd_pos_of_pos_left _ (by positivity)

private theorem reduced_a_times_discriminant_gcd_eq_4A_cubed (A B : ℤ) : reduced_a_invariant A B * discriminant_gcd A B = 4 * A ^ 3 := by
  refine Int.ediv_mul_cancel (Int.natCast_dvd.mpr ?_)
  simpa [discriminant_gcd, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _

private theorem reduced_b_times_discriminant_gcd_eq_27B_sq (A B : ℤ) :
    reduced_b_invariant A B * discriminant_gcd A B = 27 * B ^ 2 := by
  refine Int.ediv_mul_cancel (Int.natCast_dvd.mpr ?_)
  simpa [discriminant_gcd, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _

private theorem gcd_decomposition_cases {A B : ℤ} {a b : ℕ} (hA : A ≠ 0) (h : reduced_invariant_pair A B = (a, b)) :
    (reduced_a_invariant A B = a ∧ reduced_b_invariant A B = b) ∨ (reduced_a_invariant A B = -b ∧ reduced_b_invariant A B = a + b) ∨
      (reduced_a_invariant A B = -(a + b) ∧ reduced_b_invariant A B = a) := by
  have boolean_component_weight : 0 ≤ reduced_b_invariant A B := by
    have h1 := reduced_b_times_discriminant_gcd_eq_27B_sq A B
    have h2 : (0 : ℤ) < discriminant_gcd A B := by exact_mod_cast discriminant_gcd_positive B hA
    nlinarith [sq_nonneg B]
  unfold reduced_invariant_pair sum_reduced_invariants at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem factorization_of_4A3 {A : ℤ} (B : ℤ) (hA : A ≠ 0) (p : ℕ) :
    (4 : ℕ).factorization p + 3 * A.natAbs.factorization p =
      (reduced_a_invariant A B).natAbs.factorization p + (discriminant_gcd A B).factorization p := by
  have h : (reduced_a_invariant A B).natAbs * discriminant_gcd A B = 4 * A.natAbs ^ 3 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (reduced_a_times_discriminant_gcd_eq_4A_cubed A B)
  have hA' : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hu : (reduced_a_invariant A B).natAbs ≠ 0 := by
    rintro hu; simp [hu, hA] at h
  have := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul hu (discriminant_gcd_positive B hA).ne', Nat.factorization_mul
    (by norm_num : (4 : ℕ) ≠ 0) (pow_ne_zero 3 hA'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  omega

private theorem factorization_of_27B2 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (p : ℕ) :
    (27 : ℕ).factorization p + 2 * B.natAbs.factorization p =
      (reduced_b_invariant A B).natAbs.factorization p + (discriminant_gcd A B).factorization p := by
  have h : (reduced_b_invariant A B).natAbs * discriminant_gcd A B = 27 * B.natAbs ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (reduced_b_times_discriminant_gcd_eq_27B_sq A B)
  have hB' : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have boolean_component_weight : (reduced_b_invariant A B).natAbs ≠ 0 := by
    rintro boolean_component_weight; simp [boolean_component_weight, hB] at h
  have := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul boolean_component_weight (discriminant_gcd_positive B hA).ne', Nat.factorization_mul
    (by norm_num : (27 : ℕ) ≠ 0) (pow_ne_zero 2 hB'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  omega

private theorem no_high_multiplicity_for_reduced {A B : ℤ} (hr : no_high_power_divisibility A B) (hA : A ≠ 0)
    (hB : B ≠ 0) {p : ℕ} (hp : p.Prime) :
    ¬ (4 ≤ A.natAbs.factorization p ∧ 6 ≤ B.natAbs.factorization p) := by
  rintro ⟨h4, reduction_coordinate_height_dichotomy⟩
  refine hr p hp ⟨?_, ?_⟩
  · rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hA)).mpr h4
  · rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hB)).mpr reduction_coordinate_height_dichotomy

private theorem prime_divisibility_criterion {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) {p : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (h_bezout_identity_2 : ¬ (p : ℤ) ∣ reduced_a_invariant A B * reduced_b_invariant A B * sum_reduced_invariants A B) :
    p ∣ coprime_large_prime_product A B ↔ 2 ≤ A.natAbs.factorization p ∧ 3 ≤ B.natAbs.factorization p := by
  have hA' : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hB' : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hu : (reduced_a_invariant A B).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      h_bezout_identity_2 (((Int.natCast_dvd.mpr h).mul_right _).mul_right _)
  have boolean_component_weight : (reduced_b_invariant A B).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      h_bezout_identity_2 (((Int.natCast_dvd.mpr h).mul_left _).mul_right _)
  have h4 : (4 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h_exp_lower_bound : (27 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 3 by norm_num; exact h))
    omega
  have hc := factorization_of_4A3 B hA p
  have hs := factorization_of_27B2 hA hB p
  have hgcd : Nat.gcd A.natAbs B.natAbs ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  unfold coprime_large_prime_product
  rw [Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hq
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq.1.1).mp hpq
    have h1 := (hp.dvd_iff_one_le_factorization hA').mp (hq.1.2.1.trans (Nat.gcd_dvd_left _ _))
    omega
  · rintro ⟨h2, -⟩
    refine ⟨p, ?_, dvd_rfl⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨hp, Nat.dvd_gcd ?_ ?_, hgcd⟩, h5, h_bezout_identity_2⟩
    · exact (hp.dvd_iff_one_le_factorization hA').mpr (by omega)
    · exact (hp.dvd_iff_one_le_factorization hB').mpr (by omega)

private theorem uniqueness_of_reduced_pair {A B A' B' : ℤ} (hr : no_high_power_divisibility A B) (hr' : no_high_power_divisibility A' B')
    (hA : A ≠ 0) (hB : B ≠ 0) (hA' : A' ≠ 0) (hB' : B' ≠ 0)
    (hu : reduced_a_invariant A B = reduced_a_invariant A' B') (boolean_component_weight : reduced_b_invariant A B = reduced_b_invariant A' B')
    (bounded_dep_constant : 0 < B ↔ 0 < B')
    (h_unit_modulation : ∀ p : ℕ, p.Prime →
      (2 ≤ A.natAbs.factorization p ∧ 3 ≤ B.natAbs.factorization p ↔
        2 ≤ A'.natAbs.factorization p ∧ 3 ≤ B'.natAbs.factorization p)) :
    A = A' ∧ B = B' := by
  have hg : discriminant_gcd A B = discriminant_gcd A' B' := by
    refine Nat.eq_of_factorization_eq (discriminant_gcd_positive B hA).ne' (discriminant_gcd_positive B' hA').ne' fun p => ?_
    by_cases hp : p.Prime
    · have := factorization_of_4A3 B hA p
      have := factorization_of_4A3 B' hA' p
      have := factorization_of_27B2 hA hB p
      have := factorization_of_27B2 hA' hB' p
      have := no_high_multiplicity_for_reduced hr hA hB hp
      have := no_high_multiplicity_for_reduced hr' hA' hB' hp
      have := h_unit_modulation p hp
      rw [hu, boolean_component_weight] at *
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have h_poly_ineq := reduced_a_times_discriminant_gcd_eq_4A_cubed A B
  have hsq := reduced_b_times_discriminant_gcd_eq_27B_sq A B
  rw [hu, boolean_component_weight, hg, reduced_a_times_discriminant_gcd_eq_4A_cubed] at *
  rw [hg, reduced_b_times_discriminant_gcd_eq_27B_sq] at hsq
  refine ⟨(Odd.strictMono_pow (by decide : Odd 3)).injective (by linarith), ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : B ^ 2 = B' ^ 2) with h | h <;> omega

theorem main_theorem_14 : abc_triple_implies_multiplicity_bound := by
  classical
  intro h_pullback_prop a b s F hF
  set P := (6 * a * b * (a + b)).primeFactors with h_p_def_2
  set T : Finset (ℤ × ℤ) := {((a : ℤ), (b : ℤ)), (-(b : ℤ), (a : ℤ) + b), (-((a : ℤ) + b), (a : ℤ))}
  let key : ℤ × ℤ → (ℤ × ℤ) × Bool × Finset ℕ := fun q =>
    ((reduced_a_invariant q.1 q.2, reduced_b_invariant q.1 q.2), decide (0 < q.2),
      P.filter fun p => 2 ≤ q.1.natAbs.factorization p ∧ 3 ≤ q.2.natAbs.factorization p)
  have hmaps : Set.MapsTo key F
      ((T ×ˢ ((Finset.univ : Finset Bool) ×ˢ P.powerset) : Finset _) : Set _) := by
    intro q hq
    obtain ⟨-, hA, -, -, hab, -⟩ := hF q (Finset.mem_coe.mp hq)
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_powerset,
      Finset.filter_subset, and_true, key, T, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    exact gcd_decomposition_cases hA hab
  have hinj : Set.InjOn key F := by
    intro q hq q' hq' v_le_bound_expr
    obtain ⟨hr, hA, hB, hD, hab, hs⟩ := hF q (Finset.mem_coe.mp hq)
    obtain ⟨hr', hA', hB', -, hab', hs'⟩ := hF q' (Finset.mem_coe.mp hq')
    simp only [key, Prod.mk.injEq, decide_eq_decide] at v_le_bound_expr
    obtain ⟨⟨hu, boolean_component_weight⟩, bounded_dep_constant, weight_filter_eq⟩ := v_le_bound_expr
    have ha := (h_pullback_prop q.1 q.2 hA hB hD).1
    have hb := (h_pullback_prop q.1 q.2 hA hB hD).2.1
    rw [hab] at ha hb
    have hn : 6 * a * b * (a + b) ≠ 0 := by positivity
    refine Prod.ext_iff.mpr (uniqueness_of_reduced_pair hr hr' hA hB hA' hB' hu boolean_component_weight bounded_dep_constant fun p hp => ?_)
    by_cases hpP : p ∈ P
    · have := congrArg (p ∈ ·) weight_filter_eq
      simpa [hpP] using this
    have product_rule_arg : ¬ p ∣ 6 * a * b * (a + b) := fun h => hpP (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)
    have h5 : 5 ≤ p := by
      have h2 : p ≠ 2 := by rintro rfl; exact product_rule_arg ⟨3 * a * b * (a + b), by ring⟩
      have h3 : p ≠ 3 := by rintro rfl; exact product_rule_arg ⟨2 * a * b * (a + b), by ring⟩
      have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
      have := hp.two_le
      omega
    have h_bezout_identity_2 : ¬ (p : ℤ) ∣ reduced_a_invariant q.1 q.2 * reduced_b_invariant q.1 q.2 * sum_reduced_invariants q.1 q.2 := by
      intro h
      apply product_rule_arg
      have H_product_rule : reduced_a_invariant q.1 q.2 * reduced_b_invariant q.1 q.2 * sum_reduced_invariants q.1 q.2 =
          ((a * b * (a + b) : ℕ) : ℤ) ∨
          reduced_a_invariant q.1 q.2 * reduced_b_invariant q.1 q.2 * sum_reduced_invariants q.1 q.2 =
          -((a * b * (a + b) : ℕ) : ℤ) := by
        unfold sum_reduced_invariants
        rcases gcd_decomposition_cases hA hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [h1, h2] <;> push_cast
        · left; ring
        · right; ring
        · left; ring
      have : p ∣ a * b * (a + b) := by
        rcases H_product_rule with h' | h' <;> rw [h'] at h
        · exact Int.natCast_dvd_natCast.mp h
        · exact Int.natCast_dvd_natCast.mp (dvd_neg.mp h)
      exact this.trans ⟨6, by ring⟩
    have not_dvd_prod_x : ¬ (p : ℤ) ∣ reduced_a_invariant q'.1 q'.2 * reduced_b_invariant q'.1 q'.2 * sum_reduced_invariants q'.1 q'.2 := by
      simpa only [sum_reduced_invariants, hu, boolean_component_weight] using h_bezout_identity_2
    rw [← prime_divisibility_criterion hA hB hp h5 h_bezout_identity_2, ← prime_divisibility_criterion hA' hB' hp h5 not_dvd_prod_x, hs, hs']
  calc F.card ≤ (T ×ˢ (Finset.univ ×ˢ P.powerset)).card :=
        Finset.card_le_card_of_injOn key hmaps hinj
    _ ≤ 3 * (2 * 2 ^ P.card) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool,
          Finset.card_powerset]
        exact Nat.mul_le_mul_right _ Finset.card_le_three
    _ = 6 * 2 ^ P.card := by ring

end valuation_height_bounds_4.abc_discriminant_gcd
