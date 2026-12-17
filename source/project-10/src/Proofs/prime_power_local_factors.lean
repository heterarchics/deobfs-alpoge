module

public import Proofs.multiplicative_function_conjectures

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

private theorem p_not_divides_four_in_adic {p : ℕ} (p_ge_five : 5 ≤ p) : ¬ (p : ℤ) ∣ 4 := fun h => by
  have h4 : p ∣ 4 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) h4
  omega

private theorem prime_ge_five_not_divides_27 {p : ℕ} (hp : p.Prime) (p_ge_five : 5 ≤ p) : ¬ (p : ℤ) ∣ 27 :=
  fun h => by
    have h_exp_lower_bound : p ∣ 3 ^ 3 := by norm_num; exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h_exp_lower_bound)
    omega

private theorem exact_power_not_divide_product {p : ℕ} (hp : p.Prime) {c A : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    {a e : ℕ} (ha : (p : ℤ) ^ a ∣ A) (ha' : ¬ (p : ℤ) ^ (a + 1) ∣ A) :
    ¬ (p : ℤ) ^ (e * a + 1) ∣ c * A ^ e := by
  obtain ⟨A', rfl⟩ := ha
  have hA' : ¬ (p : ℤ) ∣ A' := fun h => ha' (by rw [pow_succ]; exact mul_dvd_mul_left _ h)
  have prime_int_p : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [show c * ((p : ℤ) ^ a * A') ^ e = (p : ℤ) ^ (e * a) * (c * A' ^ e) by
      rw [mul_pow, pow_mul']; ring,
    pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]
  intro h
  rcases prime_int_p.dvd_mul.mp h with h | h
  · exact hc h
  · exact hA' (prime_int_p.dvd_of_dvd_pow h)

private theorem exists_maximal_power_dividing (q X : ℤ) {lo c : ℕ} (hlo : lo ≤ c) (h : q ^ lo ∣ X) :
    ∃ a, lo ≤ a ∧ a ≤ c ∧ ∀ i ≤ c, (q ^ i ∣ X ↔ i ≤ a) :=
  ⟨Nat.findGreatest (fun i => q ^ i ∣ X) c, Nat.le_findGreatest hlo h, Nat.findGreatest_le c,
    fun _ hi => ⟨fun hi' => Nat.le_findGreatest hi hi',
      fun hia => (pow_dvd_pow q hia).trans (Nat.findGreatest_spec (P := fun i => q ^ i ∣ X) hlo h)⟩⟩

private theorem local_factor_vanishes_for_large_k {p k : ℕ} {A B : ℤ} (hk : 9 ≤ k) :
    local_factor_contribution p A B k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

private theorem indicator_as_conjunction {p e : ℕ} {A B : ℤ} (he : 2 ≤ e) :
    (local_sign p e A B : ℝ) = indicator_prop (elliptic_curve_discriminant A B ≠ 0 ∧ is_special_prime_weierstrass_curve_modular_arithmetic p A B ∧
      not_highly_divisible p A B ∧ adjusted_exponent_weierstrass_curve_modular_arithmetic p A B + 2 = e) := by
  simp only [local_sign, indicator_prop, show e ≠ 0 by omega, show e ≠ 1 by omega, ite_false]
  split_ifs <;> simp

open Classical in
private theorem prop_indicator_as_real (P : Prop) :
    indicator_prop P = ((if P then 1 else 0 : ℤ) : ℝ) := by
  rw [indicator_prop]
  split_ifs <;> simp

private theorem main_identity_small_k {p : ℕ} {A B : ℤ} {a b : ℕ}
    (hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a) (hA2 : (p : ℤ) ^ 2 ∣ A ↔ 2 ≤ a) (coeff_map_2 : (p : ℤ) ^ 3 ∣ A ↔ 3 ≤ a)
    (homogeneous_ideal_mem : (p : ℤ) ^ 4 ∣ A ↔ 4 ≤ a) (etale_lifting_3 : (p : ℤ) ^ 2 ∣ B ↔ 2 ≤ b)
    (p_adic_instances : (p : ℤ) ^ 3 ∣ B ↔ 3 ≤ b) (integrality_adjoint_kernel_2 : (p : ℤ) ^ 4 ∣ B ↔ 4 ≤ b)
    (chain_link : (p : ℤ) ^ 5 ∣ B ↔ 5 ≤ b) (h_dual_bound : (p : ℤ) ^ 6 ∣ B ↔ 6 ≤ b)
    (hD : ∀ m, (p : ℤ) ^ m ∣ elliptic_curve_discriminant A B ↔ elliptic_curve_discriminant A B = 0 ∨ m ≤ disc_val_at_p p A B)
    (ideal_restriction_norm_bound : elliptic_curve_discriminant A B = 0 ∨ min (3 * a) (2 * b) ≤ disc_val_at_p p A B)
    (h_ex_in_a : a < 4 → 3 * a < 2 * b → elliptic_curve_discriminant A B ≠ 0 ∧ disc_val_at_p p A B ≤ 3 * a)
    (h_iterate_bound_2 : b < 6 → 2 * b < 3 * a → elliptic_curve_discriminant A B ≠ 0 ∧ disc_val_at_p p A B ≤ 2 * b)
    (ha4 : a ≤ 4) (h_last_component_4 : b ≤ 6) {k : ℕ} (hk : 1 ≤ k) (truncated_lemma : k ≤ 8) :
    indicator_prop (elliptic_curve_discriminant A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ disc_val_at_p p A B ∧ disc_val_at_p p A B + 1 = k + 2) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ disc_val_at_p p A B = k + 2))) =
      indicator_prop (coprime_power_divides p (k + 1) A B) - indicator_prop (coprime_power_divides p (k + 2) A B) +
      (if 5 ≤ k then
        indicator_prop (p_exact_divisibility_cond p (k - 4) A B) - indicator_prop (p_exact_divisibility_cond p (k - 3) A B)
      else 0) + local_factor_contribution p A B k := by
  interval_cases k <;> interval_cases a <;> interval_cases b <;>
    simp only [local_factor_contribution, coprime_power_divides, p_exact_divisibility_cond, p_pow_divisibility_weierstrass_curve_modular_arithmetic, prop_indicator_as_real,
      pow_one, hA1, hA2, coeff_map_2, homogeneous_ideal_mem, etale_lifting_3, p_adic_instances, integrality_adjoint_kernel_2, chain_link, h_dual_bound, hD, Nat.reduceLeDiff, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true, false_and,
      and_false, not_true_eq_false, not_false_eq_true, false_or, or_false, add_zero, sub_zero,
      ← Int.cast_sub, ← Int.cast_add, Int.cast_inj] <;>
    clear hA1 hA2 coeff_map_2 homogeneous_ideal_mem etale_lifting_3 p_adic_instances integrality_adjoint_kernel_2 chain_link h_dual_bound hD <;>
    generalize disc_val_at_p p A B = v at * <;>
    generalize elliptic_curve_discriminant A B = D at * <;>
    (try split_ifs) <;> omega

private theorem main_identity_large_k {p : ℕ} {A B : ℤ} {a b : ℕ}
    (hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a) (hA2 : (p : ℤ) ^ 2 ∣ A ↔ 2 ≤ a) (coeff_map_2 : (p : ℤ) ^ 3 ∣ A ↔ 3 ≤ a)
    (p_adic_instances : (p : ℤ) ^ 3 ∣ B ↔ 3 ≤ b)
    (hD : ∀ m, (p : ℤ) ^ m ∣ elliptic_curve_discriminant A B ↔ elliptic_curve_discriminant A B = 0 ∨ m ≤ disc_val_at_p p A B)
    (h_ex_in_a : a < 4 → 3 * a < 2 * b → elliptic_curve_discriminant A B ≠ 0 ∧ disc_val_at_p p A B ≤ 3 * a)
    (h_iterate_bound_2 : b < 6 → 2 * b < 3 * a → elliptic_curve_discriminant A B ≠ 0 ∧ disc_val_at_p p A B ≤ 2 * b)
    {k : ℕ} (k_j_bound : 9 ≤ k) :
    indicator_prop (elliptic_curve_discriminant A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ disc_val_at_p p A B ∧ disc_val_at_p p A B + 1 = k + 2) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ disc_val_at_p p A B = k + 2))) =
      indicator_prop (coprime_power_divides p (k + 1) A B) - indicator_prop (coprime_power_divides p (k + 2) A B) +
      (if 5 ≤ k then
        indicator_prop (p_exact_divisibility_cond p (k - 4) A B) - indicator_prop (p_exact_divisibility_cond p (k - 3) A B)
      else 0) + local_factor_contribution p A B k := by
  simp only [local_factor_vanishes_for_large_k k_j_bound, show 5 ≤ k by omega, ite_true, coprime_power_divides,
    p_exact_divisibility_cond, prop_indicator_as_real, hA1, hA2, coeff_map_2, p_adic_instances, hD]
  simp only [add_zero, ← Int.cast_sub, ← Int.cast_add, Int.cast_inj]
  generalize disc_val_at_p p A B = v at *
  generalize elliptic_curve_discriminant A B = D at *
  split_ifs <;> omega

theorem recurrence_relation_property_holds : recurrence_relation_for_prime_ge5 := by
  intro p hp p_ge_five A B
  have := Fact.mk hp
  obtain ⟨a, -, ha4, hA⟩ := exists_maximal_power_dividing (p : ℤ) A (lo := 0) (c := 4) (by norm_num)
    (by simp)
  obtain ⟨b, -, h_last_component_4, hB⟩ := exists_maximal_power_dividing (p : ℤ) B (lo := 0) (c := 6) (by norm_num)
    (by simp)
  have hA1 : (p : ℤ) ∣ A ↔ 1 ≤ a := by simpa using hA 1 (by norm_num)
  have hD : ∀ m, (p : ℤ) ^ m ∣ elliptic_curve_discriminant A B ↔ elliptic_curve_discriminant A B = 0 ∨ m ≤ disc_val_at_p p A B :=
    fun m => padicValInt_dvd_iff m _
  have hD1 : (p : ℤ) ∣ elliptic_curve_discriminant A B ↔ elliptic_curve_discriminant A B = 0 ∨ 1 ≤ disc_val_at_p p A B := by
    simpa using hD 1
  have h_poly_ineq : (p : ℤ) ^ (3 * a) ∣ 4 * A ^ 3 :=
    dvd_mul_of_dvd_right (by rw [pow_mul']; exact pow_dvd_pow_of_dvd ((hA a ha4).mpr le_rfl) 3) 4
  have h_nonneg_b_sq : (p : ℤ) ^ (2 * b) ∣ 27 * B ^ 2 :=
    dvd_mul_of_dvd_right (by rw [pow_mul']; exact pow_dvd_pow_of_dvd ((hB b h_last_component_4).mpr le_rfl) 2) 27
  have ideal_restriction_norm_bound : elliptic_curve_discriminant A B = 0 ∨ min (3 * a) (2 * b) ≤ disc_val_at_p p A B :=
    (hD _).mp (dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans h_poly_ineq)
      ((pow_dvd_pow _ (min_le_right _ _)).trans h_nonneg_b_sq))
  have h_ex_in_a : a < 4 → 3 * a < 2 * b → elliptic_curve_discriminant A B ≠ 0 ∧ disc_val_at_p p A B ≤ 3 * a := by
    intro ha hab
    have h := exact_power_not_divide_product (e := 3) hp (p_not_divides_four_in_adic p_ge_five) ((hA a ha4).mpr le_rfl)
      (by rw [hA (a + 1) (by omega)]; omega)
    rw [← dvd_add_left ((pow_dvd_pow _ (by omega : 3 * a + 1 ≤ 2 * b)).trans h_nonneg_b_sq)] at h
    change ¬ _ ∣ elliptic_curve_discriminant A B at h
    rw [hD] at h
    push Not at h
    exact ⟨h.1, by omega⟩
  have h_iterate_bound_2 : b < 6 → 2 * b < 3 * a → elliptic_curve_discriminant A B ≠ 0 ∧ disc_val_at_p p A B ≤ 2 * b := by
    intro hb hab
    have h := exact_power_not_divide_product (e := 2) hp (prime_ge_five_not_divides_27 hp p_ge_five)
      ((hB b h_last_component_4).mpr le_rfl) (by rw [hB (b + 1) (by omega)]; omega)
    rw [← dvd_add_right ((pow_dvd_pow _ (by omega : 2 * b + 1 ≤ 3 * a)).trans h_poly_ineq)] at h
    change ¬ _ ∣ elliptic_curve_discriminant A B at h
    rw [hD] at h
    push Not at h
    exact ⟨h.1, by omega⟩
  have h_not_lt_five : ¬ p < 5 := by omega
  have hA2 := hA 2 (by norm_num)
  have coeff_map_2 := hA 3 (by norm_num)
  have homogeneous_ideal_mem := hA 4 le_rfl
  have etale_lifting_3 := hB 2 (by norm_num)
  have p_adic_instances := hB 3 (by norm_num)
  have integrality_adjoint_kernel_2 := hB 4 (by norm_num)
  have chain_link := hB 5 (by norm_num)
  have h_dual_bound := hB 6 le_rfl
  have special_prime_iff : is_special_prime_weierstrass_curve_modular_arithmetic p A B ↔
      (elliptic_curve_discriminant A B = 0 ∨ 2 ≤ disc_val_at_p p A B) ∧ (1 ≤ a → 2 ≤ b) := by
    simp only [is_special_prime_weierstrass_curve_modular_arithmetic, h_not_lt_five, false_or, hA1, etale_lifting_3, hD]
  have h_main_bound_2 : not_highly_divisible p A B ↔ ¬ (4 ≤ a ∧ 6 ≤ b) := by
    simp only [not_highly_divisible, homogeneous_ideal_mem, h_dual_bound]
  have h_cong_lift : correction_exponent_weierstrass_curve_modular_arithmetic p A B =
      if elliptic_curve_discriminant A B = 0 ∨ 1 ≤ disc_val_at_p p A B then if 1 ≤ a then 2 else 1 else 0 := by
    simp only [correction_exponent_weierstrass_curve_modular_arithmetic, h_not_lt_five, hD1, hA1, ite_false]
  have h_nilpotent_2 : ∀ e, (elliptic_curve_discriminant A B ≠ 0 ∧ is_special_prime_weierstrass_curve_modular_arithmetic p A B ∧ not_highly_divisible p A B ∧
      adjusted_exponent_weierstrass_curve_modular_arithmetic p A B + 2 = e) ↔ elliptic_curve_discriminant A B ≠ 0 ∧ ¬ (4 ≤ a ∧ 6 ≤ b) ∧
      ((a = 0 ∧ 2 ≤ disc_val_at_p p A B ∧ disc_val_at_p p A B + 1 = e) ∨
        (1 ≤ a ∧ 2 ≤ b ∧ disc_val_at_p p A B = e)) := by
    intro e
    rw [special_prime_iff, h_main_bound_2, adjusted_exponent_weierstrass_curve_modular_arithmetic, h_cong_lift]
    generalize disc_val_at_p p A B = v at *
    generalize elliptic_curve_discriminant A B = D at *
    split_ifs <;> omega
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · simp only [prop_indicator_as_real, ← Int.cast_add, ← Int.cast_neg, Int.cast_inj]
    simp only [local_sign, is_special_prime_weierstrass_curve_modular_arithmetic, coprime_power_divides, p_pow_divisibility_weierstrass_curve_modular_arithmetic, h_not_lt_five, false_or, one_ne_zero, ite_false,
      ite_true, pow_one, hA1, etale_lifting_3, hD]
    generalize disc_val_at_p p A B = v at *
    generalize elliptic_curve_discriminant A B = D at *
    split_ifs <;> omega
  · apply Int.cast_injective (α := ℝ)
    rw [indicator_as_conjunction le_rfl, h_nilpotent_2, indicator_prop, Int.cast_zero]
    split_ifs with hc
    · revert hc ideal_restriction_norm_bound
      generalize disc_val_at_p p A B = v
      omega
    · rfl
  · rw [indicator_as_conjunction (by omega), h_nilpotent_2]
    rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with truncated_lemma | k_j_bound
    · exact main_identity_small_k hA1 hA2 coeff_map_2 homogeneous_ideal_mem etale_lifting_3 p_adic_instances integrality_adjoint_kernel_2 chain_link h_dual_bound hD ideal_restriction_norm_bound h_ex_in_a h_iterate_bound_2
        ha4 h_last_component_4 hk truncated_lemma
    · exact main_identity_large_k hA1 hA2 coeff_map_2 p_adic_instances hD h_ex_in_a h_iterate_bound_2 k_j_bound

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
