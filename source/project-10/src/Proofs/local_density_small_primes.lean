module

public import Proofs.multiplicative_function_conjectures

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

private lemma sum_const_eq_c {m : ℕ} (hm : m ≠ 0) (c : ℝ) :
    avg_function_over_range m (fun _ _ => c) = c := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [avg_function_over_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

private lemma sum_monotone {m : ℕ} {φ ψ : ℤ → ℤ → ℝ} (h : ∀ A B, φ A B ≤ ψ A B) :
    avg_function_over_range m φ ≤ avg_function_over_range m ψ := by
  unfold avg_function_over_range
  gcongr with a _ b _
  exact h _ _

private lemma sum_nonneg_2 {m : ℕ} {φ : ℤ → ℤ → ℝ} (h : ∀ A B, 0 ≤ φ A B) :
    0 ≤ avg_function_over_range m φ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _ _) (by positivity)

private lemma sum_mul_const (m : ℕ) (c : ℝ) (φ : ℤ → ℤ → ℝ) :
    avg_function_over_range m (fun A B => c * φ A B) = c * avg_function_over_range m φ := by
  simp only [avg_function_over_range, ← Finset.mul_sum, mul_div_assoc]

private lemma indicator_nonneg_weierstrass_curve_modular_arithmetic (P : Prop) : 0 ≤ indicator_prop P := by
  unfold indicator_prop
  split_ifs <;> norm_num

private lemma sum_decomposition_prime_power (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    counting_function_weierstrass_curve_modular_arithmetic f (p ^ e) = avg_function_over_range (p ^ (6 * e)) fun A B =>
      (local_sign p e A B : ℝ) * local_weight_weierstrass_curve_modular_arithmetic f p e A B ^ ((5 : ℝ) / 6) := by
  have bounded_dep_constant (A B : ℤ) : global_sign (p ^ e) A B = local_sign p e A B := by
    rw [global_sign, hp.factorization_pow, Finsupp.prod_single_index]
    simp [local_sign]
  have homogeneous_scaling_identity (A B : ℤ) : global_weight f (p ^ e) A B = local_weight_weierstrass_curve_modular_arithmetic f p e A B := by
    rw [global_weight, hp.factorization_pow, Finsupp.prod_single_index]
    simp [local_weight_weierstrass_curve_modular_arithmetic]
  simp only [counting_function_weierstrass_curve_modular_arithmetic, bounded_dep_constant, homogeneous_scaling_identity]
  rw [show (p ^ e) ^ 6 = p ^ (6 * e) by ring]

private lemma sum_term_closed_form_small_prime (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (p_ge_five : p < 5)
    (k : ℕ) (A B : ℤ) :
    (local_sign p (k + 2) A B : ℝ) * local_weight_weierstrass_curve_modular_arithmetic f p (k + 2) A B ^ ((5 : ℝ) / 6) =
      indicator_prop (elliptic_curve_discriminant A B ≠ 0 ∧ not_highly_divisible p A B ∧ disc_val_at_p p A B = k) *
        ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) := by
  have hs : is_special_prime_weierstrass_curve_modular_arithmetic p A B := Or.inl p_ge_five
  have ht : correction_exponent_weierstrass_curve_modular_arithmetic p A B = 0 := by simp [correction_exponent_weierstrass_curve_modular_arithmetic, p_ge_five]
  have homogeneous_scaling_identity : local_weight_weierstrass_curve_modular_arithmetic f p (k + 2) A B = (p : ℝ) ^ k / (p : ℝ) ^ f p A B := by
    simp [local_weight_weierstrass_curve_modular_arithmetic, p_ge_five]
  rw [homogeneous_scaling_identity, local_sign, indicator_prop, adjusted_exponent_weierstrass_curve_modular_arithmetic, ht, Nat.sub_zero]
  split_ifs <;> first | omega | simp_all

theorem main_result_59 : prop_implication_small_primes := by
  intro hd f p hp
  have hprime : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have p_ge_five : p < 5 := by rcases hp with rfl | rfl <;> norm_num
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hnn (k : ℕ) (A B : ℤ) : 0 ≤ indicator_prop (elliptic_curve_discriminant A B ≠ 0 ∧ not_highly_divisible p A B ∧
      disc_val_at_p p A B = k) * ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) :=
    mul_nonneg (indicator_nonneg_weierstrass_curve_modular_arithmetic _) (by positivity)
  refine ⟨?_, fun k => ?_, fun k => ⟨sum_nonneg_2 (hnn k), ?_⟩, ?_⟩
  · conv_lhs => rw [← pow_one p]
    rw [sum_decomposition_prime_power f hprime]
    have h (A B : ℤ) : (local_sign p 1 A B : ℝ) * local_weight_weierstrass_curve_modular_arithmetic f p 1 A B ^ ((5 : ℝ) / 6) = -1 := by
      simp [local_sign, local_weight_weierstrass_curve_modular_arithmetic, is_special_prime_weierstrass_curve_modular_arithmetic, p_ge_five]
    simp only [h]
    exact sum_const_eq_c (pow_ne_zero _ hprime.ne_zero) _
  · rw [sum_decomposition_prime_power f hprime, density_contribution_at_k]
    congr 1
    funext A B
    exact sum_term_closed_form_small_prime f p_ge_five k A B
  · have existence_special_eigenvector (A B : ℤ) : indicator_prop (elliptic_curve_discriminant A B ≠ 0 ∧ not_highly_divisible p A B ∧
          disc_val_at_p p A B = k) * ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) ≤
        ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) *
          indicator_prop (not_highly_divisible p A B ∧ (p : ℤ) ^ k ∣ elliptic_curve_discriminant A B) := by
      unfold indicator_prop
      split_ifs with h1 h2
      · rw [mul_one, one_mul]
        exact Real.rpow_le_rpow (by positivity)
          (div_le_self (by positivity) (one_le_pow₀ hp1.le)) (by norm_num)
      · exact absurd ⟨h1.2.1, h1.2.2 ▸ padicValInt_dvd _⟩ h2
      · rw [zero_mul, mul_one]
        positivity
      · simp
    have exp_nilpotent_intertiner : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) = (p : ℝ) ^ k * (p : ℝ) ^ (-(k : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
      ring_nf
    calc density_contribution_at_k f p k
        ≤ ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) * avg_function_over_range (p ^ (6 * (k + 2))) fun A B =>
            indicator_prop (not_highly_divisible p A B ∧ (p : ℤ) ^ k ∣ elliptic_curve_discriminant A B) := by
          rw [← sum_mul_const]
          exact sum_monotone existence_special_eigenvector
      _ ≤ ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) * ((p : ℝ) ^ 12 / (p : ℝ) ^ k) := by
          gcongr
          exact hd p hp k _ (by omega)
      _ = (p : ℝ) ^ 12 * (p : ℝ) ^ (-(k : ℝ) / 6) := by
          rw [exp_nilpotent_intertiner]
          field_simp
  · have hm : 1 < p ^ (6 * (0 + 2)) := Nat.one_lt_pow (by norm_num) hprime.one_lt
    have h31 : elliptic_curve_discriminant 1 1 = 31 := by norm_num [elliptic_curve_discriminant]
    have h_main_bound_2 : not_highly_divisible p 1 1 := by
      rcases hp with rfl | rfl <;> norm_num [not_highly_divisible]
    have add_order_eq_n : disc_val_at_p p 1 1 = 0 := by
      rw [disc_val_at_p, h31]
      exact padicValInt.eq_zero_of_not_dvd (by rcases hp with rfl | rfl <;> norm_num)
    refine div_pos (Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _ _)
      ⟨1, Finset.mem_range.2 hm, Finset.sum_pos' (fun _ _ => hnn _ _ _)
        ⟨1, Finset.mem_range.2 hm, ?_⟩⟩) (by positivity)
    have hD : elliptic_curve_discriminant 1 1 ≠ 0 := by rw [h31]; norm_num
    simp only [Nat.cast_one, indicator_prop, hD, h_main_bound_2, add_order_eq_n, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte, one_mul]
    positivity

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
