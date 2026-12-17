module
public import Proofs.discriminant_volume_counting
public import Proofs.abc_quality_growth_bound
public import Proofs.kodaira_type_classify

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

noncomputable def avg_function_over_range (m : ℕ) (φ : ℤ → ℤ → ℝ) : ℝ :=
  (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, φ a b) / (m : ℝ) ^ 2

def periodic_mod_m (m : ℕ) (φ : ℤ → ℤ → ℝ) : Prop :=
  ∀ A B A' B' : ℤ, A ≡ A' [ZMOD m] → B ≡ B' [ZMOD m] → φ A B = φ A' B'

open Classical in
noncomputable def indicator_prop (P : Prop) : ℝ := if P then 1 else 0

def not_highly_divisible (p : ℕ) (A B : ℤ) : Prop := ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

def disc_val_at_p (p : ℕ) (A B : ℤ) : ℕ := padicValInt p (elliptic_curve_discriminant A B)

def stable_mod_p_for_p_2_3 (f : ℕ → ℤ → ℤ → ℕ) : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3) → ∀ A B A' B' : ℤ, elliptic_curve_discriminant A B ≠ 0 →
    A ≡ A' [ZMOD (p : ℤ) ^ (6 * (disc_val_at_p p A B + 2))] →
    B ≡ B' [ZMOD (p : ℤ) ^ (6 * (disc_val_at_p p A B + 2))] → f p A B = f p A' B'

theorem zero_function_is_stable : stable_mod_p_for_p_2_3 fun _ _ _ => 0 :=
  fun _ _ _ _ _ _ _ _ _ => rfl

def product_of_powers_times_opaque (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) : ℕ :=
  2 ^ f 2 A B * 3 ^ f 3 A B * large_prime_factor_product A B

noncomputable def density_contribution_at_k (f : ℕ → ℤ → ℤ → ℕ) (p k : ℕ) : ℝ :=
  avg_function_over_range (p ^ (6 * (k + 2))) fun A B =>
    indicator_prop (elliptic_curve_discriminant A B ≠ 0 ∧ not_highly_divisible p A B ∧ disc_val_at_p p A B = k) *
      ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6)

noncomputable def total_density_at_p (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ) : ℝ := ∑' k : ℕ, density_contribution_at_k f p k

noncomputable def local_factor_polynomial (x : ℝ) : ℝ :=
  1 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + 2 * x ^ 10 + 2 * x ^ 11 + 3 * x ^ 12 + 3 * x ^ 13 +
    3 * x ^ 14 + x ^ 15 + x ^ 16

noncomputable def local_density_factor_weierstrass_curve_modular_arithmetic (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) * local_factor_polynomial ((p : ℝ) ^ (-(1 : ℝ) / 6))

noncomputable def local_factor_weierstrass_curve_modular_arithmetic (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ) : ℝ :=
  if p < 5 then total_density_at_p f p else local_density_factor_weierstrass_curve_modular_arithmetic p

noncomputable def archimedean_constant : ℝ := unit_discriminant_volume 1 + unit_discriminant_volume (-1)

noncomputable def E_product (f : ℕ → ℤ → ℤ → ℕ) : ℝ :=
  archimedean_constant * ∏' p : Nat.Primes, local_factor_weierstrass_curve_modular_arithmetic f p

noncomputable def E_product_special : ℝ := E_product local_conductor_of_pair

def correction_exponent_weierstrass_curve_modular_arithmetic (p : ℕ) (A B : ℤ) : ℕ :=
  if p < 5 then 0 else if (p : ℤ) ∣ elliptic_curve_discriminant A B then if (p : ℤ) ∣ A then 2 else 1 else 0

def adjusted_exponent_weierstrass_curve_modular_arithmetic (p : ℕ) (A B : ℤ) : ℕ := disc_val_at_p p A B - correction_exponent_weierstrass_curve_modular_arithmetic p A B

def reduced_resultant (A B : ℤ) : ℕ := (elliptic_curve_discriminant A B).natAbs / large_prime_factor_product A B

def is_special_prime_weierstrass_curve_modular_arithmetic (p : ℕ) (A B : ℤ) : Prop :=
  p < 5 ∨ ((p : ℤ) ^ 2 ∣ elliptic_curve_discriminant A B ∧ ((p : ℤ) ∣ A → (p : ℤ) ^ 2 ∣ B))

open Classical in
noncomputable def local_sign (p e : ℕ) (A B : ℤ) : ℤ :=
  if e = 0 then 1
  else if e = 1 then if is_special_prime_weierstrass_curve_modular_arithmetic p A B then -1 else 0
  else if elliptic_curve_discriminant A B ≠ 0 ∧ is_special_prime_weierstrass_curve_modular_arithmetic p A B ∧ not_highly_divisible p A B ∧ adjusted_exponent_weierstrass_curve_modular_arithmetic p A B + 2 = e
    then 1 else 0

noncomputable def local_weight_weierstrass_curve_modular_arithmetic (f : ℕ → ℤ → ℤ → ℕ) (p e : ℕ) (A B : ℤ) : ℝ :=
  if e < 2 then 1 else (p : ℝ) ^ (e - 2) / (p : ℝ) ^ (if p < 5 then f p A B else 0)

noncomputable def global_sign (n : ℕ) (A B : ℤ) : ℤ :=
  n.factorization.prod fun p e => local_sign p e A B

noncomputable def global_weight (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (A B : ℤ) : ℝ :=
  n.factorization.prod fun p e => local_weight_weierstrass_curve_modular_arithmetic f p e A B

noncomputable def counting_function_weierstrass_curve_modular_arithmetic (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) : ℝ :=
  avg_function_over_range (n ^ 6) fun A B => (global_sign n A B : ℝ) * global_weight f n A B ^ ((5 : ℝ) / 6)

noncomputable def weighted_indicator (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ) (A B : ℤ) : ℝ :=
  (global_sign n A B : ℝ) * indicator_prop (((|elliptic_curve_discriminant A B| : ℤ) : ℝ) ≤ global_weight f n A B * X)

def representability_condition_weierstrass_curve_modular_arithmetic (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ) (A B : ℤ) : Prop :=
  elliptic_curve_discriminant A B ≠ 0 ∧ ∃ n : ℕ, Y < n ∧ global_sign n A B ≠ 0 ∧
    ((|elliptic_curve_discriminant A B| : ℤ) : ℝ) ≤ global_weight f n A B * X

def coprime_power_divides (p n : ℕ) (A B : ℤ) : Prop := ¬ (p : ℤ) ∣ A ∧ (p : ℤ) ^ n ∣ elliptic_curve_discriminant A B

def p_pow_divisibility_weierstrass_curve_modular_arithmetic (p i j : ℕ) (A B : ℤ) : Prop := (p : ℤ) ^ i ∣ A ∧ (p : ℤ) ^ j ∣ B

def p_exact_divisibility_cond (p n : ℕ) (A B : ℤ) : Prop :=
  (p : ℤ) ^ 2 ∣ A ∧ ¬ (p : ℤ) ^ 3 ∣ A ∧ (p : ℤ) ^ 3 ∣ B ∧ (p : ℤ) ^ (n + 6) ∣ elliptic_curve_discriminant A B

noncomputable def local_factor_contribution (p : ℕ) (A B : ℤ) : ℕ → ℝ
  | 1 => indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic p 1 2 A B) - indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic p 2 2 A B)
  | 2 => indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic p 2 2 A B) - indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic p 2 3 A B)
  | 4 => indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic p 2 3 A B) - indicator_prop (p_exact_divisibility_cond p 1 A B) -
      indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic p 3 4 A B)
  | 6 => indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic p 3 4 A B) - indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic p 3 5 A B)
  | 7 => indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic p 3 5 A B) - indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic p 4 5 A B)
  | 8 => indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic p 4 5 A B) - indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic p 4 6 A B)
  | _ => 0

noncomputable def explicit_error_bound_term (p k : ℕ) : ℝ :=
  if k = 0 then 0 else
    (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) +
    (if 5 ≤ k then (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) else 0) +
    (if k = 1 ∨ k = 2 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2)
      else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) else 0)

def constant_six_seventeen_three_twentyforty : ℕ := 6 ^ 17 * 3 ^ 240

def weighted_count_bound (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ := 2 * cubic_tower_bound n + 8 * (C₁ n + C₂ n)

def global_bound_expression (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ :=
  48 + 2 * constant_six_seventeen_three_twentyforty + 9 * tower_2_pow (3 * n + 2) ^ 2 * weighted_count_bound C₁ C₂ (3 * n + 2) +
    cubic_tower_bound n + C₁ n

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
