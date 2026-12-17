module
public import Proofs.elliptic_curve_height_2

namespace valuation_height_bounds_4

private lemma duplication_map_two_variable_expansion (A B a b : ℤ) :
    duplication_map A B ![a, b] 0 = a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4 := by
  simp [duplication_map]

private lemma invariant_degree_one_expansion (A B a b : ℤ) :
    duplication_map A B ![a, b] 1 = 4 * b * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := by
  simp [duplication_map]

private lemma linear_combination_gives_discriminant_b (A B a b : ℤ) :
    (12 * a ^ 2 * b + 16 * A * b ^ 3) * duplication_map A B ![a, b] 0 +
      (-3 * a ^ 3 + 5 * A * a * b ^ 2 + 27 * B * b ^ 3) * duplication_map A B ![a, b] 1 =
      4 * elliptic_curve_discriminant A B * b ^ 7 := by
  rw [duplication_map_two_variable_expansion, invariant_degree_one_expansion, elliptic_curve_discriminant]
  ring

private lemma linear_combination_gives_discriminant_a (A B a b : ℤ) :
    ((12 * A ^ 3 * B + 96 * B ^ 3) * b ^ 3 + (12 * A ^ 4 + 88 * A * B ^ 2) * a * b ^ 2 -
        4 * A ^ 2 * B * a ^ 2 * b + (16 * A ^ 3 + 108 * B ^ 2) * a ^ 3) * duplication_map A B ![a, b] 0 +
      (-(3 * A ^ 5 + 24 * A ^ 2 * B ^ 2) * b ^ 3 + (26 * A ^ 3 * B + 192 * B ^ 3) * a * b ^ 2 +
        (5 * A ^ 4 + 32 * A * B ^ 2) * a ^ 2 * b + A ^ 2 * B * a ^ 3) * duplication_map A B ![a, b] 1 =
      4 * elliptic_curve_discriminant A B * a ^ 7 := by
  rw [duplication_map_two_variable_expansion, invariant_degree_one_expansion, elliptic_curve_discriminant]
  ring

public theorem duplication_gcd_divisibility_main : duplication_gcd_divisibility := by
  intro A B _ a b hab
  have hU : (Int.gcd (duplication_map A B ![a, b] 0) (duplication_map A B ![a, b] 1) : ℤ) ∣
      duplication_map A B ![a, b] 0 := Int.gcd_dvd_left ..
  have hV : (Int.gcd (duplication_map A B ![a, b] 0) (duplication_map A B ![a, b] 1) : ℤ) ∣
      duplication_map A B ![a, b] 1 := Int.gcd_dvd_right ..
  have ha := linear_combination_gives_discriminant_a A B a b ▸
    dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
  have hb := linear_combination_gives_discriminant_b A B a b ▸
    dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
  obtain ⟨u, v, huv⟩ := hab.pow (m := 7) (n := 7)
  have key : 4 * elliptic_curve_discriminant A B =
      u * (4 * elliptic_curve_discriminant A B * a ^ 7) + v * (4 * elliptic_curve_discriminant A B * b ^ 7) := by
    linear_combination (-(4 * elliptic_curve_discriminant A B)) * huv
  rw [key]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

end valuation_height_bounds_4
