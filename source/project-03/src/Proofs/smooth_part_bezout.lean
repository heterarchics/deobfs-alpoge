module
public import Proofs.cone_data_evaluation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Height height_bound_roth_theorem

private theorem product_divides_integer {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    (smooth_part_product S A : ℤ) ∣ A := by
  unfold smooth_part_product
  push_cast
  refine Finset.prod_dvd_of_coprime ?_ fun q _ => padicValInt_dvd A
  intro q hq q' hq' kernel_nonzero
  exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hS q hq) (hS q' hq')).mpr kernel_nonzero)).pow

private theorem positive_gaussian_theta_transformations {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < smooth_part_product S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private theorem abs_le_implies_nat_abs_le {x : ℤ} {N : ℕ} (hN : 1 ≤ N) (hx : |x| ≤ 2 * (N : ℤ)) :
    bounded_height_framework.negation_vector x ≤ 2 * Real.log N + 1 := by
  unfold bounded_height_framework.negation_vector
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx' : |(x : ℝ)| ≤ 2 * (N : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hx
  have hmax : max 1 |(x : ℝ)| ≤ 2 * (N : ℝ) := max_le (by linarith) hx'
  have nonvanishing_log_representation : Real.log (max 1 |(x : ℝ)|) ≤ Real.log (2 * N) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  rw [Real.log_mul two_ne_zero (by positivity)] at nonvanishing_log_representation
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h0 : 0 ≤ Real.log N := Real.log_nonneg hN'
  linarith

private theorem exists_integer_tuple_for_rational (X : ℚ) (S : Finset ℕ) (hX : X ≠ 0) (hS : ∀ q ∈ S, q.Prime) :
    ∃ ζ : Fin 6 → ℤ, 0 < ζ 1 ∧ IsCoprime (ζ 0) (ζ 1) ∧ ((ζ 0 : ℚ) / ζ 1) = X ∧
      ζ 2 = smooth_part_product S (ζ 0) ∧ ζ 0 = ζ 2 * ζ 3 ∧ ζ 4 * ζ 1 + ζ 5 * ζ 2 = 1 ∧
      0 ≤ ζ 4 ∧ ζ 4 < ζ 2 ∧ ∀ i, bounded_height_framework.negation_vector (ζ i) ≤ 2 * logHeight₁ X + 1 := by
  set A : ℤ := X.num with hA
  set B : ℤ := (X.den : ℤ) with hB
  set u : ℤ := (smooth_part_product S A : ℤ) with hu
  have h_num_ne_zero : A ≠ 0 := Rat.num_ne_zero.mpr hX
  have b_pos_x : 0 < B := by rw [hB]; exact_mod_cast X.den_pos
  have u_pos : 0 < u := by rw [hu]; exact_mod_cast positive_gaussian_theta_transformations hS A
  have h_dvd : u ∣ A := product_divides_integer hS A
  have hcop : IsCoprime A B := Rat.isCoprime_num_den X
  obtain ⟨A₁, hA₁⟩ := h_dvd
  have select_local_pick_structure : IsCoprime u B := by
    rw [hA₁] at hcop
    exact hcop.of_mul_left_left
  obtain ⟨a, b, hab⟩ := select_local_pick_structure
  set l : ℤ := b % u with hl
  set m : ℤ := a + b / u * B with hm
  have h_bezout : l * B + m * u = 1 := by
    have log_height_division_bound : b % u + u * (b / u) = b := by rw [Int.emod_def]; ring
    rw [hl, hm]
    linear_combination hab + B * log_height_division_bound
  have h_last_bound : 0 ≤ l := Int.emod_nonneg b u_pos.ne'
  have hlu : l < u := Int.emod_lt_of_pos b u_pos
  set N : ℕ := max X.num.natAbs X.den with hN
  have hN1 : 1 ≤ N := le_trans X.den_pos (le_max_right _ _)
  have hAN : |A| ≤ (N : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_max_left _ _
  have hBN : B ≤ (N : ℤ) := by
    rw [hB]
    exact_mod_cast le_max_right _ _
  have a1_ne_zero : A₁ ≠ 0 := by
    rintro rfl
    exact h_num_ne_zero (by rw [hA₁, mul_zero])
  have h_abs_eq : |A| = u * |A₁| := by
    rw [hA₁, abs_mul, abs_of_pos u_pos]
  have abs_ge_one : 1 ≤ |A₁| := Int.one_le_abs a1_ne_zero
  have h_u_leq_abs_a : u ≤ |A| := by nlinarith
  have h_a1_le_a : |A₁| ≤ |A| := by nlinarith
  have h_abs_m_bound : |m| ≤ B + 1 := by
    have h1 : |m| * u = |1 - l * B| := by
      rw [show 1 - l * B = m * u by linarith, abs_mul, abs_of_pos u_pos]
    have h2 : |1 - l * B| ≤ 1 + l * B := by
      rw [abs_le]
      constructor <;> nlinarith
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨![A, B, u, A₁, l, m], b_pos_x, hcop, ?_, rfl, hA₁, h_bezout, h_last_bound, hlu, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hA, hB]
    push_cast
    exact Rat.num_div_den X
  · have hh : logHeight₁ X = Real.log N := by
      rw [Rat.logHeight₁_eq_log_max]
    have index_three : |A| ≤ 2 * (N : ℤ) := by linarith
    have exponential_size_bound : |B| ≤ 2 * (N : ℤ) := by rw [abs_of_pos b_pos_x]; linarith
    have product_le_exponential : |u| ≤ 2 * (N : ℤ) := by rw [abs_of_pos u_pos]; linarith
    have card_le_two_pow_threshold : |A₁| ≤ 2 * (N : ℤ) := by linarith
    have complex_expression_le_bound : |l| ≤ 2 * (N : ℤ) := by rw [abs_of_nonneg h_last_bound]; linarith
    have bound_le_two_pow_threshold : |m| ≤ 2 * (N : ℤ) := by linarith
    rw [hh]
    intro i
    refine abs_le_implies_nat_abs_le hN1 ?_
    fin_cases i
    exacts [index_three, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold]

theorem rational_bezout_existence_holds : rational_bezout_existence := by
  intro 𝒞 d₀ d' X S hX hS
  obtain ⟨ζ, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero⟩ := exists_integer_tuple_for_rational X S hX hS
  refine ⟨ζ, fun ζ' hζ' => ⟨?_, h_sub_ne_zero⟩⟩
  unfold bezout_conditions
  simp only [hζ']
  exact ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩

end bounded_height_framework.gaussian_theta_transformations
