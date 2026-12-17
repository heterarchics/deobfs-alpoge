module
public import Proofs.limiting_density_stabilization
public import Proofs.frobenius_weight_limit

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights Polynomial

theorem min_two_b_minus_a_eq_b_minus_abs (a b : ℤ) : min a (2 * b - a) = b - |a - b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right (by linarith)]; ring

theorem abs_sum_lower_bound (a : ℤ) {q : ℤ} (hq : 0 ≤ q) {m n : ℕ} (h : m ≠ n) :
    q ≤ |a - q * m| + |a - q * n| := by
  have h1 := le_abs_self (a - q * m)
  have h2 := neg_le_abs (a - q * m)
  have h3 := le_abs_self (a - q * n)
  have h4 := neg_le_abs (a - q * n)
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have hmn : (m : ℤ) + 1 ≤ n := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hmn hq
    nlinarith
  · have hmn : (n : ℤ) + 1 ≤ m := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hmn hq
    nlinarith

theorem nearest_odd_minimizes_distance {x : ℝ} (hx : 0 ≤ x) {o : ℕ} (ho : Odd o) :
    |x - ((2 * ⌊x / 2⌋₊ + 1 : ℕ) : ℝ)| ≤ |x - o| := by
  obtain ⟨m, rfl⟩ := ho
  have h1 : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
  have h2 : x / 2 < ⌊x / 2⌋₊ + 1 := Nat.lt_floor_add_one _
  generalize ⌊x / 2⌋₊ = k at h1 h2 ⊢
  have he : |x - ((2 * k + 1 : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_le]; push_cast; constructor <;> linarith
  rcases lt_trichotomy m k with h | rfl | h
  · have main_conjunction_third_group_holds : (m : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    calc _ ≤ 1 := he
      _ ≤ x - ((2 * m + 1 : ℕ) : ℝ) :=    by push_cast; linarith
      _ ≤ _ := le_abs_self _
  · exact le_refl _
  · have main_conjunction_third_group_holds : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    calc _ ≤ 1 := he
      _ ≤ -(x - ((2 * m + 1 : ℕ) : ℝ))    := by push_cast; linarith
      _ ≤ _ := neg_le_abs _

variable {p : ℕ} [Fact p.Prime]

theorem coprime_poly_resultant_bound (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3)
    {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : max_nat_degree f g ≠ 0) :
    ∃ i : ℕ, global_weighted_sum (fun _ => a) N f g ≤ (p : ℤ) ^ i ∧
      (global_weighted_sum (fun _ => a) N f g ≤ 0 ∨ ∃ o : ℕ, Odd o ∧
        global_weighted_sum (fun _ => a) N f g ≤ (p : ℤ) ^ i - 3 * |(a : ℤ) - (p : ℤ) ^ i * o|) := by
  classical
  obtain ⟨i, f₀, g₀, rfl, rfl, hc, hW⟩ := coprime_factorization_wronskian h hD
  have h_eventually : max_nat_degree f₀ g₀ ≠ 0 := by
    intro h0; apply hD; rw [resultant_pow_mul, h0, mul_zero]
  refine ⟨i, ?_⟩
  rw [sum_local_nonzero_resultant_formula a N h hD]
  simp_rw [wronskian_discriminant_scaling hc h_eventually i, resultant_pow_mul]
  have h_poly_identity := sum_local_multiplicity_bound hW N
  rw [h3] at h_poly_identity
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton] at h_poly_identity ⊢
  push_cast
  simp only [min_two_b_minus_a_eq_b_minus_abs]
  have zero_character_bounded_denominator : (0 : ℤ) ≤ (p : ℤ) ^ i := by positivity
  generalize boundary_weight_probabilistic_independence_bounds x (max_nat_degree f₀ g₀) (linear_combination_at_point x f₀ g₀) = o₁ at h_poly_identity ⊢
  generalize boundary_weight_probabilistic_independence_bounds y (max_nat_degree f₀ g₀) (linear_combination_at_point y f₀ g₀) = o₂ at h_poly_identity ⊢
  generalize boundary_weight_probabilistic_independence_bounds z (max_nat_degree f₀ g₀) (linear_combination_at_point z f₀ g₀) = tolerance_epsilon at h_poly_identity ⊢
  generalize max_nat_degree f₀ g₀ = D at h_poly_identity ⊢
  generalize (p : ℤ) ^ i = q at zero_character_bounded_denominator ⊢
  have hsN : o₁ + o₂ + tolerance_epsilon ≤ 2 * D + 1 := by omega
  have hs : (o₁ : ℤ) + o₂ + tolerance_epsilon ≤ 2 * D + 1 := by exact_mod_cast hsN
  have hA₁ := abs_nonneg ((a : ℤ) - q * o₁)
  have hA₂ := abs_nonneg ((a : ℤ) - q * o₂)
  have dense_in := abs_nonneg ((a : ℤ) - q * tolerance_epsilon)
  have hqs := mul_le_mul_of_nonneg_left hs zero_character_bounded_denominator
  refine ⟨by nlinarith, ?_⟩
  by_cases hle : o₁ + o₂ + tolerance_epsilon ≤ 2 * D
  · left
    have hs' : (o₁ : ℤ) + o₂ + tolerance_epsilon ≤ 2 * D := by exact_mod_cast hle
    have := mul_le_mul_of_nonneg_left hs' zero_character_bounded_denominator
    nlinarith
  · have evaluation_property : (o₁ : ℤ) + o₂ + tolerance_epsilon = 2 * D + 1 := by
      exact_mod_cast (by omega : o₁ + o₂ + tolerance_epsilon = 2 * D + 1)
    have h_approx_3 : q * ((o₁ : ℤ) + o₂ + tolerance_epsilon) = q * (2 * D + 1) := by rw [evaluation_property]
    by_cases heq : o₁ = o₂ ∧ o₂ = tolerance_epsilon
    · obtain ⟨h12, h23⟩ := heq
      right
      refine ⟨o₁, Nat.odd_iff.mpr (by omega), ?_⟩
      rw [← h23, ← h12] at h_approx_3 ⊢
      nlinarith
    · left
      rcases not_and_or.mp heq with kernel_nonzero_2 | kernel_nonzero_2
      · have := abs_sum_lower_bound (a : ℤ) zero_character_bounded_denominator kernel_nonzero_2
        nlinarith
      · have := abs_sum_lower_bound (a : ℤ) zero_character_bounded_denominator kernel_nonzero_2
        nlinarith

theorem odd_approximation_bound (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) {ω : ℝ≥0}
    (hω : 3 * (ω : ℝ) ≤ 2 * p) :
    ∃ e : ℕ, Odd e ∧ (limit_delta_constant_weight N ω : ℝ) ≤ max (1 / (p : ℝ)) (1 - 3 * |(ω : ℝ) - e|) := by
  refine ⟨2 * ⌊(ω : ℝ) / 2⌋₊ + 1, ⟨_, rfl⟩, ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℝ) < p := by linarith
  set e : ℕ := 2 * ⌊(ω : ℝ) / 2⌋₊ + 1 with he
  set b : ℝ := max (1 / (p : ℝ)) (1 - 3 * |(ω : ℝ) - e|) with hb
  have hb1 : 1 / (p : ℝ) ≤ b := le_max_left _ _
  have hb2 : 1 - 3 * |(ω : ℝ) - e| ≤ b := le_max_right _ _
  have h_exponent_pos : 0 < b := lt_of_lt_of_le (by positivity) hb1
  refine limit_bounded_by_uniform_bound N ω (c := 6) ?_
  intro E f g hfg
  have h_mul_ne_zero_2 : (0 : ℝ) < (p : ℝ) ^ E := by positivity
  have h_b_le_e : 0 ≤ b * (p : ℝ) ^ E := mul_nonneg h_exponent_pos.le h_mul_ne_zero_2.le
  have imaginary_part_inequality : (tag_of p ω E : ℝ) ≤ (p : ℝ) ^ E * ω := upper_bound_frobenius_polynomial_weights p ω E
  have main_implication_one_holds_number_theoretic_transfer : (p : ℝ) ^ E * ω < tag_of p ω E + 2 := lower_bound_frobenius_polynomial_weights p ω E
  generalize tag_of p ω E = a at imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer ⊢
  by_cases hD : max_nat_degree f g = 0
  · have h0 := sum_local_zero_resultant_bound a N hfg hD
    rw [hN] at h0
    push_cast at h0
    have k_nonneg : global_weighted_sum (fun _ => a) N f g ≤ 0 := by
      have : (0 : ℤ) ≤ a := Int.natCast_nonneg a
      linarith
    have : (global_weighted_sum (fun _ => a) N f g : ℝ) ≤ 0 := by exact_mod_cast k_nonneg
    linarith
  obtain ⟨i, wronskian_valuation_bounds_2, term_pfijol⟩ := coprime_poly_resultant_bound a hN hfg hD
  have hR1 : (global_weighted_sum (fun _ => a) N f g : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast wronskian_valuation_bounds_2
  rcases term_pfijol with h0 | ⟨o, ho, hlt⟩
  · have : (global_weighted_sum (fun _ => a) N f g : ℝ) ≤ 0 := by exact_mod_cast h0
    linarith
  have hR : (global_weighted_sum (fun _ => a) N f g : ℝ) ≤ (p : ℝ) ^ i - 3 * |(a : ℝ) - (p : ℝ) ^ i * o| := by
    exact_mod_cast hlt
  rcases lt_trichotomy i E with hi | hi | hi
  · have hpi : (p : ℝ) ^ i * p ≤ (p : ℝ) ^ E := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
    have h1 : (p : ℝ) ^ i ≤ 1 / p * (p : ℝ) ^ E := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]; linarith
    have := mul_le_mul_of_nonneg_right hb1 h_mul_ne_zero_2.le
    linarith
  · rw [hi] at hR
    have box_extension_bound := nearest_odd_minimizes_distance ω.coe_nonneg ho
    have h1 : (p : ℝ) ^ E * |(ω : ℝ) - o| = |(p : ℝ) ^ E * ω - (p : ℝ) ^ E * o| := by
      rw [← mul_sub, abs_mul, abs_of_pos h_mul_ne_zero_2]
    have h2 : |(p : ℝ) ^ E * ω - (p : ℝ) ^ E * o| ≤
        |(p : ℝ) ^ E * ω - a| + |(a : ℝ) - (p : ℝ) ^ E * o| := abs_sub_le _ _ _
    have h3 : |(p : ℝ) ^ E * ω - a| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have h4 := mul_le_mul_of_nonneg_left box_extension_bound h_mul_ne_zero_2.le
    have h5 := mul_le_mul_of_nonneg_right hb2 h_mul_ne_zero_2.le
    nlinarith
  · have h_eq_image : (1 : ℝ) ≤ o := Nat.one_le_cast.mpr ho.pos
    have hpi : (p : ℝ) ^ E * p ≤ (p : ℝ) ^ i := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
    have h3 := mul_le_mul_of_nonneg_left hω h_mul_ne_zero_2.le
    have habs : (p : ℝ) ^ i * o - a ≤ |(a : ℝ) - (p : ℝ) ^ i * o| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hpo : (p : ℝ) ^ i ≤ (p : ℝ) ^ i * o := le_mul_of_one_le_right (by positivity) h_eq_image
    nlinarith

end spectral_character_approximation.lattice_approximation_constructions
