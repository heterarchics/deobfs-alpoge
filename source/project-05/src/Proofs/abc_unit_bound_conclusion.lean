module

public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private theorem power_difference_nonzero {a b k : ℕ} (q : ℤ) (hb : 2 ≤ b) (hab : a.Coprime b)
    (hk : 1 ≤ k) : (a : ℤ) ^ k - q * (b : ℤ) ^ k ≠ 0 := by
  intro h
  have hdvd : b ^ k ∣ a ^ k := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    exact ⟨q, by linarith⟩
  have h1 := ((Nat.Coprime.pow k k hab).symm).eq_one_of_dvd hdvd
  rcases Nat.pow_eq_one.mp h1 with h | h <;> omega

private theorem abc_inequality_gcd_form (hR : radical_submultiplicative_properties) {x y z : ℤ} (h : x + y + z = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    Int.gcd x y * def_abs_int_to_nat (x / Int.gcd x y * (y / Int.gcd x y) * (z / Int.gcd x y)) ≤
      def_abs_int_to_nat x * y.natAbs * def_abs_int_to_nat z := by
  obtain ⟨hmul, -, hle, hdvd⟩ := hR
  set g := Int.gcd x y
  have hg : (g : ℤ) ≠ 0 := by exact_mod_cast (Int.gcd_pos_of_ne_zero_left y hx).ne'
  obtain ⟨x', hx'⟩ : (g : ℤ) ∣ x := Int.gcd_dvd_left x y
  obtain ⟨y', hy'⟩ : (g : ℤ) ∣ y := Int.gcd_dvd_right x y
  obtain ⟨z', hz'⟩ : (g : ℤ) ∣ z := by
    rw [show z = -(x + y) by linarith]
    exact (dvd_add ⟨x', hx'⟩ ⟨y', hy'⟩).neg_right
  have log_height_division_bound : ∀ w w' : ℤ, w = g * w' → w / g = w' := by
    rintro w w' rfl
    exact Int.mul_ediv_cancel_left _ hg
  rw [log_height_division_bound x x' hx', log_height_division_bound y y' hy', log_height_division_bound z z' hz']
  have hy0 : y' ≠ 0 := by rintro rfl; simp_all
  have hxr : radical_diophantine_approximation_height_bounds x'.natAbs ≤ radical_diophantine_approximation_height_bounds x.natAbs := hdvd _ _
    (Int.natAbs_dvd_natAbs.mpr (Dvd.intro_left _ hx'.symm)) (Int.natAbs_ne_zero.mpr hx)
  have hzr : radical_diophantine_approximation_height_bounds z'.natAbs ≤ radical_diophantine_approximation_height_bounds z.natAbs := hdvd _ _
    (Int.natAbs_dvd_natAbs.mpr (Dvd.intro_left _ hz'.symm)) (Int.natAbs_ne_zero.mpr hz)
  have hyr : radical_diophantine_approximation_height_bounds y'.natAbs ≤ y'.natAbs := hle _ (Int.natAbs_pos.mpr hy0)
  unfold def_abs_int_to_nat
  rw [Int.natAbs_mul, Int.natAbs_mul]
  calc g * radical_diophantine_approximation_height_bounds (x'.natAbs * y'.natAbs * z'.natAbs)
      ≤ g * (radical_diophantine_approximation_height_bounds x'.natAbs * radical_diophantine_approximation_height_bounds y'.natAbs * radical_diophantine_approximation_height_bounds z'.natAbs) := by
        gcongr
        exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))
    _ ≤ g * (radical_diophantine_approximation_height_bounds x.natAbs * y'.natAbs * radical_diophantine_approximation_height_bounds z.natAbs) := by gcongr
    _ = radical_diophantine_approximation_height_bounds x.natAbs * y.natAbs * radical_diophantine_approximation_height_bounds z.natAbs := by
        rw [hy', Int.natAbs_mul, Int.natAbs_natCast]
        ring

private theorem power_monotonicity_bound {g R P : ℕ} {K ε : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hg : 1 ≤ g) (h : g * R ≤ P) : K * g * (R : ℝ) ^ (1 + ε) ≤ K * (P : ℝ) ^ (1 + ε) := by
  have h_g_le_n_2 : (g : ℝ) * (R : ℝ) ^ (1 + ε) ≤ (P : ℝ) ^ (1 + ε) :=
    calc (g : ℝ) * (R : ℝ) ^ (1 + ε) ≤ (g : ℝ) ^ (1 + ε) * (R : ℝ) ^ (1 + ε) := by
          gcongr
          exact Real.self_le_rpow_of_one_le (by exact_mod_cast hg) (by linarith)
      _ = ((g * R : ℕ) : ℝ) ^ (1 + ε) := by
          rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ (P : ℝ) ^ (1 + ε) := by gcongr
  rw [mul_assoc]
  gcongr

theorem main_theorem_unit_bound_implies_conclusion : mahler_measure_bound_implication := by
  intro hR ε K hε hK hE a b k q hb hba hab hk
  obtain ⟨hmul, house_pow_le_pow_house, hle, -⟩ := id hR
  have ha : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have corollary_Q : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h_dim_bound : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  have hak : (0 : ℝ) < (a : ℝ) ^ k := by positivity
  set r : ℤ := (a : ℤ) ^ k - q * (b : ℤ) ^ k with hr
  have hr0 : r ≠ 0 := power_difference_nonzero q hb hab hk
  set T := |((a : ℝ) / b) ^ k - q| with hT
  have h_symplectic_invariance : T = |(r : ℝ)| / (b : ℝ) ^ k := by
    rw [hT, hr, ← abs_of_pos h_dim_bound, ← abs_div]
    congr 1
    push_cast
    rw [eq_div_iff h_dim_bound.ne', sub_mul, div_pow, div_mul_cancel₀ _ h_dim_bound.ne']
  have mul_add_mem_lattice : (1 : ℝ) ≤ 2 * a * b := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    nlinarith
  have key : 1 ≤ K * (2 * a * b) ^ (1 + ε) * (a : ℝ) ^ ((k : ℝ) * ε) * T ^ (1 + ε) := by
    rcases le_or_gt 1 T with analytic_approx | analytic_approx
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow mul_add_mem_lattice (by linarith)))
        (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ a by omega)) (by positivity)))
        (Real.one_le_rpow analytic_approx (by linarith))
    have computable_bound_existence_established : |(r : ℝ)| < (b : ℝ) ^ k := by rwa [h_symplectic_invariance, div_lt_one h_dim_bound] at analytic_approx
    have hqb : (q : ℝ) * (b : ℝ) ^ k = (a : ℝ) ^ k - r := by rw [hr]; push_cast; ring
    have h_mul_inv_eq_one : (b : ℝ) ^ k < (a : ℝ) ^ k :=
      pow_lt_pow_left₀ (by exact_mod_cast hba) corollary_Q.le (by omega)
    have lead_neq_r := abs_lt.mp computable_bound_existence_established
    have hq : (0 : ℝ) < q := (mul_pos_iff_of_pos_right h_dim_bound).mp (by linarith)
    have h_prime_le_3 : (q : ℝ) * b ^ k ≤ 2 * a ^ k := by linarith [lead_neq_r.1]
    have zero_character_bounded_denominator : q ≠ 0 := by exact_mod_cast hq.ne'
    have hbz : (b : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast corollary_Q.ne')
    have h_z_prop : (a : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha.ne')
    have hsum : q * (b : ℤ) ^ k + r + -(a : ℤ) ^ k = 0 := by rw [hr]; ring
    have h_k_exists := hE _ _ _ hsum (mul_ne_zero zero_character_bounded_denominator hbz) hr0 (neg_ne_zero.mpr h_z_prop)
    have delta_bound_hypothesis := abc_inequality_gcd_form hR hsum (mul_ne_zero zero_character_bounded_denominator hbz) hr0
      (neg_ne_zero.mpr h_z_prop)
    have hx : def_abs_int_to_nat (q * (b : ℤ) ^ k) ≤ q.natAbs * b := by
      unfold def_abs_int_to_nat
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      calc radical_diophantine_approximation_height_bounds (q.natAbs * b ^ k) ≤ radical_diophantine_approximation_height_bounds q.natAbs * radical_diophantine_approximation_height_bounds (b ^ k) := hmul _ _
        _ = radical_diophantine_approximation_height_bounds q.natAbs * radical_diophantine_approximation_height_bounds b := by rw [house_pow_le_pow_house _ _ hk]
        _ ≤ q.natAbs * b := Nat.mul_le_mul (hle _ (Int.natAbs_pos.mpr zero_character_bounded_denominator)) (hle _ (by omega))
    have hz : def_abs_int_to_nat (-(a : ℤ) ^ k) ≤ a := by
      unfold def_abs_int_to_nat
      rw [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_natCast, house_pow_le_pow_house _ _ hk]
      exact hle _ (by omega)
    have logHeight_nat_bound := delta_bound_hypothesis.trans (Nat.mul_le_mul (Nat.mul_le_mul_right r.natAbs hx) hz)
    have h1 : (a : ℝ) ^ k ≤ K * ((q.natAbs * b * r.natAbs * a : ℕ) : ℝ) ^ (1 + ε) := by
      refine le_trans (le_trans ?_ h_k_exists) (power_monotonicity_bound hε.le (by linarith)
        (Int.gcd_pos_of_ne_zero_left _ (mul_ne_zero zero_character_bounded_denominator hbz)) logHeight_nat_bound)
      push_cast
      exact le_max_of_le_right (le_max_of_le_right (le_abs.mpr (Or.inr (neg_neg _).ge)))
    have valuation_subring_integral_2 : 0 ≤ T := abs_nonneg _
    have hP : ((q.natAbs * b * r.natAbs * a : ℕ) : ℝ) ≤ 2 * a * b * (a : ℝ) ^ k * T := by
      rw [h_symplectic_invariance, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, Nat.cast_natAbs,
        Int.cast_abs, Int.cast_abs, abs_of_pos hq]
      calc (q : ℝ) * b * |(r : ℝ)| * a = (q * b ^ k) * (|(r : ℝ)| / b ^ k) * (a * b) := by
            field_simp
        _ ≤ (2 * a ^ k) * (|(r : ℝ)| / b ^ k) * (a * b) := by gcongr
        _ = 2 * a * b * (a : ℝ) ^ k * (|(r : ℝ)| / b ^ k) := by ring
    have hsplit : (2 * a * b * (a : ℝ) ^ k * T) ^ (1 + ε) =
        (2 * a * b) ^ (1 + ε) * ((a : ℝ) ^ k * (a : ℝ) ^ ((k : ℝ) * ε)) * T ^ (1 + ε) := by
      rw [Real.mul_rpow (by positivity) valuation_subring_integral_2, Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_add hak, Real.rpow_one, Real.rpow_mul ha.le, Real.rpow_natCast]
    refine le_of_mul_le_mul_left ?_ hak
    calc (a : ℝ) ^ k * 1 = (a : ℝ) ^ k := mul_one _
      _ ≤ K * (2 * a * b * (a : ℝ) ^ k * T) ^ (1 + ε) := h1.trans (by gcongr)
      _ = _ := by rw [hsplit]; ring
  calc (a : ℝ) ^ (-((k : ℝ) * ε)) / (K * (2 * a * b) ^ (1 + ε))
      = 1 / (K * (2 * a * b) ^ (1 + ε) * (a : ℝ) ^ ((k : ℝ) * ε)) := by
        rw [Real.rpow_neg ha.le]
        field_simp
    _ ≤ T ^ (1 + ε) := by
        rw [div_le_iff₀ (by positivity)]
        calc (1 : ℝ) ≤ _ := key
          _ = _ := by ring

end valuation_height_bounds_4
