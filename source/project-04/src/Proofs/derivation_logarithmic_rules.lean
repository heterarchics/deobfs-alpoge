module
public import Proofs.dual_derivations_transcendence_2

@[expose] public section

namespace bounded_height_framework.V.derivation_logarithmic_matrix

section Local
variable {K : Type} [Field K] [CharZero K]

theorem derivation_log_product_rule_derivation_logarithmic_matrix (d : Derivation ℚ K K) {y z : K} (hy : y ≠ 0) (hz : z ≠ 0) :
    d (y * z) / (y * z) = d y / y + d z / z := by
  rw [div_add_div _ _ hy hz, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem derivation_log_power_rule_derivation_logarithmic_matrix (d : Derivation ℚ K K) {y : K} (hy : y ≠ 0) (n : ℕ) :
    d (y ^ n) / y ^ n = n * (d y / y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, derivation_log_product_rule_derivation_logarithmic_matrix d (pow_ne_zero n hy) hy, ih]
    push_cast
    ring

theorem derivation_log_inverse_rule_derivation_logarithmic_matrix (d : Derivation ℚ K K) {y : K} (hy : y ≠ 0) :
    d y⁻¹ / y⁻¹ = -(d y / y) := by
  have h := derivation_log_product_rule_derivation_logarithmic_matrix d hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, Derivation.map_one_eq_zero, zero_div] at h
  linear_combination -h

theorem derivation_log_integer_power_rule (d : Derivation ℚ K K) {y : K} (hy : y ≠ 0) (n : ℤ) :
    d (y ^ n) / y ^ n = n * (d y / y) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    exact derivation_log_power_rule_derivation_logarithmic_matrix d hy k
  | negSucc k =>
    rw [zpow_negSucc, derivation_log_inverse_rule_derivation_logarithmic_matrix d (pow_ne_zero _ hy), derivation_log_power_rule_derivation_logarithmic_matrix d hy, Int.cast_negSucc]
    push_cast
    ring

theorem valuation_of_rational_is_unit (v : Valuation K (WithZero (Multiplicative ℤ))) (B : Subalgebra ℚ K)
    (hB : ∀ b ∈ B, v b ≤ 1) (r : ℚ) (hr : r ≠ 0) : v (r : K) = 1 := by
  have h1 : v (r : K) ≤ 1 := hB _ (by simpa using B.algebraMap_mem r)
  have h2 : v ((r : K)⁻¹) ≤ 1 := by
    simpa using hB _ (B.algebraMap_mem r⁻¹)
  apply le_antisymm h1
  calc (1 : WithZero (Multiplicative ℤ)) = v ((r : K) * (r : K)⁻¹) := by
        rw [mul_inv_cancel₀ (by exact_mod_cast hr), map_one]
    _ = v (r : K) * v ((r : K)⁻¹) := map_mul v _ _
    _ ≤ v (r : K) * 1 := mul_le_mul_right h2 _
    _ = v (r : K) := mul_one _

theorem derivation_logarithmic_derivative_bound (v : Valuation K (WithZero (Multiplicative ℤ))) (B : Subalgebra ℚ K)
    (hB : ∀ b ∈ B, v b ≤ 1) (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    {q : K} (zero_character_bounded_denominator : q ≠ 0) (hq : v q < 1) (h_q_in_omega_set : d q = 0) {x : K} (hx : x ≠ 0) :
    ∃ a ∈ B, ∃ b ∈ B, v a = 1 ∧ v b = 1 ∧ v (d x / x) ≤ max (v (d a)) (v (d b)) := by
  obtain ⟨α, hα⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hx)
  obtain ⟨β, hβ⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr zero_character_bounded_denominator)
  have beta_lt_pow : Multiplicative.toAdd β < 0 := by
    have h : (β : WithZero (Multiplicative ℤ)) < ((1 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.coe_one, hβ]
      exact hq
    exact WithZero.coe_lt_coe.mp h
  have hw : v (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = 1 := by
    rw [map_mul, map_zpow₀, map_zpow₀, ← hα, ← hβ, ← WithZero.coe_zpow, ← WithZero.coe_zpow, ← WithZero.coe_mul,
      ← WithZero.coe_one, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul]
    ring
  obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit _ hw
  have corollary_Q : b ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hvb]; exact one_ne_zero)
  have hva : v a = 1 := by rw [← hab, map_mul, hw, hvb, one_mul]
  have ha0 : a ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hva]; exact one_ne_zero)
  have hxe : x ^ (-Multiplicative.toAdd β) ≠ 0 := zpow_ne_zero _ hx
  have h_approx_2 : q ^ Multiplicative.toAdd α ≠ 0 := zpow_ne_zero _ zero_character_bounded_denominator
  have v_le_bound_expr : d (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) /
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = ((-Multiplicative.toAdd β : ℤ) : K) * (d x / x) := by
    rw [derivation_log_product_rule_derivation_logarithmic_matrix d hxe h_approx_2, derivation_log_integer_power_rule d hx, derivation_log_integer_power_rule d zero_character_bounded_denominator, h_q_in_omega_set]
    simp
  have hquot : x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α = a * b⁻¹ := by
    rw [← hab, mul_assoc, mul_inv_cancel₀ corollary_Q, mul_one]
  have hE : v ((-Multiplicative.toAdd β : ℤ) : K) = 1 := by
    have h := valuation_of_rational_is_unit v B hB ((-Multiplicative.toAdd β : ℤ) : ℚ) (by exact_mod_cast (by omega))
    rwa [Rat.cast_intCast] at h
  refine ⟨a, ha, b, hb, hva, hvb, ?_⟩
  calc v (d x / x) = v (((-Multiplicative.toAdd β : ℤ) : K) * (d x / x)) := by rw [map_mul, hE, one_mul]
    _ = v (d a / a - d b / b) := by
        rw [← v_le_bound_expr, hquot, derivation_log_product_rule_derivation_logarithmic_matrix d ha0 (inv_ne_zero corollary_Q), derivation_log_inverse_rule_derivation_logarithmic_matrix      d corollary_Q]
        ring_nf
    _ ≤ max (v (d a / a)) (v (d b / b)) := Valuation.map_sub v _ _
    _ = max (v (d a)) (v (d b)) := by rw [map_div₀, map_div₀, hva, hvb, div_one, div_one]

theorem aeval_preserves_subalgebra (R B : Subalgebra ℚ K) (h_subalgebra_le : R ≤ B) {u : K} (hu : u ∈ B) (f : Polynomial R) :
    Polynomial.aeval u f ∈ B := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | monomial n c => rw [Polynomial.aeval_monomial]; exact B.mul_mem (h_subalgebra_le c.2) (B.pow_mem hu n)

theorem derivation_aeval_chain_rule_derivation_logarithmic_matrix (v : Valuation K (WithZero (Multiplicative ℤ))) (R : Subalgebra ℚ K)
    (d : Derivation ℚ K K) (hR : ∀ r ∈ R, v (d r) ≤ 1) {u : K} (hu : v u ≤ 1) (f : Polynomial R) :
    v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : d (Polynomial.aeval u (p + q)) - Polynomial.aeval u (Polynomial.derivative (p + q)) * d u =
        (d (Polynomial.aeval u p) - Polynomial.aeval u (Polynomial.derivative p) * d u) +
        (d (Polynomial.aeval u q) - Polynomial.aeval u (Polynomial.derivative q) * d u) := by
      simp only [map_add]
      ring
    rw [e]
    exact (Valuation.map_add v _ _).trans (max_le hp hq)
  | monomial n c =>
    have hc : algebraMap R K c = (c : K) := rfl
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul (algebraMap R K), map_natCast (algebraMap R K), hc]
    have e : d ((c : K) * u ^ n) - (c : K) * (n : K) * u ^ (n - 1) * d u = u ^ n * d (c : K) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [e, map_mul, map_pow]
    exact (mul_le_mul' (pow_le_one' hu n) (hR _ c.2)).trans_eq (one_mul 1)

theorem derivation_valuation_strict_increase_derivation_logarithmic_matrix (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K)
    (h_subalgebra_le : R ≤ B) (hB : ∀ b ∈ B, v b ≤ 1) (hint : ∀ b ∈ B, IsIntegral R b)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    (hR : ∀ r ∈ R, v (d r) ≤ 1) {q : K} (zero_character_bounded_denominator : q ≠ 0) (hq : v q < 1) (h_q_in_omega_set : d q = 0)
    {u : K} (hu : u ∈ B) (hvu : v u = 1) (hdu : 1 < v (d u)) :
    ∃ u' ∈ B, v u' = 1 ∧ v (d u) < v (d u') := by
  classical
  have hex : ∃ n, ∃ f : Polynomial R, f.natDegree ≤ n ∧ v (f.coeff n : K) = 1 ∧ v (Polynomial.aeval u f) < 1 := by
    obtain ⟨p, pm_intertwining_2, hp⟩ := hint u hu
    refine ⟨p.natDegree, p, le_rfl, ?_, ?_⟩
    · rw [Polynomial.coeff_natDegree, pm_intertwining_2.leadingCoeff]
      simp
    · rw [Polynomial.aeval_def, hp, map_zero]
      exact zero_lt_one
  have hspec := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ m < Nat.find hex, ¬ ∃ f : Polynomial R, f.natDegree ≤ m ∧ v (f.coeff m : K) = 1 ∧
      v (Polynomial.aeval u f) < 1 := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = n at hspec exists_orthogonal_nilpotent_element
  obtain ⟨f, bilinear_form_neg_left, hfc, hfu⟩ := hspec
  cases n with
  | zero =>
    exfalso
    rw [Polynomial.eq_C_of_natDegree_le_zero bilinear_form_neg_left, Polynomial.aeval_C] at hfu
    exact (ne_of_lt hfu) hfc
  | succ k =>
    have total_coeff_degree : (Polynomial.derivative f).natDegree ≤ k :=
      (Polynomial.natDegree_derivative_le f).trans (by omega)
    have hlead : v ((Polynomial.derivative f).coeff k : K) = 1 := by
      rw [Polynomial.coeff_derivative]
      have e : ((f.coeff (k + 1) * ((k : R) + 1) : R) : K) = (f.coeff (k + 1) : K) * (((k + 1 : ℕ) : ℚ) : K) := by
        push_cast
        ring
      rw [e, map_mul, hfc, valuation_of_rational_is_unit v B hB _ (by positivity), one_mul]
    have h_deriv_eval_eq_one : v (Polynomial.aeval u (Polynomial.derivative f)) = 1 :=
      le_antisymm (hB _ (aeval_preserves_subalgebra R B h_subalgebra_le hu _))
        (not_lt.mp fun h => exists_orthogonal_nilpotent_element k (Nat.lt_succ_self k) ⟨_, total_coeff_degree, hlead, h⟩)
    have hsub := derivation_aeval_chain_rule_derivation_logarithmic_matrix v R d hR (le_of_eq hvu) f
    have H_product_rule : v (Polynomial.aeval u (Polynomial.derivative f) * d u) = v (d u) := by
      rw [map_mul, h_deriv_eval_eq_one, one_mul]
    have hlt : v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) <
        v (Polynomial.aeval u (Polynomial.derivative f) * d u) := hsub.trans_lt (by rw [H_product_rule]; exact hdu)
    have det_nonzero_2 : v (d (Polynomial.aeval u f)) = v (d u) := by
      calc v (d (Polynomial.aeval u f))
          = v ((d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) +
              Polynomial.aeval u (Polynomial.derivative f) * d u) := by rw [sub_add_cancel]
        _ = max (v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u))
              (v (Polynomial.aeval u (Polynomial.derivative f) * d u)) :=
            Valuation.map_add_of_distinct_val v (ne_of_lt hlt)
        _ = v (d u) := by rw [max_eq_right (le_of_lt hlt), H_product_rule]
    have h_du_ne_zero : v (d u) ≠ 0 := (zero_lt_one.trans hdu).ne'
    have norm_nonneg_z : Polynomial.aeval u f ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at det_nonzero_2
      exact h_du_ne_zero det_nonzero_2.symm
    have aeval_pos : 0 < v (Polynomial.aeval u f) := lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr norm_nonneg_z))
    have hgt : v (d u) < v (d (Polynomial.aeval u f) / Polynomial.aeval u f) := by
      rw [map_div₀, det_nonzero_2, lt_div_iff₀ aeval_pos]
      exact mul_lt_of_lt_one_right (zero_lt_one.trans hdu) hfu
    obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ :=
      derivation_logarithmic_derivative_bound v B hB hunit d zero_character_bounded_denominator hq h_q_in_omega_set norm_nonneg_z
    rcases le_max_iff.mp hle with h | h
    · exact ⟨a, ha, hva, hgt.trans_le h⟩
    · exact ⟨b, hb, hvb, hgt.trans_le h⟩

theorem with_zero_multiplicative_int_succ_le {j : ℤ} {y : WithZero (Multiplicative ℤ)}
    (h : ((Multiplicative.ofAdd j : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) < y) :
    ((Multiplicative.ofAdd (j + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤ y := by
  obtain ⟨γ, rfl⟩ := WithZero.ne_zero_iff_exists.mp ((WithZero.zero_lt_coe _).trans h).ne'
  have h' : j < Multiplicative.toAdd γ := WithZero.coe_lt_coe.mp h
  have h'' : j + 1 ≤ Multiplicative.toAdd γ := by omega
  exact WithZero.coe_le_coe.mpr h''

end Local

theorem derivation_valuation_bound_result_derivation_logarithmic_matrix : derivation_valuation_bound_derivation_logarithmic_matrix := by
  intro K _ _ v R B h_subalgebra_le hB hint hunit d hR hN q zero_character_bounded_denominator hq h_q_in_omega_set x
  refine not_lt.mp fun hcon => ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hcon
  obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ := derivation_logarithmic_derivative_bound v B hB hunit d zero_character_bounded_denominator hq h_q_in_omega_set hx
  obtain ⟨u0, hu0, h_v_eq_one, h_du_ne_zero⟩ : ∃ u ∈ B, v u = 1 ∧ 1 < v (d u) := by
    rcases lt_max_iff.mp (hcon.trans_le hle) with h | h
    · exact ⟨a, ha, hva, h⟩
    · exact ⟨b, hb, hvb, h⟩
  have size_bound_2 : ∀ n : ℕ, ∃ u ∈ B, v u = 1 ∧
      ((Multiplicative.ofAdd ((n : ℤ) + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤ v (d u) := by
    intro n
    induction n with
    | zero =>
      refine ⟨u0, hu0, h_v_eq_one, ?_⟩
      have h := with_zero_multiplicative_int_succ_le (j := 0) (y := v (d u0)) (by rwa [ofAdd_zero, WithZero.coe_one])
      rwa [Nat.cast_zero]
    | succ n ih =>
      obtain ⟨u, hu, hvu, hle⟩ := ih
      have h1 : (1 : WithZero (Multiplicative ℤ)) < v (d u) := by
        refine lt_of_lt_of_le ?_ hle
        rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
        omega
      obtain ⟨u', hu', valuation_increase, hlt⟩ := derivation_valuation_strict_increase_derivation_logarithmic_matrix v R B h_subalgebra_le hB hint hunit d hR zero_character_bounded_denominator hq h_q_in_omega_set hu hvu h1
      refine ⟨u', hu', valuation_increase, ?_⟩
      rw [Nat.cast_succ]
      exact with_zero_multiplicative_int_succ_le (hle.trans_lt hlt)
  obtain ⟨N, hN⟩ := hN
  have valuation_bound_submodule_2 : N ≠ 0 := by
    intro h0
    obtain ⟨u, hu, -, hle⟩ := size_bound_2 0
    have h := hle.trans (hN u hu)
    rw [h0] at h
    exact absurd h (not_le.mpr (WithZero.zero_lt_coe _))
  obtain ⟨γ, rfl⟩ := WithZero.ne_zero_iff_exists.mp valuation_bound_submodule_2
  obtain ⟨u, hu, -, hle⟩ := size_bound_2 (Multiplicative.toAdd γ).toNat
  have h : (((Multiplicative.toAdd γ).toNat : ℕ) : ℤ) + 1 ≤ Multiplicative.toAdd γ :=
    WithZero.coe_le_coe.mp (hle.trans (hN u hu))
  have h2 := Int.self_le_toNat (Multiplicative.toAdd γ)
  omega

end bounded_height_framework.V.derivation_logarithmic_matrix
