module
public import Proofs.wronskian_dual_height_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open MvPolynomial
open bounded_height_framework.V.derivation_logarithmic_matrix

section Helpers
variable {K : Type} [Field K] [CharZero K]

private theorem valuation_of_coprime_integer_local_density_root_counting (v : Valuation K (WithZero (Multiplicative ℤ)))
    (B : Subalgebra ℚ K) (hB : ∀ b ∈ B, v b ≤ 1) {m : ℤ} (hm : m ≠ 0) : v (m : K) = 1 := by
  have h := valuation_of_rational_is_unit v B hB (m : ℚ) (by exact_mod_cast hm)
  rwa [Rat.cast_intCast] at h

private theorem derivation_log_ratio_decomposition
    (v : Valuation K (WithZero (Multiplicative ℤ))) (B : Subalgebra ℚ K)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    {q : K} (zero_character_bounded_denominator : q ≠ 0) (hq : v q < 1) {x : K} (hx : x ≠ 0) :
    ∃ a ∈ B, ∃ b ∈ B, v a = 1 ∧ v b = 1 ∧ ∃ e m : ℤ, e ≠ 0 ∧ (v x < 1 → m ≠ 0) ∧
      (e : K) * (d x / x) = d a / a - d b / b - (m : K) * (d q / q) := by
  obtain ⟨α, hα⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hx)
  obtain ⟨β, hβ⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr zero_character_bounded_denominator)
  have beta_lt_pow : Multiplicative.toAdd β < 0 := by
    have h : (β : WithZero (Multiplicative ℤ)) <
        ((1 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.coe_one, hβ]
      exact hq
    exact WithZero.coe_lt_coe.mp h
  have hw : v (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = 1 := by
    rw [map_mul, map_zpow₀, map_zpow₀, ← hα, ← hβ, ← WithZero.coe_zpow, ← WithZero.coe_zpow,
      ← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_inj]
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
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) =
      ((-Multiplicative.toAdd β : ℤ) : K) * (d x / x) +
        ((Multiplicative.toAdd α : ℤ) : K) * (d q / q) := by
    rw [derivation_log_product_rule_derivation_logarithmic_matrix d hxe h_approx_2, derivation_log_integer_power_rule d hx,
      derivation_log_integer_power_rule d zero_character_bounded_denominator]
  have hquot : x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α = a * b⁻¹ := by
    rw [← hab, mul_assoc, mul_inv_cancel₀ corollary_Q, mul_one]
  have h_tau_3 : d (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) /
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = d a / a - d b / b := by
    rw [hquot, derivation_log_product_rule_derivation_logarithmic_matrix d ha0 (inv_ne_zero corollary_Q), derivation_log_inverse_rule_derivation_logarithmic_matrix d corollary_Q,
      sub_eq_add_neg]
  refine ⟨a, ha, b, hb, hva, hvb, -Multiplicative.toAdd β, Multiplicative.toAdd α, by omega,
    fun hlt => ?_, ?_⟩
  · have h : (α : WithZero (Multiplicative ℤ)) <
        ((1 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.coe_one, hα]
      exact hlt
    have h' : Multiplicative.toAdd α < 0 := WithZero.coe_lt_coe.mp h
    omega
  · linear_combination h_tau_3 - v_le_bound_expr

private theorem derivation_valuation_strict_increase_derivations_and_power_series_independence
    (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (h_subalgebra_le : R ≤ B)
    (hB : ∀ b ∈ B, v b ≤ 1) (hint : ∀ b ∈ B, IsIntegral R b) (d : Derivation ℚ K K)
    (hR : ∀ r ∈ R, v (d r) ≤ 1) {u : K} (hu : u ∈ B) (hvu : v u = 1) (hdu : 1 < v (d u)) :
    ∃ z : K, z ≠ 0 ∧ v (d u) < v (d z / z) := by
  classical
  have hex : ∃ n, ∃ f : Polynomial R, f.natDegree ≤ n ∧ v (f.coeff n : K) = 1 ∧
      v (Polynomial.aeval u f) < 1 := by
    obtain ⟨p, pm_intertwining_2, hp⟩ := hint u hu
    refine ⟨p.natDegree, p, le_rfl, ?_, ?_⟩
    · rw [Polynomial.coeff_natDegree, pm_intertwining_2.leadingCoeff]
      simp
    · rw [Polynomial.aeval_def, hp, map_zero]
      exact zero_lt_one
  have hspec := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ m < Nat.find hex, ¬ ∃ f : Polynomial R, f.natDegree ≤ m ∧
      v (f.coeff m : K) = 1 ∧ v (Polynomial.aeval u f) < 1 := fun m hm => Nat.find_min hex hm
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
      have e : ((f.coeff (k + 1) * ((k : R) + 1) : R) : K) =
          (f.coeff (k + 1) : K) * (((k + 1 : ℕ) : ℚ) : K) := by
        push_cast
        ring
      rw [e, map_mul, hfc, valuation_of_rational_is_unit v B hB _ (by positivity), one_mul]
    have h_deriv_eval_eq_one : v (Polynomial.aeval u (Polynomial.derivative f)) = 1 :=
      le_antisymm (hB _ (aeval_preserves_subalgebra R B h_subalgebra_le hu _))
        (not_lt.mp fun h => exists_orthogonal_nilpotent_element k (Nat.lt_succ_self k) ⟨_, total_coeff_degree, hlead, h⟩)
    have hsub := derivation_aeval_chain_rule_derivation_logarithmic_matrix v R d hR (le_of_eq hvu) f
    have H_product_rule : v (Polynomial.aeval u (Polynomial.derivative f) * d u) = v (d u) := by
      rw [map_mul, h_deriv_eval_eq_one, one_mul]
    have hlt : v (d (Polynomial.aeval u f) -
        Polynomial.aeval u (Polynomial.derivative f) * d u) <
        v (Polynomial.aeval u (Polynomial.derivative f) * d u) :=
      hsub.trans_lt (by rw [H_product_rule]; exact hdu)
    have det_nonzero_2 : v (d (Polynomial.aeval u f)) = v (d u) := by
      calc v (d (Polynomial.aeval u f))
          = v ((d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) +
              Polynomial.aeval u (Polynomial.derivative f) * d u) := by rw [sub_add_cancel]
        _ = v (Polynomial.aeval u (Polynomial.derivative f) * d u) :=
          Valuation.map_add_eq_of_lt_right v hlt
        _ = v (d u) := H_product_rule
    have h_du_ne_zero : v (d u) ≠ 0 := (zero_lt_one.trans hdu).ne'
    have norm_nonneg_z : Polynomial.aeval u f ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at det_nonzero_2
      exact h_du_ne_zero det_nonzero_2.symm
    have aeval_pos : 0 < v (Polynomial.aeval u f) :=
      lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr norm_nonneg_z))
    refine ⟨_, norm_nonneg_z, ?_⟩
    rw [map_div₀, det_nonzero_2, lt_div_iff₀ aeval_pos]
    exact mul_lt_of_lt_one_right (zero_lt_one.trans hdu) hfu

private theorem no_infinite_ascending_chain_bounded {P : WithZero (Multiplicative ℤ) → Prop}
    {N : WithZero (Multiplicative ℤ)} (hN : ∀ y, P y → y ≤ N)
    (reduce_polynomial_identity_to_S : ∀ y, P y → 1 < y → ∃ y', P y' ∧ y < y') {y₀ : WithZero (Multiplicative ℤ)}
    (hy₀ : P y₀) (h1 : 1 < y₀) : False := by
  have size_bound_2 : ∀ n : ℕ, ∃ y, P y ∧
      ((Multiplicative.ofAdd ((n : ℤ) + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤
        y := by
    intro n
    induction n with
    | zero =>
      refine ⟨y₀, hy₀, ?_⟩
      have h := with_zero_multiplicative_int_succ_le (j := 0) (y := y₀) (by rwa [ofAdd_zero, WithZero.coe_one])
      rwa [Nat.cast_zero]
    | succ n ih =>
      obtain ⟨y, hy, hle⟩ := ih
      have hy1 : (1 : WithZero (Multiplicative ℤ)) < y := by
        refine lt_of_lt_of_le ?_ hle
        rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
        omega
      obtain ⟨y', hy', hlt⟩ := reduce_polynomial_identity_to_S y hy hy1
      refine ⟨y', hy', ?_⟩
      rw [Nat.cast_succ]
      exact with_zero_multiplicative_int_succ_le (hle.trans_lt hlt)
  have valuation_bound_submodule_2 : N ≠ 0 := by
    intro h0
    obtain ⟨y, hy, hle⟩ := size_bound_2 0
    have h := hle.trans (hN y hy)
    rw [h0] at h
    exact absurd h (not_le.mpr (WithZero.zero_lt_coe _))
  obtain ⟨γ, rfl⟩ := WithZero.ne_zero_iff_exists.mp valuation_bound_submodule_2
  obtain ⟨y, hy, hle⟩ := size_bound_2 (Multiplicative.toAdd γ).toNat
  have h : (((Multiplicative.toAdd γ).toNat : ℕ) : ℤ) + 1 ≤ Multiplicative.toAdd γ :=
    WithZero.coe_le_coe.mp (hle.trans (hN y hy))
  have h2 := Int.self_le_toNat (Multiplicative.toAdd γ)
  omega

end Helpers

theorem valuation_derivation_product_bounds {K : Type} [Field K] [CharZero K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (R B : Subalgebra ℚ K) (h_subalgebra_le : R ≤ B) (hB : ∀ b ∈ B, v b ≤ 1) (hint : ∀ b ∈ B, IsIntegral R b)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    (hR : ∀ r ∈ R, v (d r) ≤ 1) (hN : ∃ N, ∀ b ∈ B, v (d b) ≤ N) {q : K} (hq : v q < 1)
    (h_q_in_omega_set : v (d q) = 1) :
    (∀ b ∈ B, v (q * d b) < 1) ∧ ∀ x : K, x ≠ 0 → v x < 1 → v (q * (d x / x)) = 1 := by
  have zero_character_bounded_denominator : q ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at h_q_in_omega_set
    exact zero_ne_one h_q_in_omega_set
  have h_vanishing_ideal_cone : v q ≠ 0 := (Valuation.ne_zero_iff v).mpr zero_character_bounded_denominator
  have q_in_span_2 : v q * v (d q / q) = 1 := by rw [map_div₀, h_q_in_omega_set, mul_one_div_cancel h_vanishing_ideal_cone]
  have h_div_lt_val : 1 < v (d q / q) := by
    refine not_le.mp fun h => ?_
    have h' : v q * v (d q / q) ≤ v q * 1 := mul_le_mul' le_rfl h
    rw [q_in_span_2, mul_one] at h'
    exact absurd hq (not_lt.mpr h')
  have hbound : ∀ x : K, x ≠ 0 → ∃ a ∈ B, ∃ b ∈ B, v a = 1 ∧ v b = 1 ∧
      v (d x / x) ≤ max (v (d q / q)) (max (v (d a)) (v (d b))) := by
    intro x hx
    obtain ⟨a, ha, b, hb, hva, hvb, e, m, he, -, fiber_product_construction⟩ :=
      derivation_log_ratio_decomposition v B hunit d zero_character_bounded_denominator hq hx
    refine ⟨a, ha, b, hb, hva, hvb, ?_⟩
    have hvm : v (m : K) ≤ 1 := hB _ (by simp)
    calc v (d x / x) = v ((e : K) * (d x / x)) := by
          rw [map_mul, valuation_of_coprime_integer_local_density_root_counting v B hB he, one_mul]
      _ = v ((d a / a - d b / b) - (m : K) * (d q / q)) := by rw [fiber_product_construction]
      _ ≤ max (v (d a / a - d b / b)) (v ((m : K) * (d q / q))) := Valuation.map_sub v _ _
      _ ≤ max (max (v (d a)) (v (d b))) (v (d q / q)) := by
          refine max_le_max ?_ ?_
          · refine (Valuation.map_sub v _ _).trans_eq ?_
            rw [map_div₀, map_div₀, hva, hvb, div_one, div_one]
          · rw [map_mul]
            exact (mul_le_mul' hvm le_rfl).trans_eq (one_mul _)
      _ = max (v (d q / q)) (max (v (d a)) (v (d b))) := max_comm _ _
  have h_tau_3 : ∀ u ∈ B, v u = 1 → v (d u) < v (d q / q) := by
    intro u hu hvu
    refine not_le.mp fun h_mul_vec_zero => ?_
    obtain ⟨N, hN⟩ := hN
    refine no_infinite_ascending_chain_bounded
      (P := fun y => ∃ u ∈ B, v u = 1 ∧ v (d q / q) ≤ y ∧ v (d u) = y) (N := N)
      (by rintro y ⟨u, hu, -, -, rfl⟩; exact hN u hu) ?_ ⟨u, hu, hvu, h_mul_vec_zero, rfl⟩
      (h_div_lt_val.trans_le h_mul_vec_zero)
    rintro y ⟨u, hu, hvu, y_is_n_smul_x, rfl⟩ h1
    obtain ⟨z, norm_nonneg_z, hgt⟩ := derivation_valuation_strict_increase_derivations_and_power_series_independence v R B h_subalgebra_le hB hint d hR hu hvu h1
    obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ := hbound z norm_nonneg_z
    have hle' : v (d z / z) ≤ max (v (d a)) (v (d b)) := by
      rcases le_max_iff.mp hle with h | h
      · exact absurd h (not_le.mpr (y_is_n_smul_x.trans_lt hgt))
      · exact h
    rcases le_max_iff.mp hle' with h | h
    · exact ⟨v (d a), ⟨a, ha, hva, y_is_n_smul_x.trans (hgt.trans_le h).le, rfl⟩, hgt.trans_le h⟩
    · exact ⟨v (d b), ⟨b, hb, hvb, y_is_n_smul_x.trans (hgt.trans_le h).le, rfl⟩, hgt.trans_le h⟩
  have nonvanishing_log_representation : ∀ x : K, x ≠ 0 → v (d x / x) ≤ v (d q / q) := by
    intro x hx
    obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ := hbound x hx
    exact hle.trans (max_le le_rfl (max_le (h_tau_3 a ha hva).le (h_tau_3 b hb hvb).le))
  refine ⟨fun b hb => ?_, fun x hx hvx => ?_⟩
  · by_cases corollary_Q : b = 0
    · simp [corollary_Q]
    rcases (hB b hb).lt_or_eq with hlt | heq
    · have valuation_ne_zero : v b ≠ 0 := (Valuation.ne_zero_iff v).mpr corollary_Q
      calc v (q * d b) = v q * v (d b / b) * v b := by
            rw [map_mul, map_div₀, mul_assoc, div_mul_cancel₀ _ valuation_ne_zero]
        _ ≤ v q * v (d q / q) * v b := mul_le_mul' (mul_le_mul' le_rfl (nonvanishing_log_representation b corollary_Q)) le_rfl
        _ = v b := by rw [q_in_span_2, one_mul]
        _ < 1 := hlt
    · calc v (q * d b) = v q * v (d b) := map_mul v _ _
        _ < v q * v (d q / q) := mul_lt_mul_of_pos_left (h_tau_3 b hb heq) (zero_lt_iff.mpr h_vanishing_ideal_cone)
        _ = 1 := q_in_span_2
  · obtain ⟨a, ha, b, hb, hva, hvb, e, m, he, hm, fiber_product_construction⟩ :=
      derivation_log_ratio_decomposition v B hunit d zero_character_bounded_denominator hq hx
    have hvm := valuation_of_coprime_integer_local_density_root_counting v B hB (hm hvx)
    have hA : v (d a / a - d b / b) < v ((m : K) * (d q / q)) := by
      rw [map_mul, hvm, one_mul]
      refine (Valuation.map_sub v _ _).trans_lt ?_
      rw [map_div₀, map_div₀, hva, hvb, div_one, div_one]
      exact max_lt (h_tau_3 a ha hva) (h_tau_3 b hb hvb)
    have hdx : v (d x / x) = v (d q / q) := by
      calc v (d x / x) = v ((e : K) * (d x / x)) := by
            rw [map_mul, valuation_of_coprime_integer_local_density_root_counting v B hB he, one_mul]
        _ = v ((d a / a - d b / b) - (m : K) * (d q / q)) := by rw [fiber_product_construction]
        _ = v ((m : K) * (d q / q)) := Valuation.map_sub_eq_of_lt_right v hA
        _ = v (d q / q) := by rw [map_mul, hvm, one_mul]
    rw [map_mul, hdx, q_in_span_2]

end valuation_height_bounds_4.derivations_and_power_series_independence
