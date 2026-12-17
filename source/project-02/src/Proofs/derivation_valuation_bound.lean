module
public import Proofs.iterated_growth_bound
public import Proofs.derivation_logarithmic_rules

@[expose] public section

noncomputable section
namespace bounded_height_framework.derivation_valuation_main
open bounded_height_framework.V

section valuation_subring_data_reduced_basis_valuation
variable {K : Type} [Field K] [CharZero K]

theorem derivation_valuation_bound_derivation_valuation_main_2 (v : Valuation K (WithZero (Multiplicative ℤ)))
    (B : Subalgebra ℚ K) (hB : ∀ b ∈ B, v b ≤ 1) (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a)
    (d : Derivation ℚ K K) {q : K} (zero_character_bounded_denominator : q ≠ 0) (hq : v q < 1) (h_q_in_omega_set : v (d q / q) ≤ 1) {x : K} (hx : x ≠ 0) :
    ∃ a ∈ B, ∃ b ∈ B, v a = 1 ∧ v b = 1 ∧ v (d x / x) ≤ max (max (v (d a)) (v (d b))) 1 := by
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
  have h_approx_4 : q ^ Multiplicative.toAdd α ≠ 0 := zpow_ne_zero _ zero_character_bounded_denominator
  have v_le_bound_expr : d (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) /
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) =
      ((-Multiplicative.toAdd β : ℤ) : K) * (d x / x) + ((Multiplicative.toAdd α : ℤ) : K) * (d q / q) := by
    rw [derivation_logarithmic_matrix.derivation_log_product_rule_derivation_logarithmic_matrix d hxe h_approx_4, derivation_logarithmic_matrix.derivation_log_integer_power_rule d hx,
      derivation_logarithmic_matrix.derivation_log_integer_power_rule d zero_character_bounded_denominator]
  have hquot : x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α = a * b⁻¹ := by
    rw [← hab, mul_assoc, mul_inv_cancel₀ corollary_Q, mul_one]
  have hab' : d (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) /
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = d a / a - d b / b := by
    rw [hquot, derivation_logarithmic_matrix.derivation_log_product_rule_derivation_logarithmic_matrix d ha0 (inv_ne_zero corollary_Q), derivation_logarithmic_matrix.derivation_log_inverse_rule_derivation_logarithmic_matrix d corollary_Q,
      sub_eq_add_neg]
  have h_linear_map_2 : ((-Multiplicative.toAdd β : ℤ) : K) * (d x / x) =
      (d a / a - d b / b) + -(((Multiplicative.toAdd α : ℤ) : K) * (d q / q)) := by
    linear_combination hab' - v_le_bound_expr
  have hE : v ((-Multiplicative.toAdd β : ℤ) : K) = 1 := by
    have h := derivation_logarithmic_matrix.valuation_of_rational_is_unit v B hB ((-Multiplicative.toAdd β : ℤ) : ℚ) (by exact_mod_cast (by omega))
    rwa [Rat.cast_intCast] at h
  have h_alpha : v ((Multiplicative.toAdd α : ℤ) : K) ≤ 1 := by
    have h := hB _ (B.algebraMap_mem ((Multiplicative.toAdd α : ℤ) : ℚ))
    rwa [eq_ratCast, Rat.cast_intCast] at h
  refine ⟨a, ha, b, hb, hva, hvb, ?_⟩
  calc v (d x / x) = v (((-Multiplicative.toAdd β : ℤ) : K) * (d x / x)) := by rw [map_mul, hE, one_mul]
    _ = v ((d a / a - d b / b) + -(((Multiplicative.toAdd α : ℤ) : K) * (d q / q))) := by rw [h_linear_map_2]
    _ ≤ max (v (d a / a - d b / b)) (v (-(((Multiplicative.toAdd α : ℤ) : K) * (d q / q)))) :=
        Valuation.map_add v _ _
    _ ≤ max (max (v (d a)) (v (d b))) 1 := by
        refine max_le_max ((Valuation.map_sub v _ _).trans_eq ?_) ?_
        · rw [map_div₀, map_div₀, hva, hvb, div_one, div_one]
        · rw [Valuation.map_neg, map_mul]
          exact (mul_le_mul' h_alpha h_q_in_omega_set).trans_eq (one_mul 1)

theorem derivation_valuation_strict_increase_derivation_valuation_main (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K)
    (h_subalgebra_le : R ≤ B) (hB : ∀ b ∈ B, v b ≤ 1) (hint : ∀ b ∈ B, IsIntegral R b)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    (hR : ∀ r ∈ R, v (d r) ≤ 1) {q : K} (zero_character_bounded_denominator : q ≠ 0) (hq : v q < 1) (h_q_in_omega_set : v (d q / q) ≤ 1)
    {u : K} (hu : u ∈ B) (hvu : v u = 1) (hdu : 1 < v (d u)) :
    ∃ u' ∈ B, v u' = 1 ∧ v (d u) < v (d u') := by
  classical
  have hex : ∃ n, ∃ f : Polynomial R, f.natDegree ≤ n ∧ v (f.coeff n : K) = 1 ∧ v (Polynomial.aeval u f) < 1 := by
    obtain ⟨p, pm_intertwining, hp⟩ := hint u hu
    refine ⟨p.natDegree, p, le_rfl, ?_, ?_⟩
    · rw [Polynomial.coeff_natDegree, pm_intertwining.leadingCoeff]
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
      rw [e, map_mul, hfc, derivation_logarithmic_matrix.valuation_of_rational_is_unit v B hB _ (by positivity), one_mul]
    have h_deriv_eval_eq_one : v (Polynomial.aeval u (Polynomial.derivative f)) = 1 :=
      le_antisymm (hB _ (derivation_logarithmic_matrix.aeval_preserves_subalgebra R B h_subalgebra_le hu _))
        (not_lt.mp fun h => exists_orthogonal_nilpotent_element k (Nat.lt_succ_self k) ⟨_, total_coeff_degree, hlead, h⟩)
    have hsub := derivation_logarithmic_matrix.derivation_aeval_chain_rule_derivation_logarithmic_matrix v R d hR (le_of_eq hvu) f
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
      derivation_valuation_bound_derivation_valuation_main_2 v B hB hunit d zero_character_bounded_denominator hq h_q_in_omega_set norm_nonneg_z
    rcases lt_max_iff.mp (hgt.trans_le hle) with h | h
    · rcases lt_max_iff.mp h with h | h
      · exact ⟨a, ha, hva, h⟩
      · exact ⟨b, hb, hvb, h⟩
    · exact absurd (hdu.trans h) (lt_irrefl 1)

end valuation_subring_data_reduced_basis_valuation

theorem main_result_103 : derivation_valuation_bound_derivation_valuation_main_3 := by
  intro K _ _ v R B h_subalgebra_le hB hint hunit d hR hN q zero_character_bounded_denominator hq h_q_in_omega_set x
  refine not_lt.mp fun hcon => ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hcon
  obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ := derivation_valuation_bound_derivation_valuation_main_2 v B hB hunit d zero_character_bounded_denominator hq h_q_in_omega_set hx
  obtain ⟨u0, hu0, h_v_eq_one_2, h_du_ne_zero⟩ : ∃ u ∈ B, v u = 1 ∧ 1 < v (d u) := by
    rcases lt_max_iff.mp (hcon.trans_le hle) with h | h
    · rcases lt_max_iff.mp h with h | h
      · exact ⟨a, ha, hva, h⟩
      · exact ⟨b, hb, hvb, h⟩
    · exact absurd h (lt_irrefl 1)
  have size_bound_3 : ∀ n : ℕ, ∃ u ∈ B, v u = 1 ∧
      ((Multiplicative.ofAdd ((n : ℤ) + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤ v (d u) := by
    intro n
    induction n with
    | zero =>
      refine ⟨u0, hu0, h_v_eq_one_2, ?_⟩
      have h := derivation_logarithmic_matrix.with_zero_multiplicative_int_succ_le (j := 0) (y := v (d u0)) (by rwa [ofAdd_zero, WithZero.coe_one])
      rwa [Nat.cast_zero]
    | succ n ih =>
      obtain ⟨u, hu, hvu, hle⟩ := ih
      have h1 : (1 : WithZero (Multiplicative ℤ)) < v (d u) := by
        refine lt_of_lt_of_le ?_ hle
        rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
        omega
      obtain ⟨u', hu', valuation_increase, hlt⟩ :=
        derivation_valuation_strict_increase_derivation_valuation_main v R B h_subalgebra_le hB hint hunit d hR zero_character_bounded_denominator hq h_q_in_omega_set hu hvu h1
      refine ⟨u', hu', valuation_increase, ?_⟩
      rw [Nat.cast_succ]
      exact derivation_logarithmic_matrix.with_zero_multiplicative_int_succ_le (hle.trans_lt hlt)
  obtain ⟨N, hN⟩ := hN
  have valuation_bound_submodule_2 : N ≠ 0 := by
    intro h0
    obtain ⟨u, hu, -, hle⟩ := size_bound_3 0
    have h := hle.trans (hN u hu)
    rw [h0] at h
    exact absurd h (not_le.mpr (WithZero.zero_lt_coe _))
  obtain ⟨γ, rfl⟩ := WithZero.ne_zero_iff_exists.mp valuation_bound_submodule_2
  obtain ⟨u, hu, -, hle⟩ := size_bound_3 (Multiplicative.toAdd γ).toNat
  have h : (((Multiplicative.toAdd γ).toNat : ℕ) : ℤ) + 1 ≤ Multiplicative.toAdd γ :=
    WithZero.coe_le_coe.mp (hle.trans (hN u hu))
  have h2 := Int.self_le_toNat (Multiplicative.toAdd γ)
  omega

end bounded_height_framework.derivation_valuation_main
