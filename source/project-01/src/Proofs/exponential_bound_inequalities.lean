import Proofs.equiv_polynomial_axioms

set_option autoImplicit false
noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence derivation_frame_existence.primcodable_structure

namespace ideal_saturation_main_theorems.E.exponential_bound_inequalities
theorem le_of_le_default (N d r c σ : ℕ) (h : 1 ≤ r) (o : N + d ≤ σ) : 16 * r ^ 2 * ((d + 1) ^ N) ^ 2 * (2 * r) ^ c ≤ (2 * r) ^ (c + (2 * σ * σ + 4)) := by
  have a : 16 * r ^ 2 ≤ (2 * r) ^ 4 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right h (by omega))
  have b : d + 1 ≤ (2 * r) ^ d := Nat.lt_pow_self (by omega)
  have e : ((d + 1) ^ N) ^ 2 ≤ (2 * r) ^ (2 * σ * σ) := by
    refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left b N) 2).trans ?_
    rw [← pow_mul, ← pow_mul]
    refine Nat.pow_le_pow_right (by omega) ?_
    have := Nat.mul_le_mul (show d ≤ σ by omega) (show N ≤ σ by omega)
    nlinarith
  rw [add_comm c, add_comm (2 * σ * σ), pow_add, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul a e)

theorem exists_bounded (cn : e_ideal_enumeration_bound) {ok : ℕ → ℕ → ℕ → Prop} (sz : e_ideal_height_bound ok) : ∃ c : ℕ → ℕ, Computable c ∧ ∀ (a b : ℕ) (σ κ : ℕ → ℕ → ℕ → ℕ), 0 < a →
    (∀ N d r, N + d + a + b ≤ σ N d r ∧ ok b r (σ N d r) ∧ (2 * r) ^ (c (σ N d r) + (2 * σ N d r * σ N d r + 4)) ≤ κ N d r) → computable_ideal_enumeration.bounded_support_step a b κ := by
  obtain ⟨c, hc, h⟩ := sz
  refine ⟨c, hc, fun a b σ κ a0 hκ N n d K _ _ S => ?_⟩
  obtain ⟨nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ := hκ N d (finrank ℚ K)
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have c1 : 1 ≤ derivation_frame_existence.computable_ideal_enumeration.computable_cond S := by
    have u := Finset.sum_nonneg fun (v : HeightOneSpectrum (𝓞 K)) (_ : v ∈ S) => Real.log_natCast_nonneg (Ideal.absNorm v.asIdeal)
    have w := Real.log_intCast_nonneg (discr K)
    rw [← Real.log_abs] at w
    unfold derivation_frame_existence.computable_ideal_enumeration.computable_cond
    linarith
  have r2 : (1 : ℝ) ≤ 2 * finrank ℚ K := by exact_mod_cast (show 1 ≤ 2 * finrank ℚ K by omega)
  have n1 : (16 * finrank ℚ K ^ 2 * ((d + 1) ^ N) ^ 2 * (2 * finrank ℚ K) ^ c (σ N d (finrank ℚ K)) : ℝ) ≤ κ N d (finrank ℚ K) := by
    exact_mod_cast (le_of_le_default N d _ _ _ r1 (by omega)).trans pair_three_eq_mul
  have real_combined_power_bound : ((2 * finrank ℚ K) ^ c (σ N d (finrank ℚ K)) : ℝ) ≤ κ N d (finrank ℚ K) := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)).trans pair_three_eq_mul
  obtain ⟨T, t1, t2⟩ := cn N d K ((2 * finrank ℚ K) ^ c (σ N d (finrank ℚ K)) * derivation_frame_existence.computable_ideal_enumeration.computable_cond S) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ r2) c1)
  refine ⟨T, t1.trans (Real.exp_le_exp.2 ?_), fun J left_kernel_of_one_minus_eps => ?_, fun I m l g => ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right n1 (by linarith)
  · obtain ⟨G, g1, g2⟩ := (t2 J).1 left_kernel_of_one_minus_eps
    exact ⟨G, g1, fun f hf => ⟨(g2 f hf).1, fun α => ((g2 f hf).2 α).trans (mul_le_mul_of_nonneg_right real_combined_power_bound (by linarith))⟩⟩
  · obtain ⟨g, G, hG⟩ := h _ N n d a b K S I nat_index_eq a0 pair_two_eq_add m l g
    exact ⟨g, (t2 _).2 ⟨G, hG⟩⟩
end ideal_saturation_main_theorems.E.exponential_bound_inequalities

namespace ideal_saturation_main_theorems.E
theorem auxiliary_implication_chain_to_conjunction : auxiliary_data_spectral_sl2_analytic → environment_bundle → e_ideal_enumeration_bound → ((e_ideal_height_bound fun b _ _ => b = 0) → computable_ideal_enumeration.computable_ideal_bound_exists_computable_ideal_enumeration) ∧ ((e_ideal_height_bound fun b r σ => 0 < b ∧ r ≤ σ) → computable_ideal_enumeration.computable_ideal_bound_two_params) := by
  intro _ e cn
  have k := e.closure_under_arithmetic_2
  have two : Computable fun σ : ℕ => 2 * σ := ((k _ _).2 (Computable.const 2) Computable.id).2.1
  have ex : ∀ c : ℕ → ℕ, Computable c → Computable fun σ => c σ + (2 * σ * σ + 4) := fun c hc =>
    ((k _ _).2 hc ((k _ _).2 ((k _ _).2 two Computable.id).2.1 (Computable.const 4)).1).1
  refine ⟨fun sz => ?_, fun sz => ?_⟩
  · obtain ⟨c, hc, h⟩ := exponential_bound_inequalities.exists_bounded cn sz
    exact ⟨_, ex c hc, fun a a0 => h a 0 (fun N d _ => N + d + a) _ a0 fun N d r => ⟨le_rfl, rfl, le_rfl⟩⟩
  · obtain ⟨c, hc, h⟩ := exponential_bound_inequalities.exists_bounded cn sz
    exact ⟨_, ((k _ _).2 two (ex c hc)).2.2.1, fun a b a0 index_three => h a b (fun N d r => N + d + a + b + r) _ a0 fun N d r =>
      ⟨Nat.le_add_right _ _, ⟨index_three, Nat.le_add_left _ _⟩, Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)) _⟩⟩
end ideal_saturation_main_theorems.E
