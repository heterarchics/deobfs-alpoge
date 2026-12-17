module
public import Proofs.sieve_parameter_constraints
public import Proofs.clamped_ramp_bounds
public import Proofs.diophantine_approximation_majorant
public import Proofs.sieve_weight_positivity
public import Proofs.weighted_log_bounds
public import Proofs.gamma_sequence_weight_bound
public import Proofs.antitone_gamma_e_bound
public import Proofs.weighted_analytic_order_sum_2
public import Proofs.additive_combinatorics_sieve_15

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace sieve_sum_log_bounds
open additive_combinatorics_sieve.CoefficientData

theorem log_product_bounded {B : ℕ} (hB : 2 ≤ B) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B ∧
    Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B ≤ 10 / (B : ℝ) ^ 2 := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hinv : 0 ≤ 1 / (B : ℝ) := by positivity
  have h_last_bound_4 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := Real.log_nonneg (by linarith)
  have l_ne_one : Real.log (1 + 1 / (B : ℝ)) ≤ 1 / B := by
    have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (B : ℝ)) (by linarith)
    linarith
  unfold inverse_two_b_plus_two ratio_b_plus_five
  have hL : 0 ≤ 8 * (1 / (2 * (B : ℝ) + 2)) := by positivity
  have hG : 0 ≤ ((B : ℝ) + 5) / ((B : ℝ) + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  calc Real.log (1 + 1 / (B : ℝ)) * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1))
      ≤ 1 / B * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1)) := by gcongr
    _ = 4 * ((B : ℝ) + 5) / ((B : ℝ) * ((B : ℝ) + 1) ^ 2) := by field_simp; ring
    _ ≤ 10 / (B : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (B : ℝ)]

theorem opaque_quantity_bounded_by_log {B : ℕ} {ℓ : ℝ} (hB : 2 ≤ B) (hℓ : 200 ≤ ℓ) (nonvanishing_log_representation : Real.log B ≤ ℓ) :
    (iterative_update_exists_gamma B : ℝ) ≤ 91 * (B : ℝ) ^ 2 * ℓ := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have h4 : (1 : ℝ) ≤ ((B : ℝ) + 4) ^ 4 := one_le_pow₀ (by linarith)
  have pair_fst_arg : (1 : ℝ) ≤ 24 * ((B : ℝ) + 4) ^ 4 := by linarith
  have h_last_bound_4 : 0 ≤ Real.log (24 * ((B : ℝ) + 4) ^ 4) := Real.log_nonneg pair_fst_arg
  have hx0 : 0 ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) := by positivity
  have hc := Nat.ceil_lt_add_one hx0
  have hlg : Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 31 + 4 * ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1 : Real.log 24 ≤ 23 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num); linarith
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have h2 : Real.log ((B : ℝ) + 4) ≤ Real.log 3 + Real.log B := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    push_cast
    linarith
  have hsq : ((B : ℝ) + 4) ^ 2 ≤ 9 * (B : ℝ) ^ 2 := by nlinarith
  have hR : (iterative_update_exists_gamma B : ℝ) ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) + 1 := by
    unfold iterative_update_exists_gamma; linarith
  have hA : 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 2 * (9 * (B : ℝ) ^ 2) * (31 + 4 * ℓ) := by
    gcongr
  have etale_lifting_3 : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hℓ (show (0 : ℝ) ≤ (B : ℝ) ^ 2 by positivity)]

theorem opaque_function_two_sided_bound {m B : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hB : 2 ≤ B) (b_le_approximation : B ≤ m_div_four_minus_one m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (h_wd_eq : 0 < wd) :
    wd ≤ sieve_weight_factor m wd r B ∧ sieve_weight_factor m wd r B ≤ 3 * m * wd / B := by
  have exp_inv_level_two : 4 ≤ m := by exact_mod_cast (show (4 : ℝ) ≤ m by linarith)
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have h_last_obtain : 4 * (B + 1) ≤ four_times_b_plus_one (m_div_four_minus_one m) := by
    unfold four_times_b_plus_one; unfold m_div_four_minus_one at b_le_approximation ⊢; omega
  have hypothesis_component : four_times_b_plus_one (m_div_four_minus_one m) ≤ m := by
    unfold four_times_b_plus_one m_div_four_minus_one; omega
  have four_b_bound : 4 * ((B : ℝ) + 1) ≤ (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) := by exact_mod_cast h_last_obtain
  have h_four_m_le_m : (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) ≤ m := by exact_mod_cast hypothesis_component
  have hg1 : 1 ≤ ratio_b_plus_five B := by
    unfold ratio_b_plus_five; rw [le_div_iff₀ (by positivity)]; linarith
  have hg2 : ratio_b_plus_five B ≤ 7 / 3 := by
    unfold ratio_b_plus_five; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hr1, norm_inv_two_real_le_one⟩ := hr
  have omega1_relation : (0 : ℝ) ≤ (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) := by positivity
  unfold sieve_weight_factor
  constructor
  · have h_two_b_bound : 2 * (B : ℝ) ≤ ratio_b_plus_five B * (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) * r := by
      calc 2 * (B : ℝ) ≤ 1 * (4 * ((B : ℝ) + 1)) * (1 / 2) := by linarith
        _ ≤ ratio_b_plus_five B * (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) * r := by       gcongr
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h_two_b_bound h_wd_eq.le]
  · have h_two_b_bound : ratio_b_plus_five B * (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) * r ≤ 6 * m := by
      calc ratio_b_plus_five B * (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) * r ≤ 7 / 3 * (m : ℝ) * 2 := by
            gcongr
        _ ≤ 6 * m := by linarith [show (0 : ℝ) ≤ m by positivity]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hwB : 0 ≤ wd * (B : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_two_b_bound hwB]

theorem harmonic_sum_log_bound (M : ℕ) : ∑ B ∈ Finset.Icc 2 M, (1 : ℝ) / B ≤ 1 + Real.log M := by
  have h := harmonic_le_one_add_log M
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  refine le_trans ?_ h
  simp_rw [one_div]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
    (fun _ _ _ => by positivity)

theorem sieve_sum_upper_bounds {m : ℕ} {wd r ℓ : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (h_wd_eq : 0 < wd)
    (hℓ : 200 ≤ ℓ) (nonvanishing_log_representation : Real.log m ≤ ℓ) :
    (∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m), Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B *
        (iterative_update_exists_gamma B : ℝ) * sieve_weight_factor m wd r B ≤ 6000 * ℓ ^ 2 * m * wd) ∧
      (∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m), Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B *
        (iterative_update_exists_gamma B : ℝ) ≤ 910 * ℓ * m) := by
  have hm0 : (0 : ℝ) < m := by linarith
  have hcg : m_div_four_minus_one m ≤ m := by unfold m_div_four_minus_one; omega
  have log_b_nonneg : ∀ B ∈ Finset.Icc 2 (m_div_four_minus_one m), Real.log B ≤ ℓ := by
    intro B hB
    have etale_lifting_3 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
    have b_le_approximation : (B : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hB).2.trans hcg
    have : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    exact (Real.log_le_log this b_le_approximation).trans nonvanishing_log_representation
  have hwn : ∀ B ∈ Finset.Icc 2 (m_div_four_minus_one m), Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B *
      (iterative_update_exists_gamma B : ℝ) ≤ 910 * ℓ := by
    intro B hB
    have etale_lifting_3 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast etale_lifting_3
    obtain ⟨h0, h1⟩ := log_product_bounded etale_lifting_3
    have hN := opaque_quantity_bounded_by_log etale_lifting_3 hℓ (log_b_nonneg B hB)
    calc _ ≤ 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) := by gcongr
      _ = 910 * ℓ := by field_simp; ring
  constructor
  · have log_height_bound_2 : ∀ B ∈ Finset.Icc 2 (m_div_four_minus_one m), Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B *
        (iterative_update_exists_gamma B : ℝ) * sieve_weight_factor m wd r B ≤ 2730 * ℓ * m * wd * (1 / (B : ℝ)) := by
      intro B hB
      have etale_lifting_3 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
      obtain ⟨hlo, hhi⟩ := opaque_function_two_sided_bound hm etale_lifting_3 (Finset.mem_Icc.mp hB).2 hr h_wd_eq
      have h0 := (log_product_bounded etale_lifting_3).1
      calc _ ≤ 910 * ℓ * (3 * m * wd / B) :=
            mul_le_mul (hwn B hB) hhi (le_trans h_wd_eq.le hlo) (by positivity)
        _ = 2730 * ℓ * m * wd * (1 / (B : ℝ)) := by ring
    calc _ ≤ ∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m), 2730 * ℓ * m * wd * (1 / (B : ℝ)) := Finset.sum_le_sum log_height_bound_2
      _ = 2730 * ℓ * m * wd * ∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m), (1 / (B : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ 2730 * ℓ * m * wd * (1 + ℓ) := by
          gcongr
          refine (harmonic_sum_log_bound _).trans ?_
          have hc : Real.log (m_div_four_minus_one m) ≤ Real.log m := by
            rcases Nat.eq_zero_or_pos (m_div_four_minus_one m) with h | h
            · rw [h]; simp; exact Real.log_nonneg (by linarith)
            · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcg)
          linarith
      _ ≤ 6000 * ℓ ^ 2 * m * wd := by
          have : 0 ≤ ℓ * m * wd := by positivity
          nlinarith
  · calc _ ≤ ∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m), 910 * ℓ := Finset.sum_le_sum hwn
      _ = (Finset.Icc 2 (m_div_four_minus_one m)).card * (910 * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (910 * ℓ) := by
          gcongr
          rw [Nat.card_Icc]
          exact_mod_cast (show m_div_four_minus_one m + 1 - 2 ≤ m by omega)
      _ = 910 * ℓ * m := by ring


theorem threshold_at_least_two_sieve_sum_log_bounds {m : ℕ} (hm : (10 : ℝ) ^ 6 ≤ m) : 2 ≤ m_div_four_minus_one m := by
  have hm' : 10 ^ 6 ≤ m := by exact_mod_cast hm
  unfold m_div_four_minus_one
  omega

theorem six_log_four_b_plus_one_nonneg (B₁ : ℕ) : 0 ≤ six_log_four_b_plus_one B₁ := by
  unfold six_log_four_b_plus_one four_times_b_plus_one
  have : (1 : ℝ) ≤ ((4 * (B₁ + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * (B₁ + 1))
  have := Real.log_nonneg this
  linarith

theorem partial_sieve_sum_bounded_by_log_threshold {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (h_wd_eq : 0 < wd) (hr : 0 < r)
    (μ : ℝ) (i : ℕ) : sieve_sum_expression m k wd r μ i ≤ six_log_four_b_plus_one (m_div_four_minus_one m) := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · rw [sieve_sum_vanishes_for_small_mu h_wd_eq hr hk hμ i]
    exact six_log_four_b_plus_one_nonneg _
  · replace hμ := not_le.mp hμ
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h0 : 0 ≤ μ / (r * wd) := by
      have : 0 < r * wd / (2 * k) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    exact (sieve_sum_bounded_by_rescaled_weighted_log_sum m k h_wd_eq hr μ i).trans (bounded_by_threshold (threshold_at_least_two_sieve_sum_log_bounds hm) h0 i)

theorem decay_rate_function_at_most_one {k : ℕ} {lam : ℝ} (hk : 1 ≤ k) (hl : 0 < lam) (μ : ℝ) : decay_rate_function k lam μ ≤ 1 := by
  unfold decay_rate_function
  rcases le_or_gt 0 μ with h | h
  · have h1 := min_le_left 1 (μ * k / lam)
    have : 0 ≤ 2 * μ / lam := by positivity
    linarith
  · have h1 := min_le_right 1 (μ * k / lam)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : μ * k / lam ≤ μ / lam := (div_le_div_iff_of_pos_right hl).2 (by nlinarith)
    have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
    linarith

theorem sieve_weight_factor_positive {m B : ℕ} {wd r : ℝ} (hB : 1 ≤ B) (h_wd_eq : 0 < wd) (hr : 0 < r) : 0 < sieve_weight_factor m wd r B := by
  unfold sieve_weight_factor ratio_b_plus_five four_times_b_plus_one
  have : (0 : ℝ) < B := by exact_mod_cast hB
  positivity

theorem decreasing_truncated_seq_nonneg_result {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (h_wd_eq : 0 < wd) (hr : 0 < r) :
    decreasing_truncated_sequence_prop (2 * m) (fun i μ => (sieve_sum_expression m k wd r μ i).toNNReal) := by
  refine ⟨fun i => (sieve_sum_expression_measurable_in_mu m k wd r i).real_toNNReal,
    ⟨(six_log_four_b_plus_one (m_div_four_minus_one m)).toNNReal, fun i μ => Real.toNNReal_le_toNNReal (partial_sieve_sum_bounded_by_log_threshold hm hk h_wd_eq hr μ i)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (sieve_sum_expression_antitone_in_mu m k wd r μ (Nat.le_succ i)), fun i hi => ?_⟩
  funext μ
  show (sieve_sum_expression m k wd r μ i).toNNReal = 0
  suffices h : sieve_sum_expression m k wd r μ i = 0 by rw [h]; simp
  unfold sieve_sum_expression
  refine Finset.sum_eq_zero fun B hB => ?_
  rw [Finset.mem_Icc] at hB
  have hB' : B ≤ m / 4 - 1 := hB.2
  have hz := iterate_step_gap_bounds.vanishes_explicit (decay_rate_function_at_most_one hk (sieve_weight_factor_positive (m := m) (B := B) (by omega) h_wd_eq hr) μ)
    (B := B + 5) (by omega) (iterative_update_exists_gamma B) (i := i) (by omega)
  push_cast at hz
  rw [hz, mul_zero]

theorem log_weight_product_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B := by
  have h1 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity])
  unfold inverse_two_b_plus_two ratio_b_plus_five
  positivity

theorem sieve_sum_equals_partial_sum_identity {m k : ℕ} {wd r : ℝ} (i : ℕ) (μ : ℝ) :
    ((∑ B ∈ Finset.Icc 2 (m_div_four_minus_one m), (Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * ratio_b_plus_five B).toNNReal •
      fold_list (decay_rate_function k (sieve_weight_factor m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (iterative_update_exists_gamma B)) i μ : ℝ) =
      sieve_sum_expression m k wd r μ i := by
  simp only [Finset.sum_apply, NNReal.coe_sum, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, coe_eq_real_version]
  unfold sieve_sum_expression
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Real.coe_toNNReal _ (log_weight_product_nonneg B)]
  push_cast
  ring


theorem monotone_in_B_e {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.compatibility_condition_extension_data_boundedness ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem toNNReal_min_formula (A α : ℕ) (x : ℝ) :
    (orbit_set_def A α x).toNNReal = min 1 (Real.toNNReal (A * x - α)) := by
  apply NNReal.coe_injective
  simp only [orbit_set_def, Real.coe_toNNReal', NNReal.coe_min, NNReal.coe_one]
  exact max_eq_left (le_min zero_le_one (le_max_right _ _))

theorem fourth_root_bound_sieve_sum_log_bounds {x S : ℝ} (hx : 0 ≤ x) (hS : 0 ≤ S) (h : x ^ 4 ≤ S) :
    x ≤ S ^ ((1 : ℝ) / 4) := by
  have h4 : (S ^ ((1 : ℝ) / 4)) ^ 4 = S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num
  have h0 : 0 ≤ S ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hS _
  exact (pow_le_pow_iff_left₀ (n := 4) hx h0 (by norm_num)).mp (by rw [h4]; exact h)

theorem log_bound_on_exponent {h m : ℕ} {ℓ : ℝ} (hm : (1 : ℝ) ≤ m) (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6)
    (nonvanishing_log_representation : Real.log m ≤ ℓ) : (h : ℝ) ≤ 2 + 12 * ℓ := by
  have h1 : (h : ℝ) * Real.log 2 ≤ Real.log 2 + 6 * Real.log m := by
    have := Real.log_le_log (by positivity) hA
    rwa [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have h4 : 0 ≤ Real.log m := Real.log_nonneg hm
  nlinarith

end sieve_sum_log_bounds
end additive_combinatorics_sieve
