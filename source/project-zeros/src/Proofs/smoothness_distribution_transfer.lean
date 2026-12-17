module
public import Proofs.decomposition_strategy_data
public import Proofs.free_lattice_independence
public import Proofs.l2_tower_comparison_bound
public import Proofs.bilinear_form_lower_bound
public import Proofs.independence_norm_bounds
public import Proofs.gauss_sum_approximation_3
public import Proofs.norm_associativity_bounds
public import Proofs.quadratic_form_distance_bounds
public import Proofs.cone_box_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

namespace scaling_preservation_and_transfer

theorem log_exp_interval_bound {T x : ℝ} (hT : 1 ≤ T)
    (beta_T_bounds : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have valuation_subring_integral : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := beta_T_bounds

theorem smoothed_integer_existence {T : ℝ} (hT : 4 ≤ T)
    (beta_T_bounds : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (h_q_exists_3 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have fourier_parity : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have t_plus_s1_ne : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ analytic_approx
  have h_e_le_t : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le fourier_parity t_plus_s1_ne
  have h_q_exists_6 : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log zero_character_bounded_denominator).symm
      _ ≤ _ := Real.exp_le_exp.mpr h_q_exists_3
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, h_log_bound_24, hq_bound⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, q_two_exists, q2_exists⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul h_e_le_t t_plus_s1_ne zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right h_log_bound_24 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have h_adjoin_le_q : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) t_plus_s1_ne).trans hq_bound
  have h_transpose_mul_inv : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) t_plus_s1_ne
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) h_adjoin_le_q
  have hd_one_one : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have log_q_upper_bound_2 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left hd_one_one hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast h_log_height_nonneg_2, by exact_mod_cast (lt_of_lt_of_le h_log_height_nonneg_2 (h_transpose_mul_inv.trans q_two_exists)), ?_, q_two_exists,
    log_exp_interval_bound analytic_approx beta_T_bounds h_adjoin_le_q log_q_upper_bound_2, log_exp_interval_bound analytic_approx beta_T_bounds (h_adjoin_le_q.trans (h_transpose_mul_inv.trans q_two_exists)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right h_q_exists_6 (by positivity)).trans hq_bound


theorem smoothness_preserved_under_scaling {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (t : ℝ≥0) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem pseudorandomness_preserved_under_scaling {to_onnf_abbrev : Parameters} {a : ℕ → ℝ → ℝ≥0} (ha : to_onnf_abbrev.consistent_weighting a) (t : ℝ≥0) :
    to_onnf_abbrev.consistent_weighting (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q q' : ℕ} [NeZero q] [NeZero q']

theorem crt_subtraction_surjective : uniform_fiber_cardinality (fun a : ZMod q × ZMod q' => a.1 - ((a.2.val : ℕ) : ZMod q)) := by
  intro c
  have e : {a : ZMod q × ZMod q' // a.1 - ((a.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, h⟩
        simp only [Subtype.mk.injEq, Prod.mk.injEq, and_true]
        rw [← h]; ring
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

theorem distribution_transfer_lemma (hT : zmod_equidistribution_main.sieve_condition sc) {Q : ℕ} [NeZero Q] (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) (hq' : (q' : ℝ) * sc.T ^ 4 ≤ q) {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc Q a)
    {y : approximation_data_field_sieve_construction w (ZMod q × ZMod q')} {δ : ℝ}
    (h : Le (fun (B : ZMod Q) (d : ZMod q × ZMod q') =>
      B + (((d.1 - ((d.2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + ((d.2.val : ℕ) : ZMod Q)) J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction y δ) :
    Le (fun (B : ZMod Q) (d : ZMod q × ZMod q') => B + ((d.1.val : ℕ) : ZMod Q)) J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction y
      (δ + 2 * zmod_equidistribution_main.sieve_decay_power sc 1) := by
  refine ⟨fun d => (Equiv.addRight _).bijective, fun A X h_mul_le_16 => ?_⟩
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (v.1 - ((v.2.val : ℕ) : ZMod q), v.2)
      invFun := fun v => (v.1 + ((v.2.val : ℕ) : ZMod q), v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hE : uniform_random_variable (shifted_pair A fun o => e (X o)) :=
    composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid ((Equiv.refl (ZMod Q)).prodCongr e)) _ h_mul_le_16
  obtain ⟨hA, h_eval_ne_prob, hIE⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  obtain ⟨hX1, hβ, hI1⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (show uniform_random_variable (shifted_pair (fun o => (X o).1 - (((X o).2.val : ℕ) : ZMod q))
    (fun o => (X o).2)) from h_eval_ne_prob)
  have hκ : ∀ x : ZMod q', |(((x.val : ℕ) : ℤ) : ℝ)| * sc.T ^ 4 ≤ q := by
    intro x
    have hx : (x.val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt x).le
    have cumulative_implication : (0 : ℝ) ≤ sc.T ^ 4 := by positivity
    calc |(((x.val : ℕ) : ℤ) : ℝ)| * sc.T ^ 4 = (x.val : ℝ) * sc.T ^ 4 := by
          rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      _ ≤ q' * sc.T ^ 4 := mul_le_mul_of_nonneg_right hx cumulative_implication
      _ ≤ q := hq'
  have hw := zmod_equidistribution_main.shifted_evaluation_bounds.distribution_approximation_bound_shifted_evaluation_bounds hT pair_second_component hq J (A := A) (X := fun o => (X o).1 - (((X o).2.val : ℕ) : ZMod q))
    (β := fun o => (X o).2) hA hX1 hβ.1 (show Indep A (shifted_pair _ _) from hIE) hI1 (fun x : ZMod q' => ((x.val : ℕ) : ℤ)) hκ
  have h1 := h.2 A X h_mul_le_16
  calc dist (J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y A ⊞₂ y.Y X)
        (J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => A o + (((X o).1.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
      ≤ dist (J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y A ⊞₂ y.Y X) (J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o =>
            A o + ((((X o).1 - (((X o).2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + (((X o).2.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
        + dist (J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o =>
            A o + ((((X o).1 - (((X o).2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + (((X o).2.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
          (J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => A o + (((X o).1.val : ℕ) : ZMod Q)) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ δ + 2 * zmod_equidistribution_main.sieve_decay_power sc 1 := by
        refine add_le_add h1 ((box_op_nonexpansive_second_arg _ _ _).trans ?_)
        have hw' := hw
        simp only [Int.cast_natCast, sub_add_cancel] at hw'
        exact hw'


theorem growth_rate_inequalities_scaling_preservation_and_transfer {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) :
    zmod_equidistribution_main.sieve_decay_power sc 1 + 10 * (zmod_equidistribution_main.sieve_decay_power sc 1 + zmod_equidistribution_main.sieve_decay_power sc 1 + 2 * zmod_equidistribution_main.sieve_decay_power sc 1) * sc.T ^ (1 / 1000 : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 2 ∧
    ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) → x ≤ sc.T ^ (1 / 2 : ℝ) / 2 := by
  have linear_bound_sq : (2 : ℝ) ^ 9000 ≤ (10 : ℝ) ^ 5000 := by
    calc (2 : ℝ) ^ 9000 = 8 ^ 3000 := by rw [show (9000 : ℕ) = 3 * 3000 from rfl, pow_mul]; norm_num
      _ ≤ 10 ^ 3000 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  set r := sc.T ^ (1 / 9000 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos valuation_subring_integral _
  have h_symplectic_invariance : ∀ x : ℝ, sc.T ^ x = r ^ (9000 * x) := fun x => by
    rw [hr, ← Real.rpow_mul valuation_subring_integral.le]; ring_nf
  have norm_inv_two_real_le_one : (2 : ℝ) ≤ r := by
    have h : ((2 : ℝ) ^ (9000 : ℕ) : ℝ) ≤ sc.T := linear_bound_sq.trans hT.1
    calc (2 : ℝ) = ((2 : ℝ) ^ (9000 : ℕ)) ^ (1 / 9000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ r := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have e1 : zmod_equidistribution_main.sieve_decay_power sc 1 = r ^ (-3000 : ℝ) := by unfold zmod_equidistribution_main.sieve_decay_power; rw [h_symplectic_invariance]; norm_num
  have e2 : zmod_equidistribution_main.sieve_decay_power sc 2 = r ^ (-1000 : ℝ) := by unfold zmod_equidistribution_main.sieve_decay_power; rw [h_symplectic_invariance]; norm_num
  have eval_rename_sum_inr_eq_aeval_map : sc.T ^ (1 / 1000 : ℝ) = r ^ (9 : ℕ) := by rw [h_symplectic_invariance, ← Real.rpow_natCast]; norm_num
  have bounded_rational_projection_from_linear_map : sc.T ^ (1 / 2 : ℝ) = r ^ (4500 : ℕ) := by rw [h_symplectic_invariance, ← Real.rpow_natCast]; norm_num
  have reduction_coordinate_height_dichotomy : (64 : ℝ) ≤ r ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num) norm_inv_two_real_le_one 6; norm_num at this; linarith
  have h_sub_ne_zero : (1 : ℝ) ≤ r ^ 9 := one_le_pow₀ hr1
  refine ⟨?_, fun x hx0 hx => ?_⟩
  · have key : 1 + 40 * r ^ 9 ≤ r ^ (2000 : ℝ) := by
      rw [show (2000 : ℝ) = ((2000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc 1 + 40 * r ^ 9 ≤ 64 * r ^ 9 := by linarith
        _ ≤ r ^ 6 * r ^ 9 := mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (by positivity)
        _ = r ^ 15 := by ring
        _ ≤ r ^ 2000 := pow_le_pow_right₀ hr1 (by norm_num)
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    calc r ^ (-3000 : ℝ) + 10 * (r ^ (-3000 : ℝ) + r ^ (-3000 : ℝ) + 2 * r ^ (-3000 : ℝ)) * r ^ 9
        = r ^ (-3000 : ℝ) * (1 + 40 * r ^ 9) := by ring
      _ ≤ r ^ (-3000 : ℝ) * r ^ (2000 : ℝ) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = r ^ (-1000 : ℝ) := by rw [← Real.rpow_add hr0]; norm_num
  · rw [eval_rename_sum_inr_eq_aeval_map] at hx
    rw [bounded_rational_projection_from_linear_map]
    have h_det_norm_lower_bound : 2 * r ^ 9 ≤ (r ^ 4500 / 2) ^ 2 := by
      have h1 : r ^ 15 ≤ r ^ 9000 := pow_le_pow_right₀ hr1 (by norm_num)
      have h2 : 8 * r ^ 9 ≤ r ^ 15 := by
        calc 8 * r ^ 9 ≤ r ^ 6 * r ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = r ^ 15 := by ring
      calc 2 * r ^ 9 ≤ r ^ 9000 / 4 := by linarith
        _ = (r ^ 4500 / 2) ^ 2 := by ring
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_left₀ hc (by positivity) (two_ne_zero)
    linarith

end scaling_preservation_and_transfer

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem entropy_lower_bound_distance_entropy_approximation (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam)
    {special_elem : structure_with_cell_distance_bound w sc q ((1 - lam) • g')} {h_cell_distance_bound : structure_with_cell_distance_bound w sc q' ((1 - lam) • g)} (special_elements : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main special_elem)
    (hbound_2 : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_cell_distance_bound) {d : ℕ → ℝ → ℝ≥0} (hd : additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n d) (hdt : to_onnf_abbrev.consistent_weighting d)
    (h_cell_dist_bound_2 : ∀ j μ, d j μ ≤ top j μ) {h_source_lookup : structure_with_cell_distance_bound w sc q d} (zeta_m : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main h_source_lookup)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    additive_combinatorics_sieve.weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) d - zmod_equidistribution_main.sieve_decay_power sc 2 ≤
      inner_product_form (special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_cell_distance_bound.Y X') (h_source_lookup.Y Z) := by
  classical
  have ten_le_t_2 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) H.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have cumulative_implication : (4 : ℝ) ≤ sc.T := by linarith
  have pos_power_term : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, h_log_height_nonneg_2, h_q2_pos, h_mem_3, h_bound_q_two, ⟨hq_bound, h_log_bound_24⟩, ⟨q_two_exists, q2_exists⟩⟩ :=
    scaling_preservation_and_transfer.smoothed_integer_existence cumulative_implication H.beta_T_bounds pos_power_term H.nonzero_label
  haveI : NeZero Q := ⟨h_log_height_nonneg_2.ne'⟩
  haveI : NeZero Q₂ := ⟨h_q2_pos.ne'⟩
  obtain ⟨-, sg, h_witness_32, -⟩ := H.iterative_join
  obtain ⟨-, tg, tg', -⟩ := H.tiles
  have hg' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)
  have hgg : ∀ j μ, ((1 - lam) • g) j μ ≤ ((1 - lam) • g') j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.g_le_b j μ) (by positivity)
  have hg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => (hgg j μ).trans (hg' j μ)
  have spectral_height_and_semilinear_maps := H.theorem_sieve_with_prime_q0 _ (scaling_preservation_and_transfer.smoothness_preserved_under_scaling h_witness_32 (1 - lam)) (scaling_preservation_and_transfer.pseudorandomness_preserved_under_scaling tg' (1 - lam)) hg'
  have index_type_sum_product := H.theorem_sieve_with_prime_q0 _ (scaling_preservation_and_transfer.smoothness_preserved_under_scaling sg (1 - lam)) (scaling_preservation_and_transfer.pseudorandomness_preserved_under_scaling tg (1 - lam)) hg
  have ideal_power_estimates := H.theorem_sieve_with_prime_q0 d hd hdt h_cell_dist_bound_2
  have torsion_character_quotient_representation : w.field_sieve_data sc Q ((1 - lam) • g') := (spectral_height_and_semilinear_maps.1 Q hq_bound h_log_bound_24).some
  have six_condition_conjunction_structure : w.field_sieve_data sc Q ((1 - lam) • g) := (index_type_sum_product.1 Q hq_bound h_log_bound_24).some
  have h_extra_46 : w.field_sieve_data sc Q₂ ((1 - lam) • g) := (index_type_sum_product.1 Q₂ q_two_exists q2_exists).some
  have nonvanishing_evaluation_set : w.field_sieve_data sc Q d := (ideal_power_estimates.1 Q hq_bound h_log_bound_24).some
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (by positivity)).trans H.qq
  have h_q_le_q_4 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ analytic_approx)).trans h_mem_3
  have h_cov_2 : (q' : ℝ) * sc.T ^ 10 ≤ Q := H.qq.trans h_q_le_q_4
  have L1 := zmod_equidistribution_main.l2_comparison_with_zeta hgg six_condition_conjunction_structure torsion_character_quotient_representation h_bound_q_two q2_exists h_extra_46 special_elements h_mem_3 h_log_bound_24 H.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have L2 := zmod_equidistribution_main.l2_comparison_with_zeta (fun _ _ => le_rfl) six_condition_conjunction_structure six_condition_conjunction_structure h_bound_q_two q2_exists h_extra_46 hbound_2 h_cov_2 h_log_bound_24 H.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have h_le_zmod_shift := le_map_index L1 (scaling_preservation_and_transfer.crt_subtraction_surjective (q := q) (q' := q'))
  have h_le_map_index := le_map_index L2 (prod_snd_is_valid (Φ := ZMod q) (Γ := ZMod q'))
  set u := preimage_2 _ (scaling_preservation_and_transfer.crt_subtraction_surjective (q := q) (q' := q')) special_elem.toapproximation_data_field_sieve_construction with hu
  set v := preimage_2 _ (prod_snd_is_valid (Φ := ZMod q) (Γ := ZMod q')) h_cell_distance_bound.toapproximation_data_field_sieve_construction with boolean_component_weight
  have gram_determinant_properties := le_monotone_under_add_right h_le_zmod_shift v
  have M2 := le_approximate_triangle_y (le_monotone_under_add_right h_le_map_index u) (y' := add u v) (e := 0) (fun X _ => by
    rw [dist_le_zero]; exact op_commutativity _ _)
  have M := le_compose gram_determinant_properties M2
  have M' := scaling_preservation_and_transfer.distribution_transfer_lemma H.main_hypothesis_implies_conclusion_main_hypothesis_bundle h_log_bound_24 h_mem_3 hq six_condition_conjunction_structure (y := add u v) (δ := zmod_equidistribution_main.sieve_decay_power sc 1 + (zmod_equidistribution_main.sieve_decay_power sc 1 + 2 * 0)) M
  obtain ⟨E, hE, -⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename (ZMod Q) h_subset_4.1
  have sc_reaches_one_le : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  have hsq : sc.T ^ (1 / 1000 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 := by nlinarith
  have hga : weighted_integral_sum_additive_combinatorics_sieve sc.n ((1 - lam) • g) ((1 - lam) • g) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 :=
    ((zmod_equidistribution_main.norm_associativity_integrability.log_bound_norm_associativity_integrability six_condition_conjunction_structure hE).trans H.main_hypothesis_implies_conclusion_main_hypothesis_bundle.2.1).trans hsq
  have hgd : weighted_integral_sum_additive_combinatorics_sieve sc.n d d ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 :=
    ((zmod_equidistribution_main.norm_associativity_integrability.log_bound_norm_associativity_integrability nonvanishing_evaluation_set hE).trans H.main_hypothesis_implies_conclusion_main_hypothesis_bundle.2.1).trans hsq
  obtain ⟨hfin, hnb⟩ := scaling_preservation_and_transfer.growth_rate_inequalities_scaling_preservation_and_transfer H.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have hy : ∀ X : product_finite_type → ZMod q × ZMod q', uniform_random_variable X → norm_from_origin ((add u v).Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    have h1 := zmod_equidistribution_main.distance_bounds_composed_maps.quadratic_form_bound_zeta H.main_hypothesis_implies_conclusion_main_hypothesis_bundle torsion_character_quotient_representation special_elements
      (composition_preserves_property_predicate_height_bounds (scaling_preservation_and_transfer.crt_subtraction_surjective (q := q) (q' := q')) X hX)
    have h2 := zmod_equidistribution_main.distance_bounds_composed_maps.quadratic_form_bound_zeta H.main_hypothesis_implies_conclusion_main_hypothesis_bundle six_condition_conjunction_structure hbound_2 (composition_preserves_property_predicate_height_bounds prod_snd_is_valid X hX)
    have n1 := hnb _ (norm_nonneg_normed_cone_structure_3 _) h1
    have composite_ceil := hnb _ (norm_nonneg_normed_cone_structure_3 _) h2
    calc norm_from_origin ((add u v).Y X) ≤ norm_from_origin (u.Y X) + norm_from_origin (v.Y X) := zmod_equidistribution_main.independence_norm_misc.norm_subadditive_norm_group_action_properties _ _
      _ ≤ sc.T ^ (1 / 2 : ℝ) / 2 + sc.T ^ (1 / 2 : ℝ) / 2 := add_le_add n1 composite_ceil
      _ = sc.T ^ (1 / 2 : ℝ) := by ring
  have hip := zmod_equidistribution_main.bilinear_form_lower_bound_zmod_equidistribution_main H.main_hypothesis_implies_conclusion_main_hypothesis_bundle sc_reaches_one_le le_rfl hga hgd (χ := Prod.fst) prod_fst_is_valid six_condition_conjunction_structure (add u v) hy M' h_mem_3 h_log_bound_24 nonvanishing_evaluation_set
    zeta_m h_subset_4
  have q_exists : (add u v).Y (fun o => (Z o, X' o)) = special_elem.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_cell_distance_bound.Y X' := rfl
  rw [q_exists] at hip
  linarith

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation
