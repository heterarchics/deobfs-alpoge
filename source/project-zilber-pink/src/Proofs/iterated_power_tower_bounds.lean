import Mathlib
import Proofs.transcendence_approximation
import Proofs.iterated_exponential_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main

namespace iterated_power_tower_bounds_2

open bounded_height_finiteness

theorem lift {y k k' a : ℕ} (ha : a ≤ iterated_power_tower_bounded_height_finiteness k y) (h : k ≤ k') : a ≤ iterated_power_tower_bounded_height_finiteness k' y :=
  ha.trans (iterated_op_monotone h y)

theorem matrix_mul_span_mem {y k a b : ℕ} (hy : growth_param_conditions y) (ha : a ≤ iterated_power_tower_bounded_height_finiteness k y) (hb : b ≤ iterated_power_tower_bounded_height_finiteness k y) : a * b ≤ iterated_power_tower_bounded_height_finiteness (k + 1) y :=
  up hy (c := 2) (by norm_num) (by rw [sq]; exact Nat.mul_le_mul ha hb)

theorem l_function_monotone_under_subsets {y k a b : ℕ} (hy : growth_param_conditions y) (ha : a ≤ iterated_power_tower_bounded_height_finiteness k y) (hb : b ≤ iterated_power_tower_bounded_height_finiteness k y) : a + b ≤ iterated_power_tower_bounded_height_finiteness (k + 1) y := by
  have ht : 65536 ≤ iterated_power_tower_bounded_height_finiteness k y := hy.iterated_power_tower_bounded_height_finiteness k
  refine up hy (c := 2) (by norm_num) ?_
  nlinarith

theorem two_pow_q_leq_C {y k a b : ℕ} (hy : growth_param_conditions y) (ha : a ≤ iterated_power_tower_bounded_height_finiteness k y) (hb : b ≤ iterated_power_tower_bounded_height_finiteness k y) : a ^ b ≤ iterated_power_tower_bounded_height_finiteness (k + 2) y :=
  up_pow_commutes hy (c := 1) (by norm_num) (ha.trans (iterated_op_monotone_succ k y)) (by rw [pow_one]; exact hb)

theorem small {y c : ℕ} (hy : growth_param_conditions y) (hc : c ≤ 65536) (k : ℕ) : c ≤ iterated_power_tower_bounded_height_finiteness k y :=
  le_trans (le_trans hc hy) (iterate_extensive k y)

theorem tau_coefficient_quadratic_bound {y B : ℕ} (hy : growth_param_conditions y) (hB : B ≤ y) : entropy_bound_function B ≤ iterated_power_tower_bounded_height_finiteness 2 y := by
  have h1 : 10 ^ 58 ≤ iterated_power_tower_bounded_height_finiteness 1 y := by
    rw [tower_succ_recurrence, map_zero_witt_vector_filtration_construction]
    calc (10 : ℕ) ^ 58 ≤ 2 ^ 200 := by norm_num
      _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hy)
  have h2 : B + 4 ≤ iterated_power_tower_bounded_height_finiteness 1 y := l_function_monotone_under_subsets hy hB (small hy (by norm_num) 0)
  unfold entropy_bound_function
  exact matrix_mul_span_mem hy h1 h2

theorem monotone_iterated_power_tower_bounds_3_2 (n h : ℕ) : Monotone (nonunit_iff_valuation_lt_one n h) := fun a b hab => by
  unfold nonunit_iff_valuation_lt_one; exact mono_right_2 _ (by omega)

theorem norm_le_l1_bound (n h : ℕ) (x : ℕ) : x ≤ nonunit_iff_valuation_lt_one n h x := by
  unfold nonunit_iff_valuation_lt_one; exact le_trans (by omega) (iterate_extensive _ _)

theorem monotone_iterated_power_tower_bounds_3_3 {ν : ℕ → ℕ} (hν : Monotone ν) (A B D n : ℕ) : Monotone (compose_choice ν A B D n) := fun a b hab => by
  unfold compose_choice
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))) _

theorem le_iterated_power_tower_bounds_3 {n A B D y : ℕ} (hy : growth_param_conditions y) (hn : n + 10 ≤ y) (hA : A ≤ y) (hB : B ≤ y) (hD : D ≤ y) :
    compose_choice (nonunit_iff_valuation_lt_one n (4 * entropy_bound_function B)) A B D n y ≤ iterated_power_tower_bounded_height_finiteness (4 * n + 33) y := by
  have h0 : ∀ c, c ≤ 65536 → ∀ k, c ≤ iterated_power_tower_bounded_height_finiteness k y := fun c hc k => small hy hc k
  have hy0 : ∀ k, y ≤ iterated_power_tower_bounded_height_finiteness k y := fun k => iterate_extensive k y
  have hk := tau_coefficient_quadratic_bound hy hB
  have h1 : ex n ≤ iterated_power_tower_bounded_height_finiteness 3 y := by unfold ex; exact mono_right_2 3 (by omega)
  have h2 : n + 1 ≤ iterated_power_tower_bounded_height_finiteness 3 y := le_trans (by omega) (hy0 3)
  have hE : ex n ^ (n + 1) ≤ iterated_power_tower_bounded_height_finiteness 5 y := two_pow_q_leq_C hy h1 h2
  have hz : y ^ ex n ^ (n + 1) ≤ iterated_power_tower_bounded_height_finiteness 7 y := two_pow_q_leq_C hy (hy0 5) hE
  have imaginary_part_inequality : 8 * y ^ ex n ^ (n + 1) ≤ iterated_power_tower_bounded_height_finiteness 8 y := matrix_mul_span_mem hy (h0 8 (by norm_num) 7) hz
  have main_implication_one_holds_number_theoretic_transfer : 4 * entropy_bound_function B ≤ iterated_power_tower_bounded_height_finiteness 8 y := lift (matrix_mul_span_mem hy (h0 4 (by norm_num) 2) hk) (by norm_num)
  have analytic_equiv_property_implication : 6 * n ≤ iterated_power_tower_bounded_height_finiteness 9 y := lift (matrix_mul_span_mem hy (h0 6 (by norm_num) 0) (by rw [map_zero_witt_vector_filtration_construction]; omega)) (by norm_num)
  have pair_fst_arg : 8 * y ^ ex n ^ (n + 1) + 4 * entropy_bound_function B + 6 * n + 16 ≤ iterated_power_tower_bounded_height_finiteness 11 y :=
    l_function_monotone_under_subsets hy (l_function_monotone_under_subsets hy (l_function_monotone_under_subsets hy imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer) analytic_equiv_property_implication) (h0 16 (by norm_num) 10)
  have norm_sq_eq_4 : nonunit_iff_valuation_lt_one n (4 * entropy_bound_function B) (y ^ ex n ^ (n + 1)) ≤ iterated_power_tower_bounded_height_finiteness (4 * n + 30) y := by
    unfold nonunit_iff_valuation_lt_one
    calc iterated_power_tower_bounded_height_finiteness (4 * n + 19) (8 * y ^ ex n ^ (n + 1) + 4 * entropy_bound_function B + 6 * n + 16)
        ≤ iterated_power_tower_bounded_height_finiteness (4 * n + 19) (iterated_power_tower_bounded_height_finiteness 11 y) := mono_right_2 _ pair_fst_arg
      _ = iterated_power_tower_bounded_height_finiteness (4 * n + 30) y := by rw [polynomial_ring_hom_composition]
  have hAD : 4 * A * D ≤ iterated_power_tower_bounded_height_finiteness (4 * n + 30) y :=
    lift (matrix_mul_span_mem hy (matrix_mul_span_mem hy (h0 4 (by norm_num) 0) hA) (le_trans hD (hy0 1))) (by omega)
  have hV : 4 * A * D * nonunit_iff_valuation_lt_one n (4 * entropy_bound_function B) (y ^ ex n ^ (n + 1)) ≤ iterated_power_tower_bounded_height_finiteness (4 * n + 31) y := matrix_mul_span_mem hy hAD norm_sq_eq_4
  have h2p : 2 ^ (n + 10) ≤ iterated_power_tower_bounded_height_finiteness 2 y := by
    refine le_trans ?_ (iterated_op_monotone_succ 1 y)
    rw [tower_succ_recurrence, map_zero_witt_vector_filtration_construction]; exact Nat.pow_le_pow_right (by norm_num) hn
  have hex : entropy_bound_function B * 2 ^ (n + 10) ≤ iterated_power_tower_bounded_height_finiteness (4 * n + 31) y := lift (matrix_mul_span_mem hy hk h2p) (by omega)
  have := two_pow_q_leq_C hy hV hex
  unfold compose_choice
  simpa [show 4 * n + 31 + 2 = 4 * n + 33 by omega] using this

theorem iterate_le_iterated_power_tower_bounds_3 {f : ℕ → ℕ} (hf : Monotone f) {M c : ℕ} (hM : ∀ y, M ≤ y → f y ≤ iterated_power_tower_bounded_height_finiteness c y) :
    ∀ j, f^[j] M ≤ iterated_power_tower_bounded_height_finiteness (j * c) M
  | 0 => by rw [Function.iterate_zero_apply, Nat.zero_mul, map_zero_witt_vector_filtration_construction]
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    calc f (f^[j] M) ≤ f (iterated_power_tower_bounded_height_finiteness (j * c) M) := hf (iterate_le_iterated_power_tower_bounds_3 hf hM j)
      _ ≤ iterated_power_tower_bounded_height_finiteness c (iterated_power_tower_bounded_height_finiteness (j * c) M) := hM _ (iterate_extensive _ _)
      _ = iterated_power_tower_bounded_height_finiteness ((j + 1) * c) M := by rw [polynomial_ring_hom_composition]; congr 1; ring

theorem monotone_delta_iterated_power_tower_bounds_3 {n : ℕ} {K : Set ℂ} {δ δ' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : bounded_degree_cut K δ p)
    (hδ : δ ≤ δ') : bounded_degree_cut K δ' p := by
  unfold bounded_degree_cut at h ⊢
  have hp : p.radical = p := by
    conv_lhs => rw [h]
    rw [Ideal.radical_idem]; exact h.symm
  apply le_antisymm
  · calc p = _ := h
      _ ≤ (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K}).radical :=
        Ideal.radical_mono (Ideal.span_mono fun F (hF : F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) =>
          (⟨hF.1, hF.2.1.trans hδ, hF.2.2⟩ : F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K))
  · calc (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K}).radical ≤ p.radical :=
        Ideal.radical_mono (Ideal.span_le.2 fun F (hF : F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K) => hF.1)
      _ = p := hp

theorem monotone_omega {n : ℕ} {K : Set ℂ} {ω ω' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : bounded_separated_set_def K ω p)
    (hω : ω ≤ ω') : bounded_separated_set_def K ω' p := by
  unfold bounded_separated_set_def at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2.trans hω, fun q hq => ?_⟩
  obtain ⟨a, b, c⟩ := h3 q hq
  refine ⟨fun S hS => ?_, fun i x hx boolean_component_weight => ?_, fun i k N h1 h2 => (c i k N h1 h2).trans hω⟩
  · unfold sparse_generator_exists at a
    obtain ⟨G, hG, h0, hd, boolean_component_weight, hc⟩ := a S hS
    exact ⟨G, hG, h0, hd.trans hω, boolean_component_weight, hc⟩
  · have hb := b i x hx boolean_component_weight
    unfold bounded_quadratic_algebraic_number at hb ⊢
    obtain ⟨τ, a', b', c', e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := hb
    exact ⟨τ, a', b', c', e1, e2, g_inverse_lipschitz, eventually_property_c_at_top.trans (by exact_mod_cast hω)⟩

end iterated_power_tower_bounds_2

open bounded_height_finiteness iterated_power_tower_bounds_2

theorem main_implication_transcendence_approximation_main : matrix_transform_vanishing → iterated_bound_implies_property → main_statement_field := by
  intro h_submodule_pow_le h_alg_independent_2 A B hA habc n δ D r t K₀ p ht hfd hfr h_k_g_snd
  have hFG : graded_finite_generation D (K₀.restrictScalars ℚ) := ⟨r, t, K₀, ht, hfd, hfr, rfl⟩
  have hk : 1 ≤ entropy_bound_function B := Nat.succ_le_of_lt (by unfold entropy_bound_function; positivity)
  have hyp : lie_submodule_congruence_data A B (nonunit_iff_valuation_lt_one n (4 * entropy_bound_function B)) n :=
    ⟨hA, habc, monotone_iterated_power_tower_bounds_3_2 n _, norm_le_l1_bound n _, h_submodule_pow_le n _ (by omega)⟩
  have h_eval_inf : bounded_degree_cut ((K₀.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ)
      (n + δ + A + B + D + 65536) p := monotone_delta_iterated_power_tower_bounds_3 h_k_g_snd (by omega)
  have hf := h_alg_independent_2 A B (nonunit_iff_valuation_lt_one n (4 * entropy_bound_function B)) n (n + δ + A + B + D + 65536) D (K₀.restrictScalars ℚ) p hyp hFG
    (by omega) (by omega) h_eval_inf
  refine monotone_omega hf ?_
  have pow_k_eq_16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  unfold saturation_set
  rw [pow_k_eq_16]
  calc (compose_choice (nonunit_iff_valuation_lt_one n (4 * entropy_bound_function B)) A B D n)^[n + 2] (n + δ + A + B + D + 65536)
      ≤ iterated_power_tower_bounded_height_finiteness ((n + 2) * (4 * n + 33)) (n + δ + A + B + D + 65536) :=
        iterate_le_iterated_power_tower_bounds_3 (monotone_iterated_power_tower_bounds_3_3 (monotone_iterated_power_tower_bounds_3_2 n _) A B D n)
          (fun y hy => le_iterated_power_tower_bounds_3 (show growth_param_conditions y from le_trans (by omega) hy) (by omega) (by omega) (by omega)
            (by omega)) (n + 2)
    _ ≤ iterated_power_tower_bounded_height_finiteness ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 65536) := iterated_op_monotone (by nlinarith) _

end transcendence_approximation_main
