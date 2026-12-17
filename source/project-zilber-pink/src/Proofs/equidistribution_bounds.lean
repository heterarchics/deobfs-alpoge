module
public import Proofs.probabilistic_independence_bounds_9

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (product_dimension_structure ultraproduct_transfer_framework good_filter triple_bound_on_w_and_v lam_pow_a_le_j_eventually eventually_c_le_J)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (aeval_bind1_substitution_eq eventually_c_le_lam eventually_t_le_lam_le_J eventually_c_le_t)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc (sc_log_nat_ceil_bound lift_to_extended_index scaled_lambda t sc_inv_lam_pow_c)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

theorem le_good_regime_parameter_bounds {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) : log_ratio_expr η ≤ η := by
  have hd : 0 < 1 - η / 4 := by linarith
  have hq : 0 < (1 + η / 2) / (1 - η / 4) := div_pos (by linarith) hd
  refine (Real.log_le_sub_one_of_pos hq).trans ?_
  rw [div_sub_one hd.ne', div_le_iff₀ hd]
  nlinarith

theorem eventually_sqrt_two_pow_j_inv_le_inv_hundred_and_epsilon_bound :
    ∀ᶠ s : Sc in good_filter, log_ratio_expr s.inv_sq ≤ 1 / 100 ∧ (epsilon_bound_v2 s.inv_sq s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [eventually_c_le_t 100, eventually_t_le_lam_le_J] with s ht hp
  have hu : s.t⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h1 : s.inv_sq ≤ 1 / 100 := by
    change s.t⁻¹ ^ 2 ≤ _; nlinarith [inv_nonneg.2 (by linarith : 0 ≤ s.t)]
  refine ⟨(le_good_regime_parameter_bounds (by change 0 ≤ s.t⁻¹ ^ 2; positivity) (by linarith)).trans h1, ?_⟩
  rw [epsilon_bound_v2, Real.coe_toNNReal', hi_expand]
  exact max_le (by nlinarith [hp.1, hp.2.1]) (by linarith [hp.1, hp.2.1])

theorem J_sq_le_p {C₀ : ℕ} (h₀ : 10 ≤ C₀) {J : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) (p : product_dimension_structure C₀ J) :
    J ^ 2 ≤ (p.1 : ℕ) :=
  (pow_le_pow_right₀ left_kernel_of_one_minus_eps (by omega)).trans p.2.1

open Classical in
theorem fiber_card_bound_mod_p_equidistribution_approximation_3 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (m : ℕ) (c : K) :
    (Finset.univ.filter fun i : Fin (m + 1) => fin_succ_cast_to_field K i = c).card ≤ (m + 1) / p + 1 := by
  rw [← Finset.card_range ((m + 1) / p + 1)]
  refine Finset.card_le_card_of_injOn (fun i => ((i : ℕ) + 1) / p)
    (fun i _ => Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))) ?_
  intro i hi j hj (hq : ((i : ℕ) + 1) / p = ((j : ℕ) + 1) / p)
  have hm : ((i : ℕ) + 1) % p = ((j : ℕ) + 1) % p := (CharP.natCast_eq_natCast K p).1
    ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  have e1 := Nat.div_add_mod ((i : ℕ) + 1) p
  have e2 := Nat.div_add_mod ((j : ℕ) + 1) p
  rw [hq, hm] at e1
  exact Fin.ext (by omega)

theorem eventually_at_J_inv {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ p : product_dimension_structure C₀ s.J,
    ultraproduct_transfer_framework (fin_succ_cast_to_field (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.sc_J_pow_floor C₀)) s.J⁻¹ := by
  filter_upwards [eventually_c_le_J 2] with s left_kernel_of_one_minus_eps p c
  have : Fact (p.1 : ℕ).Prime := ⟨p.1.2⟩
  have hc := fiber_card_bound_mod_p_equidistribution_approximation_3 (AlgebraicClosure (ZMod (p.1 : ℕ))) (p.1 : ℕ) (s.sc_J_pow_floor C₀) c
  set N := s.sc_J_pow_floor C₀ + 1
  have hN : s.J ^ 2 ≤ (N : ℝ) := by
    simp only [N, Sc.sc_J_pow_floor]; push_cast; linarith [Nat.lt_floor_add_one (s.J ^ (3 * C₀)),
      pow_le_pow_right₀ (by linarith : 1 ≤ s.J) (by omega : 2 ≤ 3 * C₀)]
  have hP : 2 * s.J ≤ ((p.1 : ℕ) : ℝ) := by nlinarith [J_sq_le_p h₀ (by linarith) p]
  have h1 : 1 ≤ (N : ℝ) / (2 * s.J) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  refine (Nat.cast_le.2 hc).trans ?_
  calc ((N / (p.1 : ℕ) + 1 : ℕ) : ℝ) ≤ N / (2 * s.J) + N / (2 * s.J) := by
        push_cast; linarith [(Nat.cast_div_le : ((N / (p.1 : ℕ) : ℕ) : ℝ) ≤ _),
          div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ N) (by positivity) hP]
    _ = s.J⁻¹ * Fintype.card (Fin (s.sc_J_pow_floor C₀ + 1)) := by
        rw [Fintype.card_fin]; field_simp; ring

theorem eventually_log_bound_by_t_cubed (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ) :
    ∀ᶠ s : Sc in good_filter, ∀ k' ≤ k, 100 * Real.log (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k') ≤ s.t ^ 3 := by
  filter_upwards [triple_bound_on_w_and_v n (by omega : 1 ≤ C₀), eventually_c_le_J 3, eventually_t_le_lam_le_J,
    eventually_c_le_t (100 * (k + 1) * ((n + 4) * C₀ + 21))] with s hD left_kernel_of_one_minus_eps hp ht k' hk
  have hb : 3 ≤ s.lift_to_extended_index n C₀ := by
    have := Nat.le_ceil (s.J ^ ((n + 4) * C₀ + 20))
    have := le_self_pow₀ (show 1 ≤ s.J by linarith) (show (n + 4) * C₀ + 20 ≠ 0 by omega)
    exact_mod_cast (show (3 : ℝ) ≤ s.lift_to_extended_index n C₀ by rw [Sc.lift_to_extended_index]; linarith)
  have hle : s.weight_function_sieve_bilinear_intersection_axioms n C₀ k' ≤ s.lift_to_extended_index n C₀ ^ (k + 1) := by
    have := Nat.pow_le_pow_right (by omega : 0 < s.lift_to_extended_index n C₀) hk
    have := Nat.one_le_pow k' _ (by omega : 0 < s.lift_to_extended_index n C₀)
    rw [Sc.weight_function_sieve_bilinear_intersection_axioms, pow_succ]; nlinarith
  have nonvanishing_log_representation : Real.log (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k') ≤ ((k + 1 : ℕ) : ℝ) * s.sc_log_nat_ceil_bound n C₀ := by
    rw [Sc.sc_log_nat_ceil_bound, ← Real.log_pow]
    exact Real.log_le_log (by have := s.sc_field_size_at_least_two n C₀ k'; positivity) (by exact_mod_cast hle)
  push_cast at nonvanishing_log_representation
  have h1 := mul_le_mul_of_nonneg_left hD.2.1 (show (0 : ℝ) ≤ k + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_right ht (show 0 ≤ s.t by linarith [hp.1])
  nlinarith [hp.1]

theorem eventually_log_pow_le_J (n C₀ : ℕ) :
    ∀ᶠ s : Sc in good_filter, ∀ p : product_dimension_structure C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [aeval_bind1_substitution_eq (n * (1 + C₀)) 1, eventually_t_le_lam_le_J] with s hl hp p
  have left_kernel_of_one_minus_eps : 0 < s.J := by linarith [hp.1, hp.2.1, hp.2.2]
  have ring_equiv_mul_div_identity : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + C₀ * s.t := by
    refine (Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.t]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  push_cast; rw [Real.log_pow]
  nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n), (C₀.cast_nonneg : (0 : ℝ) ≤ C₀), hp.2.2]

theorem eventually_ratio_le_J_inv_pow4 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ k,
    ((s.sc_J_pow_floor C₀ + 1 : ℕ) * (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k : ℝ)) / s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [eventually_c_le_J 6] with s left_kernel_of_one_minus_eps k
  have hY : s.J ^ (3 * C₀) * s.J ^ 4 * 6 ≤ (s.lift_to_extended_index n C₀ : ℝ) := by
    rw [Sc.lift_to_extended_index, ← pow_add]
    nlinarith [Nat.le_ceil (s.J ^ ((n + 4) * C₀ + 20)), pow_succ s.J (3 * C₀ + 4),
      pow_le_pow_right₀ (by linarith : 1 ≤ s.J) (by nlinarith : 3 * C₀ + 4 + 1 ≤ (n + 4) * C₀ + 20),
      (by positivity : 0 ≤ s.J ^ (3 * C₀ + 4))]
  have h_contradiction : (s.sc_J_pow_floor C₀ : ℝ) + 1 ≤ 2 * s.J ^ (3 * C₀) := by
    rw [Sc.sc_J_pow_floor]; linarith [Nat.floor_le (by positivity : 0 ≤ s.J ^ (3 * C₀)),
      (one_le_pow₀ (by linarith) : 1 ≤ s.J ^ (3 * C₀))]
  have hB1 : 1 ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ k :=
    one_le_pow₀ (by exact_mod_cast Nat.ceil_pos.2 (pow_pos (by linarith) _))
  rw [Sc.weight_function_sieve_bilinear_intersection_axioms, Sc.weight_function_sieve_bilinear_intersection_axioms, div_le_iff₀ (by positivity), inv_pow, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  push_cast; rw [pow_succ (s.lift_to_extended_index n C₀ : ℝ) k]
  nlinarith [mul_le_mul_of_nonneg_right h_contradiction
      (by positivity : 0 ≤ ((s.lift_to_extended_index n C₀ : ℝ) ^ k + 2) * s.J ^ 4),
    mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ k),
    (by positivity : 0 ≤ s.J ^ (3 * C₀) * s.J ^ 4)]

theorem eventually_coefficient_bounds_at_16_and_17 : ∀ᶠ s : Sc in good_filter, (s.coefficient_true_branch 16 : ℝ) = s.sc_inv_lam_pow_c 16 ∧ s.sc_inv_lam_pow_c 16 * s.lam ^ 4 ≤ 1 ∧
    s.sc_inv_lam_pow_c 16 ≤ 1 ∧ s.sc_inv_lam_pow_c 17 ≤ 1 / 2 ∧ ∀ r : ℕ, r * s.sc_inv_lam_pow_c 16 ≤ s.lam ^ 4 →
      80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.sc_inv_lam_pow_c 16 ≤ 1 / 2 := by
  filter_upwards [eventually_c_le_lam 2, lam_pow_a_le_j_eventually 80 60] with s hl left_kernel_of_one_minus_eps
  have hu0 : 0 < s.lam⁻¹ := inv_pos.2 (by linarith)
  have hu2 : s.lam⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have house_pow_le_pow_house : ∀ a b : ℕ, s.lam⁻¹ ^ (a + b) * s.lam ^ b = s.lam⁻¹ ^ a := fun a b => by
    rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by linarith), one_pow, mul_one]
  have h1 : ∀ a : ℕ, s.lam⁻¹ ^ a ≤ 1 := fun a => pow_le_one₀ hu0.le (by linarith)
  simp only [Sc.sc_inv_lam_pow_c, Sc.coefficient_true_branch]
  refine ⟨Real.coe_toNNReal _ (by positivity), (house_pow_le_pow_house 12 4).le.trans (h1 12), h1 16,
    (pow_le_of_le_one hu0.le (by linarith) (by norm_num)).trans hu2, fun r hr => ?_⟩
  have r_le_lambda_sq : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (show 0 ≤ s.lam ^ 16 by positivity)
    rwa [mul_assoc, (house_pow_le_pow_house 0 16 : s.lam⁻¹ ^ 16 * s.lam ^ 16 = _), pow_zero, mul_one,
      ← pow_add] at this
  constructor
  · rw [← div_eq_mul_inv, div_le_one
      ((mul_pos (by norm_num) (pow_pos (by linarith) 60)).trans_le left_kernel_of_one_minus_eps)]
    nlinarith [(by simpa [← pow_mul] using pow_le_pow_left₀ (by positivity) r_le_lambda_sq 3 :
      (r : ℝ) ^ 3 ≤ s.lam ^ 60)]
  · have hs : √(r : ℝ) ≤ s.lam ^ 10 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by linarith [show (s.lam ^ 10) ^ 2 = s.lam ^ 20 by ring]⟩
    calc 9 * √(r : ℝ) * s.lam⁻¹ ^ 16 ≤ 9 * s.lam ^ 10 * s.lam⁻¹ ^ 16 := by gcongr
      _ = 9 * s.lam⁻¹ ^ 6 := by rw [← house_pow_le_pow_house 6 10]; ring
      _ ≤ 1 / 2 := by linarith [pow_le_pow_left₀ hu0.le hu2 6]

theorem eventually_sqrt_lower_bound_equidistribution_approximation_4 (a : ℕ) :
    ∀ᶠ s : Sc in good_filter, 3 + 20 * √(2 * s.t ^ 2 * s.lam + 1) ≤ s.scaled_lambda a * s.lam := by
  filter_upwards [aeval_bind1_substitution_eq (43 ^ 2) (2 * a + 2), eventually_t_le_lam_le_J] with s hl hp
  have hq := Real.sq_sqrt (show 0 ≤ s.lam by linarith)
  have h_sqrt_ineq_2 : 43 * s.t ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le
    (by linarith [show (43 * s.t ^ (a + 1)) ^ 2 = 43 ^ 2 * s.t ^ (2 * a + 2) by ring])
  have hsq : √(2 * s.t ^ 2 * s.lam + 1) ≤ 2 * s.t * √s.lam :=
    Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith [hp.1]) (Real.sqrt_nonneg _),
      by rw [mul_pow, hq]; nlinarith [hp.1, hp.2.1]⟩
  have h := mul_le_mul_of_nonneg_right h_sqrt_ineq_2 (Real.sqrt_nonneg s.lam)
  have h1 : (1 : ℝ) ≤ s.t ^ (a + 1) := one_le_pow₀ (by linarith [hp.1])
  have mul_nonneg_bound : 0 ≤ (s.t - 2) * (√s.lam - 43) := mul_nonneg (by linarith [hp.1]) (by linarith)
  rw [pow_succ] at h
  rw [Sc.scaled_lambda, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos (by linarith [hp.1]) a)]
  calc (3 + 20 * √(2 * s.t ^ 2 * s.lam + 1)) * s.t ^ a ≤ (43 * s.t * √s.lam) * s.t ^ a :=
        mul_le_mul_of_nonneg_right (by nlinarith [hp.1]) (pow_pos (by linarith [hp.1]) a).le
    _ ≤ s.lam := by nlinarith

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
