module

public import Proofs.sc_parameter_definitions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
open normed_smul_metric_space

theorem le_eta {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) : kernel_weight η ≤ η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ pos]
  nlinarith

theorem eventually_and_lam_bound : ∀ᶠ s : Sc in good_filter, kernel_weight s.inv_sq ≤ 1 / 100 ∧ (epsilon_bound_v2 s.inv_sq s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [eventually_c_le_t 10, eventually_c_le_lam 0] with s ht hl
  have h₀ : 0 ≤ s.inv_sq := sq_nonneg _
  have h₁ : s.inv_sq ≤ 1 / 100 :=
    calc s.inv_sq ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(le_eta h₀ (by linarith)).trans h₁, ?_⟩
  rw [epsilon_bound_v2, Real.coe_toNNReal _ (by unfold hi_embedding; positivity), hi_embedding]
  nlinarith

theorem J_sq_le_prime {C₀ : ℕ} (h₀ : 10 ≤ C₀) {J : ℝ} (left_kernel_of_one_minus_eps : 1 ≤ J) (p : divisibility_constraints_full C₀ J) : J ^ 2 ≤ (p.1 : ℕ) :=
  (pow_le_pow_right₀ left_kernel_of_one_minus_eps (by omega)).trans p.2.1

open Classical in
theorem fiber_card_bound_mod_p_equidistribution_approximation_2 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (m : ℕ) (c : K) :
    (Finset.univ.filter fun i : Fin (m + 1) => fin_succ_cast_to_field K i = c).card ≤ (m + 1) / p + 1 := by
  rw [← Finset.card_range ((m + 1) / p + 1)]
  refine Finset.card_le_card_of_injOn (fun i => ((i : ℕ) + 1) / p) (fun i _ => ?_) fun i hi j hj e => ?_
  · exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right i.2)))
  · have mod : (i : ℕ) + 1 ≡ j + 1 [MOD p] :=
      (CharP.natCast_eq_natCast K p).1 ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
    have : (i : ℕ) + 1 = j + 1 := by
      rw [← Nat.div_add_mod (i + 1) p, ← Nat.div_add_mod (j + 1) p, mod, show (i + 1) / p = (j + 1) / p from e]
    exact Fin.ext (by omega)

theorem eventually_is_unit {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ p : divisibility_constraints_full C₀ s.J,
    ultraproduct_transfer_framework (fin_succ_cast_to_field (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.sc_J_pow_floor C₀)) s.J⁻¹ := by
  filter_upwards [eventually_c_le_J 2] with s left_kernel_of_one_minus_eps p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (J_sq_le_prime h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.sc_J_pow_floor C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.sc_J_pow_floor C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.sc_J_pow_floor C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.sc_J_pow_floor C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.sc_J_pow_floor C₀ + 1 : ℕ) / (2 * s.J) + (s.sc_J_pow_floor C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast fiber_card_bound_mod_p_equidistribution_approximation_2 _ _ _ c) card

theorem eventually_log_bound_by_cubed_quantity (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ k' ≤ k,
    100 * Real.log (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k') ≤ s.t ^ 3 := by
  filter_upwards [triple_bound_on_w_and_v n (C₀ := C₀) (by omega), eventually_c_le_t (100 * (k * ((n + 4) * C₀ + 21) + 2)), eventually_c_le_t 1, eventually_c_le_J 1]
    with s ⟨_, hD, _⟩ ht h1 left_kernel_of_one_minus_eps k' hk
  have base : (1 : ℝ) ≤ s.lift_to_extended_index n C₀ := (one_le_pow₀ left_kernel_of_one_minus_eps).trans (Nat.le_ceil _)
  have house_pow_le_pow_house : (1 : ℝ) ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ k := one_le_pow₀ base
  have log_three_n_bounds : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * s.t :=
    calc Real.log (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k') ≤ Real.log (3 * (s.lift_to_extended_index n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.weight_function_sieve_bilinear_intersection_axioms]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.restricted_involution_structure n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.restricted_involution_structure]
      _ ≤ 2 * s.t + k * (((n + 4) * C₀ + 21) * s.t) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * s.t := by linarith
    _ ≤ s.t * s.t := by gcongr
    _ ≤ s.t ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)

theorem eventually_log_power_bound (n C₀ : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ p : divisibility_constraints_full C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [lam_dominates_poly_in_t (n * (C₀ + 1)) 1, eventually_t_le_lam_le_J] with s hl ⟨ht, _, left_kernel_of_one_minus_eps⟩ p
  have h_compat_3 : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * s.t) := by gcongr
    _ ≤ s.J := by linarith

theorem eventually_ratio_bound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ k,
    ((s.sc_J_pow_floor C₀ + 1 : ℕ) * (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k : ℝ)) / s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [triple_bound_on_w_and_v n (C₀ := C₀) (by omega), eventually_c_le_J 1] with s ⟨_, _, hb⟩ left_kernel_of_one_minus_eps k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ left_kernel_of_one_minus_eps
  have base : (1 : ℝ) ≤ s.lift_to_extended_index n C₀ := (one_le_pow₀ left_kernel_of_one_minus_eps).trans (Nat.le_ceil _)
  have house_pow_le_pow_house : (1 : ℝ) ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.sc_J_pow_floor C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.sc_J_pow_floor C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have sigma_tendsto_at_top : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.lift_to_extended_index n C₀ :=
    calc _ ≤ (2 * s.J ^ C₀) ^ 3 * s.J ^ 4 := by gcongr; nlinarith [one_le_pow₀ (n := 3) one]
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by gcongr <;> linarith
      _ ≤ _ := hb
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) (by positivity), one_mul]
  simp only [Sc.weight_function_sieve_bilinear_intersection_axioms, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at nodes ⊢
  calc _ ≤ 2 * (s.J ^ C₀) ^ 3 * (3 * (s.lift_to_extended_index n C₀ : ℝ) ^ k) * s.J ^ 4 := by gcongr; linarith
    _ = (s.lift_to_extended_index n C₀ : ℝ) ^ k * (6 * (s.J ^ C₀) ^ 3 * s.J ^ 4) := by ring
    _ ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ k * s.lift_to_extended_index n C₀ := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith

theorem eventually_coefficient_bounds : ∀ᶠ s : Sc in good_filter, (s.coefficient_true_branch 16 : ℝ) = s.sc_inv_lam_pow_c 16 ∧ s.sc_inv_lam_pow_c 16 * s.lam ^ 4 ≤ 1 ∧ s.sc_inv_lam_pow_c 16 ≤ 1 ∧ s.sc_inv_lam_pow_c 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.sc_inv_lam_pow_c 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.sc_inv_lam_pow_c 16 ≤ 1 / 2 := by
  filter_upwards [eventually_c_le_lam 1, J_dominates_poly_in_lam 80 60, c_lam_pow_b_w_succ_le_w 324 4 11, c_lam_pow_b_w_succ_le_w 2 0 16] with s hl left_kernel_of_one_minus_eps h₁ h₂
  have pos : 0 < s.lam := by linarith
  have h_kernel_pos : 0 < s.J := lt_of_lt_of_le (by positivity) left_kernel_of_one_minus_eps
  have h_pos_inv_lam_pow : ∀ c, 0 < s.sc_inv_lam_pow_c c := fun c => by unfold Sc.sc_inv_lam_pow_c; positivity
  have ti₁ : ∀ c, s.sc_inv_lam_pow_c c ≤ 1 := fun c => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have small : s.sc_inv_lam_pow_c 16 * s.lam ^ 4 ≤ 1 / 324 := by linarith [ti₁ 11]
  refine ⟨Real.coe_toNNReal _ (h_pos_inv_lam_pow 16).le, by linarith, ti₁ 16, by linarith [ti₁ 16], fun r hr => ⟨?_, ?_⟩⟩
  · have steps : (r : ℝ) ≤ s.lam ^ 20 := by
      rw [Sc.sc_inv_lam_pow_c, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
      exact hr.trans_eq (by ring)
    calc _ ≤ 80 * (s.lam ^ 20) ^ 3 * (80 * s.lam ^ 60)⁻¹ := by gcongr
      _ = 1 := by field_simp
  · refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hr (h_pos_inv_lam_pow 16).le]

theorem eventually_lower_bound_on_scaled_quantity (a : ℕ) : ∀ᶠ s : Sc in good_filter, 3 + 20 * √(2 * s.t ^ 2 * s.lam + 1) ≤ s.scaled_lambda a * s.lam := by
  filter_upwards [lam_dominates_poly_in_t (43 ^ 2) (2 * (a + 1)), eventually_t_le_lam_le_J] with s h ⟨ht, hl, _⟩
  have root : 43 * s.t ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ s.t * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : (s.t * √s.lam) ^ 2 = s.t ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * s.t ^ 2 * s.lam + 1) ≤ 2 * (s.t * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [Sc.scaled_lambda, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ s.t ^ a * (43 * (s.t * √s.lam)) := by gcongr; linarith
    _ = 43 * s.t ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)

end entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
