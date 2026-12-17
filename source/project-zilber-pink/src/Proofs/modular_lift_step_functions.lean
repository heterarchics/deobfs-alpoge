module
public import Proofs.truncation_increment_bounds
public import Proofs.sieve_truncation_construction
public import Proofs.additive_sieve_approximation
public import Proofs.uniform_random_variable
public import Proofs.valuation_transfer_sieve

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace modular_data_structure
variable (L : modular_data_structure)

def option_sum_elim_to_nat (k : ℕ) : Option (Fin k ⊕ Fin (L.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

def truncation_index_map {g : Parameters} {Lp : ℕ} (t : flat_sequence g Lp) (k : ℕ) : Option (Fin k ⊕ Fin (L.n - k)) → ℕ → ℝ → ℝ≥0 :=
  fun α => (t.trunc (L.n - L.option_sum_elim_to_nat k α)).iterative_join

def field_v_shift (k : ℕ) (v : saturation_set → ℤ) : Option (Fin k ⊕ Fin (L.n - k)) → saturation_set → ℤ :=
  fun α => α.elim v fun β => L.conditional_generator k (L.option_sum_elim_to_nat k (some β))

def field_v_shift_with_c (c : ℤ) (k : ℕ) (v : saturation_set → ℤ) : Option (Fin k ⊕ Fin (L.n - k)) → saturation_set → ℤ :=
  fun α => α.elim v fun β => L.piecewise_lift_or_scaled c k (L.option_sum_elim_to_nat k (some β))


private theorem step_function_injection_unfold (k : ℕ) (hk : k < L.n) (v : saturation_set → ℤ) :
    L.field_v_shift k v = fun α => α.elim v fun β => inv_apply_2 (approximation_embedding_construction.low_poly L k β) := by
  funext α
  rcases α with _ | a | b
  · rfl
  · exact (approximation_embedding_construction.poly_inl_inr_degree_eq L k hk (.inl a)).symm
  · exact (approximation_embedding_construction.poly_inl_inr_degree_eq L k hk (.inr b)).symm

private theorem step_function_coefficient_unfold {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) (hk : k < L.n) (v : saturation_set → ℤ) :
    L.field_v_shift_with_c c k v = fun α => α.elim v fun β => inv_apply_2 (approximation_embedding_construction.high_poly L c k β) := by
  funext α
  rcases α with _ | a | b
  · rfl
  · exact (approximation_embedding_construction.sum_elim_eq L hc k hk (.inl a)).symm
  · exact (approximation_embedding_construction.sum_elim_eq L hc k hk (.inr b)).symm

theorem field_main_existence_recursive_approximation (hR : local_uniqueness_property) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (Lp : ℕ) (t : flat_sequence g Lp)
    (L : modular_data_structure) (G₀ e₀ ε₀ : ℝ), L.parameter_constraints_modular_lift_approximations c sc g t G₀ e₀ ε₀ → ∀ k < L.n,
    (∀ x x' : w.A.M.F, w.good_reduction_element sc (L.truncation_index_map t k) (L.field_v_shift k (inv_apply_2 (L.X k))) x →
      w.good_reduction_element sc (L.truncation_index_map t k) (L.field_v_shift k (L.tower_one_lower_bound k)) x' →
      dist ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • x')) ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.A.M.F, w.good_reduction_element sc (L.truncation_index_map t k) (L.field_v_shift_with_c c' k (inv_apply_2 (L.X k))) x →
      w.good_reduction_element sc (L.truncation_index_map t k) (L.field_v_shift_with_c c' k (L.small (L.scaled_R_element c') k)) x' →
      dist ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • x')) ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g Lp t L G₀ e₀ ε₀ hF k hk => ?_⟩
  have hq : ∀ e, NeZero ((L.q₀ : ℕ) ^ e) := approximation_embedding_construction.q0_pow_ne_zero L
  have hτ := sc.tau_positive
  have hT := sc.sc_T_lower_bound
  obtain ⟨ring_int_embedding, hj0⟩ : ∃ j : Fin (L.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨l, l_ne_one, linear_le_tower⟩ := t.trunc_increment_characterization (r := L.n - k) (by omega) (by rw [hF.n_eq]; omega)
  have e1 : L.n - L.option_sum_elim_to_nat k (some (.inr ring_int_embedding)) = L.n - k - 1 := by simp only [option_sum_elim_to_nat, hj0]; omega
  have hw1 : ∀ i, l ≤ i → i < l + Lp → (t.trunc (L.n - L.option_sum_elim_to_nat k none)).f i =
      (t.trunc (L.n - L.option_sum_elim_to_nat k (some (.inr ring_int_embedding)))).f i + 1 := by
    rw [e1]
    exact l_ne_one
  have exists_lift_with_decomposition : ∀ i, (i < l ∨ l + Lp ≤ i) → (t.trunc (L.n - L.option_sum_elim_to_nat k none)).f i =
      (t.trunc (L.n - L.option_sum_elim_to_nat k (some (.inr ring_int_embedding)))).f i := by
    rw [e1]
    exact linear_le_tower
  have hf : ∀ (α : Option (Fin k ⊕ Fin (L.n - k))) i, (t.trunc (L.n - L.option_sum_elim_to_nat k α)).f i ≤ sc.n :=
    fun α i => (t.trunc_upper_bound _ i).trans ((Nat.sub_le _ _).trans hF.discriminant_n_bound)
  have hcard : (Fintype.card (Option (Fin k ⊕ Fin (L.n - k))) : ℝ) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (L.n - k) + 1 = L.n + 1 by omega]
    push_cast
    linarith [hF.card_le]
  have diag_conjugator_low_eigenvalue : (Fintype.card ((approximation_embedding_construction.low_part_type L k)) : ℝ) ≤ Real.exp sc.T :=
    (Nat.cast_le.mpr (approximation_embedding_construction.cardinality_bound_approximation_embedding_construction L k)).trans (approximation_embedding_construction.q0_pow_e_le_exp_T L hF (by nlinarith))
  have h_pow_bound_14 : (Fintype.card ((approximation_embedding_construction.high_part_type L k)) : ℝ) ≤ Real.exp sc.T :=
    (Nat.cast_le.mpr (approximation_embedding_construction.card_fiber_bound L k)).trans (approximation_embedding_construction.q0_pow_e_le_exp_T L hF (by nlinarith))
  have hN : ((L.modulus_exponent_shifted k : ℕ) : ℝ) ≤ Real.exp sc.T := by
    have : 2 * L.b * (L.n - k - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
    exact (approximation_embedding_construction.q0_pow_two_sided_bound L hF (e := L.b + 2 * L.b * (L.n - k - 1) + L.b₀) (by have := L.sieve_width_bound; omega)
      (by omega)).2
  have eta_in_interval : 1 / (L.u : ℝ) ≤ sc.τ / 4 := by
    have h := hF.cubic_bound_inequality_2
    have hu : (0 : ℝ) < L.u := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
    have hn : (0 : ℝ) ≤ L.n := by positivity
    rw [div_le_iff₀ hu] at h ⊢
    nlinarith
  have norm_inv_two_rat_le_one : (2 : ℝ) ≤ (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.two_le
  have h_log_nonneg_29 : Real.log (1 + ((|(0 : ℤ)| : ℤ) : ℝ)) ≤ sc.T := by simp; linarith
  have h_log_height_nonneg_3 : ∀ Y : saturation_set → ℤ, probability_x (fun ω => inv_apply_2 (L.X k) ω ≠ inv_apply_2 (L.X k) ω + (0 : ℤ) * Y ω) ≤ sc.τ / 4 := by
    intro Y
    rw [independent_family_measure.probability_of_false_event fun ω h => h (by simp)]
    linarith
  have h_measurable_22 : ∀ a : Fin k, measurable_wrt (L.X a) ((approximation_embedding_construction.low L k)) := fun a ω ω' e =>
    congrFun e ⟨⟨a, by have := a.2; omega⟩, a.2⟩
  have h_phi_q_bound : ∀ a : Fin k, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ ((L.modulus_exponent_shifted a : ℕ) : ℝ) ∧
      ((L.modulus_exponent_shifted a : ℕ) : ℝ) ≤ Real.exp sc.T := fun a => by
    have := a.2
    have : 2 * L.b * (L.n - a - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
    exact approximation_embedding_construction.q0_pow_two_sided_bound L hF (by have := L.sieve_width_bound; omega) (by omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have := approximation_embedding_construction.modulus_for_inl_inr_nezero L k
    rw [dist_comm]
    refine H w sc g hF.jacobian_u_bound_exp L.q₀ hF.q_le_two_x (Fin k) (Fin (L.n - k)) ring_int_embedding hcard
      (fun α => t.trunc (L.n - L.option_sum_elim_to_nat k α)) (fun _ _ => rfl) hf l Lp hw1 exists_lift_with_decomposition hF.weight_formula_mid_range
      (L.modulus_exponent_shifted k) ((approximation_embedding_construction.low_part_type L k)) ((approximation_embedding_construction.high_part_type L k)) (L.X k) ((approximation_embedding_construction.low L k)) ((approximation_embedding_construction.high L k)) diag_conjugator_low_eigenvalue h_pow_bound_14 ((approximation_embedding_construction.triple_decomposition L k hk))
      ((approximation_embedding_construction.index_to_degree L k)) ((approximation_embedding_construction.low_poly L k)) ?_ h_measurable_22 ?_ ?_ ?_ ?_ hN 0 (L.s : ℤ) ?_ h_log_nonneg_29 ?_ (inv_apply_2 (L.X k)) (L.tower_one_lower_bound k)
      (approximation_embedding_construction.loc_from_zmod_valuation (approximation_embedding_construction.X_k_measurable L hk)) ?_ (h_log_height_nonneg_3 _) ?_ x x' ?_ ?_
    · rintro (a | b)
      · exact approximation_embedding_construction.X_k_measurable L (by have := a.2; omega)
      · exact L.m_k_valid_for_k_le_n (by have := b.2; omega)
    · intro b ω ω' e
      have := b.2
      refine approximation_embedding_construction.scaling_preserves_valuation_transfer_and_sieve_constructions (L.k_is_admissible (k := k + 1 + b) (by omega)) ω ω' ?_
      simp only [approximation_embedding_construction.high, Prod.mk.injEq] at e
      exact Prod.ext (funext fun j => congrFun e.1 ⟨j.1, by have := j.2; omega⟩) e.2.1
    · rintro (a | b)
      · exact h_phi_q_bound a
      · have : 2 * L.b * (L.n - (k + 1 + b)) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
        exact approximation_embedding_construction.q0_pow_two_sided_bound L hF (by have := L.sieve_width_bound; omega) (by omega)
    · intro P hP
      have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, hE, hpr⟩ := L.exists_encoding_low_disagreement hk.le ((P : ℕ) ^ sc.n)
      refine approximation_embedding_construction.schwartz_zippel_small L k hk ((approximation_embedding_construction.low_poly L k)) (L.conditional_generator k) ((approximation_embedding_construction.poly_inl_inr_degree_eq L k hk)) _ E hE (hpr.trans ?_)
      have := approximation_embedding_construction.prime_power_sum_bound_valuation_transfer_and_sieve_constructions L hF hP
      have : (0 : ℝ) ≤ 2 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
      linarith
    · refine approximation_embedding_construction.q0_pow_bound_from_exponent_inequality L hF ?_
      rw [hj0, add_zero, Nat.sub_sub]
      omega
    · refine Int.modEq_iff_dvd.mpr ?_
      simp only [s]
      push_cast
      rw [sub_zero]
      exact dvd_pow_self _ (by have := L.b_at_least_one; omega)
    · rw [Int.cast_abs]
      have hs : (1 : ℝ) + |((L.s : ℤ) : ℝ)| ≤ (((L.q₀ : ℕ) ^ (2 * L.b + 1) : ℕ) : ℝ) := by
        simp only [s]
        push_cast
        rw [abs_of_nonneg (by positivity), pow_succ]
        have : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ (2 * L.b) := one_le_pow₀ (by linarith)
        nlinarith
      have hE : 2 * L.b + 1 ≤ 2 * L.b * L.n + L.b + L.b₀ + L.b₁ := by
        have := L.h_size_bound_3
        have := L.b_at_least_one
        omega
      rw [Real.log_le_iff_le_exp (by positivity)]
      exact hs.trans (approximation_embedding_construction.q0_pow_e_le_exp_T L hF (hE.trans (Nat.le_mul_of_pos_left _ (by omega))))
    · rw [← L.proj_k hk.le]
      exact approximation_embedding_construction.loc_from_zmod_valuation (L.m_k_valid_for_k_le_n hk.le)
    · have e : inv_apply_2 ((approximation_embedding_construction.low_poly L k) (.inr ring_int_embedding)) = L.tower_one_lower_bound (k + 1) := by
        rw [approximation_embedding_construction.poly_inl_inr_degree_eq L k hk]
        simp only [Sum.elim_inr, hj0, add_zero]
        exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      rw [e]
      exact (L.recurrence_measure_small hk).trans eta_in_interval
    · rw [L.step_function_injection_unfold k hk] at hx
      exact hx
    · rw [L.step_function_injection_unfold k hk] at hx'
      exact hx'
  · have := approximation_embedding_construction.modulus_for_inl_inr_alt_nezero L k
    rw [dist_comm]
    refine H w sc g hF.jacobian_u_bound_exp L.q₀ hF.q_le_two_x (Fin k) (Fin (L.n - k)) ring_int_embedding hcard
      (fun α => t.trunc (L.n - L.option_sum_elim_to_nat k α)) (fun _ _ => rfl) hf l Lp hw1 exists_lift_with_decomposition hF.weight_formula_mid_range
      (L.modulus_exponent_shifted k) ((approximation_embedding_construction.low_part_type L k)) ((approximation_embedding_construction.high_part_type L k)) (L.X k) ((approximation_embedding_construction.low L k)) ((approximation_embedding_construction.high L k)) diag_conjugator_low_eigenvalue h_pow_bound_14 ((approximation_embedding_construction.triple_decomposition L k hk))
      ((approximation_embedding_construction.index_to_degree_ext L k)) ((approximation_embedding_construction.high_poly L c' k)) ?_ h_measurable_22 ?_ ?_ ?_ ?_ hN 0
      (if k + 1 < L.n then (L.q₀ : ℤ) else (L.q₀ : ℤ) * c') ?_ h_log_nonneg_29 ?_ (inv_apply_2 (L.X k))
      (L.small (L.scaled_R_element c') k) (approximation_embedding_construction.loc_from_zmod_valuation (approximation_embedding_construction.X_k_measurable L hk)) ?_ (h_log_height_nonneg_3 _) ?_ x x' ?_ ?_
    · rintro (a | b)
      · exact approximation_embedding_construction.X_k_measurable L (by have := a.2; omega)
      · have := b.2
        show proper_analytic_action_data (real_span_lie _ (L.piecewise_lift_or_scaled c' k (k + 1 + b)))
        by_cases h : k + 1 + (b : ℕ) < L.n
        · refine approximation_embedding_construction.valuation_eq_mod_eq_transfer (m := L.modulus_exponent_shifted (k + 1 + b)) (by simp [approximation_embedding_construction.index_to_degree_ext, h]) ?_
          rw [approximation_embedding_construction.eq_small_for_k_lt_j L c' (by omega) h]
          exact L.small_term_valid_approx hc' h
        · refine approximation_embedding_construction.valuation_eq_mod_eq_transfer (m := (L.q₀ : ℕ) ^ L.b₁) (by simp [approximation_embedding_construction.index_to_degree_ext, h]) ?_
          rw [show k + 1 + (b : ℕ) = L.n by omega, approximation_embedding_construction.at_n_eq_R L c' hk, approximation_embedding_construction.q0_pow_b1_maps_R_to_R L]
          exact approximation_embedding_construction.R_is_good L
    · intro b ω ω' e
      have := b.2
      show real_span_lie _ (L.piecewise_lift_or_scaled c' k (k + 1 + b)) ω = real_span_lie _ (L.piecewise_lift_or_scaled c' k (k + 1 + b)) ω'
      simp only [approximation_embedding_construction.high, Prod.mk.injEq] at e
      by_cases h : k + 1 + (b : ℕ) < L.n
      · rw [approximation_embedding_construction.eq_small_for_k_lt_j L c' (by omega) h]
        refine approximation_embedding_construction.scaling_preserves_valuation_transfer_and_sieve_constructions (L.small_is_measurable c' (k := k + 1 + b) (by omega)) ω ω' ?_
        exact Prod.ext (funext fun j => congrFun e.1 ⟨j.1, by have := j.2; omega⟩) e.2.2
      · rw [show k + 1 + (b : ℕ) = L.n by omega, approximation_embedding_construction.at_n_eq_R L c' hk]
        simp only [real_span_lie, inv_apply_2, e.2.2]
    · rintro (a | b)
      · exact h_phi_q_bound a
      · have := b.2
        simp only [approximation_embedding_construction.index_to_degree_ext, Sum.elim_inr]
        split_ifs with h
        · have : 2 * L.b * (L.n - (k + 1 + b) - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
          exact approximation_embedding_construction.q0_pow_two_sided_bound L hF (by have := L.sieve_width_bound; omega) (by omega)
        · exact approximation_embedding_construction.q0_pow_two_sided_bound L hF le_rfl (by have := L.sieve_width_bound; omega)
    · intro P hP
      have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, hE, hpr⟩ := L.exists_encoding_low_disagreement_shifted hc' hk.le ((P : ℕ) ^ sc.n)
      exact approximation_embedding_construction.schwartz_zippel_small L k hk ((approximation_embedding_construction.high_poly L c' k)) (L.piecewise_lift_or_scaled c' k) ((approximation_embedding_construction.sum_elim_eq L hc' k hk)) _ E hE
        (hpr.trans (approximation_embedding_construction.prime_power_sum_bound_valuation_transfer_and_sieve_constructions L hF hP))
    · simp only [approximation_embedding_construction.index_to_degree_ext, Sum.elim_inr]
      rw [hj0, add_zero]
      split_ifs with h
      · refine approximation_embedding_construction.q0_pow_bound_from_exponent_inequality L hF ?_
        have : 2 * L.b * (L.n - k - 1) = 2 * L.b * (L.n - (k + 1) - 1) + 2 * L.b := by
          rw [show L.n - k - 1 = L.n - (k + 1) - 1 + 1 by omega, mul_add, mul_one]
        omega
      · refine approximation_embedding_construction.q0_pow_bound_from_exponent_inequality L hF ?_
        have := L.sieve_width_bound
        rw [show L.n - k - 1 = 0 by omega]
        omega
    · refine Int.modEq_iff_dvd.mpr ?_
      split_ifs <;> simp
    · have hab : |((if k + 1 < L.n then (L.q₀ : ℤ) else (L.q₀ : ℤ) * c' : ℤ) : ℝ)| ≤ (L.q₀ : ℕ) := by
        split_ifs
        · simp
        · rcases hc' with rfl | rfl <;> simp
      rw [Int.cast_abs, Real.log_le_iff_le_exp (by positivity)]
      refine le_trans ?_ (approximation_embedding_construction.q0_pow_e_le_exp_T L hF (e := 2) ?_)
      · rw [Nat.cast_pow]
        nlinarith
      · exact le_trans (by norm_num : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) (by have := L.b_at_least_one; omega))
    · rw [← L.proj_small_term hc' hk]
      exact approximation_embedding_construction.loc_from_zmod_valuation (L.small_term_valid_approx hc' hk)
    · have e : inv_apply_2 ((approximation_embedding_construction.high_poly L c' k) (.inr ring_int_embedding)) = L.piecewise_lift_or_scaled c' k (k + 1) := by
        rw [approximation_embedding_construction.sum_elim_eq L hc' k hk]
        simp only [Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (approximation_embedding_construction.valuation_monotone_in_predicate fun ω h => ?_) ((L.small_element_error_bound hc' hk).trans eta_in_interval)
      split_ifs at h with h1
      · rwa [approximation_embedding_construction.eq_small_for_k_lt_j L c' (by omega) h1] at h
      · have h2 : k + 1 = L.n := by omega
        have e2 : L.small (L.scaled_R_element c') L.n = L.scaled_R_element c' := by
          simp only [small, Nat.sub_self]
          rfl
        rw [h2, approximation_embedding_construction.at_n_eq_R      L c' hk] at h
        rw [h2, e2]
        intro h'
        apply h
        rw [h']
        simp only [scaled_R_element]
        ring
    · rw [L.step_function_coefficient_unfold hc' k hk] at hx
      exact hx
    · rw [L.step_function_coefficient_unfold hc' k hk] at hx'
      exact hx'

end modular_data_structure
end additive_combinatorics_sieve
