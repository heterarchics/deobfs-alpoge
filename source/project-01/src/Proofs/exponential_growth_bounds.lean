import Proofs.roth_theorem_height_2

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open NumberField Module Height bounded_height_framework_2.V.primcodable_structure
open Fintype (card)

namespace exponential_growth_bounds_3

theorem size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem L_le_size_L (L : ℕ) : L ≤ size L :=
  Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le

theorem binomial_coefficient_positivity (a k : ℕ) : 0 < threshold_power a k := by unfold threshold_power; positivity

theorem function_monotone_in_k (a : ℕ) {k k' : ℕ} (h : k ≤ k') : threshold_power a k ≤ threshold_power a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem bounded_algebraic_dependence_degree_monotone {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  refine ⟨H, hH, ?_, hz⟩
  unfold bounded_height_number_field_conditions at hb ⊢
  exact ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem square_le_exponential_bound_exponential_growth_bounds_3 (a β : ℕ) : a ^ 2 ≤ exponential_bound_height_bound_roth_theorem a β := by
  unfold exponential_bound_height_bound_roth_theorem
  calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ 2 ^ ((a + 11) ^ 163 * (β + 1)) := Nat.lt_two_pow_self.le

theorem exponential_bound_positive (a β : ℕ) : 0 < exponential_bound_height_bound_roth_theorem a β := by
  unfold exponential_bound_height_bound_roth_theorem
  positivity

theorem exponential_bound_le_growth_under_hypothesis (hM : growth_function_monotonicity_and_bound_height_bound_roth_theorem_2) (a β : ℕ) : exponential_bound_height_bound_roth_theorem a β ≤ iterate_Q a β := by
  unfold iterate_Q
  exact (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)

theorem depth_positive (hM : growth_function_monotonicity_and_bound_height_bound_roth_theorem_2) (a β : ℕ) : 0 < depth a β := by
  unfold depth
  exact Nat.mul_pos (binomial_coefficient_positivity _ _) (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1

theorem log_bound_le_depth (hM : growth_function_monotonicity_and_bound_height_bound_roth_theorem_2) (a β : ℕ) : threshold_power (iterate_Q a β) 3 ≤ depth a β := by
  unfold depth
  exact (function_monotone_in_k _ (by norm_num)).trans
    (Nat.le_mul_of_pos_right _ (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1)

theorem depth_power_times_growth_le_scaled_bound (hM : growth_function_monotonicity_and_bound_height_bound_roth_theorem_2) {a β n : ℕ} (hn : n ≤ a ^ 2) :
    depth a β ^ (2 * n + 2) * iterate_Q a β ≤ scaled_depth_bound a β := by
  unfold scaled_depth_bound
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (depth_positive hM a β) (by omega))

theorem lower_bound_a_squared_le_h (hM : growth_function_monotonicity_and_bound_height_bound_roth_theorem_2) (a β : ℕ) : a ^ 2 ≤ scaled_depth_bound a β :=
  ((square_le_exponential_bound_exponential_growth_bounds_3 a β).trans (exponential_bound_le_growth_under_hypothesis hM a β)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (depth_positive hM a β)))

end exponential_growth_bounds_3

open exponential_growth_bounds_3 in
theorem main_theorem_instance_height_bound_roth_theorem : exponential_growth_bounds_3 := by
  unfold exponential_growth_bounds_3
  intro hMin _ h_intro_38 hM h_transfer_step h_bound_mono_exp
  unfold dichotomy_sum_height_bound
  intro F σ _ _ _ _ a β r R x V hP left_kernel_of_one_minus_eps
  generalize def_j_eq : ∑ i, logHeight₁ (x (.inl i)) = J at left_kernel_of_one_minus_eps ⊢
  have hdim : card σ + finrank ℚ F ≤ a := by
    unfold valid_polynomial_system at hP
    exact hP.1
  have hτ : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h_finrank_le_s : a ^ 2 ≤ iterate_Q a β := (square_le_exponential_bound_exponential_growth_bounds_3 a β).trans (exponential_bound_le_growth_under_hypothesis hM a β)
  have hpos : 0 < iterate_Q a β := (exponential_bound_positive a β).trans_le (exponential_bound_le_growth_under_hypothesis hM a β)
  have hE := depth_power_times_growth_le_scaled_bound (β := β) hM hτ
  obtain ⟨h_full_equiv, hs0, h_third_component_15⟩ := h_intro_38.2
  have h0 := h_third_component_15 (iterate_Q a β) (iterate_Q a β)
    (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * iterate_Q a β) J le_rfl hpos
    (le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (size_monotone_inductive_step_arithmetic hE)) left_kernel_of_one_minus_eps)
  obtain ⟨𝒢', ε, c, X', L', -, -, hL', -, hc, hT, h_remaining_15⟩ :=
    h_transfer_step h_full_equiv (iterate_Q a β) 2 (iterate_Q a β) (depth a β) J (σ × Fin (finrank ℚ F)) (index_d0_inj x)
      (by rw [hs0, zero_add]; exact hτ.trans h_finrank_le_s) (log_bound_le_depth hM a β) h0
  have h_continuous_6 : ∀ k, 𝒢'.T k ∈ Set.range c := by
    intro k
    apply hT
    rintro ⟨i, -⟩
    have := i.isLt
    omega
  have hh : ∀ k, logHeight₁ (index_d0_inj x k) ≤ 2 * J := by
    rintro ⟨i, m⟩
    have exists_orthogonal_nilpotent_element := hMin F (x (.inl i)) m
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    simp only [diophantine_approximation_height_bounds.ht, finrank_self, Nat.cast_one, div_one] at exists_orthogonal_nilpotent_element
    rw [mul_add, mul_div_cancel₀ _ hd.ne', mul_one] at exists_orthogonal_nilpotent_element
    have hi : logHeight₁ (x (.inl i)) ≤ J :=
      def_j_eq ▸ Finset.single_le_sum (fun j _ => zero_le_logHeight₁ (x (.inl j))) (Finset.mem_univ i)
    have ha : (finrank ℚ F : ℝ) ≤ J := by
      refine le_trans ?_ left_kernel_of_one_minus_eps
      exact_mod_cast (show finrank ℚ F ≤ 2 ^ size (scaled_depth_bound a β) by
        calc finrank ℚ F ≤ a ^ 2 := (by omega : finrank ℚ F ≤ a).trans (Nat.le_self_pow (by norm_num) a)
          _ ≤ scaled_depth_bound a β := lower_bound_a_squared_le_h hM a β
          _ ≤ size (scaled_depth_bound a β) := L_le_size_L _
          _ ≤ 2 ^ size (scaled_depth_bound a β) := Nat.lt_two_pow_self.le)
    change logHeight₁ ((minpoly ℚ (x (.inl i))).coeff m) ≤ 2 * J
    linarith
  rcases h_bound_mono_exp F σ a β X' L' r J R x V 𝒢' c hP h_remaining_15 h_continuous_6 (fun k => ⟨(hc k).1, (hc k).2, hh k⟩) with hx | hx
  · left
    refine bounded_algebraic_dependence_degree_monotone (Nat.pow_le_pow_right (by norm_num) (size_monotone_inductive_step_arithmetic ?_)) hx
    calc depth a β * L' ≤ depth a β * (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 1) * iterate_Q a β) :=
          Nat.mul_le_mul_left _ hL'
      _ = depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * iterate_Q a β := by ring
      _ ≤ scaled_depth_bound a β := hE
  · exact Or.inr hx

end bounded_height_framework_2.V.height_bound_roth_theorem
