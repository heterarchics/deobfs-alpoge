import Proofs.gauge_data_framework
import Proofs.valuation_bound_estimates
set_option autoImplicit false

namespace ideal_saturation_main_theorems.C
open ideal_saturation_main_theorems.E ideal_saturation_main_theorems.E.base_case_prop

theorem base_case_prop.sum_is_type_fn {K ι : Type} [Field K] [Fintype ι] {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) {g : ι → K} {Λ : ℝ} (h0 : 0 ≤ Λ) (h : ∀ l, w (g l) ≤ Λ) : w (∑ l, g l) ≤ Λ :=
  Finset.sum_induction g (w · ≤ Λ) (fun a b u v => (hw a b).trans (max_le u v)) ((map_zero w).trans_le h0) fun l _ => h l

theorem structure_gauge_data_implies_bounded_absolute_value : structure_gauge_data → bounded_absolute_value_estimate := fun e => by
  have ad := fun {f g} a b => ((e.closure_under_arithmetic_2 f g).2 a b).1
  have mu := fun {f g} a b => ((e.closure_under_arithmetic_2 f g).2 a b).2.1
  have weight_sum_equals_fderiv_ratio := fun {f g} a b => ((e.closure_under_arithmetic_2 f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  refine ⟨fun σ => (σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1))) ^ (σ + 2), weight_sum_equals_fderiv_ratio (mu ((e.closure_under_arithmetic_2 _ _).2 i i).2.2.2
    (mu (weight_sum_equals_fderiv_ratio (ad i (.const 1)) i) (ad (mu (mu i i) (weight_sum_equals_fderiv_ratio (ad (ad i i) (.const 2)) i)) (.const 1)))) (ad i (.const 2)), fun σ => ⟨?_, ?_⟩⟩
  · have := σ.factorial_pos
    positivity
  rintro k T p q h m K _ _ y τ π z Ξ t w v r_log_bound o Λ s - ⟨c1, c2⟩ ratio_le_sum_cross h_lambda_2 hl
  have d : k.factorial ∣ σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) :=
    (Nat.factorial_dvd_factorial (by omega)).mul_right _
  have n1 := le_of_le_default (show k + p + h + m ≤ σ by omega)
  have real_combined_power_bound := le_of_le_default (show k + q + h + m ≤ σ by omega)
  have degree_triple := le_of_le_default (show k + q + h + 0 ≤ σ by omega)
  beta_reduce
  generalize σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) = A at d n1 real_combined_power_bound degree_triple ⊢
  have kronecker_delta_index : w 0 ≤ 1 := by simp
  have h_nonneg_9 := zero_le_one.trans h_lambda_2
  refine ⟨fun hw => ?_, fun hw => ⟨?_, fun a1 hy sum_is_type_fn hz => ?_⟩⟩
  · obtain ⟨j, hj⟩ := (e.abs_val_bound _ _ K k h _ _ _ w c1 fun _ => kronecker_delta_index).2 hw
    rw [Fintype.card_unique] at hj
    have C1 := Nat.le_add_left 1 (h * k * (1 + 2 * h + 1) ^ k)
    generalize h * k * (1 + 2 * h + 1) ^ k + 1 = C at *
    have nm : p ^ m * C * (q * C) ^ m ≤ A ^ (σ + 2) := by
      rw [pow_zero, one_mul] at degree_triple
      rw [mul_pow, pow_succ', pow_succ']
      exact Nat.mul_le_mul n1 (Nat.mul_le_mul ((Nat.le_mul_of_pos_right _ C1).trans real_combined_power_bound) ((Nat.pow_le_pow_left degree_triple m).trans (Nat.pow_le_pow_right (C1.trans degree_triple) (by omega))))
    refine (galois_sum_norm_bound (Λ := q * C * Λ) (ratio_le_sum_cross j) (fun L => (one_mul _).symm.trans_le (inv_2 (Nat.cast_nonneg _) (hj (.inl (o, L)) kronecker_delta_index))) fun i a =>
      (w.sum_le _ _).trans ((Finset.sum_le_sum fun l _ => (map_mul w _ _).trans_le (mul_le_mul ((one_mul _).symm.trans_le (inv_2 (Nat.cast_nonneg _) (hj (.inr (a, l)) kronecker_delta_index)))
        (hl i l) (w.nonneg _) (Nat.cast_nonneg _))).trans_eq (by simp [mul_assoc]))).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast nm) (pow_nonneg h_nonneg_9 m)
  · obtain ⟨j, hj⟩ := (e.abs_val_bound _ _ K k h _ _ _ w c1 fun _ => kronecker_delta_index).1 hw
    have b := valuation_bound_unit (x := k.factorial * o.elim 1 τ) (π := π) (t := t j) (v := fun i a => k.factorial * v i a) (r_log_bound := fun i a => ∑ l, k.factorial * Ξ j (a, l) * r_log_bound i l) hw
      (fun i a => by simp only [ratio_le_sum_cross j, Finset.mul_sum, mul_assoc, mul_left_comm]) h_nonneg_9 (fun L => by
        rw [mul_assoc, map_mul]
        exact inv_2 zero_le_one ((hj (.inl (o, L)) kronecker_delta_index).trans_eq (one_mul _).symm)) fun i a => .inr (base_case_prop.sum_is_type_fn hw h_nonneg_9 fun l => by
        rw [map_mul, map_mul]
        exact (mul_le_mul (inv_2 zero_le_one ((hj (.inr (a, l)) kronecker_delta_index).trans_eq (one_mul _).symm)) (hl i l) (w.nonneg _) zero_le_one).trans_eq (one_mul Λ))
    rw [map_mul]
    refine (mul_le_mul_of_nonneg_right (adjugate_times_eval hw ((pow_dvd_pow_of_dvd d (m + 1)).trans (pow_dvd_pow A (by omega)))) (w.nonneg _)).trans ((map_mul w _ _).symm.trans_le
      ((congrArg w ?_).trans_le b))
    simp only [rel_prod_x, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.mul_sum, Nat.cast_pow]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨j, hj⟩ := (e.abs_val_bound _ _ K k h _ _ _ w c2 hy).1 hw
  have one := fun u b => (a1.ge.trans (adjugate_times_eval hw (d.trans (dvd_pow_self A σ.succ.succ_ne_zero)))).trans (hj u b)
  refine (valuation_bound_unit hw (ratio_le_sum_cross j) zero_le_one (fun L => (one_mul _).symm.trans_le (inv_2 zero_le_one ((one (.inl (.inl (o, L))) kronecker_delta_index).trans_eq (one_mul _).symm)))
    fun i a => .inr (base_case_prop.sum_is_type_fn hw zero_le_one fun l => ?_)).trans_eq (one_pow m)
  rw [map_mul]
  obtain u | u : w (Ξ j (a, l)) < 1 ∨ w (Ξ j (a, l)) = 1 := ((one_mul _).symm.trans_le (inv_2 zero_le_one ((one (.inl (.inr (a, l))) kronecker_delta_index).trans_eq (one_mul _).symm))).lt_or_eq
  · exact (mul_le_mul_of_nonneg_left (hl i l) (w.nonneg _)).trans (sum_is_type_fn _ u)
  have n : ![Ξ j (a, l)] ≠ 0 := fun n => zero_ne_one ((map_zero w).symm.trans ((congrArg w (congrFun n 0)).symm.trans u))
  have r : w (Ξ j (a, l))⁻¹ ≤ 1 := by rw [map_inv₀, u, inv_one]
  have a' : 1 ≤ w (cond_one_or_id ![Ξ j (a, l)] (z l)) := one (.inr (.inl (a, l))) r
  have b' : 1 ≤ w (cond_one_or_id ![Ξ j (a, l)] (z l)⁻¹) := one (.inr (.inr (a, l))) r
  simp only [cond_one_or_id, n, if_false, map_inv₀] at a' b'
  rw [u, one_mul]
  exact hz i l (le_antisymm ((one_le_inv₀ (one_pos.trans_le a')).1 b') a')

end ideal_saturation_main_theorems.C
