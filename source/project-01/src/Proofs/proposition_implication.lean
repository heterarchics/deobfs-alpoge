import Proofs.height_bound_statement
import Proofs.place_log_height_bound
set_option autoImplicit false

namespace derivation_frame_existence.primcodable_structure
open NumberField Height Real Module place_log_height_bound

theorem implies_prop_a_to_b : absolute_value_bound_property_computable_height_bounds_4 → main_height_bound_statement_computable_height_bounds_4 := by
  intro cs b c m p N ι K _ _ _ y τ u J ξ f tuple_x lower_half_digit theta_nonvanishing_bound pair_zero_eq_eq t0 n0 h h' hy
  classical
  choose a ha using combine_x cs pair_zero_eq_eq t0 (fun j => (n0 j).2.1) h
  choose a' t ht ha' using fin cs theta_nonvanishing_bound pair_zero_eq_eq t0 n0 h h' hy
  have M0 : 0 < N * b.factorial := Nat.mul_pos theta_nonvanishing_bound b.factorial_pos
  obtain ⟨s₁, h₁⟩ := val_top_determinant_bound (fun i => f * one_2 τ i) fun i => mul_ne_zero pair_zero_eq_eq (nonzero_tuple_evaluation t0 i)
  obtain ⟨s₂, h₂⟩ := val_top_determinant_bound J fun j => (n0 j).2.1
  obtain ⟨s₃, h₃⟩ := val_top_determinant_bound (fun q : Fin c × Fin p => u q.1 q.2) fun q => (n0 q.1).2.2 q.2
  obtain ⟨s₄, h₄⟩ := val_top_determinant_bound (fun _ : Unit => ((N * b.factorial : ℕ) : K)) fun _ => Nat.cast_ne_zero.2 M0.ne'
  have k := admissible_D_bound (fun i => f * one_2 τ i) (fun i => mul_ne_zero pair_zero_eq_eq (nonzero_tuple_evaluation t0 i)) _ _ (s₁ ∪ s₂ ∪ s₃ ∪ s₄)
    (fun w q => h₁ w fun e => q (by simp [e])) ha ha'
  have e : logHeight (fun i => f * one_2 τ i) = logHeight (one_2 τ) := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← mulHeight_smul_eq_mulHeight (one_2 τ) pair_zero_eq_eq]
    rfl
  have sl := sum_log_rational_integer_places M0 (s₁ ∪ s₂ ∪ s₃ ∪ s₄) fun w q => h₄ w (fun e => q (by simp [e])) ()
  have nu := mul_le_mul_of_nonneg_left (le_of_le_default tuple_x lower_half_digit theta_nonvanishing_bound) (Nat.cast_nonneg (α := ℝ) (finrank ℚ K))
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨a, a', ?_⟩
  have fs : ∑ w : InfinitePlace K, w.mult * log (w (J (a w))) + ∑ w ∈ s₁ ∪ s₂ ∪ s₃ ∪ s₄, (log (w (J (a' w))) - t w) ≤
      bounded_height_framework_2.V.height_sum_diophantine_approximation_framework_2_2 J u a a' := by
    rw [bounded_height_framework_2.V.height_sum_diophantine_approximation_framework_2_2, finsum_eq_sum_of_support_subset (s := s₁ ∪ s₂ ∪ s₃ ∪ s₄) _ fun w q => by
      by_contra r
      refine q ?_
      have r2 := h₂ w (fun e => r (by simp [e])) (a' w)
      have real_inequality_convexity := fun i => h₃ w (fun e => r (by simp [e])) (a' w, i)
      simp only at real_inequality_convexity
      simp only [r2, real_inequality_convexity, log_one, ne_eq, not_true, exists_false, if_false, sub_zero]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => sub_le_sub_left ?_ _)
    split_ifs with q
    · obtain e | ⟨-, e⟩ := ht w
      · exact e.ge
      · exact q.elim fun i n => (n (e i)).elim
    · obtain e | ⟨e, -⟩ := ht w
      · exact e ▸ finite_place_log_norm_nonneg w
      · exact e.ge
  rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sl] at k
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (m : ℝ), ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq] at k
  nlinarith [mul_le_mul_of_nonneg_left fs m0]

end derivation_frame_existence.primcodable_structure
