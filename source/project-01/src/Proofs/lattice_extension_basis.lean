import Proofs.abelian_variety_heights
import Proofs.valuation_determinant_bounds
set_option autoImplicit false

open theta_abelian_variety_heights theta_abelian_variety_heights.P.bounded_rational_submodule Matrix in
theorem theta_abelian_variety_heights.P.bound_span (growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties) (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (r_log_bound : theta_abelian_variety_heights.height_inequality_from_valuation_bound_theta_abelian_variety_heights) (index_to_variable : theta_abelian_variety_heights.not_implies_x) : theta_abelian_variety_heights.finite_zero_set_witness := by
  classical
  intro α ι _ k R H Y fd nat_matrix_to_real H0 hY
  obtain ⟨M, d0, m1, rho_inv_mul_eq_one⟩ := basis_repr_decomposition Y
  have pointwise_subset_of_family_eq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → Q) (y : κ → Q), (∀ j, y j = 0 ∨ ∃ i, y j = x i) → ht y ≤ ht x := fun x y h =>
    (hk _ _ x y).2.2.2.2.2.1 fun j => (h j).imp_right fun ⟨i, e⟩ => ⟨i, 1, IsOfFinOrder.one, e.trans (one_mul _).symm⟩
  have term_one_x : ∀ {κ : Type} [Fintype κ] (y : κ → Q), (∀ j, y j = 0 ∨ y j = 1) → ht y ≤ 0 := fun y h => by
    have e := (hk _ _ y y).2.2.2.2.1 0
    rw [Nat.cast_zero, zero_mul] at e
    exact (pointwise_subset_of_family_eq (product_powers 0 y) y fun j => (h j).imp_right fun q => ⟨Fin.elim0, q.trans (Fin.prod_univ_zero _).symm⟩).trans e.le
  have row : ∀ s, closure_under_ops_analytic_closure_operations k (M s) ∧ ht (one_2 (M s)) ≤ H := fun s => by
    obtain ⟨a, e⟩ | ⟨l, e⟩ := m1 s <;> rw [e]
    · exact hY a
    · have : ∀ i, (Pi.single l 1 : ι → Q) i = 0 ∨ (Pi.single l 1 : ι → Q) i = 1 := fun i => by rw [Pi.single_apply]; split <;> simp
      refine ⟨fun i => (this i).elim (fun q => by rw [q]; exact zero_mem k) fun q => by rw [q]; exact one_mem k, (term_one_x _ ?_).trans H0⟩
      rintro (_ | i)
      exacts [.inr rfl, this i]
  have row_at_label : ∀ S : Finset ι, ht (one_2 fun p : ι × ι => if p.1 ∈ S then M p.1 p.2 else 0) ≤ S.card * H := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      refine (term_one_x _ ?_).trans (by simp)
      rintro (_ | p)
      exacts [.inr rfl, .inl (by simp [one_2])]
    | insert s S n ih =>
      rw [Finset.card_insert_of_notMem n, Nat.cast_succ, add_mul, one_mul]
      refine (pointwise_subset_of_family_eq (one_2 (Sum.elim (fun p : ι × ι => if p.1 ∈ S then M p.1 p.2 else 0) (M s))) _ ?_).trans (((hk _ _ _ _).2.2.2.2.2.2.1).trans (add_le_add ih (row s).2))
      rintro (_ | p)
      · exact .inr ⟨none, rfl⟩
      · by_cases e : p.1 = s
        · exact .inr ⟨some (.inr p.2), by simp [one_2, e]⟩
        · exact .inr ⟨some (.inl p), by simp [one_2, e]⟩
  have h1 : ht (one_2 fun p : ι × ι => M p.1 p.2) ≤ Fintype.card ι * H := by simpa using row_at_label Finset.univ
  have h2 := r_log_bound _ _ _ (one_2 fun _ : Unit => M.det⁻¹) (one_2 fun p : ι × ι => M p.1 p.2) (fun _ : Unit => 1) M.det 1 (Fintype.card ι) (Fintype.card ι).factorial d0
    (fun e => one_ne_zero (congrFun e none)) (fun e => one_ne_zero (congrFun e ())) (Nat.factorial_pos _) fun v => by
      have le : ∀ o, v (one_2 (fun p : ι × ι => M p.1 p.2) o) ≤ valuation_subring_not_mem_iff v (one_2 fun p : ι × ι => M p.1 p.2) := fun o =>
        le_ciSup (f := fun o => v (one_2 (fun p : ι × ι => M p.1 p.2) o)) (Finite.bddAbove_range _) o
      have l1 : 1 ≤ valuation_subring_not_mem_iff v (one_2 fun p : ι × ι => M p.1 p.2) := (map_one v).ge.trans (le none)
      have sum_type_cardinality_bound : ∀ i j, v (M i j) ≤ valuation_subring_not_mem_iff v (one_2 fun p : ι × ι => M p.1 p.2) := fun i j => le (some (i, j))
      have e : valuation_subring_not_mem_iff v (fun _ : Unit => (1 : Q)) = 1 := by simp [valuation_subring_not_mem_iff]
      generalize valuation_subring_not_mem_iff v (one_2 fun p : ι × ι => M p.1 p.2) = m at l1 sum_type_cardinality_bound
      have period_matrix_col0 : 1 ≤ wt v (Fintype.card ι).factorial := by
        unfold wt
        split
        exacts [le_rfl, Nat.one_le_cast.2 (Nat.factorial_pos _)]
      have period_matrix_col1 : v M.det ≤ wt v (Fintype.card ι).factorial * m ^ Fintype.card ι := by
        unfold wt
        split
        · rw [one_mul]; exact valuation_det_bound_valuation_determinant_bounds ‹_› M (zero_le_one.trans l1) sum_type_cardinality_bound
        · exact (det_le sum_type_cardinality_bound).trans (nsmul_eq_mul _ _).le
      rw [pow_one, e, mul_one, ← le_div_iff₀' (v.pos d0)]
      refine ciSup_le ?_
      rintro (_ | _) <;> rw [le_div_iff₀' (v.pos d0), ← v.map_mul]
      · exact (congrArg v (mul_one _)).le.trans period_matrix_col1
      · exact ((congrArg v (mul_inv_cancel₀ d0)).trans (map_one v)).le.trans (one_le_mul_of_one_le_of_one_le period_matrix_col0 (one_le_pow₀ l1))
  have h3 := term_one_x (fun _ : Unit => (1 : Q)) fun _ => .inr rfl
  have h4 := (hk _ _ (fun p : ι × ι => M p.1 p.2) fun _ : Unit => M.det⁻¹).2.2.2.2.2.2.1
  have h5 := Real.log_le_self (Nat.cast_nonneg (Fintype.card ι).factorial)
  have reduction_coordinate_height_dichotomy := (le_of_le_default nat_matrix_to_real).trans ((Nat.factorial_le (Nat.le_self_pow (by positivity) _)).trans (growack_function_properties_holds.2.2.1 0 R (R + 2) (le_trans (by omega) (growack_function_properties_holds.2.1 0 R))))
  rw [zero_add] at reduction_coordinate_height_dichotomy
  generalize iterated_power_tower_bounded_height_finiteness 1 R = W at reduction_coordinate_height_dichotomy ⊢
  obtain ⟨N, n0, n1, real_combined_power_bound⟩ := index_to_variable _ k (Sum.elim (fun p : ι × ι => M p.1 p.2) fun _ : Unit => M.det⁻¹) fd (by
    rintro (p | _)
    exacts [(row _).1 _, inv_mem (mem_2 k M fun i j => (row i).1 j)])
  refine ⟨N, n0, n1.trans ?_, fun v nonarchimedean_valuation_sum_bound e i j h y m residual_vector => ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h4.trans ?_) (Nat.cast_nonneg _)
    have h7 : (Fintype.card ι : ℝ) + Fintype.card ι * Fintype.card ι + (Fintype.card ι).factorial ≤ W := by exact_mod_cast reduction_coordinate_height_dichotomy
    have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have c1 : (0 : ℝ) ≤ (Fintype.card ι).factorial := Nat.cast_nonneg _
    rw [Nat.cast_one, one_mul] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 c0, mul_le_mul_of_nonneg_right h7 H0, mul_nonneg c1 H0, mul_nonneg c0 c0]
  · obtain ⟨c, rfl, hc⟩ := rho_inv_mul_eq_one y m
    have t := real_combined_power_bound v nonarchimedean_valuation_sum_bound e
    refine implies_loc nonarchimedean_valuation_sum_bound M d0 (fun i j => t (.inl (i, j))) (t (.inr ())) c i j (fun s n => ?_) residual_vector
    obtain ⟨a, q⟩ := hc s n
    rw [q]
    exact h a fun l => q ▸ t (.inl (s, l))
