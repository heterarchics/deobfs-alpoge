module

public import Proofs.quadratic_field_height_bounds_5
public import Proofs.quadratic_field_height
public import Mathlib.Combinatorics.Nullstellensatz

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open NumberField Module Real diophantine_approximation_height_bounds valuation_height_bounds_4.mordell_heights_and_laurent_derivatives valuation_height_bounds_4.collinear_cospherical_decomposition

private lemma nonvanishing_eval_large_set {K : Type} [Field K] {k n : ℕ}
    (G : MvPolynomial (Fin k) K) (hG : G ≠ 0) (total_coeff_degree : G.totalDegree ≤ n) (s : Finset K)
    (hs : n + 1 ≤ s.card) : ∃ x : Fin k → K, (∀ i, x i ∈ s) ∧ MvPolynomial.eval x G ≠ 0 := by
  by_contra! h
  refine hG (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset G (fun _ ↦ s) (fun i ↦ ?_) h)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ((G.degreeOf_le_totalDegree i).trans total_coeff_degree)) hs

private lemma finset_avoiding_finite_points {K : Type} {M n : ℕ} (e : Fin M → K) (T : Set K)
    (hT : ((n + M : ℕ) : ℕ∞) < T.encard) :
    ∃ s : Finset K, n + 1 ≤ s.card ∧ ∀ x ∈ s, x ∈ T ∧ ∀ a, x ≠ e a := by
  classical
  obtain ⟨U, hUT, hU⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hT)
  obtain ⟨u, rfl⟩ := (Set.finite_of_encard_eq_coe (k := n + M + 1) hU).exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard] at hU
  have hu : u.card = n + M + 1 := by exact_mod_cast hU
  have hsub : (u.filter fun x ↦ ¬ ∀ a, x ≠ e a) ⊆ Finset.univ.image e := by
    intro x hx
    obtain ⟨-, hx⟩ := Finset.mem_filter.1 hx
    push Not at hx
    obtain ⟨a, rfl⟩ := hx
    exact Finset.mem_image_of_mem e (Finset.mem_univ a)
  have kernel_nonzero := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_fin M).le)
  refine ⟨u.filter fun x ↦ ∀ a, x ≠ e a, ?_, fun x hx ↦ ?_⟩
  · have := Finset.card_filter_add_card_filter_not (s := u) fun x ↦ ∀ a, x ≠ e a
    omega
  · obtain ⟨hxu, hxe⟩ := Finset.mem_filter.1 hx
    exact ⟨hUT hxu, hxe⟩

theorem point_existence_implication_quadratic_field_height_bounds_2 : lift_preserves_separation := by
  intro h_local_bound_3 h_wronskian_vanish M d t n C hF K _ _ e e' T hd he coroot_commutes_with_other_e hT
  obtain ⟨G, h_min_spec, find_spec_prop, hf_existence⟩ := hF K hd e he
  obtain ⟨s, hs, h_mul_le_10⟩ := finset_avoiding_finite_points e T hT
  obtain ⟨x, hxs, scaled_denominator_result⟩ := nonvanishing_eval_large_set G h_min_spec find_spec_prop s hs
  have hxe : ∀ i a, x i ≠ e a := fun i ↦ (h_mul_le_10 _ (hxs i)).2
  obtain ⟨h_factorization_8, h_point_eq⟩ := h_local_bound_3 K M _ e e' x he coroot_commutes_with_other_e hxe
  have log_bound := hf_existence x hxe scaled_denominator_result
  have hb := h_wronskian_vanish K M e he
  have hb' := h_wronskian_vanish K M e' coroot_commutes_with_other_e
  rw [Finset.sum_sub_distrib] at h_factorization_8
  have left_kernel_of_one_minus_eps : 0 ≤ sum_of_heights_height_bounds_special_sets e := Finset.sum_nonneg fun a _ ↦ height_nonneg_height_reduction_main_theorem (e a)
  have hJ' : 0 ≤ sum_of_heights_height_bounds_special_sets e' := Finset.sum_nonneg fun a _ ↦ height_nonneg_height_reduction_main_theorem (e' a)
  have hD : 0 ≤ log |(discr K : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have moller_column_decomposition : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast finrank_pos
  have h_norm_bound_5 : log |(discr K : ℝ)| / d ≤ log |(discr K : ℝ)| := div_le_self hD moller_column_decomposition
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have height_of_finite_family_nonneg : (0 : ℝ) < t + 1 := by positivity
  have hε0 : 0 ≤ ε := by positivity
  have epsilon_minus_one_mem : ε ≤ 1 := by
    rw [hε, div_le_one height_of_finite_family_nonneg]
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  set X := sum_of_heights_height_bounds_special_sets e + sum_of_heights_height_bounds_special_sets e' + log |(discr K : ℝ)| with hX
  set B : ℝ := 4 * M ^ 2 + C with hB
  have hsum : ∑ i, (defect_at_b e e' (x i) - ε * ht (x i)) ≤ (4 * M + 3) * X + B := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hεp := mul_le_mul_of_nonneg_left h_point_eq hε0
    have t1_mul_eps_eq : ε * sum_of_heights_height_bounds_special_sets e ≤ sum_of_heights_height_bounds_special_sets e := mul_le_of_le_one_left left_kernel_of_one_minus_eps epsilon_minus_one_mem
    have h_det_eq_d : 0 ≤ (M : ℝ) * log |(discr K : ℝ)| := mul_nonneg (Nat.cast_nonneg M) hD
    linarith
  have hk : (1 : ℝ) ≤ ((4 * M + 3) * (t + 1) : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have transition_matrix_existence : (0 : ℝ) < ((4 * M + 3) * (t + 1) : ℕ) := zero_lt_one.trans_le hk
  have h_sieve_weight : ∑ _i : Fin ((4 * M + 3) * (t + 1)),
      ((4 * M + 3) * X + B) / ((4 * M + 3) * (t + 1) : ℕ) = (4 * M + 3) * X + B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ transition_matrix_existence.ne']
  have kernel_nonzero : (Finset.univ : Finset (Fin ((4 * M + 3) * (t + 1)))).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, by positivity⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le kernel_nonzero (hsum.trans_eq h_sieve_weight.symm)
  refine ⟨x i, (h_mul_le_10 _ (hxs i)).1, hxe i, ?_⟩
  have h_eps_bound_2 : ε * ((4 * M + 3) * (t + 1) : ℕ) = 4 * M + 3 := by
    rw [hε]
    push_cast
    field_simp
  have hb_cast_k : B ≤ B * ((4 * M + 3) * (t + 1) : ℕ) := le_mul_of_one_le_right (by positivity) hk
  have hq : ((4 * M + 3) * X + B) / ((4 * M + 3) * (t + 1) : ℕ) ≤ ε * X + B := by
    rw [div_le_iff₀ transition_matrix_existence]
    have exp_nilpotent_intertiner : (ε * X + B) * ((4 * M + 3) * (t + 1) : ℕ) =
        ε * ((4 * M + 3) * (t + 1) : ℕ) * X + B * ((4 * M + 3) * (t + 1) : ℕ) := by ring
    rw [exp_nilpotent_intertiner, h_eps_bound_2]
    linarith
  push_cast
  linarith

end valuation_height_bounds_4.quadratic_field_height_bounds
