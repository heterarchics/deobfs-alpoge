import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

theorem lattice_reduction_implies_valuation_reduction : prop_j_lattice_reduction_core := by
  intro cl convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 co nat_literal_bound L Ω F _ _ _ _ _ _ t ht hg X b S M hM x hx
  have op := S.not_mem_ramification_iff_fixed.1 hx
  have normalized_valuation_ratio_core_diophantine_approximation : ∀ y, M.Over y (M.sp x) ↔ M.sp y = M.sp x := fun y => by simp [reduction_problem_data.Over, op]
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, -⟩ := convolution_shift_identity_witt_vector_measure.coord L Ω F t ht X b S M hM.pre (M.sp x)
  obtain ⟨mid, derivation_pair_in_closure⟩ := c1 x (M.over_sp_valuation x)
  change x.to_fin_conversion (reduced_coordinate M x) = 1 at derivation_pair_in_closure
  have small : M.v (M.sp x).1 (algebraMap Ω F (x.val (M.par (M.sp x)))) < 1 := by rw [hM.ext]; exact mid.1
  have embed_residue_class : M.v (M.sp x).1 (reduced_coordinate M x) = 1 := by rw [reduced_coordinate, Valuation.map_sub_eq_of_lt_left _ (matrix_divisibility_implies_subspace_preservation ▸ small), matrix_divisibility_implies_subspace_preservation]
  have derivation_int_unique : M.red (M.sp x).1 (reduced_coordinate M x) = reduction_map_lattice_reduction_core M (M.sp x) := by
    rw [reduced_coordinate, hM.tocompatible_valuation_axioms.red_sub matrix_divisibility_implies_subspace_preservation.le small.le, (hM.extend_valuation_zero _ _ small.le).2 small, sub_zero, reduction_map_lattice_reduction_core]
  have h_structure : X.D (reduced_coordinate M x) = X.D (M.par (M.sp x)) := by simp [reduced_coordinate]
  have z0 : reduced_coordinate M x ≠ 0 := fun h => by simp [h] at embed_residue_class
  have label_set : ∀ y ≠ x, M.sp y = M.sp x → y.to_fin_conversion (reduced_coordinate M x) = 0 := fun y hy e => by
    have r := (hM.par (M.sp x)).1.1 y ((normalized_valuation_ratio_core_diophantine_approximation y).2 e)
    have rc := y.zero_algebraMap cl.trivial_on_base (x.val (M.par (M.sp x)))
    refine (y.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series cl z0 (y.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation r rc)).1 ?_
    rw [reduced_coordinate, y.val_subtraction cl r rc, y.val_algebraMap_eq_id cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx, sub_ne_zero]
    exact fun h => hy ((c2 _ mid).unique ⟨(normalized_valuation_ratio_core_diophantine_approximation y).2 e, h⟩ ⟨M.over_sp_valuation x, rfl⟩)
  have mem : ∀ (j : ℤ) h, M.v (M.sp x).1 h ≤ 1 → x.upper_tail_sup (-j) h → (∀ y ≠ x, M.sp y = M.sp x → y.upper_tail_sup 0 h) →
      reduced_coordinate M x ^ j * h ∈ M.computable_with_exp_bound (M.sp x) := fun j h h1 h2 h3 => by
    have : M.v (M.sp x).1 (reduced_coordinate M x ^ j * h) ≤ 1 := by simpa [embed_residue_class] using h1
    refine ⟨fun y hy => ?_, this, by rwa [op]⟩
    by_cases e : y = x
    · subst e
      simpa using y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (n := j) (Or.inr (by rw [y.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio z0, derivation_pair_in_closure, mul_one])) h2
    · simpa using y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (n := 0) (a := reduced_coordinate M x ^ j)
        (Or.inr (by rw [y.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio z0, label_set y e ((normalized_valuation_ratio_core_diophantine_approximation y).1 hy), mul_zero])) (h3 y e ((normalized_valuation_ratio_core_diophantine_approximation y).1 hy))
  have multiplication_is_invariant : ∀ (j : ℤ) h, M.v (M.sp x).1 h ≤ 1 →
      M.red (M.sp x).1 (reduced_coordinate M x ^ j * h) = reduction_map_lattice_reduction_core M (M.sp x) ^ j * M.red (M.sp x).1 h := fun j h h1 => by
    rw [hM.cast_zmod_mul _ _ _ (by simp [embed_residue_class]) h1, hM.tocompatible_valuation_axioms.valuation_pow_unit embed_residue_class, derivation_int_unique]
  obtain ⟨a1, -, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, -, a7, -⟩ := co Ω F X x _ derivation_pair_in_closure
  obtain ⟨exponential_size_bound, -, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, -, p_adic_quotient_comp, -⟩ := co L _ (S.X _) (M.sp x).2 (reduction_map_lattice_reduction_core M (M.sp x)) (hM.par _).2.1
  have nat : ∀ m : ℕ, ∀ h ∈ M.computable_with_exp_bound (M.sp x),
      witt_congruence_pair b.1 (x.basis_enum (reduced_coordinate M x) m h) ((M.sp x).2.basis_enum (reduction_map_lattice_reduction_core M (M.sp x)) m (M.red (M.sp x).1 h)) := by
    intro m
    induction m with
    | zero =>
      intro h hh
      rw [Nat.cast_zero, ← a7 h (hh.1 x (M.over_sp_valuation x)), ← p_adic_quotient_comp _ (hM.value _ h hh).1]
      exact (hM.value _ h hh).2 x (M.over_sp_valuation x)
    | succ m ih =>
      intro h hh
      have fin_function_fin_equiv_combinatorics : witt_congruence_pair b.1 (-x.val h) (-(M.sp x).2.val (M.red (M.sp x).1 h)) := by
        simpa using (valuation_map_integer 0).sub_2 ((hM.value _ h hh).2 x (M.over_sp_valuation x))
      have pi_coding : M.v (M.sp x).1 (algebraMap Ω F (-x.val h)) ≤ 1 := by rw [hM.ext]; exact fin_function_fin_equiv_combinatorics.le
      have v1 := (M.v (M.sp x).1).map_add_le hh.2.1 pi_coding
      have := ih _ (mem (-1) _ v1 (by simpa [sub_eq_add_neg] using x.val_reduction_step cl (hh.1 x (M.over_sp_valuation x)))
        fun y _ e => cl.multiplicative_to_additive_valuation Ω F y _ _ _ (hh.1 y ((normalized_valuation_ratio_core_diophantine_approximation y).2 e)) (y.zero_algebraMap cl.trivial_on_base _))
      rw [multiplication_is_invariant _ _ v1, hM.cast_zmod_add _ _ _ hh.2.1 pi_coding, hM.tocompatible_valuation_axioms.red_algebraMap_omega (b.b_algebraMap_le_one _) fin_function_fin_equiv_combinatorics, a3, card_le_two_pow_threshold, a1, exponential_size_bound,
        a_le_t_minus_invR_times_J_with_Q, complex_expression_le_bound, if_neg (by omega), if_neg (by omega), add_zero, add_zero] at this
      simpa using this
  have all : ∀ h, M.v (M.sp x).1 h ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.upper_tail_sup 0 h) → ∀ i,
      witt_congruence_pair b.1 (x.basis_enum (reduced_coordinate M x) i h) ((M.sp x).2.basis_enum (reduction_map_lattice_reduction_core M (M.sp x)) i (M.red (M.sp x).1 h)) := by
    intro h h1 h2 i
    have := nat (i.natAbs + (x.to_fin_conversion h).natAbs) _ (mem (i.natAbs + (x.to_fin_conversion h).natAbs - i) h h1 (Or.inr (by omega)) h2)
    rw [multiplication_is_invariant _ _ h1, a3, card_le_two_pow_threshold] at this
    simpa using this
  refine ⟨derivation_pair_in_closure, h_structure, embed_residue_class, derivation_int_unique, all, fun n q hq hr i => ?_⟩
  obtain ⟨e1, e2⟩ := (nat_literal_bound L Ω F t ht hg X b S M hM).2.2.2.2.2.2.1 (M.sp x) n q
  rw [lifted_polynomial_evaluation, dual_coefficient_map, dual_coefficient_map, h_structure, ← e2 hq]
  refine all _ (e1 ▸ hq) (fun y hy e => ?_) i
  have := ((co Ω F X y _ (c1 y ((normalized_valuation_ratio_core_diophantine_approximation y).2 e)).2).2.2.2.2.2.2.2.2.1 n 0 q).1 (by simpa using hr y hy e)
  simpa using this

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
