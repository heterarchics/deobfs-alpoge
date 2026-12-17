import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

theorem opaque_main_result_lattice_reduction_dimension_formula : pushforward_membership_from_setup_and_skeleton := by
  intro grothendieck_group K full_step_window_sub L Ω F _ _ _ _ _ _ t ht X b S M hP n E hE q hq frame_derivative_formula
  have cl := grothendieck_group.def_X
  have hM := K.fill L Ω F t ht X b S M hP
  by_cases q0 : q = 0
  · rw [show M.scaled_reduction X n q = 0 from funext fun i => by simp [q0, reduction_problem_data.scaled_reduction, hP.tocompatible_valuation_axioms.red_zero_eq_zero]]
    exact zero_mem _
  choose a1 a2 a3 u u0 u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2 using fun β => full_step_window_sub L Ω F t ht X b S M hP β n q
  have sg := (K.skel L S).2.2.1
  have low : ∀ β x, M.Over x β → 0 ≤ x.to_fin_conversion (q * M.gen X β ^ n) + E x := fun β x hx => by
    have := (x.iff_le_valuation q0).1 ((frame_R_characterization cl).1 hq x)
    rw [a3 β q0 x hx]
    omega
  have schwarz_lemma_monotonicity : ∀ β ∈ S.count_in_N, ∀ x, M.Over x β → E x = 0 := fun β hβ x hx =>
    by_contra fun c => hE x c (hx.elim (· ▸ hβ) (· ▸ S.action_membership_equiv.2 hβ))
  have mem : ∀ β ∈ S.count_in_N, q * M.gen X β ^ n ∈ M.computable_with_exp_bound β := fun β hβ =>
    ⟨fun x hx => Or.inr (by simpa [schwarz_lemma_monotonicity β hβ x hx] using low β x hx), a1 β ▸ frame_derivative_formula _, a2 β ▸ frame_derivative_formula _⟩
  have valuation_int_part : ∀ β : S.dependent_pair_type, M.scaled_reduction X n q β.1 ≠ 0 → M.red β.1 (q * M.gen X β ^ n) ≠ 0 ∧
      β.2.to_fin_conversion (M.red β.1 (q * M.gen X β ^ n)) =
        β.2.to_fin_conversion (M.scaled_reduction X n q β.1) + n * ((S.X β.1).K β.2 + S.indicator_divisor β.1 β.2) := fun β h => by
    have h1 := mul_ne_zero h (zpow_ne_zero n (sg β).1)
    rw [witt_vector_generator_root_height_bounds_3_2 β (frame_derivative_formula _), cl.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ h1 (u0 β), cl.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ h (zpow_ne_zero n (sg β).1),
      β.2.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio (sg β).1, (sg β).2, u1, add_zero]
    exact ⟨mul_ne_zero h1 (u0 β), rfl⟩
  have twisted_sum_map : ∀ β ∈ S.count_in_N, β.2.val (M.scaled_reduction X n q β.1 * S.gen β ^ n) = β.2.val (M.red β.1 (q * M.gen X β ^ n)) :=
    fun β hβ => by
      rw [← mul_div_cancel_right₀ (_ * _) (u0 β), ← witt_vector_generator_root_height_bounds_3_2 β (frame_derivative_formula _),
        β.2.embedding_commutes_with_rational_function cl (hM.value β _ (mem β hβ)).1 (u0 β) (u1 β), primrec_snd_unpair β hβ, div_one]
  refine Submodule.subset_span ⟨fun i => (frame_R_characterization cl).2 fun P => (eq_or_ne _ 0).imp_right fun h0 => ?_, fun β hβ => ?_⟩
  · obtain ⟨poly_f, e⟩ := valuation_int_part ⟨i, P⟩ h0
    suffices 0 ≤ P.to_fin_conversion (M.red i (q * M.gen X ⟨i, P⟩ ^ n)) + M.ef ⟨i, P⟩ E by
      rw [Finsupp.add_apply, Finsupp.smul_apply, M.push_eval_at_pair, smul_eq_mul]
      simp only [] at e
      linarith
    by_cases hβ : (⟨i, P⟩ : S.dependent_pair_type) ∈ S.count_in_N
    · rw [M.component_sum_zero_off_support fun x hx c => hE x (Finsupp.mem_support_iff.1 hx) (c ▸ hβ), add_zero]
      exact (P.iff_le_valuation poly_f).1 (hM.value _ _ (mem _ hβ)).1
    · have v1 := (hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one (a1 ⟨i, P⟩ ▸ frame_derivative_formula i)).2 poly_f
      replace low := low ⟨i, P⟩
      generalize q * M.gen X ⟨i, P⟩ ^ n = a at *
      have a0 : a ≠ 0 := fun h => by simp [h] at v1
      have e1 := hM.slope ⟨i, P⟩ a 1 1 (by rwa [one_smul]) (by rwa [S.not_mem_ramification_iff_fixed.1 hβ, one_smul])
      have e2 := M.over_sum_eq_components (property_closed_under_division Ω a) ⟨i, P⟩
      simp only [if_neg hβ, add_zero, valuation_agrees_with cl.valuation_finite_support_3 a0, one_smul] at e1 e2
      have eval_one_neg_three_sum_twelve : M.ef ⟨i, P⟩ (property_closed_under_division Ω a + E) = M.ef ⟨i, P⟩ (property_closed_under_division Ω a) + M.ef ⟨i, P⟩ E :=
        Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp
      rw [← e1, e2, ← eval_one_neg_three_sum_twelve]
      refine Finset.sum_nonneg fun x _ => ?_
      simp only [Finsupp.add_apply, valuation_agrees_with cl.valuation_finite_support_3 a0]
      split_ifs with c
      exacts [low x (Or.inl c), le_rfl]
  · have hβ' := S.action_membership_equiv.2 hβ
    rw [twisted_sum_map β hβ, twisted_sum_map _ hβ', hM.red_residue_map_compat b.2.1 (mem β hβ), ← valuation_subring_data_reduced_basis_valuation.smul_fst_commutes _ cl _ (hM.value _ _ (mem _ hβ')).1,
      ← (valuation_smul_module hM (valuation_map_algebra_map _) (mem _ hβ').2.1).2, (K.cond_reduced_basis_2 L Ω F t ht X b S M hP β hβ).1, Algebra.smul_def,
      map_zpow₀, map_zpow₀, mul_left_comm, ← mul_zpow]
    simp

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
