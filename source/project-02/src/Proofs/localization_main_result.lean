import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem loc_main_result_localization_main_results_2 : local_graded_module_axiom_implication := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := T.extended_scheme_structure_instance.def_X
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have full_step_window_sub := T.extended_scheme_structure_instance.form.gen_val_props L Ω F t hB X b S M hM
  have cn := fun n : ℕ => T.extended_scheme_structure_instance.form.frame_sup_norm_reduced_basis_valuation L Ω F t hB X b S M hM n (Int.natCast_nonneg n)
  have g_at_base : ∀ β, M.gen X β ≠ 0 := fun β h => by
    have := (T.loc.eval_term L Ω F t hB X b S M hM β).2.1
    simp [h, reduction_problem_data.minimal_bound_implies_main] at this
  have m_theorem : ∀ (n : ℕ) q β x, M.Over x β → (x.upper_tail_sup 0 (q * M.gen X β ^ n) ↔ x.upper_tail_sup (-(((n : ℤ) • X.K + 0) x)) q) :=
    fun n q β x hx => by
    by_cases hq : q = 0
    · simp [hq, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
    · have := (full_step_window_sub β n q).2.2.1 hq x hx
      rw [zpow_natCast] at this
      rw [x.iff_le_valuation hq, x.iff_le_valuation (mul_ne_zero hq (pow_ne_zero _ (g_at_base β))), this]
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul]
      omega
  have key : ∀ (n : ℕ) q, q ∈ bounded_degree_set X b.1 n ↔ ∀ β, q * M.gen X β ^ n ∈ M.computable_with_exp_bound β := fun n q => by
    constructor
    · rintro ⟨h1, h2⟩ β
      rw [(cn n q h1).2, Finset.sup_le_iff] at h2
      refine ⟨fun x hx => (m_theorem n q β x hx).mpr ((hC.valuation_ring_membership Ω F _ q).mp h1 x), ?_, ?_⟩
      · rw [← zpow_natCast, (full_step_window_sub β n q).1]
        exact h2 _ (Finset.mem_univ _)
      · rw [← zpow_natCast, (full_step_window_sub β n q).2.1]
        exact h2 _ (Finset.mem_univ _)
    · intro h
      have h1 : q ∈ X.R n 0 := (hC.valuation_ring_membership Ω F _ q).mpr fun x =>
        (m_theorem n q _ x (M.over_sp_valuation x)).mp ((h _).1 x (M.over_sp_valuation x))
      refine ⟨h1, ?_⟩
      rw [(cn n q h1).2, Finset.sup_le_iff]
      intro i _
      obtain ⟨P⟩ := (hC.infinitely_many_valuations_2 L (S.K i)).nonempty
      have := (h ⟨i, P⟩).2.1
      rwa [← zpow_natCast, (full_step_window_sub ⟨i, P⟩ n q).1] at this
  intro n
  refine ⟨key n, ?_, fun q hq => (key n q).mpr fun β => ?_, ?_⟩
  · obtain ⟨i⟩ := S.pos
    refine (hm.dim (fun i => (X.D (M.z i) ^ (n : ℤ))⁻¹) (X.R n 0) (fun h => ?_) (hC.h_finite_dim_7 Ω F _)).congr
      fun q hq => ?_
    · exact inv_ne_zero (zpow_ne_zero _ (T.loc.vertex L Ω F t hB X b S M hM i).2.2) (congrFun h i)
    · simp only [(cn n q hq).2, reduction_problem_data.minimal_bound_implies_main, div_eq_mul_inv]
  · refine span_induction_principle (fun q => q * M.gen X β ^ n ∈ M.ring hC β) (by simp) (fun a h => (key n a).mp h β)
      (fun a a' h h' => add_mul a a' _ ▸ add_mem h h') (fun c a hc h => ?_) hq
    rw [Algebra.smul_def, mul_assoc]
    exact mul_mem (M.alg_map_mem_valuation_ideal hC hM.tocompatible_valuation_axioms β hc) h
  · rintro n' _ ⟨a, ha, a', ha', rfl⟩
    refine (key _ _).mpr fun β => ?_
    rw [pow_add, mul_mul_mul_comm]
    exact (M.ring hC β).mul_mem ((key _ _).mp ha β) ((key _ _).mp ha' β)

end bounded_height_framework.scheme_height_bounds.Loc
