import Proofs.quadratic_form_valuation
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem opaque_prop_implies_dominance_bound : dominance_bound_implication := by
  intro matrix_reduction L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ρ e M H prod_in_weight_submodule hM hH A
  have := hx.closed
  have key : ∀ n : ℕ, B H (c A) ≤ B H (c (A ⊔ Submodule.span K (e '' {j | j.1 < n}))) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : n < ρ
      swap
      · have : {j : Fin ρ | j.1 < n + 1} = {j | j.1 < n} := by
          ext j; have := j.2; simp only [Set.mem_setOf_eq]; omega
        rwa [this]
      have e1 : {j : Fin ρ | j.1 < n + 1} = insert ⟨n, hn⟩ {j | j.1 < n} := by
        ext j; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]; omega
      rw [e1, Set.image_insert_eq, Submodule.span_insert, sup_comm (K ∙ _), ← sup_assoc]
      by_cases hw : e ⟨n, hn⟩ ∈ A ⊔ Submodule.span K (e '' {j | j.1 < n})
      · rwa [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)]
      obtain ⟨N, hN⟩ := (matrix_reduction L Ω K t x ht hx W G _ _).1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.span hw
      have h1 := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.step _ _ _ hN).1.right hB H
      have h2 := hH (N - M ⟨n, hn⟩) (bounded_iff_exists_valuation_bound.mpr ⟨1, one_ne_zero, fun V hV => by
        obtain ⟨u, hu⟩ := divisor_equiv_exists (M ⟨n, hn⟩) V
        obtain ⟨w, period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3⟩ := prod_in_weight_submodule V hV _ u hu
        rw [map_one, valuation_sub_div, one_le_div₀ (divisor_valuation_pos _ V), ← divisor_equiv_iff_valuation_eq.mp hu]
        refine (hN.2 V hV u).mp ⟨w - u • e ⟨n, hn⟩, Submodule.mem_sup_right (e.mem_span_image.mpr fun j hj => ?_), by
          rw [add_sub_cancel]; exact integral_closure_eq_unit_valuation.mp period_matrix_col0⟩
        have hj := Finsupp.mem_support_iff.mp hj
        rcases lt_trichotomy j ⟨n, hn⟩ with h | rfl | h
        · exact h
        · simp [weight_vector_root_height_bounds_3_3] at hj
        · simp [between_points_inequality j h, h.ne'] at hj⟩)
      have h3 := hM ⟨n, hn⟩
      simp only [map_sub] at h1 h2 h3
      linarith
  have := key ρ
  rwa [show {j : Fin ρ | j.1 < ρ} = Set.univ by simp, Set.image_univ, e.span_eq, sup_top_eq] at this

theorem long_chain_to_main_inequality : main_inequality_long_chain := by
  intro h_root_intro height_with_unity_prepended h_height_bound_37 witness_exists_3 matrix_reduction h_aux_bound h_span_ideal h_prop_5 h_intro_16 h_4 h_param_11 aux_combined h_theta_diff_2 hPos L Ω K _ _ _ _ _ t x ht hx B hB W _ _ ρ
    G e e' M M' D H hS prod_in_weight_submodule hM hH hp hT
  have := hx.closed
  have := Module.Finite.of_basis e
  obtain ⟨f1, f2, -, pair_four_eq_and, pair_five_eq_ex⟩ := height_with_unity_prepended L Ω K t x ht hx B hB
  obtain ⟨⟨o, ho⟩, -⟩ := witness_exists_3 ρ
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := h_aux_bound L Ω K t x ht hx W ρ G e o M ho
  obtain ⟨c, ch, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := h_span_ideal L Ω K t x ht hx B hB W G D (choice_alpha_exponential_bound (choice_I2_lower_bound.mp hS))
  obtain ⟨s1, s2⟩ := h_intro_16 L Ω K t x ht hx B hB W G D c ch nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ρ o e M ho (choice_I2_lower_bound.mp hS)
  rw [← s2, ← s1.right hB]
  refine h_root_intro K W (lattice_integral_closure K) ⟨B, ef K t, H, algebraic_independence_bounding L Ω, c, ch⟩ ⟨inferInstance, hB.symm, f1, f2,
    h_height_bound_37 L Ω K t x ht hx B hB, zero_divisor_bounded_at_origin, fun _ _ => bounded_add_valuation_module_main_theorems, fun _ _ h => bounded_nsmul_valuation_module_main_theorems h, fun E h => ⟨pair_five_eq_ex E h, hH E h⟩,
    ⟨hp, (hH _ pair_four_eq_and).trans_eq (hB.symm _ _)⟩, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.bot, fun A A' h hr => ?_,
    (h_4 L Ω K t x ht hx B hB W G D c ch nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat).1, fun A A' h hs => ?_, fun Q X hQ h1 h2 => ?_,
    h_theta_diff_2 L Ω K t x ht hx B hB W G D c ch nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hT, hPos L Ω K t x ht hx B hB W G D c ch nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ρ e' M' H prod_in_weight_submodule hM hH⟩
  · have r : finrank K A' = finrank K A + 1 := by
      have : (finrank K A' : ℝ) = finrank K A + 1 := by unfold rank_in_subset at hr; linarith
      exact_mod_cast this
    obtain ⟨w, period_matrix_col0, between_points_inequality⟩ := SetLike.exists_of_lt (h.lt_of_ne fun e0 => by rw [e0] at r; omega)
    have lt : A < A ⊔ K ∙ w := left_lt_sup.mpr fun h => between_points_inequality ((Submodule.span_singleton_le_iff_mem _ _).mp h)
    have eA : A ⊔ K ∙ w = A' := Submodule.eq_of_le_of_finrank_le
      (sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr period_matrix_col0)) (r ▸ Submodule.finrank_lt_finrank_of_lt lt)
    obtain ⟨N, hN⟩ := (matrix_reduction L Ω K t x ht hx W G A w).1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.span between_points_inequality
    obtain ⟨a1, a2⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.step _ _ _ hN
    rw [eA] at a1 a2
    exact a2.trans (a1.both hB a1).symm
  · obtain ⟨r, G', D', j, a1, a2, a3⟩ := h_prop_5 L Ω K t x ht hx B hB W G D c ch nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat A A' h
    have r1 : ∀ C, rank_in_subset A (j C) = finrank K C := fun C => by rw [rank_in_subset, (a3 C).2.2]; push_cast; ring
    have r2 : rank_in_subset A A' = finrank K (Fin r → K) := by rw [← a2, r1, finrank_top]
    have := h_param_11 L Ω K t x ht hx B hB _ G' D' _ _ a1 fun C => by
      have := hs (j C) (a3 C).1 (a3 C).2.1
      rw [r1, r2] at this
      simpa only [a2] using this
    rw [r2]
    simpa only [a2] using this
  · obtain ⟨r, G', D', j, a1, a2, a3⟩ := h_prop_5 L Ω K t x ht hx B hB W G D c ch nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ⊥ Q bot_le
    simp only [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.bot.1, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.bot.2, sub_zero, finrank_bot, zero_add] at a1 a3
    obtain ⟨m, m0, l, exponential_size_bound, product_le_exponential⟩ := aux_combined L Ω K t x ht hx B hB _ G' D' _ _ a1 X
      (by rw [← finrank_top, ← (a3 ⊤).2.2, a2, hQ]) h1 (by simpa only [a2] using h2)
    exact ⟨m, m0, fun i => j (l i), fun i => ⟨(a3 _).2.1, (a3 _).2.2.trans (exponential_size_bound i)⟩, by simpa only [a2] using product_le_exponential⟩

end bounded_height_framework.scheme_height_bounds.integral_element_structure
