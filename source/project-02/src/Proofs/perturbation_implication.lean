import Proofs.bounded_height_approximation

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.main_approximation_theorem
open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

theorem main_theorem_24 : eight_hypothesis_to_perturbation_implication := by
  intro pl V hF cg sc_iterate_predicate lm ⟨c₁, matrix_product_identity_implication, hc₁⟩
  refine ⟨fun p => c₁ p.1 * (p.2 + 2), by fun_prop, fun d J => ?_⟩
  obtain ⟨A, eA, hA, hp⟩ := hc₁ d
  refine ⟨A * (J + 2), by rw [eA], by positivity, ?_⟩
  clear eA hc₁
  intro F K _ _ _ _ _ _ n C hd P X s r N g n₀ n₁ b u η B e S ν no_w_ne_one hmo hgen hg h₀ h₁ hodd log_height_rational_bound ⟨κ, hκ, h_constants, h_extra_bound_9⟩ hS
  have hL := (pl.plain F).2.2.2.1
  have hB : 0 ≤ B := by simpa using h_constants ∅
  have hn : 0 ≤ ∑ l ∈ S, index_shift_fn l := Finset.sum_nonneg fun l _ => (P.finite_place_val_positive l).le
  have left_kernel_of_one_minus_eps : 0 ≤ (J : ℝ) * (B + safe_pair_index F + 1) := by positivity
  have hJ' : 0 ≤ (J : ℝ) * ∑ l ∈ S, index_shift_fn l := by positivity
  have h4 : ∃ q : F, q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ A * (J + 2) * (B + ∑ l ∈ S, index_shift_fn l + safe_pair_index F + 1) ∧
      ∀ l ∈ S, l q = l (P.π l) := by
    obtain ⟨z, hz, hz'⟩ := hp F hd Unit S (fun l _ => P.π l) index_shift_fn fun l _ =>
      ⟨(P.finite_place_val_positive l).le, fun _ => (P.pi_at_finite_place_lt_one l).le.trans (Real.one_le_exp (P.finite_place_val_positive l).le)⟩
    have h_trace_eq_2 : ht (fun x => up (z x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, index_shift_fn l + safe_pair_index F + 1) := by
      refine hz'.trans ?_
      rw [Finset.sum_add_distrib, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hA
    have h5 : ∀ l ∈ S, l (z ()) = l (P.π l) := fun l hl => by
      have parameter_y_at_least_one := hz l hl ()
      rw [← P.size] at parameter_y_at_least_one
      have y2 := l.add_le (z () - P.π l) (P.π l)
      have h_zero_set_cover := l.add_le (z ()) (P.π l - z ())
      have def_delta_weighted_term : l (P.π l - z ()) = l (z () - P.π l) := l.1.map_sub _ _
      rw [sub_add_cancel, max_eq_right parameter_y_at_least_one.le] at y2
      rw [add_sub_cancel, def_delta_weighted_term] at h_zero_set_cover
      exact le_antisymm y2 ((le_max_iff.1 h_zero_set_cover).resolve_right parameter_y_at_least_one.not_ge)
    by_cases h0 : z () = 0
    · refine ⟨1, one_ne_zero, (pl.part.1 _ _ _ _ fun j => by simp).2.trans h_trace_eq_2, fun l hl => ?_⟩
      have := h5 l hl
      rw [h0, map_zero] at this
      exact (this.not_lt (P.to_nat_primrec l)).elim
    · exact ⟨z (), h0, (pl.part.1 Unit (Fin g) (fun x => up (z x)) (fun _ => up (z ()))
        fun j => .inr (.inr ⟨(), rfl⟩)).2.trans h_trace_eq_2, h5⟩
  obtain ⟨q, hq, hq', hq''⟩ := h4
  have h1 : ∀ l, ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, l ∈ S → (∀ w i j, l (c₀ w i j) ≤ Real.exp (κ l)) ∧
      ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
        (∀ w i j, l (c w i j - c₀ w i j) < Real.exp (-(κ l + (J + 1 : ℕ) * index_shift_fn l))) →
          (∀ w ∈ weight_set n₀ n₁, (c w).det ≠ 0) ∧ ∀ v β, weighted_homogeneous_support_condition v l → ⇑v = Val.weight_function_sieve_bilinear_intersection_axioms β →
            good_function_structure_probabilistic_independence_bounds β X b (weight_set n₀ n₁) (map_4 e c) (ν l).ν ∧ section_data v X n₀ n₁ (map_4 e c) (up q) (ν l).ν (ν l).m 0 := fun l => by
    by_cases hl : l ∈ S
    swap
    · exact ⟨0, fun h => (hl h).elim⟩
    obtain ⟨v, t, frame_derivative_formula, ht, ev, box_extension_bound⟩ := h_extra_bound_9 l (hS l hl).1
    obtain ⟨G, g1, g2⟩ := (hS l hl).2
    have galois_factor_multiplicative := sc_iterate_predicate F K n C X s N g _ b l _ G no_w_ne_one hgen hg (fun w => weight_ge_two h₀ h₁) (hS l hl).1 g1
    obtain ⟨T, g1, -⟩ := g1
    obtain ⟨c₀, h, h'⟩ := lm F K n C X s g _ b l _ e G v t (κ l) no_w_ne_one.branch hgen hg (fun w => weight_ge_two h₀ h₁)
      (by simp [weight_set]) log_height_rational_bound (fun w hw => (g1 w (weight_ge_two h₀ h₁ hw)).2) galois_factor_multiplicative frame_derivative_formula ht ev box_extension_bound
    have lq : l q < 1 := hq'' l hl ▸ P.pi_at_finite_place_lt_one l
    refine ⟨c₀, fun _ => ⟨h, fun c hc => ?_⟩⟩
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := h' c (q ^ (J + 1)) (by rw [map_pow]; exact pow_lt_one₀ (apply_nonneg _ _) lq J.succ_ne_zero)
      fun w _ i j => (mul_le_mul_of_nonneg_right (hc w i j).le (Real.exp_pos _).le).trans_eq (by
        rw [map_pow, hq'' l hl, P.size, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)
    refine ⟨ceiling_quotient_formula, fun v β frame_derivative_formula hβ => ⟨degree_formula_local_embedding_approximation v β frame_derivative_formula hβ, perturbation_matrix_substitution frame_derivative_formula.1 (b := b) ((frame_derivative_formula.uniformizer_valuation_lt_one q).2 lq).le (ν l).kappa_m_bounded
      (((hF K X).1 g _ hgen hg (by omega)).2 _ (g1 _ (by omega)).1) (hβ ▸ (galois_factor_multiplicative v β frame_derivative_formula hβ).of_target _ (by simp [weight_set]))
      (hβ ▸ (degree_formula_local_embedding_approximation v β frame_derivative_formula hβ).of_target _ (by simp [weight_set])) (by simpa only [map_pow] using unit_shift_lemma v frame_derivative_formula)
      (g2 n₀ n₁ h₀ h₁ hodd q v frame_derivative_formula lq (hq'' l hl ▸ P.top l))⟩⟩
  choose c₀ hc₀ using h1
  choose z hz hz' using fun w => hp F hd (Fin (dim g w) × Fin (dim g w)) S (fun l x => c₀ l w x.1 x.2)
    (fun l => κ l + (J + 1 : ℕ) * index_shift_fn l) fun l hl => by
      have := mul_nonneg (J + 1).cast_nonneg (P.finite_place_val_positive l).le
      exact ⟨add_nonneg (hκ l) this, fun x => ((hc₀ l hl).1 w _ _).trans (Real.exp_le_exp.2 (by linarith))⟩
  have h_trace_eq_2 : ∀ w, ht (fun x => up (z w x)) ≤ A * (J + 2) * (B + ∑ l ∈ S, index_shift_fn l + safe_pair_index F + 1) := fun w => by
    have parameter_y_at_least_one := h_constants S
    refine (hz' w).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) hA
  rcases S.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · exact ⟨fun _ _ => 1, q, ⟨hq, hq', fun _ w _ => ⟨by simp, fun i => (pl.part.1 _ _ _ _ fun j => by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]).2.trans (h_trace_eq_2 w)⟩⟩, by simp⟩
  have h3 := fun l hl => (hc₀ l hl).2 (fun w => .of fun i j => z w (i, j)) fun w i j => hz w l hl (i, j)
  refine ⟨fun _ w => .of fun i j => z w (i, j), q, ⟨hq, hq', fun _ w hw => ⟨(h3 l₀ hl₀).1 w hw, fun i =>
    (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨(i, j), rfl⟩)).2.trans (h_trace_eq_2 w)⟩⟩,
    fun l hl => ⟨hq'' l hl, fun v frame_derivative_formula k => ?_⟩⟩
  obtain ⟨β, hβ⟩ := V.entropy_admissibility_2 dual_algebraic_closure_Q v (nonarchimedean_absval_nat_le_one frame_derivative_formula.1)
  refine ⟨cg F K n C P X s r N g _ n₀ n₁ b u η _ q v β l no_w_ne_one hmo (by omega) hodd frame_derivative_formula hβ hq
    (hq'' l hl ▸ P.pi_at_finite_place_lt_one l) (fun w hw j γ hγ => ?_) ((h3 l hl).2 v β frame_derivative_formula hβ).1, ((h3 l hl).2 v β frame_derivative_formula hβ).2⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, C.aeval_intertwining, hγ, log_height_rational_bound w hw i γ hγ]

end bounded_height_framework.algebraic_independence_bounding
