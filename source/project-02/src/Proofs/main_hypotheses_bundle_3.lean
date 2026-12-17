import Proofs.valuation_log_equiv

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

theorem main_theorem_hypotheses_bundle_main_approximation_theorem_3 : implies_to_main_conjecture_and_valuation_frame_9 := by
  intro pl V cg lm d
  obtain ⟨A, hA, hp⟩ := pl.patch d
  refine ⟨2 * A, by positivity, ?_⟩
  intro F K _ _ _ _ _ _ n C hd P X s r N g n₀ n₁ b u η B e S ν no_w_ne_one hmo hgen hg h₀ h₁ hodd log_height_rational_bound ⟨κ, hκ, h_constants, h_extra_bound_9⟩ hS
  have hL := (pl.plain F).2.2.2.1
  have hB : 0 ≤ B := by simpa using h_constants ∅
  have hn : 0 ≤ ∑ l ∈ S, index_shift_fn l := Finset.sum_nonneg fun l _ => (P.finite_place_val_positive l).le
  have h1 : ∀ l, ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, l ∈ S → (∀ w i j, l (c₀ w i j) ≤ Real.exp (κ l)) ∧
      ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
        (∀ w ∈ weight_set n₀ n₁, ∀ i j, l (c w i j - c₀ w i j) < Real.exp (-κ l)) → (∀ w ∈ weight_set n₀ n₁, (c w).det ≠ 0) ∧
          ∀ v β, weighted_homogeneous_support_condition v l → ⇑v = weight_function_sieve_bilinear_intersection_axioms β → good_function_structure_probabilistic_independence_bounds β X b (weight_set n₀ n₁) (map_4 e c) (ν l) := fun l => by
    by_cases hl : l ∈ S
    · obtain ⟨v, t, frame_derivative_formula, ht, ev, box_extension_bound⟩ := h_extra_bound_9 l (hS l hl).1
      obtain ⟨c₀, h⟩ := lm F K n C X s N g (ν l) b l _ e v t (κ l) no_w_ne_one hgen hg (fun w => weight_ge_two h₀ h₁)
        (by simp [weight_set]) (hS l hl).1 (hS l hl).2 log_height_rational_bound frame_derivative_formula ht (hκ l) ev box_extension_bound
      exact ⟨c₀, fun _ => h⟩
    · exact ⟨0, fun h => (hl h).elim⟩
  choose c₀ hc₀ using h1
  have h2 : ∀ k : Fin g, ∃ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
      (∀ w ∈ weight_set n₀ n₁, (c w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c w i j)) ≤ 2 * A * (B + ∑ l ∈ S, index_shift_fn l + safe_pair_index F + 1)) ∧
      ∀ l ∈ S, ν l = k → ∀ w ∈ weight_set n₀ n₁, ∀ i j, l (c w i j - c₀ l w i j) < Real.exp (-κ l) := fun k => by
    choose z hz hz' using fun w => hp F hd (Fin (dim g w) × Fin (dim g w)) (S.filter fun l => ν l = k)
      (fun l x => c₀ l w x.1 x.2) κ fun l hl => ⟨hκ l, fun x => (hc₀ l (Finset.mem_filter.1 hl).1).1 w _ _⟩
    have h_trace_eq_2 : ∀ w, ht (fun x => up (z w x)) ≤ 2 * A * (B + ∑ l ∈ S, index_shift_fn l + safe_pair_index F + 1) := fun w => by
      have parameter_y_at_least_one := h_constants (S.filter fun l => ν l = k)
      have y2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun l => ν l = k) S)
        fun l _ _ => (P.finite_place_val_positive l).le
      refine (hz' w).trans ?_
      rw [Finset.sum_add_distrib, mul_comm 2 A, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hA
    by_cases hk : ∃ l ∈ S, ν l = k
    · obtain ⟨l₀, hl₀, hk⟩ := hk
      have h3 : ∀ l ∈ S, ν l = k → ∀ w ∈ weight_set n₀ n₁, ∀ i j,
          l (Matrix.of (fun i j => z w (i, j)) i j - c₀ l w i j) < Real.exp (-κ l) :=
        fun l hl hk w _ i j => hz w l (Finset.mem_filter.2 ⟨hl, hk⟩) (i, j)
      exact ⟨fun w => .of fun i j => z w (i, j), fun w hw => ⟨((hc₀ l₀ hl₀).2 _ (h3 l₀ hl₀ hk)).1 w hw, fun i =>
        (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨(i, j), rfl⟩)).2.trans (h_trace_eq_2 w)⟩, h3⟩
    · exact ⟨fun _ => 1, fun w _ => ⟨by simp, fun i => (pl.part.1 _ _ _ _ fun j => by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]).2.trans (h_trace_eq_2 w)⟩, fun l hl h => (hk ⟨l, hl, h⟩).elim⟩
  choose c hc hc' using h2
  have h4 : ∃ q : F, q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ 2 * A * (B + ∑ l ∈ S, index_shift_fn l + safe_pair_index F + 1) ∧
      ∀ l ∈ S, l q = l (P.π l) := by
    obtain ⟨z, hz, hz'⟩ := hp F hd Unit S (fun l _ => P.π l) index_shift_fn fun l _ =>
      ⟨(P.finite_place_val_positive l).le, fun _ => (P.pi_at_finite_place_lt_one l).le.trans (Real.one_le_exp (P.finite_place_val_positive l).le)⟩
    have h_trace_eq_2 : ht (fun x => up (z x)) ≤ 2 * A * (B + ∑ l ∈ S, index_shift_fn l + safe_pair_index F + 1) := by
      refine hz'.trans ?_
      rw [Finset.sum_add_distrib, mul_comm 2 A, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hA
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
  refine ⟨c, q, hq, hq', hc, fun l hl => ⟨hq'' l hl, fun v frame_derivative_formula => ?_⟩⟩
  obtain ⟨β, hβ⟩ := V.entropy_admissibility_2 dual_algebraic_closure_Q v (nonarchimedean_absval_nat_le_one frame_derivative_formula.1)
  refine cg F K n C P X s r N g (ν l) n₀ n₁ b u η _ q v β l no_w_ne_one hmo (by omega) hodd frame_derivative_formula hβ hq
    (hq'' l hl ▸ P.pi_at_finite_place_lt_one l) (fun w hw j γ hγ => ?_) (((hc₀ l hl).2 _ (hc' _ l hl rfl)).2 v β frame_derivative_formula hβ)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, C.aeval_intertwining, hγ, log_height_rational_bound w hw i γ hγ]

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
