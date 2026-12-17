import Proofs.manifold_chart_structure
import Proofs.manifold_chain_rule
set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open smooth_chain_rule_orientation

theorem base_hypotheses_imply_main_result : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property := by
  intro L n Z
  have m := fun x : Z.M => mem_chart_source (E n) x
  have eval_zero_iff : ∀ (c : refined_local_solution_data n Z.M) x, x ∈ c.source → toP c (c x) = fderiv ℝ (chartAt (E n) x ∘ c.symm) (c x) := fun c x h => by
    rw [toP, c.left_inv h]; rfl
  have h_is_pull_family_5 : ∀ (c : refined_local_solution_data n Z.M) x, x ∈ c.source → continuous_linear_map c (c x) = fderiv ℝ (c ∘ (chartAt (E n) x).symm) (chartAt (E n) x x) := fun c x h => by
    rw [continuous_linear_map, c.left_inv h]; rfl
  have tg : ∀ (c : refined_local_solution_data n Z.M) y, y ∈ c.target → ∃ x, x ∈ c.source ∧ c x = y := fun c y h => ⟨c.symm y, c.map_target h, c.right_inv h⟩
  have sum_is_type_fn : ∀ c : refined_local_solution_data n Z.M, smooth_chart_with_positive_determinant c → ∀ x₀ x, x ∈ c.source → x ∈ (chartAt (E n) x₀).source → R c (chartAt (E n) x₀) x := fun c h x₀ x p q => h x₀ x ⟨p, q⟩
  have nn : ∀ A : E n →L[ℝ] E n, commutes_with_I A → 0 ≤ A.det := fun A h => by
    obtain ⟨k, ⟨G⟩⟩ := L.ideal_dimension_formula n
    exact (sq_nonneg _).trans ((L.G2 n _ G).2.2.2.2.2 A h).2.1.ge
  refine ⟨fun c h => ⟨fun x₀ x p => ?_, fun y q => ?_⟩, fun x => ⟨(eval_zero_iff _ x (m x)).trans (fderiv_self_inverse_id (m x)), (h_is_pull_family_5 _ x (m x)).trans (fderiv_self_inverse_id (m x))⟩, fun c h y q => ?_,
    fun c c' h h' x p => ?_, fun c h x₀ x p => ?_, fun c h x₀ x p => ?_⟩
  · have h1 := complex_diff_implies_smooth (a := c) (b := chartAt (E n) x₀) (L.e_two_arg_function (E n) (E n)) (fun x p q => (h x₀ x ⟨p, q⟩).1) p.1 p.2
    have h2 := complex_diff_implies_smooth (a := chartAt (E n) x₀) (b := c) (L.e_two_arg_function (E n) (E n)) (fun x p q => (h x₀ x ⟨q, p⟩).2) p.2 p.1
    exact ⟨h1, h2, lt_of_le_of_ne (nn _ (linear_map_preserves_reduction (h x₀ x p).1)) (right_ne_zero_of_mul_eq_one (one_2 (inv_2 p.1 p.2 h1 h2))).symm⟩
  · obtain ⟨x, p, rfl⟩ := tg c y q
    rw [eval_zero_iff c x p, h_is_pull_family_5 c x p]
    exact ⟨linear_map_preserves_reduction (h x x ⟨p, m x⟩).1, linear_map_preserves_reduction (h x x ⟨p, m x⟩).2⟩
  · obtain ⟨x, p, rfl⟩ := tg c y q
    have r := sum_is_type_fn c h x x p (m x)
    rw [eval_zero_iff c x p, h_is_pull_family_5 c x p]
    exact ⟨inv_2 (m x) p r.2.1 r.1, inv_2 p (m x) r.1 r.2.1, r.2.2⟩
  · have r := sum_is_type_fn c h x x p.1 (m x)
    have r' := sum_is_type_fn c' h' x x p.2 (m x)
    have s := r.trans (r'.symm p.2 (m x)) p.1 (m x) p.2
    rw [eval_zero_iff c x p.1, eval_zero_iff c' x p.2, h_is_pull_family_5 c x p.1, h_is_pull_family_5 c' x p.2]
    refine ⟨s.1, s.2.2, (card_ge_three_bound _ p.1 p.2 s.1 r'.1).2, (card_ge_three_bound c' (m x) p.1 r.2.1 s.1).2, inv_2 p.1 p.2 s.1 s.2.1, fun k k' => ?_⟩
    have d := (triple_span_set c' p.1 (m x) (k x x ⟨p.1, m x⟩).1 (k' x x ⟨p.2, m x⟩).2).1
    exact ⟨d, linear_map_preserves_reduction d⟩
  · obtain ⟨c', h', q, r1, r2⟩ := h x p.1
    have r : R c' c x := ⟨r1, sym q p.1 r1 r2.ne', r2⟩
    exact (r.symm q p.1).trans (sum_is_type_fn c' h' x₀ x q p.2) p.1 q p.2
  · obtain ⟨c', h', q, r1, r2⟩ := h x p.1
    exact ⟨(triple_span_set _ p.1 q r2 (h' x₀ x ⟨q, p.2⟩).1).1, (triple_span_set c p.2 q (h' x₀ x ⟨q, p.2⟩).2 r1).1⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
