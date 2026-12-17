module

public import Proofs.weierstrass_valuation_chord

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : WeierstrassCurve K}

open Classical in
private lemma valuation_symmetry_valuation_height_bounds_5 (P : W.toAffine.Point) :
    local_height_point v W (-P) = local_height_point v W P := by
  simp only [local_height_point, Affine.Point.xRep_neg]

private lemma valuation_one_for_large_norm (hW : minimal_model_condition v W) {P : W.toAffine.Point}
    (hP : 1 ≤ v (P.xRep 0)) : local_height_point v W P = 1 := by
  have hr : √(v W.b₈) ≤ 1 := Real.sqrt_le_one.mpr hW.2.2.2.1.le
  rw [local_height_point, min_eq_right hP, max_eq_left hr]

open Classical in
private lemma relation_symmetry_valuation_height_bounds_5 {P Q : W.toAffine.Point} (h : valuation_xcoord_multiset_identity v W P Q) :
    valuation_xcoord_multiset_identity v W Q P := by
  unfold valuation_xcoord_multiset_identity at h ⊢
  rw [add_comm, ← neg_sub, valuation_symmetry_valuation_height_bounds_5, min_comm, max_comm (local_height_point v W Q), mul_comm]
  exact h

open Classical in
private lemma coordinate_norm_lower_bound (h_submodule_bound : valuation_case_large_small) (boolean_component_weight : IsNonarchimedean v)
    (hW : minimal_model_condition v W) {Q R : W.toAffine.Point} (hQ : 1 ≤ v (Q.xRep 0))
    (hR : local_height_point v W (Q + R) = 1 ∨ local_height_point v W (Q - R) = 1) : 1 ≤ v (R.xRep 0) := by
  by_contra! hlt
  have analyticity_hyp := h_submodule_bound K v W boolean_component_weight hW Q R hQ hlt
  have h_q_plus_one_bound := valuation_one_for_large_norm hW hQ
  obtain ⟨-, -, -, coeff_integrality, h_w_last⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos h_w_last
  have hr0 : 0 < √(v W.b₈) := Real.sqrt_pos.2 hβ
  have hr1 : √(v W.b₈) < 1 := (Real.sqrt_lt' one_pos).2 (by rwa [one_pow])
  have h_r_le_r_prime : √(v W.b₈) ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hτ1 : local_height_point v W R < 1 := max_lt ((min_le_left _ _).trans_lt hlt) hr1
  have closure_bound : √(v W.b₈) ≤ local_height_point v W R := le_max_right _ _
  have g_nonzero_tau : 0 < local_height_point v W R := hr0.trans_le closure_bound
  unfold valuation_xcoord_multiset_identity at analyticity_hyp
  rw [h_q_plus_one_bound, one_mul, min_eq_right hτ1.le, max_eq_left hτ1.le, div_one] at analyticity_hyp
  have hmax : max (local_height_point v W R) (v W.b₈ / local_height_point v W R) < 1 :=
    max_lt hτ1 (by rw [div_lt_one g_nonzero_tau]; nlinarith)
  have key : ∀ z ∈ ({local_height_point v W (Q + R), local_height_point v W (Q - R)} : Multiset ℝ),
      z < 1 := by
    rw [analyticity_hyp]
    intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rcases hR with h | h
  · exact (key _ (by simp)).ne h
  · exact (key _ (by simp)).ne h

theorem main_result_valuation_height_bounds_5_3 : implication_three_to_four := by
  classical
  intro h_submodule_bound h_inner_2 hinner K _ v W boolean_component_weight hW P Q s t hs ht
  subst hs ht
  change valuation_xcoord_multiset_identity v W P Q
  rcases le_or_gt 1 (v (P.xRep 0)) with hP | hP <;>
    rcases le_or_gt 1 (v (Q.xRep 0)) with hQ | hQ
  · have hsum : 1 ≤ v ((P + Q).xRep 0) := by
      refine coordinate_norm_lower_bound h_submodule_bound boolean_component_weight hW hQ (.inr ?_)
      rw [show Q - (P + Q) = -P by abel, valuation_symmetry_valuation_height_bounds_5, valuation_one_for_large_norm hW hP]
    have hdiff : 1 ≤ v ((P - Q).xRep 0) := by
      refine coordinate_norm_lower_bound h_submodule_bound boolean_component_weight hW hQ (.inl ?_)
      rw [show Q + (P - Q) = P by abel, valuation_one_for_large_norm hW hP]
    unfold valuation_xcoord_multiset_identity
    rw [valuation_one_for_large_norm hW hP, valuation_one_for_large_norm hW hQ, valuation_one_for_large_norm hW hsum,
      valuation_one_for_large_norm hW hdiff]
    simp [hW.2.2.2.1.le]
  · exact h_submodule_bound K v W boolean_component_weight hW P Q hP hQ
  · exact relation_symmetry_valuation_height_bounds_5 (h_submodule_bound K v W boolean_component_weight hW Q P hQ hP)
  · rcases le_or_gt (v (Q.xRep 0)) √(v W.b₈) with h_one_le_gr | h_one_le_gr
    · exact h_inner_2 K v W boolean_component_weight hW P Q hP h_one_le_gr
    rcases le_or_gt (v (P.xRep 0)) √(v W.b₈) with h_t_2 | h_t_2
    · exact relation_symmetry_valuation_height_bounds_5 (h_inner_2 K v W boolean_component_weight hW Q P hQ h_t_2)
    rcases le_total (v (Q.xRep 0)) (v (P.xRep 0)) with h | h
    · exact hinner K v W boolean_component_weight hW P Q h_one_le_gr h hP
    · exact relation_symmetry_valuation_height_bounds_5 (hinner K v W boolean_component_weight hW Q P h_t_2 h hQ)

end valuation_height_bounds_4
