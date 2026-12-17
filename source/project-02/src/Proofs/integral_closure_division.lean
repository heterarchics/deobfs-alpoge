import Proofs.submodule_dim_finiteness
import Proofs.addsubmonoid_complement
import Proofs.valuation_integral_criterion

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field

theorem field_theorem : field_implication_four_hypotheses_to_valuation_ring_integral_closure_2 := by
  intro _ hc hp hs k K _ _ _ _ g j hg ⟨t, ht⟩
  obtain ⟨hr, hP⟩ := hp k K g j hg ⟨t, ht⟩
  obtain ⟨y, hy, h⟩ := hs k K g j hg ⟨t, ht⟩
  obtain ⟨pred_trace, hfd, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hg.2 y fun ⟨a, e⟩ => h.ne (e ▸ order_of_algebra_map_is_zero j a)
  obtain ⟨-, hD, hF, hm, -⟩ := hc k K y pred_trace hfd
  have off := integral_iff_adjoin_integral hy h
  have fraction_ring_representation : ∀ f, ∃ c ≠ 0, field_membership_via_valuation_subring j c ∧ field_membership_via_valuation_subring j (c * f) := fun f => (hF f).imp fun c ⟨hc, h0, hi⟩ =>
    ⟨h0, (off _).2 (isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {y}))), (off _).2 hi⟩
  have neg : ∀ f, field_membership_via_valuation_subring j f → ∃ i : ℕ, (j f).order = -i := fun f hf =>
    ⟨(-(j f).order).toNat, by have := nonpositive_if_unbounded_near_zero hg hP hf; omega⟩
  refine ⟨⟨fun z hz => ?_, ?_⟩, integrally_closed_of_order_neg hr hy h inferInstance, fraction_ring_representation⟩
  · obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    exact nonpositive_if_unbounded_near_zero hg hP hf
  let S : AddSubmonoid ℕ :=
    { carrier := {i | ∃ f, field_membership_via_valuation_subring j f ∧ f ≠ 0 ∧ (j f).order = -i}
      zero_mem' := ⟨1, (off _).2 isIntegral_one, one_ne_zero, by simp⟩
      add_mem' := fun ⟨f, hf, pair_zero_eq_encode_decode_state, e⟩ ⟨f', hf', h_f_zero_outside, e'⟩ => ⟨_, (off _).2 (((off _).1 hf).mul ((off _).1 hf')),
        mul_ne_zero pair_zero_eq_encode_decode_state h_f_zero_outside, by rw [order_multiplicative_valuation_ring_integral_closure j pair_zero_eq_encode_decode_state h_f_zero_outside, e, e']; omega⟩ }
  obtain ⟨c, c0, hc, hct⟩ := fraction_ring_representation t
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨a, ha⟩ := neg _ hct
  obtain ⟨d, hd⟩ := neg _ hy
  have ha' := order_multiplicative_valuation_ring_integral_closure j c0 t0
  refine .trans (congrArg _ (Set.ext fun i => ?_)) (complement_encard_of_addsubmonoid_asymptotic S (a := a) (d := d) ⟨_, hct, mul_ne_zero c0 t0, ha⟩
    ⟨c, hc, c0, by omega⟩ (by omega) (homogeneous_form_eval_diophantine_approximation_main_2.mono fun m e => .trans (congrArg (· + g) ?_) e))
  · refine ⟨fun hi ⟨f, hf, _, e⟩ => hi _ ((hr _).2 ⟨f, hf, rfl⟩) e, fun hi z hz e => hi ?_⟩
    obtain ⟨f, hf, rfl⟩ := (hr z).1 hz
    rcases eq_or_ne f 0 with rfl | pair_zero_eq_encode_decode_state
    · exact (show i = 0 by simpa using e) ▸ S.zero_mem
    · exact ⟨f, hf, pair_zero_eq_encode_decode_state, e⟩
  have hO : {n : ℤ | ∃ v ∈ integral_submodule_height_bound_conjectures_3 k y m, v ≠ 0 ∧ ((j : K →+ k⸨X⸩) v).order = n} =
      (fun i : ℕ => -(i : ℤ)) '' {i | i ∈ S ∧ i ≤ m * d} := by
    have : ∀ v (i : ℕ), (j v).order = -i → (v ∈ integral_submodule_height_bound_conjectures_3 k y m ↔ field_membership_via_valuation_subring j v ∧ i ≤ m * d) := fun v i e => by
      rw [hm, ← off]
      refine and_congr_right fun frame_derivative_formula => ?_
      rw [integral_adjoin_inverse_criterion hP h frame_derivative_formula, hd, e, mul_neg, neg_le_neg_iff]
      norm_cast
    ext n
    constructor
    · rintro ⟨v, frame_derivative_formula, v0, rfl⟩
      obtain ⟨i, e⟩ := neg v ((off _).2 ((hm _ _).1 frame_derivative_formula).1)
      exact ⟨i, ⟨⟨v, ((this v i e).1 frame_derivative_formula).1, v0, e⟩, ((this v i e).1 frame_derivative_formula).2⟩, e.symm⟩
    · rintro ⟨i, ⟨⟨v, frame_derivative_formula, v0, e⟩, hi⟩, rfl⟩
      exact ⟨v, (this v i e).2 ⟨frame_derivative_formula, hi⟩, v0, e⟩
  rw [(submodule_dim_equals_order_set_cardinality (j : K →+ k⸨X⸩) j.injective (j_smul_compat j) _
    (hO ▸ ((Set.finite_Iic _).subset fun _ h => h.2).image _)).2, hO,
    Set.ncard_image_of_injective _ fun _ _ h => by simpa using h]

end bounded_height_framework.height_bound_conjectures_2.Field
