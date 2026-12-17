import Proofs.valuation_reduction_bounds
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] {S : galois_frame_structure L}

theorem par_subring_membership (hC : conjecture_bundle_reduced_basis_valuation) {b : Valuation Ω ℝ≥0} {M : reduction_problem_data Ω F S} (hM : good_model b M) (β : S.dependent_pair_type) (n : ℕ)
    {c c' : ℕ → Ω} (h : ∀ k, b (c k) ≤ 1 ∧ b (c' k) ≤ 1) (A : Subring F) (h1 : M.par β ∈ A)
    (h2 : M.par (S.H_dominates_image β) ∈ A) (h3 : ∀ e, b e ≤ 1 → algebraMap Ω F e ∈ A) : ∃ p ∈ A, ∃ q ∈ A,
      ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.H_dominates_image β) ^ (k + 1)) =
        M.par β * p + M.par (S.H_dominates_image β) * q :=
  ⟨_, A.sum_mem fun k _ => A.mul_mem (h3 _ (h k).1) (A.pow_mem h1 k), _,
    A.sum_mem fun k _ => A.mul_mem (h3 _ (h k).2) (A.pow_mem h2 k), by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Algebra.smul_def]
    ring⟩

theorem prop_h_implication_proof : prop_h_implication := by
  intro G h_cond_3 h_analytic_on_ball L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.def_X
  have hV := hM.tocompatible_valuation_axioms
  obtain ⟨coeff_in_ring_if_nonzero, nat_cast_le_X_pow, x1, C0prime_lower_bound⟩ := h_cond_3 L Ω F t hB X b S M hM β
  obtain ⟨domination_result, -, parameter_y_at_least_one, y2⟩ := h_cond_3 L Ω F t hB X b S M hM (S.H_dominates_image β)
  refine ⟨?_, fun a ha => ?_⟩
  · by_cases hβ : β ∈ S.count_in_N
    · obtain ⟨c, -, h1, h2⟩ := ring_hom_data.measure_density_intermediate_value hB b
        ((valuation_pos_iff_lt_one_reduced_basis_valuation ((map_ne_zero (M.v (S.H_dominates_image β).1)).mpr fun h => by simp [h] at x1)).mp (C0prime_lower_bound hβ).1)
      exact (nat_cast_le_X_pow c ⟨h2, fun _ => h1⟩).exists.imp fun _ h => h.1
    · exact (nat_cast_le_X_pow 0 ⟨by simp, fun h => (hβ h).elim⟩).exists.imp fun _ h => h.1
  let T : F → L → Prop := fun f l => (M.v β.1 f ≤ 1 ∧ β.2.upper_tail_sup 0 (M.red β.1 f) ∧ β.2.val (M.red β.1 f) = l) ∧
    ∀ x, M.Over x β → x.upper_tail_sup 0 f ∧ b.1 (x.val f - algebraMap L Ω l) < 1
  have add : ∀ {f g l r}, T f l → T g r → T (f + g) (l + r) := by
    rintro f g _ _ ⟨⟨h1, h2, rfl⟩, h3⟩ ⟨⟨h4, h5, rfl⟩, reduction_coordinate_height_dichotomy⟩
    refine ⟨⟨hV.v_add_le_one h1 h4, ?_⟩, fun x hx => ⟨hC.multiplicative_to_additive_valuation _ _ _ _ _ _ (h3 x hx).1 (reduction_coordinate_height_dichotomy x hx).1, ?_⟩⟩
    · rw [hV.cast_zmod_add _ _ _ h1 h4]
      exact ⟨hC.multiplicative_to_additive_valuation _ _ _ _ _ _ h2 h5, β.2.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx h2 h5⟩
    · rw [x.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (h3 x hx).1 (reduction_coordinate_height_dichotomy x hx).1, map_add, add_sub_add_comm]
      exact b.1.map_add_lt (h3 x hx).2 (reduction_coordinate_height_dichotomy x hx).2
  have mul : ∀ {f g l r}, T f l → T g r → T (f * g) (l * r) := by
    rintro f g l r ⟨⟨h1, h2, e1⟩, h3⟩ ⟨⟨h4, h5, e2⟩, reduction_coordinate_height_dichotomy⟩
    refine ⟨⟨hV.val_mul_le_one h1 h4, ?_⟩, fun x hx => ⟨x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (h3 x hx).1 (reduction_coordinate_height_dichotomy x hx).1, ?_⟩⟩
    · rw [hV.cast_zmod_mul _ _ _ h1 h4, ← e1, ← e2]
      exact ⟨β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h2 h5, β.2.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx h2 h5⟩
    · have g1 := b.1.map_add_le (reduction_coordinate_height_dichotomy x hx).2.le (b.b_algebraMap_le_one r)
      rw [sub_add_cancel] at g1
      rw [x.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (h3 x hx).1 (reduction_coordinate_height_dichotomy x hx).1, map_mul,
        show x.val f * x.val g - algebraMap L Ω l * algebraMap L Ω r =
          (x.val f - algebraMap L Ω l) * x.val g + (x.val g - algebraMap L Ω r) * algebraMap L Ω l by ring]
      exact b.1.map_add_lt (map_mul b.1 _ _ ▸ mul_lt_one_of_lt_of_le (h3 x hx).2 g1)
        (map_mul b.1 _ _ ▸ mul_lt_one_of_lt_of_le (reduction_coordinate_height_dichotomy x hx).2 (b.b_algebraMap_le_one l))
  have mk : ∀ f (l : L), M.v β.1 f ≤ 1 → β.2.upper_tail_sup 1 (M.red β.1 f - algebraMap L _ l) →
      (∀ x, M.Over x β → x.upper_tail_sup 0 f ∧ b.1 (x.val f - algebraMap L Ω l) < 1) → T f l := fun f l h1 h2 h3 =>
    ⟨⟨h1, by simpa using hC.multiplicative_to_additive_valuation _ _ _ 0 _ _ (β.2.val_mono_valuation_algebraic_properties_3 zero_le_one h2) (β.2.zero_algebraMap hC.trivial_on_base l),
      β.2.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx h2⟩, h3⟩
  have card_le_pow_self : ∀ e, b.1 e ≤ 1 → ∃ l, T (algebraMap Ω F e) l := fun e he => by
    obtain ⟨l, hl⟩ := (G.combined_axioms.mean L Ω t hB).residue b e he
    exact ⟨l, mk _ l ((hV.ext _ e).le.trans he) (.inl (sub_eq_zero.mpr (hV.red_algebraMap_omega (b.b_algebraMap_le_one l) hl)))
      fun x _ => ⟨x.zero_algebraMap hC.trivial_on_base e, by rwa [x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]⟩⟩
  let A : Subring F :=
    { carrier := {f | ∃ l, T f l}
      mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, mul h h'⟩
      add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, add h h'⟩
      one_mem' := by simpa using card_le_pow_self 1 (by simp)
      zero_mem' := by simpa using card_le_pow_self 0 (by simp)
      neg_mem' := fun ⟨_, h⟩ => by
        obtain ⟨_, h'⟩ := card_le_pow_self (-1) (by simp)
        exact ⟨_, by simpa using mul h' h⟩ }
  have hx : M.par β ∈ A := ⟨0, mk _ 0 x1.le (.inr (by simp [(hM.par β).2.1])) fun x hx =>
    ⟨(hM.par β).1.1 x hx, by simpa using (coeff_in_ring_if_nonzero x hx).1.1⟩⟩
  have hy : M.par (S.H_dominates_image β) ∈ A := by
    by_cases hβ : β ∈ S.count_in_N
    swap
    · rwa [S.not_mem_ramification_iff_fixed.mp hβ]
    have h := (valuation_pos_iff_lt_one_reduced_basis_valuation ((map_ne_zero (M.v (S.H_dominates_image (S.H_dominates_image β)).1)).mpr fun h => by simp [h] at parameter_y_at_least_one)).mp
      (y2 (S.action_membership_equiv.mpr hβ)).1
    rw [S.involution_is_identity] at h
    exact ⟨0, mk _ 0 h.le (.inl (by simpa using (hV.extend_valuation_zero _ _ h.le).mpr h)) fun x hx =>
      ⟨(hM.par _).1.1 x (M.over_iff_conjugation_over.mpr hx), by simpa using (domination_result x (M.over_iff_conjugation_over.mpr hx)).1.1⟩⟩
  obtain ⟨n, e, c, c', u, he, hc, hu, rfl⟩ := h_analytic_on_ball L Ω F t hB X b S M hM β a ha
  obtain ⟨p, hp, q, hq, h⟩ := par_subring_membership hC hM β n hc A hx hy card_le_pow_self
  obtain ⟨_, ⟨-, h1, rfl⟩, h2⟩ := A.mul_mem (A.add_mem (card_le_pow_self e he) (A.add_mem (A.mul_mem hx hp) (A.mul_mem hy hq)))
    ⟨1, mk u 1 hu.one_relation_implies_mem.2.1 (by simpa using (hu.2 β (.inl rfl)).2) fun x hx =>
      ⟨hu.one_relation_implies_mem.1 x hx, by simpa using (hu.1 x hx).2⟩⟩
  rw [h, ← Algebra.algebraMap_eq_smul_one]
  exact ⟨h1, fun x hx => (h2 x hx).2⟩

end bounded_height_framework.reduced_basis_valuation.modular_action_structure
