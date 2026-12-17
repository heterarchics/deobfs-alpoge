import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_division_equivalence

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem valuation_division_equiv (hM : valuation_multiplicative_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a g : F} (hg : g ≠ 0) :
    P.upper_tail_sup 0 (a / g) ↔ P.upper_tail_sup (P.to_fin_conversion g) a := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_div]
    exact ⟨fun _ => P.zero_base_valuation_arithmetic_laurent_series _, fun _ => P.zero_base_valuation_arithmetic_laurent_series _⟩
  · rw [P.iff_le_valuation (div_ne_zero ha hg), P.iff_le_valuation ha, P.valuation_div_subtracts hM ha hg]
    constructor <;> intro h <;> linarith

end valuation_division_equivalence

theorem valuation_division_equivalence : finite_pole_approximation_implication := by
  intro k hR wronskian_valuation_bounds hO L Ω F _ _ _ _ _ _ t ht X b S M hM G T hG hT h h_le_two_s_minus_t log_height_upper_bound_height_bounds_and_monotonicity hfin
  have cl := k.def_X
  have h_tail_span := cl.valuation_log_index_multiplicative_height_valuation_decompositio
  have mult_to_add_valuation := cl.multiplicative_to_additive_valuation
  have a1_2 := k.to_fiber_data ht hM
  obtain ⟨-, hRb⟩ := hR L Ω F t ht X b S M hM
  have g1 := wronskian_valuation_bounds L Ω F t ht X b S M hM G hG
  obtain ⟨h_witness_82, hon⟩ := hO L Ω F t ht X b S M hM G T hG hT
  have := S.pos
  have hs0 : ∀ i, gauss_valuation_supremum M G i ≠ 0 := g1.2.2.1
  have h_sqrt_pos_2 : ∀ i, 0 < gauss_valuation_supremum M G i := fun i => pos_iff_ne_zero.mpr (hs0 i)
  have h_eval_split_2 : ∀ (β : S.dependent_pair_type) j, (j = β.1 ∨ j = (S.H_dominates_image β).1) → M.v j (G β) = gauss_valuation_supremum M G j := by
    rintro β j (rfl | rfl)
    · exact ((g1.2.1 β).2.2.1).symm
    · exact ((g1.2.1 β).2.2.2).symm
  have hdx : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, gauss_valuation_on_polynomials M G x = -x.to_fin_conversion (G (M.sp x)) := fun x =>
    g1.1 x (M.sp x) (Or.inl rfl)
  have hP : ∀ i, Nonempty (valuation_subring_data_reduced_basis_valuation L (S.K i)) := fun i => by
    have := cl.infinitely_many_valuations_2 L (S.K i)
    infer_instance
  let P0 : ∀ i, valuation_subring_data_reduced_basis_valuation L (S.K i) := fun i => (hP i).some
  obtain ⟨i0⟩ := S.pos
  set m : ℝ≥0 := Finset.univ.inf' ⟨i0, Finset.mem_univ _⟩ (gauss_valuation_supremum M G) with hm
  have hm0 : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ => h_sqrt_pos_2 i
  obtain ⟨pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero⟩ := k.approx L Ω F b.1 (k.implies_scheme_height_bounds_3 ht b) S.ι M.v hM.inj
    (fun i => a1_2.h_derivation_prop i) (fun i => h ⟨i, P0 i⟩) m hm0
  have h_equiv_eq : ∀ i, M.v i (pair_zero_eq_encode_decode_state - h ⟨i, P0 i⟩) ≤ gauss_valuation_supremum M G i := fun i =>
    (rational_in_zmultiples_implies_zero i).le.trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hB1 : ∀ β : S.dependent_pair_type, M.v β.1 (h β - pair_zero_eq_encode_decode_state) ≤ gauss_valuation_supremum M G β.1 := by
    intro β
    have e : h β - pair_zero_eq_encode_decode_state = (h β - h ⟨β.1, P0 β.1⟩) - (pair_zero_eq_encode_decode_state - h ⟨β.1, P0 β.1⟩) := by ring
    rw [e]
    exact ((M.v β.1).map_sub _ _).trans (max_le (log_height_upper_bound_height_bounds_and_monotonicity β.1 β.2 (P0 β.1)) (h_equiv_eq β.1))
  have hB : ∀ (β : S.dependent_pair_type) j, (j = β.1 ∨ j = (S.H_dominates_image β).1) →
      M.v j (h β - pair_zero_eq_encode_decode_state) ≤ gauss_valuation_supremum M G j := by
    rintro β j (rfl | rfl)
    · exact hB1 β
    · have h1 := (h_le_two_s_minus_t β).2.2
      have hpos : 0 < M.v (S.H_dominates_image β).1 (G β) := by
        rw [h_eval_split_2 β _ (Or.inr rfl)]
        exact h_sqrt_pos_2 _
      rw [map_div₀, div_le_one hpos, h_eval_split_2 β _ (Or.inr rfl)] at h1
      have e : h β - pair_zero_eq_encode_decode_state = -(h (S.H_dominates_image β) - h β) + (h (S.H_dominates_image β) - pair_zero_eq_encode_decode_state) := by ring
      rw [e]
      refine ((M.v _).map_add _ _).trans (max_le ?_ (hB1 (S.H_dominates_image β)))
      rw [Valuation.map_neg]
      exact h1
  have morphism_evaluation_at_points := hfin.union hG.fin
  obtain ⟨f1, h_dual_height_mono, dual_height_bound⟩ := (cl.dual_height_monotonicity_statement Ω F X (gauss_valuation_on_polynomials M G) morphism_evaluation_at_points.toFinset
      (fun x => h (M.sp x))).mpr (by
    intro q hq
    have zero_character_bounded_denominator : q = 0 := by
      have h' : q ∈ bounded_element_submodule Ω ((1 : ℤ) • X.K + -gauss_valuation_on_polynomials M G) := hq
      rw [one_smul, ← sub_eq_add_neg, h_witness_82] at h'
      exact (Submodule.mem_bot Ω).mp h'
    subst zero_character_bounded_denominator
    apply Finset.sum_eq_zero
    intro P _
    have h3 := (cl.h_frame_map_linearity Ω F X P 0 0 0).1
    simp only [mul_zero, add_zero] at h3 ⊢
    linear_combination -h3)
  have cone_satisfaction : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.upper_tail_sup (-(gauss_valuation_on_polynomials M G x)) (f1 - h (M.sp x)) := by
    intro x
    by_cases hx : x ∈ morphism_evaluation_at_points.toFinset
    · exact h_dual_height_mono x hx
    · have hx' := hx
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
        not_not] at hx'
      have h0 : gauss_valuation_on_polynomials M G x = 0 := by rw [hdx x, hx'.2, neg_zero]
      have h1 := dual_height_bound x hx
      rw [h0, neg_zero] at h1 ⊢
      exact x.val_sub_valuation_algebraic_properties_3 h_tail_span mult_to_add_valuation h1 hx'.1
  have h_reg_cond : ∀ ℓ ∈ bounded_element_submodule Ω (gauss_valuation_on_polynomials M G), ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.upper_tail_sup (-(gauss_valuation_on_polynomials M G x)) ℓ :=
    fun ℓ hℓ => (cl.valuation_ring_membership Ω F (gauss_valuation_on_polynomials M G) ℓ).mp hℓ
  set E := bounded_element_submodule Ω (gauss_valuation_on_polynomials M G) with hE
  set g := f1 - pair_zero_eq_encode_decode_state with hg
  have : FiniteDimensional Ω E := cl.h_finite_dim_7 Ω F (gauss_valuation_on_polynomials M G)
  set W : Submodule Ω F := E ⊔ Submodule.span Ω {g} with hW
  have h_monomial_in : g ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self g)
  have h_intro_var_32 := g1.2.2.2.2.2 W inferInstance
  obtain ⟨v, h_t_sub, h_val_pos, v_none_eq_x⟩ := ((k.combined_axioms.norm Ω F (F ⧸ E) b.1).valuation_preserved_2 (max_normalized_valuation_ratio M G) E.mkQ W
    h_intro_var_32).2 (E.mkQ g) (Submodule.mem_map_of_mem h_monomial_in)
  have exists_orthogonal_nilpotent_element : ∀ ℓ ∈ E, max_normalized_valuation_ratio M G v ≤ max_normalized_valuation_ratio M G (g + ℓ) := by
    intro ℓ hℓ
    rw [v_none_eq_x]
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨g + ℓ, W.add_mem h_monomial_in (Submodule.mem_sup_left hℓ), ?_, rfl⟩
    simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero E).mpr hℓ, add_zero]
  have h_last_bound : v - g ∈ E := by
    have := h_val_pos
    simp only [Submodule.mkQ_apply] at this
    exact (Submodule.Quotient.eq E).mp this
  have hvm : ∀ (ψ : F) j, M.v j ψ ≤ max_normalized_valuation_ratio M G ψ * gauss_valuation_supremum M G j := fun ψ j => by
    have h1 : M.v j ψ / gauss_valuation_supremum M G j ≤ max_normalized_valuation_ratio M G ψ :=
      Finset.le_sup (f := fun i => M.v i ψ / gauss_valuation_supremum M G i) (Finset.mem_univ j)
    rwa [div_le_iff₀ (h_sqrt_pos_2 j)] at h1
  have hA : ∀ r : Ω, b.1 r ≤ 1 → b.1 r * max_normalized_valuation_ratio M G v ≤ 1 → ∀ β : S.dependent_pair_type,
      r • ((v + pair_zero_eq_encode_decode_state - h β) / G β) ∈ M.computable_with_exp_bound β := by
    intro r hr1 hrm β
    have h_j_bound_3 : ∀ j, (j = β.1 ∨ j = (S.H_dominates_image β).1) →
        M.v j (r • ((v + pair_zero_eq_encode_decode_state - h β) / G β)) ≤ 1 := by
      intro j hj
      have hpos : 0 < M.v j (G β) := by
        rw [h_eval_split_2 β j hj]
        exact h_sqrt_pos_2 j
      rw [a1_2.smul, map_div₀, mul_div_assoc', div_le_one hpos, h_eval_split_2 β j hj]
      have e : v + pair_zero_eq_encode_decode_state - h β = v + -(h β - pair_zero_eq_encode_decode_state) := by ring
      have h1 : M.v j (v + pair_zero_eq_encode_decode_state - h β) ≤ max (M.v j v) (M.v j (h β - pair_zero_eq_encode_decode_state)) := by
        rw [e]
        exact ((M.v j).map_add _ _).trans (by rw [Valuation.map_neg])
      calc b.1 r * M.v j (v + pair_zero_eq_encode_decode_state - h β) ≤ b.1 r * max (M.v j v) (M.v j (h β - pair_zero_eq_encode_decode_state)) :=
            mul_le_mul' le_rfl h1
        _ ≤ gauss_valuation_supremum M G j := by
            rcases max_cases (M.v j v) (M.v j (h β - pair_zero_eq_encode_decode_state)) with ⟨h_deriv_on_ratfunc, -⟩ | ⟨h_deriv_on_ratfunc, -⟩ <;>
              rw [h_deriv_on_ratfunc]
            · calc b.1 r * M.v j v ≤ b.1 r * (max_normalized_valuation_ratio M G v * gauss_valuation_supremum M G j) :=
                    mul_le_mul' le_rfl (hvm v j)
                _ = (b.1 r * max_normalized_valuation_ratio M G v) * gauss_valuation_supremum M G j := (mul_assoc _ _ _).symm
                _ ≤ 1 * gauss_valuation_supremum M G j := mul_le_mul' hrm le_rfl
                _ = gauss_valuation_supremum M G j := one_mul _
            · calc b.1 r * M.v j (h β - pair_zero_eq_encode_decode_state) ≤ 1 * gauss_valuation_supremum M G j := mul_le_mul' hr1 (hB β j hj)
                _ = gauss_valuation_supremum M G j := one_mul _
    refine ⟨fun x hx => ?_, h_j_bound_3 β.1 (Or.inl rfl), h_j_bound_3 _ (Or.inr rfl)⟩
    have e1 : x.to_fin_conversion (G β) = -(gauss_valuation_on_polynomials M G x) := by rw [g1.1 x β hx, neg_neg]
    have h3 : x.upper_tail_sup (-(gauss_valuation_on_polynomials M G x)) (h (M.sp x) - h β) := by
      rcases hx with hx | hx
      · rw [hx, sub_self]
        exact x.zero_base_valuation_arithmetic_laurent_series _
      · rw [hx, ← e1]
        exact (valuation_division_equivalence.valuation_division_equiv h_tail_span x (hG.ne β)).mp ((h_le_two_s_minus_t β).1 x (Or.inr hx))
    have e2 : v + pair_zero_eq_encode_decode_state - h β = (f1 - h (M.sp x)) + (v - g) + (h (M.sp x) - h β) := by
      rw [hg]
      ring
    have h4 : x.upper_tail_sup (x.to_fin_conversion (G β)) (v + pair_zero_eq_encode_decode_state - h β) := by
      rw [e2, e1]
      exact mult_to_add_valuation _ _ x _ _ _ (mult_to_add_valuation _ _ x _ _ _ (cone_satisfaction x) (h_reg_cond _ h_last_bound x)) h3
    have h5 := x.field_valuation_mul h_tail_span (x.zero_algebraMap cl.trivial_on_base r)
      ((valuation_division_equivalence.valuation_division_equiv h_tail_span x (hG.ne β)).mpr h4)
    rw [zero_add, ← Algebra.smul_def] at h5
    exact h5
  have hle : max_normalized_valuation_ratio M G v ≤ 1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨choice_I2_lower_bound, -, hi1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => M.v i v / gauss_valuation_supremum M G i)
    have inv_le_one_2 : max_normalized_valuation_ratio M G v = M.v choice_I2_lower_bound v / gauss_valuation_supremum M G choice_I2_lower_bound := hi1
    obtain ⟨c1, hc1⟩ := (a1_2.h_derivation_prop choice_I2_lower_bound).2 v
    obtain ⟨c2, norm_inv_two_complex_le_one⟩ := (a1_2.h_derivation_prop choice_I2_lower_bound).2 (G ⟨choice_I2_lower_bound, P0 choice_I2_lower_bound⟩)
    have pfaffian_as_determinant_of_submatrix : gauss_valuation_supremum M G choice_I2_lower_bound = b.1 c2 := by
      rw [← norm_inv_two_complex_le_one]
      exact (h_eval_split_2 ⟨choice_I2_lower_bound, P0 choice_I2_lower_bound⟩ choice_I2_lower_bound (Or.inl rfl)).symm
    have hb1 : b.1 c1 ≠ 0 := by
      intro h0
      rw [inv_le_one_2, hc1, h0, zero_div] at hlt
      simp at hlt
    have hb2 : b.1 c2 ≠ 0 := by
      rw [← pfaffian_as_determinant_of_submatrix]
      exact hs0 choice_I2_lower_bound
    obtain ⟨c, hc⟩ : ∃ c : Ω, c = c2 / c1 := ⟨_, rfl⟩
    have preservation : b.1 c * max_normalized_valuation_ratio M G v = 1 := by
      rw [inv_le_one_2, hc1, pfaffian_as_determinant_of_submatrix, hc, map_div₀, div_mul_div_comm, mul_comm (b.1 c2),
        div_self (mul_ne_zero hb1 hb2)]
    have hc0 : c ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at preservation
      exact zero_ne_one preservation
    have h_val_lt_one_4 : b.1 c < 1 := by
      by_contra h0
      push Not at h0
      have := one_lt_mul_of_le_of_lt h0 hlt
      rw [preservation] at this
      exact lt_irrefl _ this
    set u : S.dependent_pair_type → F := fun β => c • ((v + pair_zero_eq_encode_decode_state - h β) / G β) with hu
    set e : S.dependent_pair_type → F := fun β => c • ((h β - pair_zero_eq_encode_decode_state) / G β) with he
    have h_u_fourth_bound : ∀ β, c • v / G β = u β + e β := fun β => by
      simp only [hu, he, Algebra.smul_def, div_eq_mul_inv]
      ring
    have h_u_good : ∀ β, u β ∈ M.computable_with_exp_bound β := fun β => hA c h_val_lt_one_4.le preservation.le β
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (β : S.dependent_pair_type) j, (j = β.1 ∨ j = (S.H_dominates_image β).1) → M.v j (e β) < 1 := by
      intro β j hj
      have hpos : 0 < M.v j (G β) := by
        rw [h_eval_split_2 β j hj]
        exact h_sqrt_pos_2 j
      simp only [he]
      rw [a1_2.smul, map_div₀]
      calc b.1 c * (M.v j (h β - pair_zero_eq_encode_decode_state) / M.v j (G β)) ≤ b.1 c * 1 :=
            mul_le_mul' le_rfl ((div_le_one hpos).mpr (by rw [h_eval_split_2 β j hj]; exact hB β j hj))
        _ < 1 := by rw [mul_one]; exact h_val_lt_one_4
    have huv : ∀ (β : S.dependent_pair_type) j, (j = β.1 ∨ j = (S.H_dominates_image β).1) → M.v j (u β) ≤ 1 := by
      rintro β j (rfl | rfl)
      · exact (h_u_good β).2.1
      · exact (h_u_good β).2.2
    have h_main_bound_4 : ∀ (β : S.dependent_pair_type) j, (j = β.1 ∨ j = (S.H_dominates_image β).1) →
        M.v j (c • v / G β) ≤ 1 ∧ M.red j (c • v / G β) = M.red j (u β) := by
      intro β j hj
      rw [h_u_fourth_bound]
      refine ⟨((M.v j).map_add _ _).trans (max_le (huv β j hj) (homogeneous_form_eval_diophantine_approximation_main_2 β j hj).le), ?_⟩
      rw [hM.cast_zmod_add _ _ _ (huv β j hj) (homogeneous_form_eval_diophantine_approximation_main_2 β j hj).le,
        (hM.extend_valuation_zero _ _ (homogeneous_form_eval_diophantine_approximation_main_2 β j hj).le).mpr (homogeneous_form_eval_diophantine_approximation_main_2 β j hj), add_zero]
    have commutator_in_r : ∀ β : S.dependent_pair_type, (fun _ : S.ι => c • v) β.1 / G β ∈ valuation_subring_from_beta M β := by
      intro β
      show c • v / G β ∈ valuation_subring_from_beta M β
      rw [(hRb β).1]
      obtain ⟨h1, h2⟩ := h_main_bound_4 β β.1 (Or.inl rfl)
      refine ⟨h1, ?_⟩
      rw [h2]
      exact (((hRb β).1 (u β)).mp ((hRb β).2.2.2 (u β) (h_u_good β)).1).2
    have extended_node_to_base : ∀ β ∈ S.count_in_N, M.ev β ((fun _ : S.ι => c • v) β.1 / G β) =
        M.ev (S.H_dominates_image β) ((fun _ : S.ι => c • v) (S.H_dominates_image β).1 / G β) := by
      intro β _
      show β.2.val (M.red β.1 (c • v / G β)) =
        (S.H_dominates_image β).2.val (M.red (S.H_dominates_image β).1 (c • v / G β))
      rw [(h_main_bound_4 β β.1 (Or.inl rfl)).2, (h_main_bound_4 β _ (Or.inr rfl)).2]
      exact ((hRb β).2.2.2 (u β) (h_u_good β)).2.1.symm
    obtain ⟨φ', hφ', h_phi_eq_sum⟩ := hon (fun _ => c • v) commutator_in_r extended_node_to_base
    have h_phi_eq_i : φ' ∈ E := ((g1.2.2.2.1 φ').mp hφ').1
    have h_max_lt : max_normalized_valuation_ratio M G (c • v - φ') < 1 := by
      show Finset.univ.sup (fun i => M.v i (c • v - φ') / gauss_valuation_supremum M G i) < 1
      rw [Finset.sup_lt_iff (by simp)]
      intro i _
      rw [div_lt_one (h_sqrt_pos_2 i), Valuation.map_sub_swap]
      exact h_phi_eq_sum i
    have exponential_inverse_for_level_two := exists_orthogonal_nilpotent_element (v - g - c⁻¹ • φ') (E.sub_mem h_last_bound (E.smul_mem _ h_phi_eq_i))
    have eval_one_neg_three_sum_twelve : g + (v - g - c⁻¹ • φ') = c⁻¹ • (c • v - φ') := by
      rw [smul_sub, inv_smul_smul₀ hc0]
      abel
    rw [eval_one_neg_three_sum_twelve, g1.2.2.2.2.1, map_inv₀, inv_eq_of_mul_eq_one_right preservation] at exponential_inverse_for_level_two
    exact lt_irrefl _ (exponential_inverse_for_level_two.trans_lt (mul_lt_of_lt_one_right (zero_lt_one.trans hlt) h_max_lt))
  refine ⟨v + pair_zero_eq_encode_decode_state, fun β => ?_⟩
  have := hA 1 (by rw [map_one]) (by rw [map_one, one_mul]; exact hle) β
  rwa [one_smul] at this

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
