import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem loc_prop_g_holds_localization_main_results : local_prop_g_full_implication := by
  intro T hb h1 h2 h3 h4 h5 g
  refine ⟨7, 17, by norm_num, by norm_num, by decide, 26 * (g - 1), ?_⟩
  intro L Ω F _ _ _ _ _ _ t₀ hB X β hg s b commutator_in_r rfl r ν u ξ G q δ θ hδ hθ hξ hc ε hε
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = genus_2 Ω F - 1 := ⟨_, rfl⟩
  have g2 : 1 ≤ γ := by
    have : (2 : ℝ) ≤ genus_2 Ω F := by exact_mod_cast hg
    linarith
  obtain ⟨η, hη, e1⟩ : ∃ η > 0, ε = 28 * γ * η := ⟨ε / (28 * γ), by positivity, by field_simp⟩
  obtain ⟨κ, drop_first_var_aeval, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := ring_hom_data.measure_density_intermediate_value hB β (s := ⟨Real.exp (-(δ + η)), (Real.exp_pos _).le⟩)
    (s' := ⟨Real.exp (-δ), (Real.exp_pos _).le⟩) (Real.exp_lt_exp.mpr (by linarith))
  replace ceiling_quotient_formula : Real.exp (-(δ + η)) < β.1 κ := ceiling_quotient_formula
  replace degree_formula_local_embedding_approximation : β.1 κ < Real.exp (-δ) := degree_formula_local_embedding_approximation
  have unit_shift_lemma : β.1 κ ≤ 1 := by exact_mod_cast degree_formula_local_embedding_approximation.le.trans (Real.exp_le_one_iff.mpr (by linarith))
  have pair_four_eq_neg_2 : neg_log (β.1 κ) ≤ δ + η := neg_le.mp ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans ceiling_quotient_formula)).mpr ceiling_quotient_formula.le)
  have index_degree : β.1 κ ≠ 0 := (map_ne_zero _).mpr drop_first_var_aeval
  have relative_measure_of_cell_submodule : ∀ c : Ω, c ≠ 0 → β.1 c ≤ 1 → 0 ≤ neg_log (β.1 c) := fun c c0 c1 =>
    valuation_one_eq_zero_reduced_basis_valuation ▸ (valuation_antitone_reduced_basis_valuation_3 one_ne_zero ((map_ne_zero _).mpr c0)).mpr c1
  have sc := fun w (hw : w ∈ ({2, 7, 17, 30, 32} : Finset ℕ)) => h4 L Ω F t₀ hB X β hg s b commutator_in_r w _ (G w) δ κ
    (by simp at hw; omega) (by
      rw [Real.exp_neg] at degree_formula_local_embedding_approximation
      exact (mul_le_mul_of_nonneg_right degree_formula_local_embedding_approximation.le (Real.exp_pos _).le).trans_eq (inv_mul_cancel₀ (Real.exp_pos _).ne'))
    (hc.of_target w hw)
  obtain ⟨q', q0, q_bracket_bound, pm_identity, ev_negation_identity⟩ : ∃ q' : Ω, q' ≠ 0 ∧ β.1 q' ≤ 1 ∧ β.1 q' ≤ β.1 q ∧ neg_log (β.1 q') ≤ power_ring_hom (weight_function_sieve_bilinear_intersection_axioms β.1) q := by
    rcases le_total (β.1 q) 1 with h | h
    · exact ⟨q, hc.ne, h, le_rfl, le_max_right _ _⟩
    · exact ⟨1, one_ne_zero, by simp, by simpa, by simp [valuation_one_eq_zero_reduced_basis_valuation, power_ring_hom]⟩
  obtain ⟨C, rfl⟩ := T.extended_scheme_structure_instance.family L Ω F t₀ hB X
  obtain ⟨S₀, M₀, hM, -⟩ := T.extended_scheme_structure_instance.upper_range_set_is_closed L Ω F t₀ hB hg C β
  have interleaved_element_construction := hb L Ω F t₀ hB C.X β S₀ M₀ hM.pre 2
  obtain ⟨S, M, P, μ, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, primrec2_const_second, hecke_Hv_satisfies_condition⟩ := h1 L Ω F t₀ hB C.X β hg
    (.range fun j : Fin (dim (genus_2 Ω F) 2) => (if ν ≤ j then κ else q' * κ) • G 2 j) (by
      rintro _ ⟨j, rfl⟩
      have := (sc 2 (by simp)).1 j
      dsimp only
      split_ifs
      · exact this
      · exact mul_smul q' κ (G 2 j) ▸ interleaved_element_construction.2.2.1 (negative_part_smul q_bracket_bound (element_in_span_localization_main_results this))) (Set.finite_range _) η hη
  have c0 : μ * κ ^ 4 ≠ 0 := mul_ne_zero p2 (pow_ne_zero _ drop_first_var_aeval)
  have c1 : neg_log (β.1 (μ * κ ^ 4)) = neg_log (β.1 μ) + 4 * neg_log (β.1 κ) := by
    rw [map_mul, map_pow, log_mul_nonneg ((map_ne_zero _).mpr p2) (pow_ne_zero _ index_degree), log_pow_nonneg]
    rfl
  have d1 := h3 L Ω F t₀ hB C.X β hg s b commutator_in_r r u ξ S M P (θ + neg_log (β.1 (μ * κ ^ 4)))
    (by linarith [relative_measure_of_cell_submodule μ p2 two_pow_le_ack_three, relative_measure_of_cell_submodule κ drop_first_var_aeval unit_shift_lemma]) p1 hξ fun φ hφ a => by
    have := hc.op _ (h5 Ω F C.X β.1 _ ν G q q' κ μ φ unit_shift_lemma two_pow_le_ack_three pm_identity sc (interleaved_element_construction.2.2.2 30) ⟨hφ.1, hφ.2.1⟩ (hecke_Hv_satisfies_condition φ hφ)) a
    have c2 : (0 : ℝ) < β.1 (μ * κ ^ 4) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr c0))
    rw [← hξ a _ (Submodule.smul_mem _ _ hφ.1), map_smul, smul_eq_mul, map_mul, NNReal.coe_mul] at this
    rwa [Real.exp_add, neg_log, Real.exp_neg, Real.exp_log c2, le_mul_inv_iff₀ c2, mul_comm]
  have d2 := h2 L Ω F t₀ hB C.X β S M p1.model.pre P p1 _ (G 2) (fun j => if ν ≤ j then κ else q' * κ) κ drop_first_var_aeval unit_shift_lemma
    (fun j => ⟨by split_ifs <;> simp [drop_first_var_aeval, q0], by split_ifs <;> simp [unit_shift_lemma, mul_le_one' q_bracket_bound unit_shift_lemma], primrec2_const_second ⟨j, rfl⟩⟩)
    (sc 2 (by simp)).2
  have d3 : ∀ j : Fin (dim (genus_2 Ω F) 2), neg_log (β.1 (if ν ≤ j then κ else q' * κ)) =
      neg_log (β.1 κ) + if j < ν then neg_log (β.1 q') else 0 := fun j => by
    by_cases h : ν ≤ j
    · rw [if_pos h, if_neg h.not_gt, add_zero]
    · rw [if_neg h, if_pos (not_le.mp h), map_mul, log_mul_nonneg ((map_ne_zero _).mpr q0) index_degree, add_comm]
  have two_le_W3_two_pow_2 : ((Finset.univ.filter fun j : Fin (dim (genus_2 Ω F) 2) => j < ν).card : ℝ) ≤ ν := by
    exact_mod_cast (Finset.card_le_card_of_injOn (t := Finset.range ν) Fin.val (fun j hj => by simpa using hj)
      Fin.val_injective.injOn).trans_eq (Finset.card_range ν)
  have complex_sum_le : (dim (genus_2 Ω F) 2 : ℝ) = 3 * γ := by
    rw [dim, Nat.cast_mul, Nat.cast_sub (show 1 ≤ genus_2 Ω F by omega), hγ]
    norm_num
  simp only [d3, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, complex_sum_le] at d2
  refine ⟨S, M, P, p1, ?_⟩
  have derivation_six_is_zero := mul_le_mul two_le_W3_two_pow_2 ev_negation_identity (relative_measure_of_cell_submodule q' q0 q_bracket_bound) (Nat.cast_nonneg ν)
  rw [show (2 * genus_2 Ω F - 2 : ℝ) = 2 * γ by linarith, ← hγ, e1]
  nlinarith [mul_le_mul_of_nonneg_left d1 (show 0 ≤ γ by linarith), mul_le_mul_of_nonneg_left pair_four_eq_neg_2 (show 0 ≤ γ by linarith),
    mul_le_mul_of_nonneg_left pow_four_le_two_pow (show 0 ≤ γ by linarith)]

end bounded_height_framework.scheme_height_bounds.Loc
