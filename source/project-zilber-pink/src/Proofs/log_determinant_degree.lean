import Proofs.block_matrix_submodule_transfer

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace number_field_moment_matrix

variable {A : matroid_structure_entropy_decomposition_determinant_3} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : structure_tate_data A F} (valuation_frame_bundle : compatible_basis_structure (ω := ω) B) (e : Basis (integral_data F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

omit valuation_frame_bundle in
theorem log_determinant_bound (he : house_bound_for_basis e) [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 F)) (c : ℝ)
    (hc : ∀ k i, log_house (g k i) ≤ c) :
    Real.log (matrix_max_abs_entry (scaled_repr_matrix e g)) ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by
  have kernel_nonzero : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (block_matrix_lattice_determinant.mahler_measure_nonneg _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × integral_data F) × (ι × integral_data F) => (scaled_repr_matrix e g p.1 p.2).natAbs)
  rw [matrix_max_abs_entry, hp]
  rcases Nat.eq_zero_or_pos (scaled_repr_matrix e g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (coeff_height_bound_number_field_moment_matrix e he g p.1 p.2).trans ?_
  have h3 : house ((g p.1.1 p.2.1 : 𝓞 F) : F) ≤ Real.exp (log_house (g p.1.1 p.2.1)) := by
    rw [log_house, Real.exp_log (by positivity)]
    exact le_max_right _ _
  rw [Real.exp_add, mul_comm (Real.exp c)]
  exact mul_le_mul_of_nonneg_left (h3.trans (Real.exp_le_exp.2 (hc _ _))) (Real.exp_pos _).le

theorem degree_comparison_under_matrix_map (d : entropy_structure A) (he : house_bound_for_basis e) (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ)
    (hS : B.sub_module_closure_inductive S) (hg : Function.Injective g.mulVec) (hc : ∀ k i, log_house (g k i) ≤ c) :
    d.deg (indicator_on_two_labels valuation_frame_bundle e S) / (2 * finrank ℚ F) -
        Fintype.card ι * (c + degree_dependent_constant F + Real.log (1 + Fintype.card ι)) ≤
      d.deg (indicator_on_two_labels valuation_frame_bundle e (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction g) : B.M.Sub ι)) / (2 * finrank ℚ F) := by
  have hD := block_matrix_lattice_determinant.finrank_positive_block_matrix_lattice_determinant (𝔽 := F)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction g) : B.M.Sub ι) = S := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set Y := indicator_on_two_labels valuation_frame_bundle e S
  set D : ℝ := (finrank ℚ F : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ F)) ^ 2
  have hY := transfer_preserves_finite_index valuation_frame_bundle e hS
  have h := d.g_S_bound (scaled_repr_matrix e g) Y hY (injective_mulVec_preserved e hg)
  rw [← map_submodule_commutes_with_transfer valuation_frame_bundle e g S] at h
  have h_measure_bound_3 := matrix_word_quotient_entropy.matrix_form_nonneg (scaled_repr_matrix e g) hY
  have hlg : finite_strict_complete_distance.theta_log_map Y ≤ m * (D + D) := by
    refine (finite_strict_complete_distance.val_strictMono_x.monotone le_top).trans_eq ?_
    rw [finite_strict_complete_distance.rank_top_formula, A.mass, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hc0 : 0 ≤ c := (block_matrix_lattice_determinant.mahler_measure_nonneg _).trans (hc (Classical.arbitrary ι) (Classical.arbitrary ι))
  have h_log_nonneg_29 : 0 ≤ Real.log (matrix_max_abs_entry (scaled_repr_matrix e g)) := Real.log_natCast_nonneg _
  have nonvanishing_log_representation := log_determinant_bound e he g c hc
  have filter_eval_clear_denominator := block_matrix_lattice_determinant.sparse_matrix_log_bound (scaled_repr_matrix e g)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add] at filter_eval_clear_denominator
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := F))
  have hsplit : Real.log (1 + m * (D + D)) ≤ Real.log (1 + m) + Real.log (2 * D) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h_log_d_le_e : 0 ≤ Real.log D := Real.log_nonneg hD1
  have h2D : Real.log (2 * D) ≤ s := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    have := Real.log_two_lt_d9
    nlinarith [sq_nonneg (Real.log D)]
  have hs0 : 0 ≤ s := by positivity
  have H_product_rule : finite_strict_complete_distance.theta_log_map Y * Real.log (matrix_max_abs_entry (scaled_repr_matrix e g)) ≤ m * (D + D) * (c + 8 * s) :=
    mul_le_mul hlg nonvanishing_log_representation h_log_nonneg_29 (by positivity)
  have h_mul_bound : 0 ≤ m * (D + D) := by positivity
  have h_row_support_log_sum : row_support_log_sum (scaled_repr_matrix e g) ≤ m * (D + D) * (Real.log (1 + m) + s) :=
    filter_eval_clear_denominator.trans (mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) h_mul_bound)
  have hr := block_matrix_lattice_determinant.discr_nonneg F
  have hr' : 0 ≤ m * (D + D) * normalized_log_discriminant_algebraic_number_theory_minkowski F := mul_nonneg h_mul_bound hr
  have h2 : (0 : ℝ) < 2 * D := by positivity
  rw [div_sub' h2.ne', div_le_div_iff_of_pos_right h2]
  unfold degree_dependent_constant
  nlinarith

end number_field_moment_matrix

end bounded_height_framework.algebraic_number_theory_minkowski
