import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_main_implication_holds : loc_prop_4 := by
  intro T L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E c C I sp p hE hc hs e l n s hO h
  have hC := T.extended_scheme_structure_instance.def_X
  have n1 := (hE _ e.2).1
  have tuple_x : b.1 (c e.1) ≠ 0 := (zero_le.trans_lt ((hc e).max_distance.2 n1)).ne'
  have c0 : c e.1 ≠ 0 := (map_ne_zero _).mp tuple_x
  have c1 : algebraMap Ω F (c e.1) ≠ 0 := (map_ne_zero _).mpr c0
  have hV := (hc e).verts
  have derivation_pair_in_closure : (C e).m (C e).z = 1 := (hc e).coord ▸ (hc e).mid.1.unit_determinant
  have z0 : (C e).z ≠ 0 := fun h => by simp [h] at derivation_pair_in_closure
  have degree_shifted_map : M.gen X e.1 = (C e).z / X.D (C e).z := by
    rw [reduction_problem_data.gen, if_pos n1, (hc e).coord, div_eq_inv_mul (M.par e.1) (algebraMap Ω F _), ← map_inv₀,
      ← Algebra.smul_def, X.D.map_smul, Algebra.smul_def, Algebra.smul_def,
      mul_div_mul_left _ _ ((map_ne_zero _).mpr (inv_ne_zero c0))]
  obtain ⟨κ, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ : ∃ κ, (M.extend_model_from_indexed_family I sp p).gen X (S.inject_extended_element C e l) = M.gen X e.1 * κ ∧ (C e).m κ = 1 ∧
      ((C e).pt l).to_fin_conversion ((C e).red κ) = 0 := by
    have r1 : (C e).red 1 = 1 := hV.red_one_eq_one ()
    have g1 : ∀ γ ∈ I.extend_system.count_in_N, (M.extend_model_from_indexed_family I sp p).gen X γ = p γ / X.D (p γ) := fun γ h =>
      congrArg (· / _) (if_pos h)
    have g2 : ∀ γ ∉ I.extend_system.count_in_N, (M.extend_model_from_indexed_family I sp p).gen X γ = 1 / X.D (p γ) := fun γ h => congrArg (· / _) (if_neg h)
    rw [degree_shifted_map]
    rcases l with _ | l
    · refine ⟨-1, ?_, by simp, ?_⟩
      · refine (g1 _ ((hs.nodes.2 e _).mpr (.inl rfl))).trans ?_
        rw [hs.inf, X.D.leibniz_inv, smul_eq_mul]
        by_cases h : X.D (C e).z = 0
        · simp [h]
        · field_simp
      · rw [show (C e).red (-1) = -(C e).red 1 from hV.red_neg (i := ()) (by simp), r1, valuation_subring_data_reduced_basis_valuation.valuation_neg_one_eq_zero _ hC.valuation_log_index_multiplicative_height_valuation_decompositio]
    by_cases h : l = 0
    · refine ⟨1, ?_, by simp, by rw [r1, valuation_subring_data_reduced_basis_valuation.height_one_valuation_one _ hC.valuation_log_index_multiplicative_height_valuation_decompositio]⟩
      refine (g1 _ ((hs.nodes.2 e _).mpr (.inr (by rw [h])))).trans ?_
      rw [hs.fin, h]
      simp
    · refine ⟨(C e).z⁻¹, ?_, by simp [derivation_pair_in_closure], ?_⟩
      · refine (g2 _ fun h' => by simpa [h] using (hs.nodes.2 e _).mp h').trans ?_
        rw [hs.fin, map_sub, X.D.map_algebraMap, sub_zero]
        field_simp
      · have := (C e).line.fin l 0
        rw [if_neg h, map_zero, sub_zero] at this
        rw [show (C e).red (C e).z⁻¹ = ((C e).red (C e).z)⁻¹ from hV.red_inv_val_eq_one (i := ()) derivation_pair_in_closure,
          valuation_subring_data_reduced_basis_valuation.valuation_inv_negates _ hC.valuation_log_index_multiplicative_height_valuation_decompositio ((hV.red_ne_zero_iff_val_eq_one (i := ()) derivation_pair_in_closure.le).mp derivation_pair_in_closure),
          show (C e).to_fiber_data.red () (C e).z = (C e).X.x from (hV.frame ()).2, this, neg_zero]
  have m1 := (hc e).mid.2 _ hO
  have double_poly_map := (T.valuation_separation_bound L Ω F t₀ hB X b S M hM e.1 _ _ c0 (hc e).max_distance (hc e).mid).1 _ hO
  have implication_chain_7 := ((hV.cast_zmod_eq_iff_dvd (i := ()) m1 ((hV.ext () _).trans_le (b.b_algebraMap_le_one _))).mpr double_poly_map).trans
    (hV.extend_valuation_algebra_map () _)
  have galois_division_valuation : (C e).m (κ ^ n) ≤ 1 := by simp [degree_formula_local_embedding_approximation]
  have drop_first_var_aeval : (C e).red κ ≠ 0 := (hV.red_ne_zero_iff_val_eq_one (i := ()) degree_formula_local_embedding_approximation.le).mp degree_formula_local_embedding_approximation
  have transfer_integral_closure : (C e).red (s * (M.gen X e.1 * κ) ^ n) =
      algebraMap L (C e).K (e.1.2.val (construct_germ X M n e.1 s)) * (C e).red κ ^ n := by
    rw [mul_pow, ← mul_assoc]
    exact (hV.cast_zmod_mul () _ _ m1 galois_division_valuation).trans (congrArg₂ (· * ·) implication_chain_7 (hV.red_pow_nat (i := ()) degree_formula_local_embedding_approximation.le n))
  change ((C e).pt l).val ((C e).red (s * (M.extend_model_from_indexed_family I sp p).gen X (S.inject_extended_element C e l) ^ n)) ≠ 0
  have approx_zero_diophantine_approximation_main_3 : ((C e).pt l).to_fin_conversion (algebraMap L (C e).K (e.1.2.val (construct_germ X M n e.1 s)) * (C e).red κ ^ n) = 0 := by
    rw [valuation_subring_data_reduced_basis_valuation.valuation_algebra_map_smul _ hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base h, valuation_subring_data_reduced_basis_valuation.valuation_nat_pow_scales _ hC.valuation_log_index_multiplicative_height_valuation_decompositio drop_first_var_aeval, unit_shift_lemma, mul_zero]
  rw [ceiling_quotient_formula, transfer_integral_closure]
  exact (valuation_subring_data_reduced_basis_valuation.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series _ hC (mul_ne_zero ((map_ne_zero _).mpr h) (pow_ne_zero _ drop_first_var_aeval)) (.inr approx_zero_diophantine_approximation_main_3.ge)).mpr approx_zero_diophantine_approximation_main_3

end bounded_height_framework.scheme_height_bounds.Loc
