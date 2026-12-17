import Proofs.taylor_shift_derivations
import Proofs.infinite_place_shift_bound
import Proofs.homogeneous_poly_house_bounds
import Proofs.integral_point_height_bound
import Proofs.height_bound_nonnegativity

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
open NumberField Polynomial bounded_height_framework.irreducibility_height_bounds.auxiliary_polynomial_system_height_bound_transcendence bounded_height_framework.irreducibility_height_bounds.number_field_height_descent.auxiliary_polynomial_system_height_bound_transcendence
open height_bound_monomial_system (log_house)
open algebraic_number_theory_minkowski (height_bound_constant_def)

theorem exp_growth_bound_number_field_height_descent {F : Type} [Field F] [NumberField F] {j : ℕ}
    (hj : j ≤ Module.finrank ℚ F) : 2 * ((j : ℝ) + 1) ≤ Real.exp (2 * height_bound_constant_def F) := by
  have moller_column_decomposition : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_j_lt_bound : (j : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast hj
  have nonvanishing_log_representation := Real.log_nonneg moller_column_decomposition
  have hr := algebraic_number_theory_minkowski.house_degree_nonneg F
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have e2_intertwining : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  calc 2 * ((j : ℝ) + 1) ≤ 4 * Module.finrank ℚ F := by linarith
    _ ≤ Real.exp 2 * Real.exp (Real.log (Module.finrank ℚ F)) := by
        rw [Real.exp_log (by linarith)]
        exact mul_le_mul_of_nonneg_right e2_intertwining (by linarith)
    _ = Real.exp (2 + Real.log (Module.finrank ℚ F)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 * height_bound_constant_def F) := by
        refine Real.exp_le_exp.2 ?_
        unfold height_bound_constant_def
        linarith

theorem mass_distribution_structure_instance : auxiliary_polynomial_system_height_bound_transcendence := by
  intro a N l F _ _ G s t hD hirr hat
  classical
  have total_coeff_degree := hD.shape.deg
  have hN2 := hD.N2
  have imaginary_part_inequality := hD.a1
  have hN1 : 1 ≤ N := by omega
  have hD1 : atlas_data_structure a N 0 (shear_map (l : F) G) := shift_preserves_degree_condition hD
  have hat_eval_formula : D.eval_polynomial_at_pair (shear_map (l : F) G) t (s + l * t) = 0 := by rw [shift_eval_substitution]; exact hat
  have h_irreducible_image_2 := shift_preserves_irreducibility (algebraMap F (AlgebraicClosure F)) hirr (l : F)
  obtain ⟨j, h_j_def, -, hw⟩ := bounded_height_framework.D.infinite_place_shift_bounds.unit_existence_for_update t (1 : F[X]) one_ne_zero
  have h_j_le_d_plus_one : j ≤ Module.finrank ℚ F := by simpa using h_j_def
  obtain ⟨m, y, hm0, hlm, hy⟩ := algebraic_number_theory_minkowski.scaled_integral_point_existence_conclusion F ((_ : ℕ) × ℕ)
    (G.support.sigma fun i => (G.coeff i).support) (fun p => (G.coeff p.1).coeff p.2)
  have hsum : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support), diophantine_approximation_height_bounds.ht ((G.coeff p.1).coeff p.2) =
      sum_of_coefficient_valuations G := by
    rw [Finset.sum_sigma]
    rfl
  rw [hsum] at hlm hy
  have hfe := algebraic_number_theory_minkowski.field_lower_bound (F := F)
  have height_nonneg : ∀ f : F[X], 0 ≤ bounded_height_framework.D.height_of_univariate_polynomial f := fun f => Finset.sum_nonneg fun _ _ => bounded_height_framework.D.approximation_condition_weighted_triple_approximation.height_nonneg_height_and_house_sum_bounds _
  have h_fixed_in_group : 0 ≤ sum_of_coefficient_valuations G := Finset.sum_nonneg fun i _ => height_nonneg _
  set e_base_sequence : ℝ := sum_of_coefficient_valuations G + 2 * height_bound_constant_def F with h_valuation_adjoin_def
  have hB0 : 0 ≤ e_base_sequence := by rw [h_valuation_adjoin_def]; linarith
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  set S := (algebraMap (𝓞 F) F).range with hS
  set c : F := (m : F) with h_c_def_5
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  have hc : c ≠ 0 := fun h => hm0 (hinj (by rw [map_zero]; exact h))
  have h_mem_filter_3 : c ∈ S := ⟨m, rfl⟩
  have term_bkiknc : house c ≤ Real.exp e_base_sequence := (bounded_height_framework.D.auxiliary_solution_data.house_le_exp_log m).trans (Real.exp_le_exp.2 hlm)
  have h_continuous_on_2 : ∀ i k, c * (G.coeff i).coeff k ∈ S ∧ house (c * (G.coeff i).coeff k) ≤ Real.exp e_base_sequence := by
    intro i k
    by_cases hmem : (⟨i, k⟩ : (_ : ℕ) × ℕ) ∈ G.support.sigma fun i => (G.coeff i).support
    · obtain ⟨hy1, hy2⟩ := hy _ hmem
      have h_w_sigma_eq_one : (y ⟨i, k⟩ : F) = c * (G.coeff i).coeff k := hy1
      rw [← h_w_sigma_eq_one]
      exact ⟨⟨y _, rfl⟩, (bounded_height_framework.D.auxiliary_solution_data.house_le_exp_log _).trans (Real.exp_le_exp.2 hy2)⟩
    · have hz : (G.coeff i).coeff k = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, not_and_or, not_not] at hmem
        rcases hmem with h | h
        · rw [h, coeff_zero]
        · exact h
      rw [hz, mul_zero, h0]
      exact ⟨S.zero_mem, (Real.exp_pos _).le⟩
  have nat_degree_bound_3 : (C (C c) * G).natDegree ≤ N := (natDegree_C_mul_le _ _).trans total_coeff_degree.le
  have h_coeff_mem : ∀ i k, c * ((shear_map (l : F) G).coeff i).coeff k ∈ S ∧
      house (c * ((shear_map (l : F) G).coeff i).coeff k) ≤ (N + 1) * ((2 * (l + 1)) ^ N * Real.exp e_base_sequence) := by
    intro i k
    have h := shift_coeff_ring_membership_and_house_bound (l := l) S nat_degree_bound_3 (Real.exp_pos e_base_sequence).le
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (h_continuous_on_2 i k).1)
      (fun i k => by rw [coeff_C_mul, coeff_C_mul]; exact (h_continuous_on_2 i k).2) i k
    rwa [shear_multiplicative, eval_maps_constant, coeff_C_mul, coeff_C_mul] at h
  set wronskian_valuation_bounds := shear_map (l : F) G with wronskian_valuation_bounds_2
  have h_last_component_9 := hD1.shape.deg
  have h_monic := hD1.shape.monic
  set r : F := -(j : F) with hr
  set quasi_regular_sequence : F[X][X] := (wronskian_valuation_bounds.map (shift r)).scaleRoots (C c) with hGf
  have hDf : atlas_data_structure a N 0 quasi_regular_sequence := scaleRoots_preserves_degree_condition (main_structure_preserved_under_polynomial_shift hD1 r) hc
  have h_deg : ∀ i k, (quasi_regular_sequence.coeff i).coeff k = (taylor r (wronskian_valuation_bounds.coeff i)).coeff k * c ^ (N - i) := by
    intro i k
    rw [hGf, coeff_scaleRoots, coeff_map, natDegree_map_eq_of_injective (coset_translation_injective r), h_last_component_9, ← C_pow,
      coeff_mul_C, shift_coeff_2]
  have hfac : ∀ i k, i < N → (quasi_regular_sequence.coeff i).coeff k = (taylor r (C c * wronskian_valuation_bounds.coeff i)).coeff k * c ^ (N - i - 1) := by
    intro i k hi
    have hp : c ^ (N - i) = c * c ^ (N - i - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h_deg, taylor_mul, taylor_C, coeff_C_mul, hp]
    ring
  have hrS : r ∈ S := S.neg_mem (natCast_mem S j)
  have hint' : ∀ i k, (quasi_regular_sequence.coeff i).coeff k ∈ S := by
    intro i k
    rcases lt_trichotomy i N with hi | hi | hi
    · rw [hfac i k hi]
      refine S.mul_mem (taylor_coeff_in_subring S hrS (fun n => ?_) k) (S.pow_mem h_mem_filter_3 _)
      rw [coeff_C_mul]
      exact (h_coeff_mem i n).1
    · have h1 : wronskian_valuation_bounds.coeff i = 1 := by rw [hi, ← h_last_component_9]; exact h_monic.coeff_natDegree
      rw [h_deg, h1, taylor_one, hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · rw [h_deg, coeff_eq_zero_of_natDegree_lt (p := wronskian_valuation_bounds) (n := i) (by omega), map_zero, coeff_zero, zero_mul]
      exact S.zero_mem
  set sl2_triple_module_conversion : ℝ := (N + 1) * ((2 * (l + 1)) ^ N * Real.exp e_base_sequence) with hB1
  have h_sl2_conversion_nonneg : 0 ≤ sl2_triple_module_conversion := by positivity
  have h_coeff_bound_2 : ∀ i k, i < N → house ((quasi_regular_sequence.coeff i).coeff k) ≤
      ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * sl2_triple_module_conversion) * Real.exp e_base_sequence ^ (N - 1) := by
    intro i k hi
    rw [hfac i k hi]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · refine taylor_coeff_house_bound ?_ h_sl2_conversion_nonneg (fun n => ?_) j k
      · exact (natDegree_C_mul_le _ _).trans ((hD1.shape.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      · rw [coeff_C_mul]
        exact (h_coeff_mem i n).2
    · refine (house_pow _ _).le.trans ((pow_le_pow_left₀ (house_nonneg _) term_bkiknc _).trans ?_)
      exact pow_le_pow_right₀ (Real.one_le_exp hB0) (by omega)
  set X : ℝ := sum_of_coefficient_valuations G + Real.log (l + 1) + height_bound_constant_def F with hX
  have h_log_nonneg_9 : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  have hX1 : 1 ≤ X := by rw [hX]; linarith
  have hbase : lift_to_extended_index a N 1 = 30 * a * N ^ 2 * 1 := by unfold lift_to_extended_index; push_cast; ring
  have h_ceil_bound_2 : (1 : ℝ) ≤ a := by exact_mod_cast imaginary_part_inequality
  have h_reduction_bound : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hPR : (0 : ℝ) ≤ a * N := by positivity
  have scalar_point_eq_zero : (N : ℝ) ≤ a * N := by nlinarith
  have h_growth_bound_4 : 9 * ((a : ℝ) * N) ≤ lift_to_extended_index a N 1 ^ 3 := by
    have hb1 : 9 * ((a : ℝ) * N) ≤ lift_to_extended_index a N 1 := by rw [hbase]; nlinarith
    have h_lift_ge_one : (1 : ℝ) ≤ lift_to_extended_index a N 1 := by linarith
    exact hb1.trans (le_self_pow₀ h_lift_ge_one (by norm_num))
  set E : ℝ := a * N + a * N * (2 * height_bound_constant_def F) + N + N * (1 + Real.log (l + 1)) + N * e_base_sequence with hE
  have h_eval_ne_prob : E ≤ 9 * ((a : ℝ) * N) * X := by
    have hfX : height_bound_constant_def F ≤ X := by rw [hX]; linarith
    have h_le_bound : Real.log ((l : ℝ) + 1) ≤ X := by rw [hX]; linarith
    have h_mul_le_9 : sum_of_coefficient_valuations G ≤ X := by rw [hX]; linarith
    have ceiling_quotient_formula : (a : ℝ) * N * 1 ≤ a * N * X := mul_le_mul_of_nonneg_left hX1 hPR
    have degree_formula_local_embedding_approximation : (a : ℝ) * N * height_bound_constant_def F ≤ a * N * X := mul_le_mul_of_nonneg_left hfX hPR
    have unit_shift_lemma : (N : ℝ) * X ≤ a * N * X := mul_le_mul_of_nonneg_right scalar_point_eq_zero (by linarith)
    have pair_four_eq_neg_2 : (N : ℝ) * 1 ≤ N * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
    have pair_five_eq_inv : (N : ℝ) * Real.log (l + 1) ≤ N * X := mul_le_mul_of_nonneg_left h_le_bound (by linarith)
    have bounded_isotropic_set_cardinality : (N : ℝ) * sum_of_coefficient_valuations G ≤ N * X := mul_le_mul_of_nonneg_left h_mul_le_9 (by linarith)
    have ackermann_7_realization : (N : ℝ) * height_bound_constant_def F ≤ N * X := mul_le_mul_of_nonneg_left hfX (by linarith)
    rw [hE, h_valuation_adjoin_def]
    nlinarith
  have H_product_rule : ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * sl2_triple_module_conversion) * Real.exp e_base_sequence ^ (N - 1) ≤
      Real.exp (lift_to_extended_index a N 1 ^ 3 * X) := by
    have e1 : ((a * N : ℕ) : ℝ) + 1 ≤ Real.exp (a * N) := by
      have := Real.add_one_le_exp ((a * N : ℕ) : ℝ)
      push_cast at this ⊢
      exact this
    have e2 : (2 * ((j : ℝ) + 1)) ^ (a * N) ≤ Real.exp (a * N * (2 * height_bound_constant_def F)) := by
      have h := pow_le_pow_left₀ (by positivity) (exp_growth_bound_number_field_height_descent h_j_le_d_plus_one) (a * N)
      rw [← Real.exp_nat_mul] at h
      push_cast at h
      exact h
    have eval_rename_sum_inr_eq_aeval_map : (N : ℝ) + 1 ≤ Real.exp N := Real.add_one_le_exp _
    have bounded_rational_projection_from_linear_map : (2 * ((l : ℝ) + 1)) ^ N ≤ Real.exp (N * (1 + Real.log (l + 1))) := by
      have h2 : 2 * ((l : ℝ) + 1) ≤ Real.exp (1 + Real.log (l + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact mul_le_mul_of_nonneg_right he1 (by positivity)
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) h2 N
    have bounded_height_and_index_main_implication : Real.exp e_base_sequence * Real.exp e_base_sequence ^ (N - 1) = Real.exp (N * e_base_sequence) := by
      rw [← pow_succ', Nat.sub_add_cancel hN1, Real.exp_nat_mul]
    calc ((a * N : ℕ) + 1) * ((2 * (j + 1)) ^ (a * N) * sl2_triple_module_conversion) * Real.exp e_base_sequence ^ (N - 1)
        = (((a * N : ℕ) : ℝ) + 1) * (2 * ((j : ℝ) + 1)) ^ (a * N) * ((N : ℝ) + 1) * (2 * ((l : ℝ) + 1)) ^ N *
            (Real.exp e_base_sequence * Real.exp e_base_sequence ^ (N - 1)) := by
          rw [hB1]
          ring
      _ ≤ Real.exp (a * N) * Real.exp (a * N * (2 * height_bound_constant_def F)) * Real.exp N *
            Real.exp (N * (1 + Real.log (l + 1))) * Real.exp (N * e_base_sequence) := by
          rw [bounded_height_and_index_main_implication]
          gcongr
      _ = Real.exp E := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (lift_to_extended_index a N 1 ^ 3 * X) := by
          refine Real.exp_le_exp.2 (h_eval_ne_prob.trans ?_)
          exact mul_le_mul_of_nonneg_right h_growth_bound_4 (by linarith)
  have h_nonneg_product_18 : 0 ≤ lift_to_extended_index a N 1 ^ 3 * X := by
    have : (0 : ℝ) ≤ lift_to_extended_index a N 1 := by rw [hbase]; positivity
    exact mul_nonneg (pow_nonneg this 3) (by linarith)
  have h_aux_5 : ∀ i k, house ((quasi_regular_sequence.coeff i).coeff k) ≤ Real.exp (lift_to_extended_index a N 1 ^ 3 * X) := by
    intro i k
    rcases lt_or_ge i N with hi | hi
    · exact (h_coeff_bound_2 i k hi).trans H_product_rule
    · have h1 : house ((quasi_regular_sequence.coeff i).coeff k) ≤ 1 := by
        rw [h_deg]
        rcases eq_or_lt_of_le hi with hi | hi
        · have h1 : wronskian_valuation_bounds.coeff i = 1 := by rw [← hi, ← h_last_component_9]; exact h_monic.coeff_natDegree
          rw [h1, taylor_one, ← hi, Nat.sub_self, pow_zero, mul_one, coeff_C]
          split_ifs
          · rw [← Nat.cast_one (R := F), bounded_height_framework.D.house_coe_nat_eq_self, Nat.cast_one]
          · rw [h0]
            norm_num
        · rw [coeff_eq_zero_of_natDegree_lt (p := wronskian_valuation_bounds) (n := i) (by omega), map_zero, coeff_zero, zero_mul, h0]
          norm_num
      exact h1.trans (Real.one_le_exp h_nonneg_product_18)
  have hlift : quasi_regular_sequence ∈ lifts (mapRingHom (algebraMap (𝓞 F) F)) := by
    refine (lifts_iff_coeff_lifts quasi_regular_sequence).2 fun i => ?_
    obtain ⟨q, hq⟩ := (mem_lifts (quasi_regular_sequence.coeff i)).1 ((lifts_iff_coeff_lifts _).2 fun k => RingHom.mem_range.1 (hint' i k))
    exact ⟨q, hq⟩
  obtain ⟨index_type_b_index_type_construction, coeff_zero_ne⟩ := (mem_lifts quasi_regular_sequence).1 hlift
  have bound_monotone_exponent : up index_type_b_index_type_construction = quasi_regular_sequence := coeff_zero_ne
  have inj_on_pt : Function.Injective (mapRingHom (algebraMap (𝓞 F) F)) := map_injective _ hinj
  have h_degree_cond : weighted_shape_condition a N index_type_b_index_type_construction := by
    have hs := hDf.shape
    rw [← coeff_zero_ne] at hs
    refine ⟨monic_of_injective inj_on_pt hs.monic, ?_, fun i => ?_⟩
    · rw [← natDegree_map_eq_of_injective inj_on_pt index_type_b_index_type_construction]
      exact hs.deg
    · have h := hs.wt i
      rw [coeff_map, coe_mapRingHom, natDegree_map_eq_of_injective hinj] at h
      exact h
  set ι := algebraMap F (AlgebraicClosure F) with hι
  have hcomm : (mapRingHom ι).comp (shift r) = (shift (ι r)).comp (mapRingHom ι) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, coe_mapRingHom, shift_coeff_2, map_taylor]
  have is_unit_preserved_under_ring_map : quasi_regular_sequence.map (mapRingHom ι) = ((wronskian_valuation_bounds.map (mapRingHom ι)).map (shift (ι r))).scaleRoots (C (ι c)) := by
    have hlc : (mapRingHom ι) (wronskian_valuation_bounds.map (shift r)).leadingCoeff ≠ 0 := by
      rw [(h_monic.map (shift r)).leadingCoeff, map_one]
      exact one_ne_zero
    rw [hGf, map_scaleRoots _ _ _ hlc, Polynomial.map_map, hcomm, ← Polynomial.map_map, coe_mapRingHom, map_C]
  have kernel_nonzero_result : Irreducible (quasi_regular_sequence.map (mapRingHom ι)) := by
    rw [is_unit_preserved_under_ring_map]
    exact scale_root_preserves_irreducible (irreducible_preserved_under_shift h_irreducible_image_2 _)
      (Polynomial.isUnit_C.2 (Ne.isUnit ((map_ne_zero ι).2 hc)))
  have existence_special_eigenvector : D.eval_polynomial_at_pair quasi_regular_sequence (t + j) (c * (s + l * t)) = 0 := by
    have witt_vector_prop_2 : shift r (C (s + l * t)) = C (s + l * t) := taylor_C r _
    have h_prob_bound : (wronskian_valuation_bounds.eval (C (s + l * t))).eval t = 0 := hat_eval_formula
    show (quasi_regular_sequence.eval (C (c * (s + l * t)))).eval (t + j) = 0
    rw [hGf, C_mul, scaleRoots_eval_mul, eval_map, ← witt_vector_prop_2, eval₂_at_apply, eval_mul, shift_coeff_2, taylor_eval, hr,
      add_neg_cancel_right, h_prob_bound, mul_zero]
  refine ⟨index_type_b_index_type_construction, j, c * (s + l * t), h_degree_cond, bound_monotone_exponent ▸ hDf, bound_monotone_exponent ▸ kernel_nonzero_result, fun i k => ?_, bound_monotone_exponent ▸ existence_special_eigenvector, h_j_le_d_plus_one, fun φ => ?_⟩
  · have boolean_component_weight : (((index_type_b_index_type_construction.coeff i).coeff k : 𝓞 F) : F) = (quasi_regular_sequence.coeff i).coeff k := by
      rw [← bound_monotone_exponent]
      simp only [up, coeff_map, coe_mapRingHom]
    refine bounded_height_framework.D.auxiliary_solution_data.mahler_measure_log_bound _ h_nonneg_product_18 ?_
    rw [boolean_component_weight]
    exact h_aux_5 i k
  · have h := hw (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h

end bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
