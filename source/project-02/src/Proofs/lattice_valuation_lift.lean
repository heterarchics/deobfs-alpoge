import Proofs.valuation_reduction_props_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem lattice_axioms_imply_valuation_lift : implies_to_main_conjecture_and_valuation_frame_5 := by
  intro cl index_map_fin2_to_fin7 re computable_pred_nat_le_computable_function_closure_5 h_computable_2 k K _ _ _ _ X s b hb L w M Q r f hw hf hQ hm
  have := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := k) K
  have : Nonempty (Fin s) := ⟨⟨0, by have := hb.two; omega⟩⟩
  have hg (j) : Q j ∈ clamped_quantized_step X b L := hQ.le ⟨j, rfl⟩
  have reg (i j) := (re k K X s b hb w _ (hm i)).2.2.2 (Q j) (hg j).1 (hg j).2.1
  have lin (a : Fin r → k) (j) : (Q j).val (∑ i, a i • f i) = ∑ i, a i * exponential_weight_set Q f i j :=
    (compatibility_condition_extension_data_boundedness.growth_bound_finset_sum cl _ fun i _ => compatibility_condition_extension_data_boundedness.smul cl ⟨(reg i j).1, rfl⟩ (a i)).2
  have mem (a : Fin r → k) : ∑ i, a i • f i ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hm i)
  have hd : degree_2 X ≤ L := by unfold approximation_conditions_one_point_action_gl_transform at hf; omega
  have key (β : Valuation k ℝ≥0) (h1 : β (L.factorial : k) = 1) (a) :
      pairwise_sup_bound (weight_function_sieve_bilinear_intersection_axioms β) X b w (∑ i, a i • f i) = norm_from_origin (weight_function_sieve_bilinear_intersection_axioms β) (exponential_weight_set Q f) (wt (weight_function_sieve_bilinear_intersection_axioms β) b (fun j => (Q j).val X.x) w) a := by
    refine le_antisymm (h_computable_2 k K X s b hb β L w hw hf h1 _ (mem a) _ (Real.iSup_nonneg fun j => mul_nonneg
      (NNReal.coe_nonneg _) (pow_nonneg (Real.iInf_nonneg fun _ => NNReal.coe_nonneg _) _)) fun y hy => ?_)
      (Real.iSup_le (fun j => ?_) ?_)
    · obtain ⟨j, rfl⟩ := hQ.ge hy
      rw [lin]
      exact le_ciSup_of_le (Finite.bddAbove_range _) j le_rfl
    · rw [← lin]
      exact (computable_pred_nat_le_computable_function_closure_5 k K X s b hb β L w hd h1 _ (mem a)).2 _ (hg j).1 (hg j).2.1
    · exact Real.iSup_nonneg fun _ => mul_nonneg (Real.iSup_nonneg fun _ => Real.rpow_nonneg
        (Real.iSup_nonneg fun _ => by positivity) _) (by positivity)
  refine ⟨fun hi => Fintype.linearIndependent_iff.mpr fun a ha => Fintype.linearIndependent_iff.mp hi a ?_,
    fun r' g => ⟨?_, ?_⟩, fun v => ⟨fun j => ?_, fun frame_derivative_formula h1 a => ?_⟩⟩
  · have h1 : (1 : Valuation k ℝ≥0) (L.factorial : k) = 1 :=
      Valuation.one_apply_of_ne_zero (Nat.cast_ne_zero.mpr L.factorial_ne_zero)
    by_contra h
    have h2 := (computable_pred_nat_le_computable_function_closure_5 k K X s b hb 1 L w hd h1 _ (mem a)).1 h
    have h3 (j) : ∑ i, a i * exponential_weight_set Q f i j = 0 := by simpa using congrFun ha j
    rw [key 1 h1 a] at h2
    simp [norm_from_origin, h3, weight_function_sieve_bilinear_intersection_axioms] at h2
  · ext i j
    exact lin _ j
  · ext i j
    simp only [exponential_weight_set, map_sum, Derivation.map_smul]
    exact (compatibility_condition_extension_data_boundedness.growth_bound_finset_sum cl _ fun l _ => compatibility_condition_extension_data_boundedness.smul cl ⟨(reg l j).2, rfl⟩ (g i l)).2
  · obtain ⟨l, hl⟩ := exists_eq_ciInf_of_finite (f := fun l => v ((Q j).val X.x - b l))
    exact ⟨_, pow_ne_zero w (sub_ne_zero.mpr fun h => (hg j).2.1 ⟨l, h.symm⟩), by rw [wt, ← hl, map_pow]⟩
  · obtain ⟨β, hβ⟩ := index_map_fin2_to_fin7 k v fun n => frame_derivative_formula.apply_natCast_le_one (by simp) (by simp)
    rw [hβ] at h1 ⊢
    exact key β (NNReal.coe_eq_one.mp h1) a

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
