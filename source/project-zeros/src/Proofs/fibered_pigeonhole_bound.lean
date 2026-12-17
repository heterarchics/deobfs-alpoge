module

public import Proofs.approximation_transfer_2
public import Proofs.mapped_points_distance_bound
import Proofs.truncation_vanishing

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.scaled_lattice_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open matrix_word_data truncation_vanishing_and_scaled_approximation

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem fibered_pigeonhole_bound {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]
    {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_matrix_eq : Fintype.card σ * R' ≤ R)
    (z : Fin k → ∀ α, approximation_data_field_sieve_construction w (Γ' α)) {o : ℝ} (hz : ∀ v α, approximable_by_ball (z v α) (R' / t) o) :
    corner_distance_structure (to_multilinear_map hν pt t R fun v => approximation_data_field_sieve_construction.iInf_mem_x (z v)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => to_multilinear_map hν pt t R' fun v => z v α)
      ((2 * o + 22 / t) * Fintype.card σ) := by
  intro X hX
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  have zero_character_bounded_denominator : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have hg := existence_special_eigenvector.1
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  have proper_analytic_action_4 : ∀ α, uniform_random_variable fun o => X o α := fun α =>
    composition_preserves_property_predicate_height_bounds matrix_word_data.prod_fst_is_valid _ (composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (Equiv.piSplitAt α Γ')) X hX)
  choose u hu hud using fun v α => hz v α (fun o => X o α) (proper_analytic_action_4 α)
  set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq
  set n : ℕ := Fintype.card σ with hn
  set a : Fin k → σ → w.A.M.F := fun v α => (z v α).Y fun o => X o α with ha
  set approximation_step_frobenius_approximation_convergence : Fin k → σ → w.A.M.F := fun v α => matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • a v α) with shifted_arg_dist_bound
  have almost_every : ∀ v α, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (approximation_step_frobenius_approximation_convergence v α) R' := fun v α => matrix_step_filtration_foundations.trunc_satisfies_bound R' _
  have hfix : ∀ v α, stabilizer_of_coloring (fun o => X o α) (approximation_step_frobenius_approximation_convergence v α) := fun v α =>
    rounding_preserves (scalar_mult_preserves_vanishing ((z v α).fix _ (proper_analytic_action_4 α)) t) R'
  set F : σ → w.A.M.F := fun α => (build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v))
    (shear_rows_pairwise_independent hν) (fun v => approximation_step_frobenius_approximation_convergence v α) R' (fun v => almost_every v α)).mk_step_function_data.support_pair q with hF
  set def_weighted_class := construct_approximating_family hν t R (fun v => approximation_data_field_sieve_construction.iInf_mem_x (z v)) X with hDL
  have hlen : (Finset.univ : Finset σ).toList.length = n := by rw [Finset.length_toList, Finset.card_univ]
  have hS : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (((Finset.univ : Finset σ).toList.map (approximation_step_frobenius_approximation_convergence v)).foldr (· ⊞₂ ·) 0)
      ((Finset.univ : Finset σ).toList.length * R') := fun v => list_foldr_approx_scale _ (almost_every v)
  set nonvanishing_product_condition_index_type := build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
    (fun v => ((Finset.univ : Finset σ).toList.map (approximation_step_frobenius_approximation_convergence v)).foldr (· ⊞₂ ·) 0)
    ((Finset.univ : Finset σ).toList.length * R') hS with h_last_hyp_2
  have g_eq_3 : def_weighted_class.g = nonvanishing_product_condition_index_type.g := by rw [hDL, h_last_hyp_2]; rfl
  have z_not_in_lattice : ∀ v, def_weighted_class.z v = matrix_step_filtration_foundations.trunc_id_of_bounded R (t • span_of_finset_pairwise Finset.univ (a v)) := fun v => by rw [hDL]; rfl
  have h_witness_3 : ∀ v, nonvanishing_product_condition_index_type.z v = span_of_finset_pairwise Finset.univ (approximation_step_frobenius_approximation_convergence v) := fun v => by rw [h_last_hyp_2]; rfl
  have c1 : dist (def_weighted_class.mk_step_function_data.support_pair q) (nonvanishing_product_condition_index_type.mk_step_function_data.support_pair q) ≤ k * (n * (2 * (t * o) + 3)) := by
    refine (matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances def_weighted_class nonvanishing_product_condition_index_type g_eq_3 q zero_character_bounded_denominator).trans ?_
    calc _ ≤ ∑ _v : Fin k, ((n : ℝ) * (2 * (t * o) + 3)) := Finset.sum_le_sum fun v _ => by
          rw [z_not_in_lattice, h_witness_3]
          have bound_applied : (Finset.univ : Finset σ).card * R' ≤ R := by rw [Finset.card_univ]; exact h_matrix_eq
          have := finset_approx_dist_bound (R := R) (R' := R') (Finset.univ : Finset σ) ht bound_applied
            (u := u v) (a := a v) (fun α => hu v α) (fun α => hud v α)
          rw [Finset.card_univ] at this
          exact this
      _ = k * (n * (2 * (t * o) + 3)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have c2 : dist (nonvanishing_product_condition_index_type.mk_step_function_data.support_pair q) (span_of_finset_pairwise Finset.univ F) ≤ 10 * k * n := by
    have := multi_dim_approx_dist_bound hν existence_special_eigenvector hX almost_every hfix (Finset.univ : Finset σ).toList (Finset.nodup_toList _)
      ((Finset.univ : Finset σ).toList.length * R') hS
    refine this.trans (le_of_eq ?_)
    rw [hlen]
  have hY : (to_multilinear_map hν pt t R fun v => approximation_data_field_sieve_construction.iInf_mem_x (z v)).Y X = ((k : ℝ≥0) * t)⁻¹ • (def_weighted_class.mk_step_function_data.support_pair q).is_rat_of := rfl
  have hY' : (approximation_data_field_sieve_construction.iInf_mem_x fun α => to_multilinear_map hν pt t R' fun v => z v α).Y X =
      span_of_finset_pairwise Finset.univ fun α => ((k : ℝ≥0) * t)⁻¹ • (F α).is_rat_of := rfl
  rw [hY, hY', ← scalar_mul_sum_commutes, ← commutes_with_finset_sum, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have matrix_divisibility_implies_subspace_preservation := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm (def_weighted_class.mk_step_function_data.support_pair q) (span_of_finset_pairwise Finset.univ F)
  have h_in_base_range : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  rw [h_in_base_range]
  have theorem_implies : (0 : ℝ) < k * t := mul_pos transition_matrix_existence height_of_finite_family_nonneg
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (n * (2 * (t * o) + 3)) + 10 * k * n) :=
        mul_le_mul_of_nonneg_left (matrix_divisibility_implies_subspace_preservation.trans ((dist_triangle _ _ _).trans (add_le_add c1 c2)))
          (inv_nonneg.mpr theorem_implies.le)
    _ = (2 * o + 13 / t) * n := by field_simp; ring
    _ ≤ (2 * o + 22 / t) * n := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
        have : (13 : ℝ) / t ≤ 22 / t := div_le_div_of_nonneg_right (by norm_num) height_of_finite_family_nonneg.le
        linarith

end spectral_character_approximation.scaled_lattice_approximation
