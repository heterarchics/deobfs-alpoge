module

public import Proofs.multicomplex_approximation
public import Proofs.covering_chain_existence
import Proofs.step_function_transforms
import Proofs.step_projection_volume
import Proofs.pi_map_submodule_rank
import Proofs.projection_orth_decomp
import Proofs.step_function_integration
import Proofs.sup_convolution_approximation
import Proofs.step_measure_moments
import Proofs.normed_cone_structure
import Proofs.entropy_step_convolution_2
import Proofs.admissible_density_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.scaling_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem truncation_idempotent_on_truncated {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R A : ℕ} (hA : R ≤ A)
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) : (t • u).is_rat_trunc (A : ℝ≥0) = t • u := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  have hRA : (R : ℝ) ≤ A := by exact_mod_cast hA
  obtain ⟨h1, h2⟩ := hu
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ height_of_finite_family_nonneg, neg_mul, div_mul_cancel₀ _ height_of_finite_family_nonneg.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) height_of_finite_family_nonneg

theorem scaled_element_close {y u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) (hud : dist u y ≤ o) :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) (t • y) ≤ 2 * (t * o) + 1 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have hxu : dist (t • y) (t • u) ≤ t * o := by
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have inverse_complexity_factor : dist ((t • y).is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos ((t • y).is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • y).is_rat_trunc (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [truncation_idempotent_on_truncated ht le_rfl hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h4 := dist_triangle4 (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) ((t • y).is_rat_trunc (R : ℝ≥0)) (t • u) (t • y)
  linarith [dist_comm (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) ((t • y).is_rat_trunc (R : ℝ≥0)), dist_comm (t • u) (t • y)]

theorem add_zero_scaling_approximation {x y : w.A.M.F} (hy : y.step_mean = 0) : (x ⊞₂ y).is_rat_of = x.is_rat_of ⊞₂ y := by
  unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
  rw [step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hy, add_zero]

end spectral_character_approximation.scaling_approximation

namespace spectral_character_approximation.sieve_equidistribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.scaling_approximation

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Γ : Type} [Fintype Γ] {k : ℕ}

theorem composite_approximation_error_bound_sieve_equidistribution {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R₀ : ℕ} (ρ : Fin k → ℕ) (z : Fin k → approximation_data_field_sieve_construction w Γ) {o : ℝ}
    (hz : ∀ v, approximable_by_ball (z v) (R / t) o) (h_factorization_2 : ∀ v, approximable_by_ball (perturbed_element_construction (ρ v : ℝ≥0) id (z v)) (R / t) o)
    (hF : approximable_by_ball (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Γ) 1) (R₀ / t) o) :
    corner_distance_structure (to_multilinear_map hν pt t R fun v => perturbed_element_construction (ρ v : ℝ≥0) id (z v))
      (perturbed_element_construction (((∑ v, ρ v : ℕ) : ℝ≥0) / k) id (to_multilinear_map hν pt t R z))
      (10 * (1 + ∑ v, (ρ v : ℝ)) * o + 100 * (1 + ∑ v, (ρ v : ℝ)) / t) := by
  classical
  intro X hX
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have theorem_implies : (0 : ℝ) < k * t := mul_pos transition_matrix_existence height_of_finite_family_nonneg
  set F : w.A.M.F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X with h_theta_zero_linear
  set S : ℝ := ∑ v, (ρ v : ℝ) with h_s_def_2
  set submodule_from_truncated_matrix : ℝ≥0 := ((∑ v, ρ v : ℕ) : ℝ≥0) with scaled_bound_4
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hSn : (submodule_from_truncated_matrix : ℝ) = S := by rw [scaled_bound_4, h_s_def_2]; push_cast; rfl
  have hρ : ∀ v, ((ρ v : ℝ≥0) : ℝ) = (ρ v : ℝ) := fun v => NNReal.coe_natCast _
  choose u hu hud using fun v => hz v X hX
  choose u' hu' h_exists_u using fun v => h_factorization_2 v X hX
  obtain ⟨u₀, h_u0_le_u, h_f_u0⟩ := hF X hX
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have subfield_gen_le : (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Γ) 1).Y X = F := by
    rw [show (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Γ) 1).Y X = (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X from rfl, one_smul]
  have h_perturbed_eq : ∀ v, (perturbed_element_construction (ρ v : ℝ≥0) id (z v)).Y X = (z v).Y X ⊞₂ (ρ v : ℝ≥0) • F := fun v => rfl
  have isderm_implies_homogeneity : F.step_mean = 0 := by
    have h := approximation_data_field_sieve_construction.mean_zero_smul_tower (w := w) (Γ := Γ) 1 X hX
    rwa [one_smul] at h
  have eval_rename_sum_inr_eq_aeval_map : dist (matrix_step_filtration_foundations.trunc_id_of_bounded R₀ (t • F)) (t • F) ≤ 2 * (t * o) + 1 := by
    have h := scaled_element_close ht h_u0_le_u h_f_u0
    rwa [subfield_gen_le] at h
  obtain ⟨c, hcz, h_pair_elim⟩ := spectral_character_approximation.covering_chain_existence.existence_of_covering_chain (w := w) X hX ht R₀
  obtain ⟨D, hD⟩ : ∃ D, D = construct_approximating_family hν t R z X := ⟨_, rfl⟩
  obtain ⟨D'', size_l_bound⟩ : ∃ D, D = construct_approximating_family hν t R (fun v => perturbed_element_construction (ρ v : ℝ≥0) id (z v)) X := ⟨_, rfl⟩
  have h_fixed_point_3 : ∀ v, D.z v = matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have z_def_3 : ∀ v, D''.z v = matrix_step_filtration_foundations.trunc_id_of_bounded R (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) := fun v => by
    rw [size_l_bound]; rfl
  have h_in_radical : D''.g = D.g := by rw [hD, size_l_bound]; rfl
  have hint : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (D.z v ⊞₂ (ρ v : ℝ≥0) • c.z) (D.R v + ρ v * c.R) := by
    intro v
    have h1 := (bounded_at_one_iff).2 (D.int v)
    have h2 := (bounded_at_one_iff).2 (c.int.smul (ρ v))
    have h3 := step_function_is_staircase.box one_pos h1 h2
    rw [← Nat.cast_add] at h3
    exact (bounded_at_one_iff).1 h3
  let D' : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k :=
    { D with z := fun v => D.z v ⊞₂ (ρ v : ℝ≥0) • c.z, R := fun v => D.R v + ρ v * c.R, int := hint }
  have h_weyl_norm : ∀ v, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (D.z v) := fun v => by
    rw [h_fixed_point_3]; exact h_pair_elim _ ((z v).fix X hX) R
  have almost_every : ∀ v, dist (D''.z v) (D'.z v) ≤ (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := by
    intro v
    have e1 := scaled_element_close ht (hu' v) (h_exists_u v)
    have e2 := scaled_element_close ht (hu v) (hud v)
    rw [h_perturbed_eq v] at e1
    have hs : t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F) = t • (z v).Y X ⊞₂ (ρ v : ℝ≥0) • (t • F) := by
      rw [entropy_decomposition_determinant.normed_smul_metric_space.smul_dist_add, smul_smul, smul_smul, mul_comm]
    have bounded_rational_projection_from_linear_map : dist (t • (z v).Y X ⊞₂ (ρ v : ℝ≥0) • (t • F)) (D'.z v) ≤
        (2 * (t * o) + 1) + (ρ v : ℝ) * (2 * (t * o) + 1) := by
      show dist _ (D.z v ⊞₂ (ρ v : ℝ≥0) • c.z) ≤ _
      rw [h_fixed_point_3, hcz]
      refine (entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz _ _ _ _).trans (add_le_add ?_ ?_)
      · rw [dist_comm]; exact e2
      · rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, dist_comm, hρ]
        exact mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map (Nat.cast_nonneg _)
    rw [z_def_3]
    calc _ ≤ dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F))) (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) +
          dist (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) (D'.z v) := dist_triangle _ _ _
      _ ≤ (2 * (t * o) + 1) + ((2 * (t * o) + 1) + (ρ v : ℝ) * (2 * (t * o) + 1)) :=
          add_le_add e1 (by rw [hs]; exact bounded_rational_projection_from_linear_map)
      _ = (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := by ring
  have hsum : ∑ v, dist (D''.z v) (D'.z v) ≤ (2 * k + S) * (2 * (t * o) + 1) := by
    calc _ ≤ ∑ v, (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := Finset.sum_le_sum fun v _ => almost_every v
      _ = (2 * k + S) * (2 * (t * o) + 1) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  obtain ⟨hgcd, -⟩ := existence_special_eigenvector
  have zero_character_bounded_denominator : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hgcd
    norm_num at hgcd
  have moller_column_decomposition := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D'' D' h_in_radical _ zero_character_bounded_denominator
  have height_product_bound_height_invariance_and_dependence := matrix_step_filtration_foundations.eval_adds_linear_combination c D D' rfl h_weyl_norm ρ (fun v => rfl) _ zero_character_bounded_denominator
  have hA : dist (D''.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) (D.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ submodule_from_truncated_matrix • (t • F)) ≤
      (2 * k + 2 * S) * (2 * (t * o) + 1) := by
    have e2 : dist (D'.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) (D.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ submodule_from_truncated_matrix • (t • F)) ≤
        S * (2 * (t * o) + 1) := by
      rw [height_product_bound_height_invariance_and_dependence]
      refine (entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
      rw [dist_self, zero_add, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, hcz, hSn]
      exact mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map hS
    have bounded_height_and_index_main_implication := dist_triangle (D''.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
      (D.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ submodule_from_truncated_matrix • (t • F))
    nlinarith [moller_column_decomposition.trans hsum]
  have h_sieve_weight_2 : (submodule_from_truncated_matrix • (t • F)).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, isderm_implies_homogeneity, mul_zero, mul_zero]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (submodule_from_truncated_matrix / k) • F = ((k : ℝ≥0) * t)⁻¹ • (submodule_from_truncated_matrix • (t • F)) := by
    rw [smul_smul, smul_smul]
    congr 1
    have alternative_bound_from_bundle_holds : (t : ℝ≥0) ≠ 0 := ht.ne'
    have main_result_q_submodule_and_formal_series : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  have hL : (to_multilinear_map hν pt t R fun v => perturbed_element_construction (ρ v : ℝ≥0) id (z v)).Y X =
      ((k : ℝ≥0) * t)⁻¹ • (D''.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of := by rw [size_l_bound]; rfl
  have hR : (perturbed_element_construction (submodule_from_truncated_matrix / k) id (to_multilinear_map hν pt t R z)).Y X =
      ((k : ℝ≥0) * t)⁻¹ • (D.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of ⊞₂ (submodule_from_truncated_matrix / k) • F := by rw [hD]; rfl
  rw [hL, hR, eval2_homogeneous_scaling_compatible_embedding_lifting, ← entropy_decomposition_determinant.normed_smul_metric_space.smul_dist_add, ← add_zero_scaling_approximation h_sieve_weight_2, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
  have hξ : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  rw [hξ]
  have key : ((k : ℝ) * t)⁻¹ * ((2 * k + 2 * S) * (2 * (t * o) + 1)) ≤
      10 * (1 + S) * o + 100 * (1 + S) / t := by
    rw [inv_mul_le_iff₀ theorem_implies]
    have hx : (k : ℝ) * t * (10 * (1 + S) * o + 100 * (1 + S) / t) =
        10 * k * t * (1 + S) * o + 100 * k * (1 + S) := by field_simp
    rw [hx]
    have q_bracket_bound : 0 ≤ (t : ℝ) * o := mul_nonneg height_of_finite_family_nonneg.le ho
    have pm_identity : 0 ≤ S * ((t : ℝ) * o) := mul_nonneg hS q_bracket_bound
    nlinarith [mul_nonneg (sub_nonneg.2 from_membership) pm_identity, mul_nonneg (sub_nonneg.2 from_membership) q_bracket_bound,
      mul_nonneg (sub_nonneg.2 from_membership) hS, mul_nonneg transition_matrix_existence.le q_bracket_bound]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * ((2 * k + 2 * S) * (2 * (t * o) + 1)) :=
        mul_le_mul_of_nonneg_left ((step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _).trans hA) (inv_nonneg.2 theorem_implies.le)
    _ ≤ _ := key

end spectral_character_approximation.sieve_equidistribution
