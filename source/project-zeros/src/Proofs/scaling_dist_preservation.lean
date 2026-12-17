module

public import Proofs.multicomplex_approximation
import Proofs.sl2_approximation
import Proofs.step_projection_volume
import Proofs.one_point_embedding_data
import Proofs.bounded_step_function_props
import Proofs.projection_orth_decomp
import Proofs.step_function_integration
import Proofs.sup_convolution_approximation
import Proofs.step_function_operations
import Proofs.normed_cone_structure
import Proofs.admissible_density_projection
import Proofs.ball_truncation_lattice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.distance_combined_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace filtration_vanishing_and_bilinear_bound

theorem membership_scaled_preserved {Γ : Type} {Z : product_finite_type → Γ} {y : w.A.M.F} (h : stabilizer_of_coloring Z y) (A : ℕ) (c : ℝ≥0) :
    stabilizer_of_coloring Z (matrix_step_filtration_foundations.trunc_id_of_bounded A (c • y)) := by
  intro g hg
  have e : g • y = y := h g hg
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e ⊢
  have e2 : w.A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g (c • y) = c • y := by rw [admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul, e]
  calc w.A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g (matrix_step_filtration_foundations.trunc_id_of_bounded A (c • y))
      = matrix_step_filtration_foundations.trunc_id_of_bounded A (w.A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g (c • y)) := embedding_weighted_sum_approximation.truncation_commutes_with_hom _ _ A _
    _ = matrix_step_filtration_foundations.trunc_id_of_bounded A (c • y) := by rw [e2]

theorem scaling_distance_bound {x p : w.A.M.F} {A : ℕ} (hp : step_function_threshold_probabilistic_independence_bounds p (A : ℝ)) {e : ℝ}
    (h : dist x p ≤ e) : dist (matrix_step_filtration_foundations.trunc_id_of_bounded A x) p ≤ e + 1 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have h1 : dist (x.is_rat_trunc (A : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded A x) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos (x.is_rat_trunc (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hp' : step_function_threshold_probabilistic_independence_bounds p ((A : ℝ≥0) : ℝ) := by simpa using hp
  have hc : p.is_rat_trunc (A : ℝ≥0) = p := step_function_threshold_probabilistic_independence_bounds.norm_bound_idempotent hp'
  have h2 : dist (x.is_rat_trunc (A : ℝ≥0)) p ≤ dist x p := by
    calc dist (x.is_rat_trunc (A : ℝ≥0)) p = dist (x.is_rat_trunc (A : ℝ≥0)) (p.is_rat_trunc (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x p := by simpa using (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (A : ℝ≥0)).dist_le_mul x p
  calc dist (matrix_step_filtration_foundations.trunc_id_of_bounded A x) p ≤ dist (matrix_step_filtration_foundations.trunc_id_of_bounded A x) (x.is_rat_trunc (A : ℝ≥0)) + dist (x.is_rat_trunc (A : ℝ≥0)) p :=
        dist_triangle _ _ _
    _ ≤ e + 1 := by rw [dist_comm (matrix_step_filtration_foundations.trunc_id_of_bounded A x)]; linarith

theorem norm_additive (x y : w.A.M.F) : (x ⊞₂ y).is_rat_of = x.is_rat_of ⊞₂ y.is_rat_of := by
  show (x ⊞₂ y).translate_step (-(x ⊞₂ y).step_mean) = x.translate_step (-x.step_mean) ⊞₂ y.translate_step (-y.step_mean)
  rw [step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity x (y.translate_step _), step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity y x,
    step_function_structure_entropy_decomposition_determinant.step_add_compose, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
  congr 1
  ring

end filtration_vanishing_and_bilinear_bound

theorem dist_combined_bound {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t)
    {R R' : ℕ} {ξ : Fin k → approximation_data_field_sieve_construction w Γ} {y : Fin k → approximation_data_field_sieve_construction w Δ} {o : ℝ} (hξ : ∀ v, approximable_by_ball (ξ v) (R / t) o)
    (hy : ∀ v, approximable_by_ball (y v) (R' / t) o) {B : product_finite_type → Γ} {X : product_finite_type → Δ} (hBX : uniform_random_variable (shifted_pair B X)) :
    dist ((to_multilinear_map hν pt t R ξ).Y B ⊞₂ (to_multilinear_map hν pt t R' y).Y X)
      ((to_multilinear_map hν pt t (R + R') fun v =>
        add (preimage_2 Prod.fst prod_fst_is_valid (ξ v)) (preimage_2 Prod.snd prod_snd_is_valid (y v))).Y (shifted_pair B X)) ≤
      4 * o + 44 / t := by
  classical
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  have t_ne_zero : (t : ℝ) ≠ 0 := height_of_finite_family_nonneg.ne'
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  have h_zero_ne_k : (k : ℝ) ≠ 0 := transition_matrix_existence.ne'
  have theorem_implies : (0 : ℝ) < k * t := mul_pos transition_matrix_existence height_of_finite_family_nonneg
  have hB : uniform_random_variable B := uniform_random_variable.comp hBX (prod_fst_is_valid (Γ := Γ) (Φ := Δ))
  have hX : uniform_random_variable X := uniform_random_variable.comp hBX (prod_snd_is_valid (Φ := Γ) (Γ := Δ))
  choose u hu hud using fun v => hξ v B hB
  choose u' hu' h_exists_u using fun v => hy v X hX
  have e1 : ∀ A : ℕ, (t : ℝ) * ((A : ℝ) / t) = A := fun A => by field_simp
  have hp : ∀ v, step_function_threshold_probabilistic_independence_bounds (t • u v) (R : ℝ) := fun v => by
    have h := (hu v).smul t
    rwa [e1] at h
  have hp' : ∀ v, step_function_threshold_probabilistic_independence_bounds (t • u' v) (R' : ℝ) := fun v => by
    have h := (hu' v).smul t
    rwa [e1] at h
  have hpp : ∀ v, step_function_threshold_probabilistic_independence_bounds (t • u v ⊞₂ t • u' v) ((R + R' : ℕ) : ℝ) := fun v => by
    push_cast
    exact (hp v).box (hp' v)
  have hx : ∀ v, dist (t • (ξ v).Y B) (t • u v) ≤ t * o := fun v => by
    rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    exact mul_le_mul_of_nonneg_left (hud v) t.2
  have hx' : ∀ v, dist (t • (y v).Y X) (t • u' v) ≤ t * o := fun v => by
    rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    exact mul_le_mul_of_nonneg_left (h_exists_u v) t.2
  have ha : ∀ v, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y B)) (t • u v) ≤ t * o + 1 := fun v =>
    filtration_vanishing_and_bilinear_bound.scaling_distance_bound (hp v) (hx v)
  have hb : ∀ v, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (y v).Y X)) (t • u' v) ≤ t * o + 1 := fun v =>
    filtration_vanishing_and_bilinear_bound.scaling_distance_bound (hp' v) (hx' v)
  have hc : ∀ v, dist (matrix_step_filtration_foundations.trunc_id_of_bounded (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) (t • u v ⊞₂ t • u' v) ≤
      2 * (t * o) + 1 := fun v => by
    apply filtration_vanishing_and_bilinear_bound.scaling_distance_bound (hpp v)
    rw [normed_smul_metric_space.smul_dist_add]
    calc _ ≤ dist (t • (ξ v).Y B) (t • u v) + dist (t • (y v).Y X) (t • u' v) := normed_smul_metric_space.op_lipschitz _ _ _ _
      _ ≤ 2 * (t * o) := by linarith [hx v, hx' v]
  have almost_every : ∀ v, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y B) ⊞₂ matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (y v).Y X))
      (matrix_step_filtration_foundations.trunc_id_of_bounded (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) ≤ 4 * (t * o) + 3 := fun v => by
    have h1 := normed_smul_metric_space.op_lipschitz (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y B)) (matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (y v).Y X))
      (t • u v) (t • u' v)
    have h2 := dist_triangle (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y B) ⊞₂ matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (y v).Y X))
      (t • u v ⊞₂ t • u' v) (matrix_step_filtration_foundations.trunc_id_of_bounded (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X)))
    rw [dist_comm (t • u v ⊞₂ t • u' v)] at h2
    linarith [ha v, hb v, hc v]
  have hA : ∀ v, stabilizer_of_coloring B (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y B)) := fun v =>
    filtration_vanishing_and_bilinear_bound.membership_scaled_preserved ((ξ v).fix B hB) R t
  have h_last_mul_zero : ∀ v, stabilizer_of_coloring X (matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (y v).Y X)) := fun v =>
    filtration_vanishing_and_bilinear_bound.membership_scaled_preserved ((y v).fix X hX) R' t
  have hs : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y B) ⊞₂ matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (y v).Y X)) (R + R') :=
    fun v => matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.bounded_step_additive (matrix_step_filtration_foundations.trunc_satisfies_bound R _) (matrix_step_filtration_foundations.trunc_satisfies_bound R' _)
  have zero_character_bounded_denominator : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have f1 : pt.1 = 0 := by exact_mod_cast h1
    have f2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := existence_special_eigenvector.1
    rw [f1, f2] at hg
    simp at hg
  set node_field_element : Fin k → approximation_data_field_sieve_construction w (Γ × Δ) := fun v =>
    add (preimage_2 Prod.fst prod_fst_is_valid (ξ v)) (preimage_2 Prod.snd prod_snd_is_valid (y v))
  have eval_sum_result : dist ((build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
        (fun v => matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y B) ⊞₂ matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (y v).Y X)) (R + R') hs).mk_step_function_data.support_pair
          ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((construct_approximating_family hν t R ξ B).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
        (construct_approximating_family hν t R' y X).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k :=
    matrix_word_data.dist_triangle_inequality_multicomplex hν existence_special_eigenvector hBX (fun v => matrix_step_filtration_foundations.trunc_satisfies_bound R _) (fun v => matrix_step_filtration_foundations.trunc_satisfies_bound R' _) hs
      hA h_last_mul_zero
  have moller_column_decomposition := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances (build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v))
    (shear_rows_pairwise_independent hν) (fun v => matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y B) ⊞₂ matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (y v).Y X)) (R + R') hs)
    (construct_approximating_family hν t (R + R') node_field_element (shifted_pair B X)) rfl ((pt.1 : ℚ), (pt.2 : ℚ)) zero_character_bounded_denominator
  have hz : ∀ v, (construct_approximating_family hν t (R + R') node_field_element (shifted_pair B X)).z v =
      matrix_step_filtration_foundations.trunc_id_of_bounded (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X)) := fun v => rfl
  have norm_nonneg_z : ∀ v, (build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
      (fun v => matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y B) ⊞₂ matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (y v).Y X)) (R + R') hs).z v =
      matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y B) ⊞₂ matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (y v).Y X) := fun v => rfl
  simp only [hz, norm_nonneg_z] at moller_column_decomposition
  have modular_difference_expression_derivative : ∑ v, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y B) ⊞₂ matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (y v).Y X))
      (matrix_step_filtration_foundations.trunc_id_of_bounded (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) ≤ k * (4 * (t * o) + 3) := by
    calc _ ≤ ∑ _v : Fin k, (4 * ((t : ℝ) * o) + 3) := Finset.sum_le_sum fun v _ => almost_every v
      _ = k * (4 * (t * o) + 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set product_term_definition := (construct_approximating_family hν t R ξ B).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))
  set zmod_two := (construct_approximating_family hν t R' y X).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))
  set parameter_bundle_sections := (construct_approximating_family hν t (R + R') node_field_element (shifted_pair B X)).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))
  set weight_triangle_ineq := (build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
    (fun v => matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y B) ⊞₂ matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (y v).Y X)) (R + R') hs).mk_step_function_data.support_pair
      ((pt.1 : ℚ), (pt.2 : ℚ))
  have h_poly_expr := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm (product_term_definition ⊞₂ zmod_two) parameter_bundle_sections
  have distance_triangle_ineq := dist_triangle (product_term_definition ⊞₂ zmod_two) weight_triangle_ineq parameter_bundle_sections
  rw [dist_comm (product_term_definition ⊞₂ zmod_two) weight_triangle_ineq] at distance_triangle_ineq
  have h_sum_bound_15 : dist (product_term_definition ⊞₂ zmod_two).is_rat_of parameter_bundle_sections.is_rat_of ≤ 10 * k + k * (4 * (t * o) + 3) := by linarith
  set s : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hs'
  have hsr : (s : ℝ) = ((k : ℝ) * t)⁻¹ := by
    rw [hs']
    push_cast
    ring
  show dist (s • product_term_definition.is_rat_of ⊞₂ s • zmod_two.is_rat_of) (s • parameter_bundle_sections.is_rat_of) ≤ 4 * o + 44 / t
  rw [← normed_smul_metric_space.smul_dist_add, normed_smul_metric_space.dist_smul_nnreal, ← filtration_vanishing_and_bilinear_bound.norm_additive, hsr]
  have h5 : ((k : ℝ) * t)⁻¹ * (10 * k + k * (4 * (t * o) + 3)) = 4 * o + 13 / t := by
    field_simp
    ring
  have reduction_coordinate_height_dichotomy : (13 : ℝ) / t ≤ 44 / t := div_le_div_of_nonneg_right (by norm_num) height_of_finite_family_nonneg.le
  calc ((k : ℝ) * t)⁻¹ * dist (product_term_definition ⊞₂ zmod_two).is_rat_of parameter_bundle_sections.is_rat_of ≤ ((k : ℝ) * t)⁻¹ * (10 * k + k * (4 * (t * o) + 3)) :=
        mul_le_mul_of_nonneg_left h_sum_bound_15 (inv_nonneg.mpr theorem_implies.le)
    _ ≤ 4 * o + 44 / t := by rw [h5]; linarith

end spectral_character_approximation.distance_combined_bound
