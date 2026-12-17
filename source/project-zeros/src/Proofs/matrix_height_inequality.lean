module

public import Proofs.height_shift_inequality
import Proofs.approximation_bounded
import Proofs.upper_triangular_shear
import Proofs.multicomplex_approximation
import Proofs.scalar_count_commute
import Proofs.step_projection_volume
import Proofs.one_point_embedding_data
import Proofs.projection_orth_decomp
import Proofs.joint_measure_shifts
import Proofs.step_function_integration
import Proofs.sup_convolution_approximation
import Proofs.normed_cone_structure
import Proofs.admissible_density_projection
import Proofs.probabilistic_independence_bounds_4
import Proofs.independence_factorization
import Proofs.good_regime_eventual_bounds
import Proofs.coboundary_entropy
import Proofs.diagonal_extension_counting
import Proofs.bounded_step_function_props
import Proofs.step_function_operations
import Proofs.ball_truncation_lattice
import Proofs.rounding_distance_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.infinite_place_height

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

namespace matrix_height_transform

open spectral_character_approximation.pairwise_distinct_projections

theorem matrix_transform_preserves_property_matrix_height_transform {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {K : ℕ} (parameterized_level_map : Fin K → Matrix (Fin 2) (Fin 2) ℤ) (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) {Γ : Type}
    {Z : product_finite_type → Γ} (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y u) R) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ u, stabilizer_of_coloring Z (y u))
    {p : ℚ × ℚ} (hp : p ≠ 0) : stabilizer_of_coloring Z ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R hy).mk_step_function_data.support_pair p) := by
  intro g hg
  have e : (fun u => g • y u) = y := funext fun u => one_point_weighted_sum_probabilistic_independence_bounds u g hg
  have hgy : ∀ u, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y u) R := fun u => by rw [one_point_weighted_sum_probabilistic_independence_bounds u g hg]; exact hy u
  have h := spectral_character_approximation.scalar_count_commute.scalar_action_commutes_with_count parameterized_level_map det_bound_divisibility hap g y R hy hgy hp
  have key : ∀ (y' : Fin K → w.A.M.F) (h' : ∀ u, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' u) R), y' = y →
      (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y' R h').mk_step_function_data.support_pair p = (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap y R hy).mk_step_function_data.support_pair p := by
    rintro y' h' rfl
    rfl
  rw [key _ hgy e] at h
  exact h.symm

theorem height_inequality_with_matrices {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {K : ℕ} (parameterized_level_map : Fin K → Matrix (Fin 2) (Fin 2) ℤ)
    (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1) (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0)
    {s : ℤ} (hoff : ∀ v, parameterized_level_map v 0 0 * s + parameterized_level_map v 0 1 * 1 ≠ 0) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : product_finite_type → Γ}
    {Z : product_finite_type → Δ} (h_omega_bound_2 : uniform_random_variable (shifted_pair B Z))
    (D D₁ : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M K) (h_valuation_bound_6 : ∀ u, D.g u = matrix_map_int_to_ring ℚ (parameterized_level_map u)) (h_d1_shift : ∀ u, D₁.g u = matrix_map_int_to_ring ℚ (parameterized_level_map u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, stabilizer_of_coloring Z (P u)) (hQ : ∀ u, stabilizer_of_coloring B (Q u)) {δ₀ : ℝ} {δ₁ : Fin K → ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (h_intro_13 : stabilizer_of_coloring Z c) (hc0 : c.step_mean = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) (c ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ ε) :
    inner_product_form (D₁.mk_step_function_data.support_pair ((s : ℚ), 1)) x ≤ inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) c +
      norm_from_origin x * ((∑ u, δ₁ u + 14 * (K : ℝ))) + norm_from_origin c * ((K : ℝ) * (δ₀ + 2)) +
      (norm_from_origin (D₁.mk_step_function_data.support_pair ((s : ℚ), 1)) + ((∑ u, δ₁ u + 14 * (K : ℝ)))) * ε := by
  classical
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have hε0 : 0 ≤ ε := le_trans dist_nonneg hε
  have hB : uniform_random_variable B := uniform_random_variable.comp h_omega_bound_2 (matrix_word_data.prod_fst_is_valid (Γ := Γ) (Φ := Δ))
  have hind : Indep B Z := uniform_random_variable.indep_2 h_omega_bound_2
  choose poly_f hr0 using fun u => diophantine_approximation_bounds_6.approximation_eventually_bounded w (P u)
  choose r1 hr1 using fun u => diophantine_approximation_bounds_6.approximation_eventually_bounded w (Q u)
  set R₀ : ℕ := Finset.univ.sup poly_f with hR₀
  set R₁ : ℕ := Finset.univ.sup r1 with hR₁
  have ha : ∀ u, dist (P u) (matrix_step_filtration_foundations.trunc_id_of_bounded R₀ (P u)) ≤ 2 := fun u =>
    hr0 u R₀ (Finset.le_sup (Finset.mem_univ u))
  have hb : ∀ u, dist (Q u) (matrix_step_filtration_foundations.trunc_id_of_bounded R₁ (Q u)) ≤ 2 := fun u =>
    hr1 u R₁ (Finset.le_sup (Finset.mem_univ u))
  set a : Fin K → w.A.M.F := fun u => matrix_step_filtration_foundations.trunc_id_of_bounded R₀ (P u) with ha_def
  set b : Fin K → w.A.M.F := fun u => matrix_step_filtration_foundations.trunc_id_of_bounded R₁ (Q u) with b_def_3
  have hia : ∀ u, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (a u) R₀ := fun u => matrix_step_filtration_foundations.trunc_satisfies_bound R₀ _
  have hib : ∀ u, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (b u) R₁ := fun u => matrix_step_filtration_foundations.trunc_satisfies_bound R₁ _
  have box_step_function : ∀ u, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (b u ⊞₂ a u) (R₁ + R₀) := fun u => matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.box (hib u) (hia u)
  have bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ u, stabilizer_of_coloring Z (a u) := fun u => preserved_under_stabilizer_approximation_bounds (hP u) R₀
  have hfb : ∀ u, stabilizer_of_coloring B (b u) := fun u => preserved_under_stabilizer_approximation_bounds (hQ u) R₁
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have bound_add_diophantine_approximation_bounds_7 : dist ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun u => b u ⊞₂ a u) (R₁ + R₀) box_step_function).mk_step_function_data.support_pair ((s : ℚ), 1))
      ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap b R₁ hib).mk_step_function_data.support_pair ((s : ℚ), 1) ⊞₂ (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap a R₀ hia).mk_step_function_data.support_pair ((s : ℚ), 1)) ≤
        10 * K := by
    simpa using matrix_word_data.dist_sum_decomposition_integer_point parameterized_level_map det_bound_divisibility hap (pt := (s, 1)) ⟨by simp, hoff⟩ h_omega_bound_2 hib hia box_step_function hfb bilinear_form_add_left_pointwise_product_bilinear_shift
  set F₁ := D₁.mk_step_function_data.support_pair ((s : ℚ), 1) with hF₁
  set F := D.mk_step_function_data.support_pair ((s : ℚ), 1) with hF
  set F₂ := (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun u => b u ⊞₂ a u) (R₁ + R₀) box_step_function).mk_step_function_data.support_pair ((s : ℚ), 1) with hF₂
  set F' := (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap b R₁ hib).mk_step_function_data.support_pair ((s : ℚ), 1) with hF'
  set F₀ := (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap a R₀ hia).mk_step_function_data.support_pair ((s : ℚ), 1) with hF₀
  set y := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B with hy
  have h12 : dist F₁ F₂ ≤ ∑ u, δ₁ u + 4 * K := by
    have hd := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D₁ (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun u => b u ⊞₂ a u) (R₁ + R₀) box_step_function)
      (by funext u; exact h_d1_shift u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap (fun u => b u ⊞₂ a u) (R₁ + R₀) box_step_function).z u) ≤ δ₁ u + 4 := by
      intro u
      show dist (D₁.z u) (b u ⊞₂ a u) ≤ δ₁ u + 4
      have e1 := dist_triangle (D₁.z u) (P u ⊞₂ Q u) (b u ⊞₂ a u)
      have e2 := normed_smul_metric_space.op_lipschitz (P u) (Q u) (a u) (b u)
      rw [normed_smul_metric_space.op_commutativity (b u) (a u)] at e1 ⊢
      linarith [h1 u, ha u, hb u]
    calc dist F₁ F₂ ≤ _ := hd
      _ ≤ ∑ u : Fin K, (δ₁ u + 4) := Finset.sum_le_sum fun u _ => hl u
      _ = ∑ u, δ₁ u + 4 * K := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have comap_pullback_fst : dist F₀ F ≤ K * (δ₀ + 2) := by
    have hd := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances (build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap a R₀ hia) D
      (by funext u; exact (h_valuation_bound_6 u).symm) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist ((build_diophantine_approx_data parameterized_level_map det_bound_divisibility hap a R₀ hia).z u) (D.z u) ≤ δ₀ + 2 := by
      intro u
      show dist (a u) (D.z u) ≤ δ₀ + 2
      have e1 := dist_triangle (a u) (P u) (D.z u)
      have e2 := dist_comm (a u) (P u)
      have eval_rename_sum_inr_eq_aeval_map := dist_comm (P u) (D.z u)
      linarith [h0 u, ha u]
    calc dist F₀ F ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₀ + 2) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₀ + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set z₂ := F' ⊞₂ F₀ with hz₂
  have hz : dist F₁ z₂ ≤ (∑ u, δ₁ u + 14 * K) := by
    linarith [dist_triangle F₁ F₂ z₂]
  have stabilizer_fixed_pt_5 : stabilizer_of_coloring B F' := matrix_transform_preserves_property_matrix_height_transform parameterized_level_map det_bound_divisibility hap b R₁ hib hfb hp0
  have stabilizer_fixed_pt_15 : stabilizer_of_coloring Z F₀ := matrix_transform_preserves_property_matrix_height_transform parameterized_level_map det_bound_divisibility hap a R₀ hia bilinear_form_add_left_pointwise_product_bilinear_shift hp0
  have hy0 : y.step_mean = 0 := by simpa using spectral_character_approximation.approximation_data_field_sieve_construction.mean_zero_smul_tower (w := w) 1 B hB
  have hfy : stabilizer_of_coloring B y := by simpa using spectral_character_approximation.approximation_data_field_sieve_construction.fix_smul_tower (w := w) 1 B hB
  have hN := pythagorean_indep_families (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hind (x := F'.is_rat_of) (x' := y) (y := F₀.is_rat_of) (y' := c)
    (zero_norm_implies_special_property (step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm F')) (zero_norm_implies_special_property hy0)
    (zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm, hy0]; ring)) (predicate_preserved_under_projection stabilizer_fixed_pt_5) hfy (predicate_preserved_under_projection stabilizer_fixed_pt_15) h_intro_13
  have h_val_ideal : (F' ⊞₂ F₀).is_rat_of = F'.is_rat_of ⊞₂ F₀.is_rat_of := by
    show (F' ⊞₂ F₀).translate_step (-(F' ⊞₂ F₀).step_mean) = F'.translate_step (-F'.step_mean) ⊞₂ F₀.translate_step (-F₀.step_mean)
    rw [step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity F' (F₀.translate_step _), step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity F₀ F',
      step_function_structure_entropy_decomposition_determinant.step_add_compose, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
    congr 1
    ring
  have h_cayley_zero : (y ⊞₂ c).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hy0, hc0]; ring
  have h4 : inner_product_form z₂ (c ⊞₂ y) = inner_product_form F₀ c + inner_product_form F' y := by
    have e1 : inner_product_form z₂ (c ⊞₂ y) = inner_product_form z₂.is_rat_of (y ⊞₂ c) := by
      rw [normed_smul_metric_space.op_commutativity c y]
      show inner_product_form z₂ (y ⊞₂ c) = inner_product_form (z₂.translate_step (-z₂.step_mean)) (y ⊞₂ c)
      rw [step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, h_cayley_zero]; ring
    have e2 : inner_product_form F'.is_rat_of y = inner_product_form F' y := by
      show inner_product_form (F'.translate_step (-F'.step_mean)) y = inner_product_form F' y
      rw [step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, hy0]; ring
    have eval_rename_sum_inr_eq_aeval_map : inner_product_form F₀.is_rat_of c = inner_product_form F₀ c := by
      show inner_product_form (F₀.translate_step (-F₀.step_mean)) c = inner_product_form F₀ c
      rw [step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, hc0]; ring
    rw [e1, hz₂, h_val_ideal, hN.2.1, e2, eval_rename_sum_inr_eq_aeval_map]; ring
  have h5 : inner_product_form F' y + inner_product_form F₀ y ≤ inner_product_form z₂ y := by
    have e := normed_smul_metric_space.additive_pairing y F' F₀
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure y F', normed_smul_metric_space.inner_symm_normed_cone_structure y F₀, normed_smul_metric_space.inner_symm_normed_cone_structure y] at e
    exact e
  have reduction_coordinate_height_dichotomy : inner_product_form F₀ y = 0 := (indep_conditional_expectation_orthogonality (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hind.symm stabilizer_fixed_pt_15).2
  have h2 := normed_smul_metric_space.additive_pairing z₂ x y
  have h3 : inner_product_form z₂ (x ⊞₂ y) ≤ inner_product_form z₂ (c ⊞₂ y) + norm_from_origin z₂ * ε := by
    have e := normed_smul_metric_space.cross_inner_product_approx z₂ (x ⊞₂ y) (c ⊞₂ y)
    have e' := mul_le_mul_of_nonneg_left hε (norm_nonneg_normed_cone_structure_3 z₂)
    linarith [le_abs_self (inner_product_form z₂ (x ⊞₂ y) - inner_product_form z₂ (c ⊞₂ y))]
  have h_coeff_eq_5 : inner_product_form F₁ x ≤ inner_product_form z₂ x + norm_from_origin x * ((∑ u, δ₁ u + 14 * K)) := by
    have e := normed_smul_metric_space.cross_inner_product_approx x F₁ z₂
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure x F₁, normed_smul_metric_space.inner_symm_normed_cone_structure x z₂] at e
    have e' := mul_le_mul_of_nonneg_left hz (norm_nonneg_normed_cone_structure_3 x)
    linarith [le_abs_self (inner_product_form F₁ x - inner_product_form z₂ x)]
  have h7 : inner_product_form F₀ c ≤ inner_product_form F c + norm_from_origin c * (K * (δ₀ + 2)) := by
    have e := normed_smul_metric_space.cross_inner_product_approx c F₀ F
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure c F₀, normed_smul_metric_space.inner_symm_normed_cone_structure c F] at e
    have e' := mul_le_mul_of_nonneg_left comap_pullback_fst (norm_nonneg_normed_cone_structure_3 c)
    linarith [le_abs_self (inner_product_form F₀ c - inner_product_form F c)]
  have z_sub_x_ne_zero : norm_from_origin z₂ ≤ norm_from_origin F₁ + ((∑ u, δ₁ u + 14 * K)) := by
    have e := filtration_data_field_galois_approximation.norm_triangle_ineq_norm_group_action_properties z₂ F₁
    rw [dist_comm] at e
    linarith
  have h_sub_ne_zero := mul_le_mul_of_nonneg_right z_sub_x_ne_zero hε0
  linarith

end matrix_height_transform

open matrix_height_transform

theorem height_inequality_infinite_place {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : product_finite_type → Γ} {Z : product_finite_type → Δ} (h_omega_bound_2 : uniform_random_variable (shifted_pair B Z))
    (D D₁ : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1)) (h_valuation_bound_6 : ∀ u : Fin k, D.g u.castSucc = foldr_update (ν u))
    (h_d1_shift : ∀ u : Fin k, D₁.g u.castSucc = foldr_update (ν u)) (h_analytic_3 : D.g (Fin.last k) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty)
    (h_g_last_eq_inf : D₁.g (Fin.last k) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty)
    (P Q : Fin (k + 1) → w.A.M.F) (hP : ∀ u, stabilizer_of_coloring Z (P u)) (hQ : ∀ u, stabilizer_of_coloring B (Q u)) {δ₀ : ℝ}
    {δ₁ : Fin (k + 1) → ℝ} (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (h_intro_13 : stabilizer_of_coloring Z c) (hc0 : c.step_mean = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) (c ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ ε) :
    inner_product_form (D₁.mk_step_function_data.support_pair ((s : ℚ), 1)) x ≤ inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) c +
      norm_from_origin x * (∑ u, δ₁ u + 14 * ((k + 1 : ℕ) : ℝ)) + norm_from_origin c * (((k + 1 : ℕ) : ℝ) * (δ₀ + 2)) +
      (norm_from_origin (D₁.mk_step_function_data.support_pair ((s : ℚ), 1)) + (∑ u, δ₁ u + 14 * ((k + 1 : ℕ) : ℝ))) * ε := by
  classical
  set parameterized_level_map : Fin (k + 1) → Matrix (Fin 2) (Fin 2) ℤ :=
    Fin.lastCases !![0, 1; -1, 0] (fun u => matrix_word_data.matrix_from_fin3 (ν u)) with h_cond
  have det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_cond, Matrix.det_fin_two_of]
    | cast u => simpa [h_cond] using matrix_word_data.shear_matrix_det_one (ν u)
  have hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0 := by
    intro v v' hvv'
    induction v using Fin.lastCases with
    | last =>
      induction v' using Fin.lastCases with
      | last => exact absurd rfl hvv'
      | cast u' => simp [h_cond, matrix_word_data.matrix_from_fin3]
    | cast u =>
      induction v' using Fin.lastCases with
      | last => simp [h_cond, matrix_word_data.matrix_from_fin3]
      | cast u' =>
        have h := matrix_word_data.shear_rows_pairwise_independent hν (fun h : u = u' => hvv' (by rw [h]))
        simpa [h_cond] using h
  have hoff : ∀ v, parameterized_level_map v 0 0 * s + parameterized_level_map v 0 1 * 1 ≠ 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_cond]
    | cast u =>
      have := hs u
      simp [h_cond, matrix_word_data.matrix_from_fin3]
      omega
  have hg : ∀ (E : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1)), (∀ u : Fin k, E.g u.castSucc = foldr_update (ν u)) →
      E.g (Fin.last k) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty → ∀ u, E.g u = matrix_map_int_to_ring ℚ (parameterized_level_map u) := by
    intro E hE h_applied_2 u
    induction u using Fin.lastCases with
    | last =>
      rw [h_applied_2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h_cond, matrix_step_filtration_foundations.matrix_from_fin3, matrix_map_int_to_ring]
    | cast u =>
      rw [hE u]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h_cond, matrix_word_data.matrix_from_fin3, foldr_update, matrix_map_int_to_ring]
  exact height_inequality_with_matrices parameterized_level_map det_bound_divisibility hap hoff h_omega_bound_2 D D₁ (hg D h_valuation_bound_6 h_analytic_3) (hg D₁ h_d1_shift h_g_last_eq_inf) P Q hP hQ h0 h1 x c h_intro_13 hc0 hε

end spectral_character_approximation.global_zeta_properties.infinite_place_height
