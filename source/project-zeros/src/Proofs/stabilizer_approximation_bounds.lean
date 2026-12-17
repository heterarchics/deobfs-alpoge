module
public import Proofs.approximation_bounded
public import Proofs.upper_triangular_shear
public import Proofs.multicomplex_approximation
public import Proofs.scalar_count_commute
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

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairwise_distinct_projections

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem preserved_under_stabilizer_approximation_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} {Z : product_finite_type → Γ} {y : w.A.M.F} (h : stabilizer_of_coloring Z y) (A : ℕ) :
    stabilizer_of_coloring Z (matrix_step_filtration_foundations.trunc_id_of_bounded A y) := by
  intro g hg
  have e : g • y = y := h g hg
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e ⊢
  calc w.A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g (matrix_step_filtration_foundations.trunc_id_of_bounded A y) = matrix_step_filtration_foundations.trunc_id_of_bounded A (w.A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g y) :=
        embedding_weighted_sum_approximation.truncation_commutes_with_hom _ _ A _
    _ = matrix_step_filtration_foundations.trunc_id_of_bounded A y := by rw [e]

theorem predicate_preserved_under_projection {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} {Z : product_finite_type → Γ} {y : w.A.M.F} (h : stabilizer_of_coloring Z y) : stabilizer_of_coloring Z y.is_rat_of := by
  intro g hg
  have e : g • y = y := h g hg
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e ⊢
  show w.A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g (y.translate_step (-y.step_mean)) = y.translate_step (-y.step_mean)
  rw [admissible_structure_entropy_decomposition_determinant.commutes_with_group_action, e]

theorem constructed_object_g_equals_indexed_map {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν)
    (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y u) R) :
    (matrix_word_data.mk_configured_data hν y R hy).g = fun u => foldr_update (ν u) := by
  funext u
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_word_data.mk_configured_data, build_diophantine_approx_data, matrix_word_data.matrix_from_fin3, foldr_update, matrix_map_int_to_ring]

theorem predicate_holds_at_evaluated_point {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {Γ : Type}
    {Z : product_finite_type → Γ} (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y u) R) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ u, stabilizer_of_coloring Z (y u))
    {p : ℚ × ℚ} (hp : p ≠ 0) : stabilizer_of_coloring Z ((matrix_word_data.mk_configured_data hν y R hy).mk_step_function_data.support_pair p) := by
  intro g hg
  have e : (fun u => g • y u) = y := funext fun u => one_point_weighted_sum_probabilistic_independence_bounds u g hg
  have hgy : ∀ u, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y u) R := fun u => by rw [one_point_weighted_sum_probabilistic_independence_bounds u g hg]; exact hy u
  have h := spectral_character_approximation.scalar_count_commute.scalar_action_commutes_with_count (fun u => matrix_word_data.matrix_from_fin3 (ν u)) (fun u => matrix_word_data.shear_matrix_det_one (ν u))
    (matrix_word_data.shear_rows_pairwise_independent hν) g y R hy hgy hp
  have key : ∀ (y' : Fin K → w.A.M.F) (h' : ∀ u, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' u) R), y' = y →
      (build_diophantine_approx_data (fun u => matrix_word_data.matrix_from_fin3 (ν u)) (fun u => matrix_word_data.shear_matrix_det_one (ν u)) (matrix_word_data.shear_rows_pairwise_independent hν) y' R h').mk_step_function_data.support_pair p =
        (build_diophantine_approx_data (fun u => matrix_word_data.matrix_from_fin3 (ν u)) (fun u => matrix_word_data.shear_matrix_det_one (ν u)) (matrix_word_data.shear_rows_pairwise_independent hν) y R hy).mk_step_function_data.support_pair p := by
    rintro y' h' rfl
    rfl
  rw [key _ hgy e] at h
  exact h.symm

theorem main_approximation_bound_stabilizer_approximation_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : product_finite_type → Γ} {Z : product_finite_type → Δ} (h_omega_bound_2 : uniform_random_variable (shifted_pair B Z))
    (D D₁ : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M K) (h_valuation_bound_6 : ∀ u, D.g u = foldr_update (ν u)) (h_d1_shift : ∀ u, D₁.g u = foldr_update (ν u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, stabilizer_of_coloring Z (P u)) (hQ : ∀ u, stabilizer_of_coloring B (Q u)) {δ₀ δ₁ : ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁)
    (x c : w.A.M.F) (h_intro_13 : stabilizer_of_coloring Z c) (hc0 : c.step_mean = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) (c ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ ε) :
    inner_product_form (D₁.mk_step_function_data.support_pair ((s : ℚ), 1)) x ≤ inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) c +
      norm_from_origin x * (K * (δ₁ + 4) + 10 * K) + norm_from_origin c * (K * (δ₀ + 2)) +
      (norm_from_origin (D₁.mk_step_function_data.support_pair ((s : ℚ), 1)) + (K * (δ₁ + 4) + 10 * K)) * ε := by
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
  have existence_special_eigenvector : matrix_word_data.good_point_condition_predicate_height_bounds ν (s, 1) := ⟨by simp, fun v => by simpa using sub_ne_zero.2 (hs v)⟩
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have bound_add_diophantine_approximation_bounds_7 : dist ((matrix_word_data.mk_configured_data hν (fun u => b u ⊞₂ a u) (R₁ + R₀) box_step_function).mk_step_function_data.support_pair ((s : ℚ), 1))
      ((matrix_word_data.mk_configured_data hν b R₁ hib).mk_step_function_data.support_pair ((s : ℚ), 1) ⊞₂ (matrix_word_data.mk_configured_data hν a R₀ hia).mk_step_function_data.support_pair ((s : ℚ), 1)) ≤
        10 * K := by
    simpa using matrix_word_data.dist_triangle_inequality_multicomplex hν existence_special_eigenvector h_omega_bound_2 hib hia box_step_function hfb bilinear_form_add_left_pointwise_product_bilinear_shift
  set F₁ := D₁.mk_step_function_data.support_pair ((s : ℚ), 1) with hF₁
  set F := D.mk_step_function_data.support_pair ((s : ℚ), 1) with hF
  set F₂ := (matrix_word_data.mk_configured_data hν (fun u => b u ⊞₂ a u) (R₁ + R₀) box_step_function).mk_step_function_data.support_pair ((s : ℚ), 1) with hF₂
  set F' := (matrix_word_data.mk_configured_data hν b R₁ hib).mk_step_function_data.support_pair ((s : ℚ), 1) with hF'
  set F₀ := (matrix_word_data.mk_configured_data hν a R₀ hia).mk_step_function_data.support_pair ((s : ℚ), 1) with hF₀
  set y := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B with hy
  have h12 : dist F₁ F₂ ≤ K * (δ₁ + 4) := by
    have hd := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D₁ (matrix_word_data.mk_configured_data hν (fun u => b u ⊞₂ a u) (R₁ + R₀) box_step_function)
      (by rw [constructed_object_g_equals_indexed_map]; funext u; exact h_d1_shift u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((matrix_word_data.mk_configured_data hν (fun u => b u ⊞₂ a u) (R₁ + R₀) box_step_function).z u) ≤ δ₁ + 4 := by
      intro u
      show dist (D₁.z u) (b u ⊞₂ a u) ≤ δ₁ + 4
      have e1 := dist_triangle (D₁.z u) (P u ⊞₂ Q u) (b u ⊞₂ a u)
      have e2 := normed_smul_metric_space.op_lipschitz (P u) (Q u) (a u) (b u)
      rw [normed_smul_metric_space.op_commutativity (b u) (a u)] at e1 ⊢
      linarith [h1 u, ha u, hb u]
    calc dist F₁ F₂ ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₁ + 4) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₁ + 4) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have comap_pullback_fst : dist F₀ F ≤ K * (δ₀ + 2) := by
    have hd := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances (matrix_word_data.mk_configured_data hν a R₀ hia) D
      (by rw [constructed_object_g_equals_indexed_map]; funext u; exact (h_valuation_bound_6 u).symm) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist ((matrix_word_data.mk_configured_data hν a R₀ hia).z u) (D.z u) ≤ δ₀ + 2 := by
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
  have hz : dist F₁ z₂ ≤ K * (δ₁ + 4) + 10 * K := by
    linarith [dist_triangle F₁ F₂ z₂]
  have stabilizer_fixed_pt_5 : stabilizer_of_coloring B F' := predicate_holds_at_evaluated_point hν b R₁ hib hfb hp0
  have stabilizer_fixed_pt_15 : stabilizer_of_coloring Z F₀ := predicate_holds_at_evaluated_point hν a R₀ hia bilinear_form_add_left_pointwise_product_bilinear_shift hp0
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
  have h_coeff_eq_5 : inner_product_form F₁ x ≤ inner_product_form z₂ x + norm_from_origin x * (K * (δ₁ + 4) + 10 * K) := by
    have e := normed_smul_metric_space.cross_inner_product_approx x F₁ z₂
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure x F₁, normed_smul_metric_space.inner_symm_normed_cone_structure x z₂] at e
    have e' := mul_le_mul_of_nonneg_left hz (norm_nonneg_normed_cone_structure_3 x)
    linarith [le_abs_self (inner_product_form F₁ x - inner_product_form z₂ x)]
  have h7 : inner_product_form F₀ c ≤ inner_product_form F c + norm_from_origin c * (K * (δ₀ + 2)) := by
    have e := normed_smul_metric_space.cross_inner_product_approx c F₀ F
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure c F₀, normed_smul_metric_space.inner_symm_normed_cone_structure c F] at e
    have e' := mul_le_mul_of_nonneg_left comap_pullback_fst (norm_nonneg_normed_cone_structure_3 c)
    linarith [le_abs_self (inner_product_form F₀ c - inner_product_form F c)]
  have z_sub_x_ne_zero : norm_from_origin z₂ ≤ norm_from_origin F₁ + (K * (δ₁ + 4) + 10 * K) := by
    have e := filtration_data_field_galois_approximation.norm_triangle_ineq_norm_group_action_properties z₂ F₁
    rw [dist_comm] at e
    linarith
  have h_sub_ne_zero := mul_le_mul_of_nonneg_right z_sub_x_ne_zero hε0
  linarith

theorem evaluated_point_norm_bound_by_sum {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    norm_from_origin (D.mk_step_function_data.support_pair p) ≤ ∑ v, norm_from_origin (D.z v) := by
  let D' : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k :=
    { g := D.g, det := D.det, reduced_matrix_construction := D.reduced_matrix_construction, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.zero_element_property }
  have h_matrix_eq : D'.total_rank_sum = 0 := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, D']
  have hm : top_val (A.M.Sub Unit) = 1 := probabilistic_independence_bounds.submodule_index_one A
  have h_val_ideal : norm_from_origin (D'.mk_step_function_data.support_pair p).is_rat_of ≤ 0 := by
    have h := euclidean_step_telescoping_bounds.le_R (D'.bound_at_infinity hp)
    rwa [h_matrix_eq, Nat.cast_zero] at h
  have h_sieve_weight_2 : (D'.mk_step_function_data.support_pair p).step_mean = 0 := by
    rw [D'.equals_sum hp]
    simp [D', step_function_structure_entropy_decomposition_determinant.F_map_mean_zero]
  have hsq := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm (D'.mk_step_function_data.support_pair p)
  have h0 : norm_from_origin (D'.mk_step_function_data.support_pair p) = 0 := by
    have hc0 : norm_from_origin (D'.mk_step_function_data.support_pair p).is_rat_of = 0 := le_antisymm h_val_ideal (norm_nonneg_normed_cone_structure_3 _)
    rw [hc0, h_sieve_weight_2] at hsq
    have h2 : norm_from_origin (D'.mk_step_function_data.support_pair p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D D' rfl p hp
  calc norm_from_origin (D.mk_step_function_data.support_pair p) ≤ dist (D.mk_step_function_data.support_pair p) (D'.mk_step_function_data.support_pair p) + norm_from_origin (D'.mk_step_function_data.support_pair p) := probabilistic_independence_bounds.iterated_step.norm_le_dist_add_norm _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, norm_from_origin (D.z v) := rfl

theorem subadditivity_of_seminorm {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (a b : w.A.M.F) : norm_from_origin (a ⊞₂ b) ≤ norm_from_origin a + norm_from_origin b := by
  have h := normed_smul_metric_space.op_lipschitz a b 0 0
  rw [normed_smul_metric_space.op_zero_right] at h
  exact h

theorem norm_shifted_distance_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (x c y : w.A.M.F) : norm_from_origin x ≤ norm_from_origin c + dist (x ⊞₂ y) (c ⊞₂ y) := by
  have h1 : norm_from_origin x = dist y (x ⊞₂ y) := by rw [normed_smul_metric_space.op_commutativity x y, normed_smul_metric_space.dist_op_right]
  have h2 : norm_from_origin c = dist y (c ⊞₂ y) := by rw [normed_smul_metric_space.op_commutativity c y, normed_smul_metric_space.dist_op_right]
  have h3 := dist_triangle y (c ⊞₂ y) (x ⊞₂ y)
  rw [dist_comm (c ⊞₂ y)] at h3
  linarith

theorem rounding_distance_bound_stabilizer_approximation_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {x p : w.A.M.F} {A : ℕ} (hp : step_function_threshold_probabilistic_independence_bounds p (A : ℝ)) {e : ℝ}
    (h : dist x p ≤ e) : dist (matrix_step_filtration_foundations.trunc_id_of_bounded A x) x ≤ 2 * e + 1 := by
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
  have h3 := dist_triangle (matrix_step_filtration_foundations.trunc_id_of_bounded A x) (x.is_rat_trunc (A : ℝ≥0)) p
  have h4 := dist_triangle (matrix_step_filtration_foundations.trunc_id_of_bounded A x) p x
  rw [dist_comm (matrix_step_filtration_foundations.trunc_id_of_bounded A x) (x.is_rat_trunc _)] at h3
  rw [dist_comm p x] at h4
  linarith

end spectral_character_approximation.pairwise_distinct_projections
