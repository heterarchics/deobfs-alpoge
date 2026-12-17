module

public import Proofs.multidimensional_sieve_approximation
public import Proofs.box_character_product
public import Proofs.energy_bound_induction
public import Proofs.multicomplex_approximation
public import Proofs.equidistribution_sieve_bounds
import Proofs.sl2_approximation
import Proofs.rational_approximation_projection
import Proofs.normed_cone_structure
import Proofs.sup_convolution_approximation
import Proofs.step_function_operations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairwise_distinct_projections

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ]

theorem truncation_id_on_ball {u : w.A.M.F} {R : ℕ} (hu : step_function_threshold_probabilistic_independence_bounds u (R : ℝ)) :
    u.is_rat_trunc (R : ℝ≥0) = u := by
  obtain ⟨h1, h2⟩ := hu
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    exact c1
  · rfl
  · symm
    apply h2
    push_cast at c2
    linarith

theorem scalar_mul_radius {u : w.A.M.F} {R : ℝ} (hu : step_function_threshold_probabilistic_independence_bounds u R) {t : ℝ≥0} (ht : t ≠ 0) :
    step_function_threshold_probabilistic_independence_bounds (t • u) (t * R) := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t := lt_of_le_of_ne t.2 (by exact_mod_cast ht.symm)
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun a ha => ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht, neg_div, mul_div_cancel_left₀ _ height_of_finite_family_nonneg.ne']
    exact h1
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht]
    apply h2
    rw [gt_iff_lt, lt_div_iff₀ height_of_finite_family_nonneg, mul_comm]
    exact ha

theorem truncation_distance_bound_stabilizer_approximation_bounds {u x : w.A.M.F} {R : ℕ} (hu : step_function_threshold_probabilistic_independence_bounds u (R : ℝ)) :
    dist x (x.is_rat_trunc (R : ℝ≥0)) ≤ 2 * dist x u := by
  have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul u x
  rw [truncation_id_on_ball hu] at h
  simp only [NNReal.coe_one, one_mul] at h
  linarith [dist_triangle x u (x.is_rat_trunc (R : ℝ≥0)), dist_comm x u]

theorem dist_to_rounded_le_dist_plus_one (R : ℕ) (x : w.A.M.F) :
    dist x (matrix_step_filtration_foundations.trunc_id_of_bounded R x) ≤ dist x (x.is_rat_trunc (R : ℝ≥0)) + 1 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have inverse_complexity_factor : dist (x.is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R x) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos (x.is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  linarith [dist_triangle x (x.is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R x)]

theorem scaled_element_close (y : approximation_data_field_sieve_construction w Γ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ}
    (hy : approximable_by_ball y ((R : ℝ) / t) (t : ℝ)⁻¹) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    dist (t • y.Y X) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y.Y X)) ≤ 3 := by
  obtain ⟨u, hu, hd⟩ := hy X hX
  have height_of_finite_family_nonneg : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have pred_trace : (0 : ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht)
  have hu' : step_function_threshold_probabilistic_independence_bounds (t • u) (R : ℝ) := by
    have := scalar_mul_radius hu height_of_finite_family_nonneg
    rwa [mul_div_cancel₀ _ pred_trace.ne'] at this
  have hd' : dist (t • y.Y X) (t • u) ≤ 1 := by
    rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    calc (t : ℝ) * dist u (y.Y X) ≤ t * (t : ℝ)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ pred_trace.ne'
  have h1 := truncation_distance_bound_stabilizer_approximation_bounds (x := t • y.Y X) hu'
  have h2 := dist_to_rounded_le_dist_plus_one R (t • y.Y X)
  linarith


open spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem constructed_divisor_g_equals_D_g {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (y : Fin k → w.A.M.F)
    (R : ℕ) (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k) (hD : ∀ u, D.g u = foldr_update (ν u)) :
    (matrix_word_data.mk_configured_data hν y R hy).g = D.g := by
  funext u
  rw [hD u]
  simp only [matrix_word_data.mk_configured_data]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_word_data.matrix_from_fin3, foldr_update, build_diophantine_approx_data]

theorem extend_injective_map_by_new_value {k : ℕ} {ν : Fin k → ℤ} {s : ℤ} (hs : ∀ u, s ≠ ν u) : matrix_word_data.good_point_condition_predicate_height_bounds ν (s, 1) := by
  refine ⟨by simp, fun v => ?_⟩
  simpa [sub_eq_zero] using hs v

theorem dist_divisor_sum_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : product_finite_type → Γ} {X : product_finite_type → Δ} (h_mul_le_16 : uniform_random_variable (shifted_pair A X))
    (D₁ : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k) (hg : ∀ u, D₁.g u = foldr_update (ν u)) {y y' : Fin k → w.A.M.F} {R R' : ℕ}
    (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) (hy' : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' v) R') (hA : ∀ v, stabilizer_of_coloring A (y v))
    (hX : ∀ v, stabilizer_of_coloring X (y' v)) :
    dist (D₁.mk_step_function_data.support_pair ((s : ℚ), 1)) ((matrix_word_data.mk_configured_data hν y R hy).mk_step_function_data.support_pair ((s : ℚ), 1) ⊞₂
        (matrix_word_data.mk_configured_data hν y' R' hy').mk_step_function_data.support_pair ((s : ℚ), 1)) ≤ 10 * k + ∑ u, dist (D₁.z u) (y u ⊞₂ y' u) := by
  have hs' : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v ⊞₂ y' v) (R + R') := fun v => (hy v).box (hy' v)
  have h1 := matrix_word_data.dist_triangle_inequality_multicomplex hν (extend_injective_map_by_new_value hs) h_mul_le_16 hy hy' hs' hA hX
  have h2 := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D₁ (matrix_word_data.mk_configured_data hν (fun v => y v ⊞₂ y' v) (R + R') hs')
    (constructed_divisor_g_equals_D_g hν _ _ hs' D₁ hg).symm ((s : ℚ), 1) (by simp)
  have h3 : ∑ v, dist (D₁.z v) ((matrix_word_data.mk_configured_data hν (fun v => y v ⊞₂ y' v) (R + R') hs').z v) =
      ∑ u, dist (D₁.z u) (y u ⊞₂ y' u) := rfl
  push_cast at h1
  linarith [dist_triangle (D₁.mk_step_function_data.support_pair ((s : ℚ), 1))
    ((matrix_word_data.mk_configured_data hν (fun v => y v ⊞₂ y' v) (R + R') hs').mk_step_function_data.support_pair ((s : ℚ), 1))
    ((matrix_word_data.mk_configured_data hν y R hy).mk_step_function_data.support_pair ((s : ℚ), 1) ⊞₂ (matrix_word_data.mk_configured_data hν y' R' hy').mk_step_function_data.support_pair ((s : ℚ), 1))]

theorem dist_divisor_single_sum_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (s : ℤ)
    (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k) (hg : ∀ u, D.g u = foldr_update (ν u)) {y : Fin k → w.A.M.F} {R : ℕ}
    (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) :
    dist (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ((matrix_word_data.mk_configured_data hν y R hy).mk_step_function_data.support_pair ((s : ℚ), 1)) ≤ ∑ u, dist (D.z u) (y u) :=
  matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D (matrix_word_data.mk_configured_data hν y R hy) (constructed_divisor_g_equals_D_g hν _ _ hy D hg).symm ((s : ℚ), 1) (by simp)

theorem Y_of_combined_boxes_decomposition {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α)))
    (u : ℤ) (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N) :
    (weighted_indicator_approximation.box_char_mul_prod e J u N).Y (shifted_pair B' Z) =
      (lift_zmod_to_box e J u).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' := by
  simp [weighted_indicator_approximation.box_char_mul_prod, matrix_word_data.perturbed_element_construction, matrix_word_data.preimage_2]
  rfl


theorem rounding_combined_Y_dist_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α)))
    (u : ℤ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ}
    (hR : matrix_word_data.approximable_by_ball (weighted_indicator_approximation.box_char_mul_prod e J u N) ((R : ℝ) / t) (t : ℝ)⁻¹)
    (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N) (h_omega_bound_2 : uniform_random_variable (shifted_pair B' Z)) (c y y' : w.A.M.F) {ε δ δ' : ℝ}
    (hε : dist ((lift_zmod_to_box e J u).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
      (c ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ ε) (hy : dist (t • c) y ≤ δ)
    (hy' : dist (t • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') y' ≤ δ') :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (weighted_indicator_approximation.box_char_mul_prod e J u N).Y (shifted_pair B' Z))) (y ⊞₂ y') ≤ 3 + t * ε + δ + δ' := by
  have h1 := scaled_element_close (weighted_indicator_approximation.box_char_mul_prod e J u N) ht hR (shifted_pair B' Z) h_omega_bound_2
  rw [dist_comm] at h1
  have h2 : dist (t • (weighted_indicator_approximation.box_char_mul_prod e J u N).Y (shifted_pair B' Z)) (t • (c ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')) ≤ t * ε := by
    rw [Y_of_combined_boxes_decomposition, normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left hε (by positivity)
  have h3 : dist (t • (c ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')) (y ⊞₂ y') ≤ δ + δ' := by
    rw [smul_dist_add]
    exact (op_lipschitz _ _ _ _).trans (add_le_add hy hy')
  linarith [dist_triangle (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (weighted_indicator_approximation.box_char_mul_prod e J u N).Y (shifted_pair B' Z)))
    (t • (weighted_indicator_approximation.box_char_mul_prod e J u N).Y (shifted_pair B' Z)) (t • (c ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')),
    dist_triangle (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (weighted_indicator_approximation.box_char_mul_prod e J u N).Y (shifted_pair B' Z)))
    (t • (c ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')) (y ⊞₂ y')]

section stabilizer_preservation


open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space


theorem height_bound_with_zero_component {Γ Δ : Type} {Z : product_finite_type → Γ} {B : product_finite_type → Δ} (hI : Indep Z B) {a b c h F : w.A.M.F}
    (ha0 : a.step_mean = 0) (hc0 : c.step_mean = 0) (ha : stabilizer_of_coloring Z a) (hc : stabilizer_of_coloring Z c) (hb : stabilizer_of_coloring B b) (hF : stabilizer_of_coloring B F) {ε : ℝ}
    (hε : dist (h ⊞₂ F) (c ⊞₂ F) ≤ ε) : inner_product_form (a ⊞₂ b) h ≤ inner_product_form a c + norm_from_origin (a ⊞₂ b) * ε := by
  have hN : is_nonpositive_on_special_set a := zero_implies_vanishing_under_hypothesis w.A.prod ha0
  have h_n_ne_zero : is_nonpositive_on_special_set c := zero_implies_vanishing_under_hypothesis w.A.prod hc0
  have absnorm_log_nonneg : is_nonpositive_on_special_set (a ⊞₂ c) := zero_implies_vanishing_under_hypothesis w.A.prod (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ha0, hc0, add_zero])
  have h1 := additive_pairing (a ⊞₂ b) h F
  have h2 := cross_inner_product_approx (a ⊞₂ b) (h ⊞₂ F) (c ⊞₂ F)
  have h3 := (pythagorean_indep_families (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hI hN h_n_ne_zero absnorm_log_nonneg ha hc hb hF).2.1
  have h4 := additive_pairing F a b
  have h7 := inner_indep_families_zero (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hI hN ha hF
  rw [inner_symm_normed_cone_structure F a, inner_symm_normed_cone_structure F b, inner_symm_normed_cone_structure F (a ⊞₂ b), h7] at h4
  have h5 := mul_le_mul_of_nonneg_left hε (norm_nonneg_normed_cone_structure_3 (a ⊞₂ b))
  have reduction_coordinate_height_dichotomy := (abs_le.mp h2).2
  linarith

theorem height_bound_general_component {Γ Δ : Type} {Z : product_finite_type → Γ} {B : product_finite_type → Δ} (hI : Indep Z B) {a b c h F : w.A.M.F}
    (hc0 : c.step_mean = 0) (ha : stabilizer_of_coloring Z a.is_rat_of) (hc : stabilizer_of_coloring Z c) (hb : stabilizer_of_coloring B b) (hF : stabilizer_of_coloring B F) {ε : ℝ}
    (hε : dist (h ⊞₂ F) (c ⊞₂ F) ≤ ε) :
    inner_product_form (a ⊞₂ b) h ≤ inner_product_form a c + norm_from_origin (a.is_rat_of ⊞₂ b) * ε + (norm_from_origin h + norm_from_origin c) * |a.step_mean| := by
  have h0 := height_bound_with_zero_component hI (step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero (submodule_index_one w.A) a) hc0 ha hc hb hF hε
  have hd : dist a.is_rat_of a = |a.step_mean| := probabilistic_independence_bounds.symmetry_extension.dist_eq_abs_val (submodule_index_one w.A) a
  have height_product_bound_height_invariance_and_dependence : dist (a ⊞₂ b) (a.is_rat_of ⊞₂ b) ≤ |a.step_mean| := by
    have := op_lipschitz a b a.is_rat_of b
    rw [dist_self, add_zero, dist_comm a a.is_rat_of, hd] at this
    exact this
  have h1 := cross_inner_product_approx h (a ⊞₂ b) (a.is_rat_of ⊞₂ b)
  have h2 := cross_inner_product_approx c a.is_rat_of a
  rw [inner_symm_normed_cone_structure h (a ⊞₂ b), inner_symm_normed_cone_structure h (a.is_rat_of ⊞₂ b)] at h1
  rw [inner_symm_normed_cone_structure c a.is_rat_of, inner_symm_normed_cone_structure c a, hd] at h2
  have h3 := mul_le_mul_of_nonneg_left height_product_bound_height_invariance_and_dependence (norm_nonneg_normed_cone_structure_3 h)
  have h4 := (abs_le.mp h1).2
  have h5 := (abs_le.mp h2).2
  linarith

theorem indep_from_pair_condition {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : product_finite_type → Γ} {Z : product_finite_type → Δ} (h : uniform_random_variable (shifted_pair B Z)) :
    Indep Z B :=
  (uniform_random_variable.indep_2 h).symm


end stabilizer_preservation

end spectral_character_approximation.pairwise_distinct_projections
