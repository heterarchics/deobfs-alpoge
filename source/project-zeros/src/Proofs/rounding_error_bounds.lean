module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
import Proofs.multicomplex_approximation
import Proofs.step_convolution_rank_bound
import Proofs.step_projection_volume
import Proofs.one_point_embedding_data
import Proofs.diagram_dual_map_bounds
import Proofs.height_divisor_minkowski
import Proofs.normed_cone_structure
import Proofs.projection_orth_decomp
import Proofs.lattice_step_functions
import Proofs.joint_measure_shifts
import Proofs.step_function_lattice_metric
import Proofs.equidistribution_sieve_bounds
import Proofs.admissible_density_projection
import Proofs.independent_family_props
import Proofs.kernel_equivariance_local
import Proofs.sup_convolution_approximation
import Proofs.step_function_operations
import Proofs.amfm_process_factors

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}
variable {witness_4 Γ nested_bool_fin_sum_type : Type} [Fintype witness_4] [Fintype Γ] [Fintype nested_bool_fin_sum_type] {k : ℕ} {ν : Fin k → ℤ}

private theorem dist_squared_triangle_inequality_zmod_equidistribution_main (u x F : w.A.M.F) :
    dist u (x ⊞₂ F) ^ 2 ≤ dist u x ^ 2 + norm_from_origin F ^ 2 + 2 * inner_product_form x F - 2 * inner_product_form u F := by
  have h1 := dist_sq_expansion_normed_cone_structure u (x ⊞₂ F)
  have h2 := dist_sq_expansion_normed_cone_structure u x
  have h3 := norm_sq_expansion x F
  have h4 := additive_pairing u x F
  nlinarith

private theorem rounding_preserves {Δ : Type} {Z : product_finite_type → Δ} {y : w.A.M.F} (h : stabilizer_of_coloring Z y) (R : ℕ) (t : ℝ≥0) :
    stabilizer_of_coloring Z (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) := by
  intro g hg
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.cyclic_permutation, embedding_weighted_sum_approximation.truncation_commutes_with_hom, ← admissible_structure_entropy_decomposition_determinant.cyclic_permutation,
    ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, smul_comm g t y, h g hg]

private theorem injective_indexed_sum_equals_smul {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (L : w.A.M.F) (R : ℕ)
    (hL : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations L R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
      (fun _ => L) R (fun _ => hL)).mk_step_function_data.support_pair p = (k : ℝ≥0) • L := by
  set D := build_diophantine_approx_data (A := w.A) (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
    (fun _ => L) R (fun _ => hL) with hD
  have hM : w.A.M.top_val = 1 := submodule_index_one w.A
  set N : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ) with card_def_x
  have hN : Function.Injective N := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  have hg : ∀ v, D.g v = matrix_step_filtration_foundations.matrix_from_fin3 (N v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, build_diophantine_approx_data, matrix_from_fin3, matrix_step_filtration_foundations.matrix_from_fin3, N, ]
  have h_red : norm_from_origin (D.mk_step_function_data.support_pair p) ≤ k * norm_from_origin L := by
    have h1 := (measure_minkowski_constructions.lipschitz_and_norm_bound_measure_minkowski_constructions_2 hM hN (z := D.z) (z' := D.z) (fun _ => ⟨R, hL⟩) (fun _ => ⟨R, hL⟩) hp).2
    rw [measure_minkowski_constructions.height_eq_divisor_height hM D hg hp] at h1
    have hz : ∀ v, D.z v = L := fun _ => rfl
    simpa [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hpos : ∑ v, inner_product_form (D.z v) L ≤ inner_product_form (D.mk_step_function_data.support_pair p) L := matrix_step_filtration_foundations.u0_lower_bound D p hp L
  have hsum : ∑ v, inner_product_form (D.z v) L = k * norm_from_origin L ^ 2 := by
    have hz : ∀ v, inner_product_form (D.z v) L = norm_from_origin L ^ 2 := fun _ => norm_sq_eq_sq_norm L
    simp [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := dist_sq_expansion_normed_cone_structure (D.mk_step_function_data.support_pair p) ((k : ℝ≥0) • L)
  rw [norm_smul_nnreal, inner_smul_right_normed_cone_structure] at hd
  have hF0 := norm_nonneg_normed_cone_structure_3 (D.mk_step_function_data.support_pair p)
  have l_pos := norm_nonneg_normed_cone_structure_3 L
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : norm_from_origin (D.mk_step_function_data.support_pair p) ^ 2 ≤ (k * norm_from_origin L) ^ 2 := pow_le_pow_left₀ hF0 h_red 2
  have hle : dist (D.mk_step_function_data.support_pair p) ((k : ℝ≥0) • L) ^ 2 ≤ 0 := by
    rw [hd]
    push_cast
    nlinarith [hpos, hsum, hsq]
  have h0 : dist (D.mk_step_function_data.support_pair p) ((k : ℝ≥0) • L) = 0 := by
    have := dist_nonneg (x := D.mk_step_function_data.support_pair p) (y := (k : ℝ≥0) • L)
    nlinarith
  exact dist_eq_zero.1 h0

private theorem truncation_idempotent_on_truncated {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) : (t • u).is_rat_trunc (R : ℝ≥0) = t • u := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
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

private theorem distance_bound_under_scaling {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) (hud : dist u x ≤ o) :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have inverse_complexity_factor : dist ((t • x).is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos ((t • x).is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).is_rat_trunc (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [truncation_idempotent_on_truncated ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ((t • x).is_rat_trunc (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ((t • x).is_rat_trunc (R : ℝ≥0)), dist_comm (t • u) (t • x)]


private theorem rounding_error_at_most_two (x : w.A.M.F) (t : ℝ≥0) :
    ∃ R' : ℕ, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • x)) (t • x) ≤ 2 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  obtain ⟨n, hn⟩ := ((step_function_structure_entropy_decomposition_determinant.shift_approximates_x (t • x)).eventually (gt_mem_nhds one_pos)).exists
  refine ⟨n, ?_⟩
  have inverse_complexity_factor : dist ((t • x).is_rat_trunc (n : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded n (t • x)) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos ((t • x).is_rat_trunc (n : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have h3 := dist_triangle (matrix_step_filtration_foundations.trunc_id_of_bounded n (t • x)) ((t • x).is_rat_trunc (n : ℝ≥0)) (t • x)
  linarith [dist_comm (matrix_step_filtration_foundations.trunc_id_of_bounded n (t • x)) ((t • x).is_rat_trunc (n : ℝ≥0)),
    dist_comm ((t • x).is_rat_trunc (n : ℝ≥0)) (t • x)]

private theorem sieve_error_term_bounds {D d h_finite_place_log e₀ e₁ o t : ℝ} (hD : 0 ≤ D) (log_lead_exists : 0 ≤ h_finite_place_log) (he₀ : 0 ≤ e₀) (ho : 0 ≤ o)
    (ht : 0 < t) (moller_character_formula : 0 ≤ d) (hd : d ≤ h_finite_place_log + (e₀ + 4 * o + 16 / t))
    (hsq : D ^ 2 ≤ d ^ 2 + h_finite_place_log ^ 2 + 2 * e₁ - 2 * h_finite_place_log ^ 2) :
    D ≤ 100 * (e₀ + √e₁ + √((e₀ + o + 1 / t) * (h_finite_place_log + 1)) + o + 1 / t) := by
  set b := e₀ + o + 1 / t with hb
  set a := e₀ + 4 * o + 16 / t with ha
  have height_eq_one_when_in_ring : 0 < 1 / t := by positivity
  have corollary_Q : 0 < b := by rw [hb]; linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hab : a ≤ 16 * b := by
    rw [ha, hb]
    have : 16 / t = 16 * (1 / t) := by ring
    linarith
  set S1 := √e₁ with hS1
  set kth_power_subalgebra_galois_action := √(b * (h_finite_place_log + 1)) with hS2
  have h_s_ge_ten : 0 ≤ S1 := Real.sqrt_nonneg _
  have s_pow_20_pos : 0 ≤ kth_power_subalgebra_galois_action := Real.sqrt_nonneg _
  have he1 : e₁ ≤ S1 ^ 2 := by
    rcases le_or_gt 0 e₁ with h | h
    · rw [hS1, Real.sq_sqrt h]
    · nlinarith [sq_nonneg S1]
  have h_poly_bound_6 : kth_power_subalgebra_galois_action ^ 2 = b * (h_finite_place_log + 1) := by
    rw [hS2, Real.sq_sqrt]
    positivity
  have h_sq_le_mq_bound : d ^ 2 ≤ (h_finite_place_log + a) ^ 2 := pow_le_pow_left₀ moller_character_formula hd 2
  have local_cont_diff_congruence_2 : D ^ 2 ≤ (100 * (b + S1 + kth_power_subalgebra_galois_action)) ^ 2 := by
    have h1 : D ^ 2 ≤ 2 * a * h_finite_place_log + a ^ 2 + 2 * S1 ^ 2 := by nlinarith
    have h2 : 2 * a * h_finite_place_log ≤ 32 * (b * h_finite_place_log) := by nlinarith
    have h3 : a ^ 2 ≤ 256 * b ^ 2 := by nlinarith
    have h4 : b * h_finite_place_log ≤ kth_power_subalgebra_galois_action ^ 2 := by rw [h_poly_bound_6]; nlinarith
    nlinarith [mul_nonneg corollary_Q.le h_s_ge_ten, mul_nonneg corollary_Q.le s_pow_20_pos, mul_nonneg h_s_ge_ten s_pow_20_pos]
  have r_nonneg : 0 ≤ 100 * (b + S1 + kth_power_subalgebra_galois_action) := by positivity
  have h_obtain_mid : D ≤ 100 * (b + S1 + kth_power_subalgebra_galois_action) := by
    by_contra h
    have h' : 100 * (b + S1 + kth_power_subalgebra_galois_action) < D := lt_of_not_ge h
    nlinarith
  have q_exists : 100 * (e₀ + S1 + kth_power_subalgebra_galois_action + o + 1 / t) = 100 * (b + S1 + kth_power_subalgebra_galois_action) := by rw [hb]; ring
  rw [q_exists]
  exact h_obtain_mid

theorem approximate_map_distance_bound (hk : 0 < k) (hν : Function.Injective ν) {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt)
    {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (ξ : Fin k → approximation_data_field_sieve_construction w witness_4) (h_k_witness : Fin k → approximation_data_field_sieve_construction w Γ) (j : nested_bool_fin_sum_type × Γ → witness_4)
    (hj : uniform_fiber_cardinality j) {e₀ e₁ o : ℝ} (he₀ : 0 ≤ e₀) (ho : 0 ≤ o) (hξ : ∀ v, approximable_by_ball (ξ v) (R / t) o)
    (xi_ne_zero : ∀ v, approximable_by_ball (h_k_witness v) (R / t) o) {B : product_finite_type → nested_bool_fin_sum_type} {X : product_finite_type → Γ} (hBX : uniform_random_variable fun o => (B o, X o))
    (h₀ : ∀ v, dist ((ξ v).Y (fun o => j (B o, X o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B)
      ((h_k_witness v).Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ e₀)
    (h₁ : inner_product_form ((to_multilinear_map hν pt t R ξ).Y fun o => j (B o, X o)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ e₁) :
    dist ((to_multilinear_map hν pt t R ξ).Y (fun o => j (B o, X o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B)
      ((to_multilinear_map hν pt t R h_k_witness).Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤
      100 * (e₀ + √e₁ + √((e₀ + o + 1 / t) * (norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) + 1)) + o + 1 / t) := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hB, hX, h_ae_linear⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hBX
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun o => j (B o, X o) := composition_preserves_property_predicate_height_bounds hj _ hBX
  have zero_character_bounded_denominator : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := existence_special_eigenvector.1
    rw [e1, e2] at hg
    norm_num at hg
  set F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B with h_theta_zero_linear
  set Z : product_finite_type → witness_4 := fun o => j (B o, X o) with z_def_4
  obtain ⟨R', hR'⟩ := rounding_error_at_most_two F t
  set matrix_factorization_inductive := matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • F) with h_matrix_factorization
  set h_zero_smul : Fin k → w.A.M.F := fun v => matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (h_k_witness v).Y X) with set_max_bound
  have hL : ∀ v, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y Z)) (t • (ξ v).Y Z) ≤ 2 * (t * o) + 1 := fun v => by
    obtain ⟨u, hu, hud⟩ := hξ v Z one_point_weighted_sum_probabilistic_independence_bounds
    exact distance_bound_under_scaling ht hu hud
  have l_pos : ∀ v, dist (h_zero_smul v) (t • (h_k_witness v).Y X) ≤ 2 * (t * o) + 1 := fun v => by
    obtain ⟨u, hu, hud⟩ := xi_ne_zero v X hX
    exact distance_bound_under_scaling ht hu hud
  have almost_every : ∀ v, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y Z)) (matrix_factorization_inductive ⊞₂ h_zero_smul v) ≤
      t * (norm_from_origin F + e₀) + 4 * (t * o) + 4 := by
    intro v
    have a1 : dist ((ξ v).Y Z) (F ⊞₂ (h_k_witness v).Y X) ≤ norm_from_origin F + e₀ := by
      have h := dist_triangle ((ξ v).Y Z) ((ξ v).Y Z ⊞₂ F) (F ⊞₂ (h_k_witness v).Y X)
      rw [dist_op_right, op_commutativity F] at h
      rw [op_commutativity F]
      linarith [h₀ v]
    have a2 : dist (t • (ξ v).Y Z) (t • F ⊞₂ t • (h_k_witness v).Y X) ≤ t * (norm_from_origin F + e₀) := by
      rw [← smul_dist_add, normed_smul_metric_space.dist_smul_nnreal]
      exact mul_le_mul_of_nonneg_left a1 t.2
    have a3 : dist (t • F ⊞₂ t • (h_k_witness v).Y X) (matrix_factorization_inductive ⊞₂ h_zero_smul v) ≤ 2 + (2 * (t * o) + 1) := by
      refine (op_lipschitz _ _ _ _).trans ?_
      rw [dist_comm (t • F), dist_comm (t • (h_k_witness v).Y X)]
      exact add_le_add hR' (l_pos v)
    have h4 := dist_triangle4 (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y Z)) (t • (ξ v).Y Z)
      (t • F ⊞₂ t • (h_k_witness v).Y X) (matrix_factorization_inductive ⊞₂ h_zero_smul v)
    linarith [hL v]

  have hsL : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (matrix_factorization_inductive ⊞₂ h_zero_smul v) (R' + R) := fun v =>
    step_function_convolution_height.convolution_preserves_rank_bound (matrix_step_filtration_foundations.trunc_satisfies_bound R' _) (matrix_step_filtration_foundations.trunc_satisfies_bound R _)
  set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq_def
  set f := (construct_approximating_family hν t R ξ Z).mk_step_function_data.support_pair q with hf_def
  set pair_zero_eq_encode_decode_state := (construct_approximating_family hν t R h_k_witness X).mk_step_function_data.support_pair q with h_pair_zero_eq
  have h_eval_distance_le := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances (construct_approximating_family hν t R ξ Z)
    (mk_configured_data hν (fun v => matrix_factorization_inductive ⊞₂ h_zero_smul v) (R' + R) hsL) rfl q zero_character_bounded_denominator
  have bound_add_diophantine_approximation_bounds_7 := dist_triangle_inequality_multicomplex hν existence_special_eigenvector (A := B) (X := X) hBX (y := fun _ => matrix_factorization_inductive) (y' := h_zero_smul)
    (R := R') (R' := R) (fun _ => matrix_step_filtration_foundations.trunc_satisfies_bound R' _) (fun v => matrix_step_filtration_foundations.trunc_satisfies_bound R _) hsL
    (fun _ => rounding_preserves (W_Z_satisfies_predicate hB.1) R' t) (fun v => rounding_preserves ((h_k_witness v).fix X hX) R t)
  have hconst : (mk_configured_data hν (fun _ => matrix_factorization_inductive) R' (fun _ => matrix_step_filtration_foundations.trunc_satisfies_bound R' _)).mk_step_function_data.support_pair q =
      (k : ℝ≥0) • matrix_factorization_inductive := injective_indexed_sum_equals_smul hν matrix_factorization_inductive R' (matrix_step_filtration_foundations.trunc_satisfies_bound R' _) zero_character_bounded_denominator
  rw [hconst] at bound_add_diophantine_approximation_bounds_7
  have hsum : ∑ v, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (ξ v).Y Z)) (matrix_factorization_inductive ⊞₂ h_zero_smul v) ≤
      k * (t * (norm_from_origin F + e₀) + 4 * (t * o) + 4) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => almost_every v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have h_dist_bound_9 : dist f ((mk_configured_data hν (fun v => matrix_factorization_inductive ⊞₂ h_zero_smul v) (R' + R) hsL).mk_step_function_data.support_pair q) ≤
      k * (t * (norm_from_origin F + e₀) + 4 * (t * o) + 4) := le_trans h_eval_distance_le hsum
  have last_component_7 : dist f ((k : ℝ≥0) • matrix_factorization_inductive ⊞₂ pair_zero_eq_encode_decode_state) ≤ k * (t * (norm_from_origin F + e₀) + 4 * (t * o) + 4) + 10 * k := by
    have h := dist_triangle f ((mk_configured_data hν (fun v => matrix_factorization_inductive ⊞₂ h_zero_smul v) (R' + R) hsL).mk_step_function_data.support_pair q)
      ((k : ℝ≥0) • matrix_factorization_inductive ⊞₂ pair_zero_eq_encode_decode_state)
    have h' : dist ((mk_configured_data hν (fun v => matrix_factorization_inductive ⊞₂ h_zero_smul v) (R' + R) hsL).mk_step_function_data.support_pair q) ((k : ℝ≥0) • matrix_factorization_inductive ⊞₂ pair_zero_eq_encode_decode_state) ≤ 10 * k :=
      bound_add_diophantine_approximation_bounds_7
    linarith

  set s : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with h_sigma_over_sqrt_m
  set c := (to_multilinear_map hν pt t R ξ).Y Z with h_c_def_4
  set c0 := (to_multilinear_map hν pt t R h_k_witness).Y X with hc0_2
  have hc : c = s • f.is_rat_of := rfl
  have hc0 : c0 = s • pair_zero_eq_encode_decode_state.is_rat_of := rfl
  have hk' : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
  have hsk : s * (k : ℝ≥0) = t⁻¹ := by
    rw [h_sigma_over_sqrt_m, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hk', one_mul]
  have hM : s • ((k : ℝ≥0) • matrix_factorization_inductive ⊞₂ pair_zero_eq_encode_decode_state) = t⁻¹ • matrix_factorization_inductive ⊞₂ s • pair_zero_eq_encode_decode_state := by
    rw [smul_dist_add, smul_smul, hsk]
  have h5 : dist c (t⁻¹ • matrix_factorization_inductive ⊞₂ s • pair_zero_eq_encode_decode_state).is_rat_of ≤ s * dist f ((k : ℝ≥0) • matrix_factorization_inductive ⊞₂ pair_zero_eq_encode_decode_state) := by
    rw [hc, ← step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, ← hM]
    refine (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _).trans ?_
    rw [normed_smul_metric_space.dist_smul_nnreal]
  have h_c0_ne_zero : c0 = (s • pair_zero_eq_encode_decode_state).translate_step (-(s • pair_zero_eq_encode_decode_state).step_mean) := by
    rw [hc0, ← step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps]
    rfl
  have h_val_ideal : (t⁻¹ • matrix_factorization_inductive ⊞₂ s • pair_zero_eq_encode_decode_state).is_rat_of = (t⁻¹ • matrix_factorization_inductive ⊞₂ c0).is_rat_of := by
    rw [h_c0_ne_zero, op_commutativity (t⁻¹ • matrix_factorization_inductive) ((s • pair_zero_eq_encode_decode_state).translate_step _), step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, step_function_structure_entropy_decomposition_determinant.valuation_scalar_invariant hm,
      op_commutativity (t⁻¹ • matrix_factorization_inductive) (s • pair_zero_eq_encode_decode_state)]
  have step_mean_zero_6 : (c0 ⊞₂ F).step_mean = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (to_multilinear_map hν pt t R h_k_witness).mean X hX, h_theta_zero_linear, amfm_entropy_decomposition.local_zero _ hB.1]
    ring
  have hT : (c0 ⊞₂ F).is_rat_of = c0 ⊞₂ F := by
    have h := probabilistic_independence_bounds.symmetry_extension.dist_eq_abs_val hm (c0 ⊞₂ F)
    rw [step_mean_zero_6, abs_zero] at h
    exact dist_eq_zero.1 h
  have h_le_hi : dist (t⁻¹ • matrix_factorization_inductive) F ≤ 2 / t := by
    have hF' : F = t⁻¹ • (t • F) := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [hF', normed_smul_metric_space.dist_smul_nnreal]
    calc ((t⁻¹ : ℝ≥0) : ℝ) * dist matrix_factorization_inductive (t • F) ≤ ((t⁻¹ : ℝ≥0) : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left hR' (by positivity)
      _ = 2 / t := by push_cast; ring
  have reduction_coordinate_height_dichotomy : dist (t⁻¹ • matrix_factorization_inductive ⊞₂ s • pair_zero_eq_encode_decode_state).is_rat_of (c0 ⊞₂ F) ≤ 2 / t := by
    rw [h_val_ideal, ← hT, op_commutativity c0 F]
    refine (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _).trans ?_
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_le_hi
  have h_case : dist c (c0 ⊞₂ F) ≤ norm_from_origin F + (e₀ + 4 * o + 16 / t) := by
    have h7 : (s : ℝ) * dist f ((k : ℝ≥0) • matrix_factorization_inductive ⊞₂ pair_zero_eq_encode_decode_state) ≤ norm_from_origin F + e₀ + 4 * o + 14 / t := by
      calc (s : ℝ) * dist f ((k : ℝ≥0) • matrix_factorization_inductive ⊞₂ pair_zero_eq_encode_decode_state)
          ≤ (s : ℝ) * (k * (t * (norm_from_origin F + e₀) + 4 * (t * o) + 4) + 10 * k) :=
            mul_le_mul_of_nonneg_left last_component_7 s.2
        _ = norm_from_origin F + e₀ + 4 * o + 14 / t := by
            rw [h_sigma_over_sqrt_m]
            push_cast
            field_simp
            ring
    have pow_k_eq_16 : (16 : ℝ) / t = 14 / t + 2 / t := by ring
    linarith [dist_triangle c (t⁻¹ • matrix_factorization_inductive ⊞₂ s • pair_zero_eq_encode_decode_state).is_rat_of (c0 ⊞₂ F)]
  have h_inner_prod_zero_3 : inner_product_form c0 F = 0 := (indep_conditional_expectation_orthogonality h_ae_linear.symm ((to_multilinear_map hν pt t R h_k_witness).fix X hX)).2
  have h_norm_sq_bound_6 : norm_from_origin F ^ 2 ≤ inner_product_form (c0 ⊞₂ F) F := by
    have h := additive_pairing F c0 F
    rw [inner_symm_normed_cone_structure F c0, h_inner_prod_zero_3, norm_sq_eq_sq_norm, inner_symm_normed_cone_structure F (c0 ⊞₂ F)] at h
    linarith
  have hcone := dist_squared_triangle_inequality_zmod_equidistribution_main (c0 ⊞₂ F) c F
  rw [dist_comm]
  exact sieve_error_term_bounds (D := dist (c0 ⊞₂ F) (c ⊞₂ F)) (d := dist (c0 ⊞₂ F) c) dist_nonneg (norm_nonneg_normed_cone_structure_3 F)
    he₀ ho height_of_finite_family_nonneg dist_nonneg (by rw [dist_comm]; exact h_case) (by linarith)

end spectral_character_approximation.zmod_equidistribution_main
