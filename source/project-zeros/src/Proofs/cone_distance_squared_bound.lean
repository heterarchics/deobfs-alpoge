module
public import Proofs.three_point_sieve
public import Proofs.cone_evaluation_sieve
public import Proofs.orthogonal_cone_family
public import Proofs.cone_eval_mod_p
public import Proofs.coprime_polynomial_discrepancy
public import Proofs.cone_decomposition_validity
public import Proofs.weighted_sum_relations
public import Proofs.normed_cone_structure
public import Proofs.gaussian_factor_summation
public import Proofs.good_regime_eventual_bounds
public import Proofs.event_probability_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.orthogonal_cone_family

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}

theorem single_cone_distance_squared_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p)
    {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {tag_of : ℝ≥0} {J : Set ℝ}
    (left_kernel_of_one_minus_eps : MeasurableSet J) (h_smooth_perturbation : J ⊆ Set.Ici (2 * (tag_of : ℝ)) ∩ open_interval_one_to_p p) :
    dist (fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun x => cone_family_by_option_int S n ((tag_of * (complement_weight (three_point_index p x)).toNNReal) •
        decreasing_scalar_cone_sequence r n (J.indicator fun _ => (1 : ℝ≥0))) Z (Q_to_B (three_point_index p x))) (option_int_type.mk_word p (some 0)))
      (additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun _ : Fin (r + 1) =>
        (tag_of * r) • additive_combinatorics_sieve.Cone.truncate_at_j n (J.indicator fun _ => (1 : ℝ≥0))) Z) ^ 2 ≤
      (r + 1) * r ^ 2 * n * Real.log p := by
  classical
  set I : ℝ := inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (J.indicator fun _ => (1 : ℝ≥0)))
    (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (J.indicator fun _ => (1 : ℝ≥0))) with hI
  set z : OnePoint (ZMod p) → W.M.F := fun x => cone_family_by_option_int S n ((tag_of * (complement_weight (three_point_index p x)).toNNReal) •
    decreasing_scalar_cone_sequence r n (J.indicator fun _ => (1 : ℝ≥0))) Z (Q_to_B (three_point_index p x)) with hz
  set X := additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun _ : Fin (r + 1) =>
    (tag_of * r) • additive_combinatorics_sieve.Cone.truncate_at_j n (J.indicator fun _ => (1 : ℝ≥0))) Z with hX
  set s := option_int_type.mk_word p (some 0)
  have h1 := second_moment_bound_orthogonal_cone_family S hW hn hp one_point_weighted_sum_probabilistic_independence_bounds left_kernel_of_one_minus_eps h_smooth_perturbation (Z' := fun _ : product_finite_type => ()) (modular_update_probability.indep_trivial one_point_weighted_sum_probabilistic_independence_bounds.1)
    (y := fun _ => 0) (fun _ _ => filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _) s
  simp only [normed_smul_metric_space.op_zero_right, lipschitz_homomorphism_fiber_function.vanishing_of_constant_function, normed_smul_metric_space.norm_zero_normed_cone_structure_3] at h1
  have h3 : n * tag_of ^ 2 * r * I * 2 * (r * (r + 1) / 2) ≤ inner_product_form (fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) z s) X := by
    refine le_trans (le_of_eq ?_) (weighted_sum_le_avg (three_point_set_sieve_constructions p) z s X)
    rw [Finset.sum_congr rfl fun x _ => cross_term_volume_formula S left_kernel_of_one_minus_eps one_point_weighted_sum_probabilistic_independence_bounds _ tag_of _,
      sum_reindex_by_cube_root (fun k => (n : ℝ) * ((tag_of * (complement_weight k).toNNReal : ℝ≥0) : ℝ) * tag_of * r * I * (r * (r + 1) / 2))]
    simp only [NNReal.coe_mul, fun k => Real.coe_toNNReal _ (weight_nonneg_sum_two.1 k).1]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, weight_nonneg_sum_two.2]
    ring
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, ← normed_smul_metric_space.norm_sq_eq_sq_norm X, hX, diagonal_term_volume_formula S left_kernel_of_one_minus_eps one_point_weighted_sum_probabilistic_independence_bounds tag_of]
  push_cast at h1 h3 ⊢
  nlinarith

private theorem off_diagonal_double_sum_vanishes {κ : ℕ} (f : Fin κ → Fin κ → ℝ) (hf : ∀ k l, k ≠ l → f k l = 0) :
    ∑ k, ∑ l, f k l = ∑ k, f k k :=
  Finset.sum_congr rfl fun k _ =>
    Finset.sum_eq_single k (fun l _ hl => hf k l (Ne.symm hl)) (by simp)

theorem multi_cone_distance_squared_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p)
    {κ : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {tag_of : ℝ≥0} {J : Set ℝ}
    (left_kernel_of_one_minus_eps : MeasurableSet J) (h_smooth_perturbation : J ⊆ Set.Ici (2 * (tag_of : ℝ)) ∩ open_interval_one_to_p p) :
    dist (fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun x => span_of_finset_pairwise Finset.univ fun k : Fin κ =>
        cone_family_by_option_int S n ((tag_of * (complement_weight (three_point_index p x)).toNNReal) • decreasing_scalar_cone_sequence r n (J.indicator fun _ => (1 : ℝ≥0)))
          (fun ω => Z ω k) (Q_to_B (three_point_index p x))) (option_int_type.mk_word p (some 0)))
      (span_of_finset_pairwise Finset.univ fun k : Fin κ => additive_combinatorics_sieve.Cone.cone_module_from_family S n (fun _ : Fin (r + 1) =>
        (tag_of * r) • additive_combinatorics_sieve.Cone.truncate_at_j n (J.indicator fun _ => (1 : ℝ≥0))) fun ω => Z ω k) ^ 2 ≤
      κ * ((r + 1) * r ^ 2 * n * Real.log p) := by
  classical
  set I : ℝ := inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (J.indicator fun _ => (1 : ℝ≥0)))
    (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (J.indicator fun _ => (1 : ℝ≥0))) with hI
  set c : mono_data r := fun _ => (tag_of * r) • additive_combinatorics_sieve.Cone.truncate_at_j n (J.indicator fun _ => (1 : ℝ≥0)) with hc
  have h_case : all_satisfy_predicate n c := fun _ => cone_indicator_membership left_kernel_of_one_minus_eps _
  have h_set_eq_2 : ∀ k, uniform_random_variable fun ω => Z ω k := fun k => ((indep_pi_iff (E := fun k ω => Z ω k)).1 one_point_weighted_sum_probabilistic_independence_bounds).1 k
  set L : Fin κ → OnePoint (ZMod p) → W.M.F := fun k x =>
    cone_family_by_option_int S n ((tag_of * (complement_weight (three_point_index p x)).toNNReal) • decreasing_scalar_cone_sequence r n (J.indicator fun _ => (1 : ℝ≥0)))
      (fun ω => Z ω k) (Q_to_B (three_point_index p x)) with hL
  set set_mapped_x : Fin κ → W.M.F := fun k => additive_combinatorics_sieve.Cone.cone_module_from_family S n c fun ω => Z ω k with four_k_eq
  set s0 := option_int_type.mk_word p (some 0)
  choose ℒ convex_set_exists hmem h_trace_zero using fun w => existence_of_orthogonal_family_with_parameter S one_point_weighted_sum_probabilistic_independence_bounds w
  have fderiv_input : ∀ k w, set_mapped_x k = cone_family_by_option_int S n c (fun ω => Z ω k) w := fun k w =>
    (cone_eval_constant_poly S h_case (fun _ => rfl) (h_set_eq_2 k) w).symm
  have hl_in_orthocomp : ∀ k x, L k x ∈ ℒ (Q_to_B (three_point_index p x)) := fun k x => hmem _ _ (indicator_cone_measurable left_kernel_of_one_minus_eps _) k
  have intro_arg : ∀ k w, set_mapped_x k ∈ ℒ w := fun k w => by rw [fderiv_input k w]; exact hmem w c h_case k
  set B : ℝ := n * ((r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * tag_of) ^ 2 * I) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ I := by
      rw [hI, ← integral_gamma_squared_eq_bilinear_form]
      exact setIntegral_nonneg additive_combinatorics_sieve.Cone.cone_set_is_measurable fun μ _ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    positivity
  have hnorm : ∀ t : Finset (Fin κ),
      norm_from_origin (fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun x => span_of_finset_pairwise t fun k => L k x) s0) ^ 2 ≤ t.card * B := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simp only [finsum_empty_is_zero, lipschitz_homomorphism_fiber_function.vanishing_of_constant_function, normed_smul_metric_space.norm_zero_normed_cone_structure_3, Finset.card_empty]
      simp
    · intro a t ha ih
      have hsplit : (fun x => span_of_finset_pairwise (insert a t) fun k => L k x) =
          fun x => L a x ⊞₂ span_of_finset_pairwise t fun k => L k x := by
        funext x
        exact independent_sum_insert (convex_set_exists (Q_to_B (three_point_index p x))) ha fun k _ => hl_in_orthocomp k x
      have hind : Indep (fun ω => Z ω a) fun ω (k : t) => Z ω k :=
        uniform_random_variable.indep_element_vs_rest (E := fun k ω => Z ω k) one_point_weighted_sum_probabilistic_independence_bounds (i := Subtype.val) fun k h => ha (h ▸ k.2)
      have hfix : ∀ v ∈ three_point_set_sieve_constructions p, stabilizer_of_coloring (fun ω (k : t) => Z ω k) (span_of_finset_pairwise t fun k => L k v) := by
        intro v _ g hg
        rw [smul_finite_sum]
        refine finset_sum_congr_modular_pair_constructions fun k hk => ?_
        refine stabilizer_of_coloring.mono (cone_eval_is_nonneg S (indicator_cone_measurable left_kernel_of_one_minus_eps _) (h_set_eq_2 k) _) (fun ω ω' h => ?_) g hg
        exact congrFun h ⟨k, hk⟩
      have h := second_moment_bound_orthogonal_cone_family S hW hn hp (h_set_eq_2 a) left_kernel_of_one_minus_eps h_smooth_perturbation hind hfix s0
      rw [hsplit, Finset.card_insert_of_notMem ha]
      calc norm_from_origin (fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun x => L a x ⊞₂ span_of_finset_pairwise t fun k => L k x) s0) ^ 2
          ≤ B + norm_from_origin (fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun x => span_of_finset_pairwise t fun k => L k x) s0) ^ 2 := h
        _ ≤ ((t.card + 1 : ℕ) : ℝ) * B := by push_cast; nlinarith [ih]
  have hX2 : inner_product_form (span_of_finset_pairwise Finset.univ set_mapped_x) (span_of_finset_pairwise Finset.univ set_mapped_x) =
      κ * ((r + 1) * (n * (((r : ℝ) * tag_of) ^ 2 * I))) := by
    rw [(convex_set_exists (Q_to_B 0)).pairing_of_sums_expansion (fun k _ => intro_arg k _) (fun k _ => intro_arg k _),
      off_diagonal_double_sum_vanishes _ fun k l exists_compatible_beta => by rw [fderiv_input k (Q_to_B 0), fderiv_input l (Q_to_B 0)]; exact h_trace_zero _ c c h_case h_case k l exists_compatible_beta]
    simp only [four_k_eq, hc, diagonal_term_volume_formula S left_kernel_of_one_minus_eps (h_set_eq_2 _) tag_of, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hI]
  have h_inner_le_norm : ∀ x, inner_product_form (span_of_finset_pairwise Finset.univ fun k => L k x) (span_of_finset_pairwise Finset.univ set_mapped_x) =
      κ * (n * (tag_of * (complement_weight (three_point_index p x)).toNNReal : ℝ≥0) * tag_of * r * I * (r * (r + 1) / 2)) := fun x => by
    rw [(convex_set_exists (Q_to_B (three_point_index p x))).pairing_of_sums_expansion (fun k _ => hl_in_orthocomp k x) (fun k _ => intro_arg k _),
      off_diagonal_double_sum_vanishes _ fun k l exists_compatible_beta => by
        rw [fderiv_input l (Q_to_B (three_point_index p x))]; exact h_trace_zero _ _ c (indicator_cone_measurable left_kernel_of_one_minus_eps _) h_case k l exists_compatible_beta]
    simp only [hL, four_k_eq, hc, cross_term_volume_formula S left_kernel_of_one_minus_eps (h_set_eq_2 _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hI]
  have h3 : κ * (n * tag_of ^ 2 * r * I * 2 * (r * (r + 1) / 2)) ≤
      inner_product_form (fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun x => span_of_finset_pairwise Finset.univ fun k => L k x) s0) (span_of_finset_pairwise Finset.univ set_mapped_x) := by
    refine le_trans (le_of_eq ?_) (weighted_sum_le_avg (three_point_set_sieve_constructions p) _ s0 _)
    rw [Finset.sum_congr rfl fun x _ => h_inner_le_norm x, sum_reindex_by_cube_root (fun k => (κ : ℝ) *
      (n * ((tag_of * (complement_weight k).toNNReal : ℝ≥0) : ℝ) * tag_of * r * I * (r * (r + 1) / 2)))]
    simp only [NNReal.coe_mul, fun k => Real.coe_toNNReal _ (weight_nonneg_sum_two.1 k).1]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, weight_nonneg_sum_two.2]
    ring
  have h1 := hnorm Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, ← normed_smul_metric_space.norm_sq_eq_sq_norm (span_of_finset_pairwise Finset.univ set_mapped_x), hX2]
  push_cast at h1 h3 ⊢
  nlinarith

end spectral_character_approximation.Filter
