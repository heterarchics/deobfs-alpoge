module

public import Proofs.gauss_sum_moment_function
public import Proofs.probabilistic_independence_bounds_5
import Proofs.cone_approximation_bounds_3
import Proofs.cone_decomposition_validity
import Proofs.cone_construction_properties
import Proofs.det_truncation_invariance
import Proofs.weighted_sum_relations
import Proofs.good_regime_eventual_bounds
import Proofs.normed_cone_structure
import Proofs.truncated_grid_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.truncation_cone_approximation.weight_functions_pairing
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.truncation_cone_approximation spectral_character_approximation.measurable_function_integral_properties

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private def weight_fn_infinity_case (m k : ℕ) (f : ℝ → ℕ) : mono_data m :=
  fun i j μ => if j < f μ then μ.toNNReal * ((m - (i : ℕ) + k : ℕ) : ℝ≥0) else 0

private def weight_fn_finite_case_with_offset (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : mono_data m :=
  fun i j μ => if j < f μ then (4 * (ϖ : ℝ) - μ).toNNReal * ((m - (i : ℕ) + k : ℕ) : ℝ≥0) else 0

private def weight_fn_finite_case_simple (m : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : mono_data m :=
  fun i j μ => if j < f μ then ϖ * ((3 * (m - (i : ℕ)) : ℕ) : ℝ≥0) else 0

private theorem simple_weight_eq_scalar_mul : (ϖ • scaled_indicator_tuple (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f) = weight_fn_finite_case_simple m ϖ f := by
  funext i j μ
  simp only [weight_fn_finite_case_simple, scaled_indicator_tuple, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  unfold spectral_character_approximation.truncation_cone_approximation.of_submodule
  by_cases h : j < f μ <;> simp [h]

private theorem infinity_weight_satisfies_weight_functions_pairing_2 (hf : bounded_support_function p n ϖ f) : all_satisfy_predicate n (weight_fn_infinity_case m k f) :=
  measurable_truncated_grid_property hf _ (fun _ => measurable_id.real_toNNReal.mul_const _) ((4 * ϖ) * ((m + k : ℕ) : ℝ≥0))
    fun i μ h => by
      have hμ := support_in_interval hf h
      gcongr
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith)]
        push_cast; exact hμ.2
      · exact_mod_cast (by omega)

private theorem offset_weight_satisfies_weight_functions_pairing_2 (hf : bounded_support_function p n ϖ f) : all_satisfy_predicate n (weight_fn_finite_case_with_offset m k ϖ f) :=
  measurable_truncated_grid_property hf _ (fun _ => (measurable_const.sub measurable_id).real_toNNReal.mul_const _)
    ((4 * ϖ) * ((m + k : ℕ) : ℝ≥0))
    fun i μ h => by
      have hμ := support_in_interval hf h
      gcongr
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hμ.2])]
        push_cast; have := hμ.1; linarith [ϖ.2]
      · exact_mod_cast (by omega)

private theorem simple_weight_satisfies (hf : bounded_support_function p n ϖ f) : all_satisfy_predicate n (weight_fn_finite_case_simple m ϖ f) :=
  measurable_truncated_grid_property hf _ (fun _ => measurable_const) (ϖ * ((3 * m : ℕ) : ℝ≥0))
    fun i μ _ => by gcongr; exact_mod_cast (by omega)

private theorem infinity_weight_satisfies_weight_functions_pairing_3 : modulus_growth_condition_sieve_constructions p (weight_fn_infinity_case m k f) := by
  intro i j μ _
  simp only [weight_fn_infinity_case, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · gcongr; omega
  · exact le_rfl

private theorem offset_weight_satisfies_weight_functions_pairing_3 : modulus_growth_condition_sieve_constructions p (weight_fn_finite_case_with_offset m k ϖ f) := by
  intro i j μ _
  simp only [weight_fn_finite_case_with_offset, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · gcongr; omega
  · exact le_rfl

private theorem infinity_weight_lipschitz (i : Fin m) (l : ℕ) (μ : ℝ) :
    weight_fn_infinity_case m k f i.castSucc l μ ≤ weight_fn_infinity_case m k f i.succ l μ + μ.toNNReal := by
  simp only [weight_fn_infinity_case, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · have e : m - (i : ℕ) + k = (m - ((i : ℕ) + 1) + k) + 1 := by omega
    rw [e, Nat.cast_succ, mul_add, mul_one]
  · simp

private theorem simple_weight_lipschitz (hf : bounded_support_function p n ϖ f) (i : Fin m) (l : ℕ) (μ : ℝ) :
    weight_fn_finite_case_simple m ϖ f i.castSucc l μ ≤ weight_fn_finite_case_simple m ϖ f i.succ l μ + μ.toNNReal := by
  simp only [weight_fn_finite_case_simple, Fin.val_succ, Fin.val_castSucc]
  split_ifs with h
  · have hμ := support_in_interval hf (by omega : 0 < f μ)
    have e : 3 * (m - (i : ℕ)) = 3 * (m - ((i : ℕ) + 1)) + 3 := by omega
    have h3 : 3 * ϖ ≤ μ.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith)]
      push_cast; exact hμ.1
    rw [e, Nat.cast_add, mul_add]
    gcongr
    calc ϖ * ((3 : ℕ) : ℝ≥0) = 3 * ϖ := by push_cast; ring
      _ ≤ μ.toNNReal := h3
  · simp

open Classical in
private def combined_weight_fn (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) (v : OnePoint (ZMod p)) : mono_data m :=
  if v = OnePoint.infty then weight_fn_infinity_case m k f else weight_fn_finite_case_simple m ϖ f

open Classical in
private def combined_offset_weight_fn (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) (v : OnePoint (ZMod p)) : mono_data m :=
  if v = OnePoint.infty then weight_fn_finite_case_with_offset m k ϖ f else 0

private def lift (p : ℕ) (v : OnePoint (ZMod p)) : option_int_type :=
  Option.elim v none fun a => some (if a = -1 then -1 else if a = -2 then -2 else ((ZMod.val a : ℕ) : ℤ))

private theorem lift_roundtrip (v : OnePoint (ZMod p)) : (lift p v).mk_word p = v := by
  rcases v with _ | a
  · rfl
  · simp only [lift, Option.elim, option_int_type.mk_word]
    split_ifs with h1 h2
    · subst h1; push_cast; rfl
    · subst h2; push_cast; rfl
    · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl

private theorem neg_one_ne_neg_two_mod_p : ((-1 : ℤ) : ZMod p) ≠ ((-2 : ℤ) : ZMod p) := by
  intro h
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) (-2) p).1 h
  have h2 : (p : ℤ) ∣ 1 := by have := h1.neg_right; simpa using this
  have h3 := Int.eq_one_of_dvd_one (by positivity) h2
  have := (Fact.out : p.Prime).one_lt
  omega

private theorem zero_is_valid_weight_functions_pairing : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (0 : W.M.F) := ⟨∅, entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _⟩

private theorem cone_eval_zero_eq_cone_map {Z : product_finite_type → Fin (m + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : ℤ) :
    cone_with_integer_shift S n (0 : mono_data m) Z v = 0 := by
  unfold cone_with_integer_shift
  have h0 : (0 : mono_data m) = (0 : ℝ≥0) • (0 : mono_data m) := (_root_.zero_smul ℝ≥0 (0 : mono_data m)).symm
  rw [h0, additive_combinatorics_sieve.Cone.smul_rational_approximation_construction S (fun _ => zero_function_satisfies_property _) 0 (spectral_character_approximation.cone_evaluation_bounds.finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _), normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]

private theorem smul_shift_decomposition (hf : bounded_support_function p n ϖ f) :
    (ϖ • scaled_indicator_tuple (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) f) = weight_fn_infinity_case m k f + weight_fn_finite_case_with_offset m k ϖ f := by
  funext i j μ
  simp only [scaled_indicator_tuple, Pi.smul_apply, Pi.add_apply, weight_fn_infinity_case, weight_fn_finite_case_with_offset]
  simp only [spectral_character_approximation.truncation_cone_approximation.of_submodule, smul_eq_mul, nsmul_eq_mul]
  by_cases h : j < f μ
  · simp only [h, if_true, mul_one]
    have hμ := support_in_interval hf (by omega : 0 < f μ)
    rw [← NNReal.coe_inj]
    push_cast
    rw [Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith),
      Real.coe_toNNReal _ (by linarith [hμ.2])]
    ring
  · simp [h]

private theorem neg_two_ne_neg_one_zmod : (-2 : ZMod p) ≠ -1 := fun h =>
  neg_one_ne_neg_two_mod_p (by push_cast; exact h.symm)

private theorem sum_lift_identity (hf : bounded_support_function p n ϖ f) {Z : product_finite_type → Fin (m + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    ∀ v ∈ three_point_finset p, (cone_family_by_option_int S n (combined_weight_fn m k ϖ f v) Z (lift p v) ⊞₂ cone_family_by_option_int S n (combined_offset_weight_fn m k ϖ f v) Z (lift p v) ⊞₂
      (0 : W.M.F)) = three_branch_moment_function S n (ϖ • scaled_indicator_tuple (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f)
        (ϖ • scaled_indicator_tuple (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f)
        (ϖ • scaled_indicator_tuple (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) f) Z v := by
  intro v boolean_component_weight
  rw [simple_weight_eq_scalar_mul]
  simp only [three_point_finset, Finset.mem_insert, Finset.mem_singleton] at boolean_component_weight
  rcases boolean_component_weight with rfl | rfl | rfl
  · have hne1 : option_int_type.mk_word p (some (-1)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have h_word_neq : option_int_type.mk_word p (some (-1)) ≠ option_int_type.mk_word p none := hne1
    have hne2 : option_int_type.mk_word p (some (-1)) ≠ option_int_type.mk_word p (some (-2)) := fun h =>
      neg_one_ne_neg_two_mod_p (Option.some_injective _ h)
    have hl : lift p (option_int_type.mk_word p (some (-1))) = some (-1) := by
      simp only [lift, Option.elim, option_int_type.mk_word]
      push_cast
      rw [if_pos rfl]
    rw [show combined_weight_fn m k ϖ f (option_int_type.mk_word p (some (-1))) = weight_fn_finite_case_simple m ϖ f from if_neg hne1,
      show combined_offset_weight_fn m k ϖ f (option_int_type.mk_word p (some (-1))) = 0 from if_neg hne1, hl]
    simp only [three_branch_moment_function, if_neg h_word_neq, if_neg hne2, cone_family_by_option_int, cone_eval_zero_eq_cone_map S one_point_weighted_sum_probabilistic_independence_bounds, normed_smul_metric_space.op_zero_right]
  · have hne1 : option_int_type.mk_word p (some (-2)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have h_word_neq : option_int_type.mk_word p (some (-2)) ≠ option_int_type.mk_word p none := hne1
    have hl : lift p (option_int_type.mk_word p (some (-2))) = some (-2) := by
      simp only [lift, Option.elim, option_int_type.mk_word]
      push_cast
      rw [if_neg neg_two_ne_neg_one_zmod, if_pos rfl]
    rw [show combined_weight_fn m k ϖ f (option_int_type.mk_word p (some (-2))) = weight_fn_finite_case_simple m ϖ f from if_neg hne1,
      show combined_offset_weight_fn m k ϖ f (option_int_type.mk_word p (some (-2))) = 0 from if_neg hne1, hl]
    simp only [three_branch_moment_function, if_neg h_word_neq, cone_family_by_option_int, cone_eval_zero_eq_cone_map S one_point_weighted_sum_probabilistic_independence_bounds, normed_smul_metric_space.op_zero_right, ite_true]
  · rw [show combined_weight_fn m k ϖ f (option_int_type.mk_word p none) = weight_fn_infinity_case m k f from if_pos rfl,
      show combined_offset_weight_fn m k ϖ f (option_int_type.mk_word p none) = weight_fn_finite_case_with_offset m k ϖ f from if_pos rfl,
      show lift p (option_int_type.mk_word p none) = none from rfl]
    simp only [three_branch_moment_function, cone_family_by_option_int, normed_smul_metric_space.op_zero_right]
    rw [smul_shift_decomposition hf]
    unfold cone_reversed_coefficients
    exact (additive_combinatorics_sieve.Cone.additive_rational_approximation_construction S (fun α => infinity_weight_satisfies_weight_functions_pairing_2 hf _) (fun α => offset_weight_satisfies_weight_functions_pairing_2 hf _) one_point_weighted_sum_probabilistic_independence_bounds).symm

private theorem log_deriv_integral_bound (hf : bounded_support_function p n ϖ f) (main_conjunction_third_group_holds : m + k = r) (μ : ℝ) :
    (∑ i, ∑ j ∈ Finset.range n, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (weight_fn_finite_case_simple m ϖ f i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (shifted_threshold_coefficient r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (weight_fn_finite_case_simple m ϖ f i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (shifted_threshold_coefficient r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (weight_fn_infinity_case m k f i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (shifted_threshold_coefficient r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n,
        (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((weight_fn_finite_case_with_offset m k ϖ f ∘ Fin.rev) i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (shifted_threshold_coefficient r m k f i j) μ : ℝ))
    - 2 * ∑ i, spectral_character_approximation.cone_evaluation_bounds.density_x m i * ∑ j ∈ Finset.range n,
        (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (shifted_threshold_coefficient r m k f i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => μ.toNNReal) μ : ℝ)
    - (ϖ : ℝ) * (∑ i, ∑ j ∈ Finset.range n,
        (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (shifted_threshold_coefficient r m k f i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (shifted_threshold_coefficient r m k f i j) μ : ℝ)) = 0 := by
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans
      (antisymmetric_sum_vanishes m n (f μ) (hf.le μ) (fun ν => (ϖ : ℝ) * ((5 * r - k + (m - ν) : ℕ) : ℝ)))
    simp only [weight_fn_finite_case_simple, weight_fn_infinity_case, weight_fn_finite_case_with_offset, shifted_threshold_coefficient, Function.comp_apply, Fin.val_rev, spectral_character_approximation.cone_evaluation_bounds.density_x]
    by_cases h : (i : ℕ) + j < f μ
    · have hj : j < f μ := by omega
      have hI := support_in_interval       hf (by omega : 0 < f μ)
      have hi : (i : ℕ) ≤ m := by omega
      have ht : m - ((i : ℕ) + j) ≤ m := Nat.sub_le _ _
      have h0 : 0 ≤ μ := by have := hI.1; have := ϖ.2; linarith
      have h4 : 0 ≤ 4 * (ϖ : ℝ) - μ := by linarith [hI.2]
      simp only [h, hj, if_true,
        show m - (m + 1 - ((i : ℕ) + 1)) + k = (i : ℕ) + k by omega,
        show 5 * r - k + (m - (i : ℕ) - j) = 5 * m + 4 * k + (m - ((i : ℕ) + j)) by omega,
        show 5 * r - k + (m - ((i : ℕ) + j)) = 5 * m + 4 * k + (m - ((i : ℕ) + j)) by omega]
      have hA : ((m - (i : ℕ) : ℕ) : ℝ) = (m : ℝ) - ((i : ℕ) : ℝ) := Nat.cast_sub hi
      have hB : ((m - (m - ((i : ℕ) + j)) : ℕ) : ℝ) = (m : ℝ) - ((m - ((i : ℕ) + j) : ℕ) : ℝ) :=
        Nat.cast_sub ht
      generalize m - ((i : ℕ) + j) = t at hB ⊢
      generalize m - (i : ℕ) = a at hA ⊢
      generalize m - t = b at hB ⊢
      push_cast
      rw [hA, hB, Real.coe_toNNReal _ h0, Real.coe_toNNReal _ h4]
      ring
    · simp [h]
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]

private theorem core_construction (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hf : bounded_support_function p n ϖ f) (main_conjunction_third_group_holds : m + k = r) :
    cone_pairing_sum p n (weight_fn_finite_case_simple m ϖ f) (shifted_threshold_coefficient r m k f) + cone_pairing_sum p n (weight_fn_finite_case_simple m ϖ f) (shifted_threshold_coefficient r m k f) +
      cone_pairing_sum p n (weight_fn_infinity_case m k f) (shifted_threshold_coefficient r m k f) + cone_pairing_sum_reversed p n (weight_fn_finite_case_with_offset m k ϖ f) (shifted_threshold_coefficient r m k f) - weighted_cone_sum_cone_evaluation_bounds_3 p n (shifted_threshold_coefficient r m k f) =
      ϖ * cone_pairing_sum p n (shifted_threshold_coefficient r m k f) (shifted_threshold_coefficient r m k f) := by
  have hP : all_satisfy_predicate n (shifted_threshold_coefficient r m k f) := of_truncation_cone_approximation hf
  have hz_property : all_satisfy_predicate n (weight_fn_finite_case_with_offset m k ϖ f ∘ Fin.rev) := fun i => offset_weight_satisfies_weight_functions_pairing_2 hf _
  rw [bilinear_form_reversal_symmetry, inner_product_integral_formula_measurable_function_integral_properties (simple_weight_satisfies hf) hP, inner_product_integral_formula_measurable_function_integral_properties (infinity_weight_satisfies_weight_functions_pairing_2 hf) hP, inner_product_integral_formula_measurable_function_integral_properties hz_property hP,
    norm_squared_integral_formula hW hP, inner_product_integral_formula_measurable_function_integral_properties hP hP]
  exact integral_linear_combination_measurable_function_integral_properties (integrable_double_sum_product (simple_weight_satisfies hf) hP) (integrable_double_sum_product (infinity_weight_satisfies_weight_functions_pairing_2 hf) hP) (integrable_double_sum_product hz_property hP)
    (integrable_weighted_sum_identity hW hP) (integrable_double_sum_product hP hP) _ (log_deriv_integral_bound hf main_conjunction_third_group_holds)

theorem cone_volume_upper_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : bounded_support_function p n ϖ f)
    (main_conjunction_third_group_holds : m + k = r) {Z : product_finite_type → Fin (m + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    cone_pairing_sum p n (shifted_threshold_coefficient r m k f) (shifted_threshold_coefficient r m k f) ≤ inner_product_form (weighted_average_moment_function S n ϖ m k f Z) (cone_with_integer_shift S n (shifted_threshold_coefficient r m k f) Z 0) := by
  classical
  have wronskian_vanishing_membership : all_satisfy_predicate n (shifted_threshold_coefficient r m k f) := of_truncation_cone_approximation hf
  have hy : ∀ v : OnePoint (ZMod p), all_satisfy_predicate n (combined_weight_fn m k ϖ f v) := by
    intro v
    by_cases boolean_component_weight : v = OnePoint.infty
    · rw [combined_weight_fn, if_pos boolean_component_weight]; exact infinity_weight_satisfies_weight_functions_pairing_2 hf
    · rw [combined_weight_fn, if_neg boolean_component_weight]; exact simple_weight_satisfies hf
  have hy₀ : ∀ v : OnePoint (ZMod p), all_satisfy_predicate n (combined_offset_weight_fn m k ϖ f v) := by
    intro v
    by_cases boolean_component_weight : v = OnePoint.infty
    · rw [combined_offset_weight_fn, if_pos boolean_component_weight]; exact offset_weight_satisfies_weight_functions_pairing_2 hf
    · rw [combined_offset_weight_fn, if_neg boolean_component_weight]; exact zero_function_satisfies_property
  have modulus_growth_2 : ∀ v : OnePoint (ZMod p), modulus_growth_condition_sieve_constructions p (combined_offset_weight_fn m k ϖ f v) := by
    intro v
    by_cases boolean_component_weight : v = OnePoint.infty
    · rw [combined_offset_weight_fn, if_pos boolean_component_weight]; exact offset_weight_satisfies_weight_functions_pairing_3
    · rw [combined_offset_weight_fn, if_neg boolean_component_weight]; exact fun _ _ _ _ => le_rfl
  have sieve_nonzero_cond : ∀ (v : OnePoint (ZMod p)) (i : Fin m) (l : ℕ), ∀ μ ∈ open_interval_one_to_p p, (∃ i' l', shifted_threshold_coefficient r m k f i' l' μ ≠ 0) →
      combined_weight_fn m k ϖ f v i.castSucc l μ ≤ combined_weight_fn m k ϖ f v i.succ l μ + μ.toNNReal := by
    intro v i l μ _ _
    by_cases boolean_component_weight : v = OnePoint.infty
    · rw [combined_weight_fn, if_pos boolean_component_weight]; exact infinity_weight_lipschitz i l μ
    · rw [combined_weight_fn, if_neg boolean_component_weight]; exact simple_weight_lipschitz hf i l μ
  have h_modulus_growth_3 : ∀ v : OnePoint (ZMod p), lift p v = none → modulus_growth_condition_sieve_constructions p (combined_weight_fn m k ϖ f v) := fun v boolean_component_weight => by
    have : v = OnePoint.infty := by rw [← lift_roundtrip v, boolean_component_weight]; rfl
    subst this
    rw [combined_weight_fn, if_pos rfl]
    exact infinity_weight_satisfies_weight_functions_pairing_3
  have key := sum_lower_bound_approximation_cone_evaluation_bounds_3 S hW hn one_point_weighted_sum_probabilistic_independence_bounds wronskian_vanishing_membership of_derived (three_point_finset p) (combined_weight_fn m k ϖ f) (combined_offset_weight_fn m k ϖ f) hy hy₀
    modulus_growth_2 sieve_nonzero_cond (lift p) (lift p) lift_roundtrip lift_roundtrip h_modulus_growth_3 (fun _ => (0 : W.M.F)) (fun _ => zero_is_valid_weight_functions_pairing) (some 0)
  have almost_every := entropy_decomposition_determinant.probabilistic_independence_bounds.sum_congr_fun (C := three_point_finset p) (sum_lift_identity S (k := k) hf one_point_weighted_sum_probabilistic_independence_bounds) (option_int_type.mk_word p (some 0))
  have hsum : ∑ v ∈ three_point_finset p, (cone_pairing_sum p n (combined_weight_fn m k ϖ f v) (shifted_threshold_coefficient r m k f) + cone_pairing_sum_reversed p n (combined_offset_weight_fn m k ϖ f v) (shifted_threshold_coefficient r m k f))
      - weighted_cone_sum_cone_evaluation_bounds_3 p n (shifted_threshold_coefficient r m k f) = ϖ * cone_pairing_sum p n (shifted_threshold_coefficient r m k f) (shifted_threshold_coefficient r m k f) := by
    have hne1 : option_int_type.mk_word p (some (-1)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have hne2 : option_int_type.mk_word p (some (-2)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have h_sum_solution : option_int_type.mk_word p (some (-1)) ≠ option_int_type.mk_word p (some (-2)) := fun h =>
      neg_one_ne_neg_two_mod_p (Option.some_injective _ h)
    have hN : three_point_finset p = {option_int_type.mk_word p (some (-1)), option_int_type.mk_word p (some (-2)), option_int_type.mk_word p none} := by
      ext x; simp [three_point_finset]
    have h1 : option_int_type.mk_word p (some (-1)) ∉ ({option_int_type.mk_word p (some (-2)), option_int_type.mk_word p none} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h_sum_solution, hne1⟩
    have h2 : option_int_type.mk_word p (some (-2)) ∉ ({option_int_type.mk_word p none} : Finset (OnePoint (ZMod p))) := by
      simp only [Finset.mem_singleton]
      exact hne2
    rw [hN, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      show combined_weight_fn m k ϖ f (option_int_type.mk_word p (some (-1))) = weight_fn_finite_case_simple m ϖ f from if_neg hne1,
      show combined_offset_weight_fn m k ϖ f (option_int_type.mk_word p (some (-1))) = 0 from if_neg hne1,
      show combined_weight_fn m k ϖ f (option_int_type.mk_word p (some (-2))) = weight_fn_finite_case_simple m ϖ f from if_neg hne2,
      show combined_offset_weight_fn m k ϖ f (option_int_type.mk_word p (some (-2))) = 0 from if_neg hne2,
      show combined_weight_fn m k ϖ f (option_int_type.mk_word p none) = weight_fn_infinity_case m k f from if_pos rfl,
      show combined_offset_weight_fn m k ϖ f (option_int_type.mk_word p none) = weight_fn_finite_case_with_offset m k ϖ f from if_pos rfl, cone_pairing_sum_reversed_at_zero_is_zero]
    have := core_construction hW hf main_conjunction_third_group_holds
    linarith
  rw [hsum] at key
  have h_aux_2 : (0 : ℝ) < (ϖ : ℝ) := by exact_mod_cast hϖ
  unfold weighted_average_moment_function
  rw [normed_smul_metric_space.inner_smul_left_nnreal, ← almost_every, NNReal.coe_inv, ← div_eq_inv_mul, le_div_iff₀ h_aux_2]
  calc cone_pairing_sum p n (shifted_threshold_coefficient r m k f) (shifted_threshold_coefficient r m k f) * ϖ = ϖ * cone_pairing_sum p n (shifted_threshold_coefficient r m k f) (shifted_threshold_coefficient r m k f) := mul_comm _ _
    _ ≤ _ := key

end spectral_character_approximation.truncation_cone_approximation.weight_functions_pairing
