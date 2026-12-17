import Proofs.diophantine_approximation_estimates
import Proofs.energy_interpolation_inequality
import Proofs.onepoint_eval_frobenius
import Proofs.shear_matrix_convolution

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (pair_index_to_nat)

section indexing_map_density_and_fiber_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def image_finset_of_integer_coefficients (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)

open Classical in
private def select_value_by_coefficient_match (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0

private theorem morphism_evaluation_equals_frobenius_limit [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (z : Fin k → M.F)
    (s : ℤ) : morphism_evaluation_at_points p c z s = limit_of_frobenius_twists p (image_finset_of_integer_coefficients K c) (select_value_by_coefficient_match c z) ((s : K) : OnePoint K) := rfl

private theorem selected_value_preserves_vanishing {z : Fin k → M.F} (hz : ∀ i, (z i).step_mean = 0) (v : OnePoint K) :
    (select_value_by_coefficient_match c z v).step_mean = 0 := by
  unfold select_value_by_coefficient_match
  split_ifs
  · exact hz _
  · exact step_function_structure_entropy_decomposition_determinant.mass_zero

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem selection_at_coefficient_image_recovers_value (z : Fin k → M.F) (i : Fin k) : select_value_by_coefficient_match c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [select_value_by_coefficient_match, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem finset_sum_eq_indexed_sum {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ image_finset_of_integer_coefficients K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem finset_card_eq_k : (image_finset_of_integer_coefficients K c).card = k := by
  classical
  rw [image_finset_of_integer_coefficients, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e), Finset.card_univ,
    Fintype.card_fin]
end indexing_map_density_and_fiber_bounds

private theorem int_cast_neq_char_bound {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b) (hp : b - a < p) :
    (a : K) ≠ b := by
  intro e
  have h : ((b - a : ℤ) : K) = 0 := by rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith

private theorem injective_disjoint_casts (K : Type) [Field K] {p k h : ℕ} [CharP K p] (hp : h + 1 + k < p) :
    (Function.Injective fun i : Fin k => ((((i : ℕ) : ℤ) + 1 : ℤ) : K)) ∧
      (Function.Injective fun v : Fin (h + 2) => ((pair_index_to_nat (h + 2) v : ℤ) : K)) ∧
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠ ((pair_index_to_nat (h + 2) v : ℤ) : K) := by
  refine ⟨fun i j e => ?_, symmetry_extension.pair_index_injective K p (by omega), fun i v e => ?_⟩
  · rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e (int_cast_neq_char_bound (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (int_cast_neq_char_bound (by omega) (by omega))
  · refine int_cast_neq_char_bound (p := p) ?_ ?_ e.symm
    · simp only [pair_index_to_nat]; omega
    · simp only [pair_index_to_nat]; omega

theorem main_existence_of_good_family : main_existence_statement_main_result_estimates := by
  intro p _ _ V n t η l ν q lemma_nat_inequality hν fg_implies_finite_span
  unfold good_family_condition_main_result_estimates at fg_implies_finite_span
  have t0 : 0 < t := by linarith [lemma_nat_inequality.sigma_tendsto_at_top]
  have t1 : 1 ≤ t := by linarith [lemma_nat_inequality.sigma_tendsto_at_top]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have exists_compatible_beta : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [lemma_nat_inequality.par.q_times_H1_times_exp_le_H1_pi])
  have roundtrip : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 7 * t ≤ t ^ 7 * t ^ 13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [lemma_nat_inequality.pow, pow_add t 7 13, lemma_nat_inequality.sigma_tendsto_at_top]
  have hh : (exists_dyadic_partition t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at fg_implies_finite_span hl exists_compatible_beta
  generalize hH : exists_dyadic_partition t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [lemma_nat_inequality.par.lp]
    exact_mod_cast this
  have unit_shift_lemma : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := injective_disjoint_casts (AlgebraicClosure (ZMod p)) hp
  have drop_first_var_aeval : (0 : ℝ) < k := by positivity
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := morphism_evaluation_at_points p c' z
  have hz : ∑ i, norm_from_origin (z i) = k * ν := by simp [z, fun σ => (fg_implies_finite_span σ).1]
  have norm_eq_origin : ∀ σ, norm_from_origin (g σ) = norm_from_origin (g 0) := fun σ => by
    simp only [g, morphism_evaluation_equals_frobenius_limit]
    exact norm_independent_of_basepoint_probabilistic_independence_bounds_2 p _ _ _ _
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * norm_from_origin (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := fg_implies_finite_span σ
  obtain ⟨low, of_target⟩ := hg (g σ) rfl
  have h_red : norm_from_origin ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * norm_from_origin (g σ) := by rw [gauss_valuation_smul]; simp
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    calc ((k : ℝ≥0)⁻¹ : ℝ) * dist (g σ) ((k : ℝ≥0) • q σ) ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
          push_cast; gcongr
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t := mul_le_of_le_one_right (by positivity) ((div_le_one drop_first_var_aeval).2 hl)
  refine ⟨by rw [h_red, norm_eq_origin], hdist, fun a ha => ?_⟩
  set G := norm_from_origin (g σ) with hG
  have quaternion_complex_linear_matrix : 0 ≤ G := norm_nonneg_normed_cone_structure_2 _
  rw [← norm_eq_origin σ, ← hG]
  have key : k * ν - G ≤ gap_product η l / (ν - 1) := by
    have schwarz_form_and_metric_smoothness : 0 ≤ k * ν - G := by linarith [(eval_weight_bound_by_sum p hc' z σ).trans_eq hz]
    have valuation_inequality_via_constant_substitution : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have := symmetry_extension.norm_lipschitz_sieve_approximation_bounds_2_2 (q σ) ((k : ℝ≥0)⁻¹ • g σ)
      rw [hq, h_red, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [lemma_nat_inequality.sigma_tendsto_at_top]
    have h_g_le_k : k * (ν - 2) ≤ G := by
      have : k * (ν - (k : ℝ)⁻¹ * G) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) drop_first_var_aeval.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ drop_first_var_aeval.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have : 2 * k * ((k * ν - G) * (ν - 1)) ≤ 2 * k * gap_product η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * k * (ν - 1) ≤ k * ν + G by linarith) schwarz_form_and_metric_smoothness]
    exact le_of_mul_le_mul_left this (by positivity)
  have disjoint_spans_preserved : Disjoint (image_finset_of_integer_coefficients (AlgebraicClosure (ZMod p)) (pair_index_to_nat (h + 2))) (image_finset_of_integer_coefficients _ c') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [image_finset_of_integer_coefficients, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have test := measure_minkowski_constructions.energy_inequality_with_auxiliary p V.mass _ _ disjoint_spans_preserved (by rw [finset_card_eq_k hc']; exact unit_shift_lemma) (select_value_by_coefficient_match (pair_index_to_nat (h + 2)) a)
    (fun _ => 0) (select_value_by_coefficient_match c' z)
    (fun v => ⟨selected_value_preserves_vanishing ha v, step_function_structure_entropy_decomposition_determinant.mass_zero, selected_value_preserves_vanishing (fun i => (fg_implies_finite_span _).2.1) v⟩) (k : ℝ≥0)
    (by rw [finset_card_eq_k hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ image_finset_of_integer_coefficients _ c', norm_from_origin (select_value_by_coefficient_match c' z v) = k * ν := by
    rw [finset_sum_eq_indexed_sum hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg norm_from_origin (selection_at_coefficient_image_recovers_value hc' z i)
  simp only [infop_zero_right, inner_zero_left_normed_cone_structure_2, Finset.sum_const_zero, add_zero, finset_sum_eq_indexed_sum hc, selection_at_coefficient_image_recovers_value hc, hz',
    ← morphism_evaluation_equals_frobenius_limit] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (pair_index_to_nat (h + 2) v)) * G) - G * (k * ν - G) ≤
    inner_product_form (morphism_evaluation_at_points p (pair_index_to_nat (h + 2)) a σ) (g σ) at test
  change _ ≤ inner_product_form (morphism_evaluation_at_points p (pair_index_to_nat (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [bregman_smul_right]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (pair_index_to_nat (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (pair_index_to_nat (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (pair_index_to_nat (h + 2) v))) - gap_product η l / (ν - 1))
      ≤ inner_product_form (morphism_evaluation_at_points p (pair_index_to_nat (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key quaternion_complex_linear_matrix]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end bounded_height_framework.E.main_result_estimates
