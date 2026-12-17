import Proofs.diophantine_approximation_estimates
import Proofs.trilinear_energy_bounds
import Proofs.onepoint_weighted_sum_bounds
import Proofs.binomial_approximation_data

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (negated_fin_embedding)

section indexing_map_density_and_fiber_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def image_finset_of_integer_coefficients (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)

open Classical in
private def one_point_elim_weight (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0

private theorem morphism_evaluation_equals_frobenius_limit [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (z : Fin k → M.F)
    (s : ℤ) : one_point_weighted_sum_probabilistic_independence_bounds p c z s = limit_of_frobenius_twists p (image_finset_of_integer_coefficients K c) (one_point_elim_weight c z) ((s : K) : OnePoint K) := rfl

private theorem selected_value_preserves_vanishing {z : Fin k → M.F} (hz : ∀ i, (z i).step_mean = 0) (v : OnePoint K) :
    (one_point_elim_weight c z v).step_mean = 0 := by
  unfold one_point_elim_weight
  split_ifs
  · exact hz _
  · exact step_function_structure_entropy_decomposition_determinant.F_map_mean_zero

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem selection_at_coefficient_image_recovers_value (z : Fin k → M.F) (i : Fin k) : one_point_elim_weight c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [one_point_elim_weight, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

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
      (Function.Injective fun v : Fin (h + 2) => ((negated_fin_embedding (h + 2) v : ℤ) : K)) ∧
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠ ((negated_fin_embedding (h + 2) v : ℤ) : K) := by
  refine ⟨fun i j e => ?_, symmetry_extension.onepoint_image_injective K p (by omega), fun i v e => ?_⟩
  · rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e (int_cast_neq_char_bound (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (int_cast_neq_char_bound (by omega) (by omega))
  · refine int_cast_neq_char_bound (p := p) ?_ ?_ e.symm
    · simp only [negated_fin_embedding]; omega
    · simp only [negated_fin_embedding]; omega

theorem main_existence_of_good_family : height_approximation_data := by
  intro p _ _ V n t η l ν q jacobian_u_bound_exp hν height_bind_le
  unfold good_family_condition_main_result_estimates at height_bind_le
  have t0 : 0 < t := by linarith [jacobian_u_bound_exp.tower_one_lower_bound]
  have t1 : 1 ≤ t := by linarith [jacobian_u_bound_exp.tower_one_lower_bound]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have exists_compatible_beta : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [jacobian_u_bound_exp.par.choice_q_H_pi_bound])
  have roundtrip : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 7 * t ≤ t ^ 7 * t ^ 13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [jacobian_u_bound_exp.pow, pow_add t 7 13, jacobian_u_bound_exp.tower_one_lower_bound]
  have hh : (ceiling_of_t_to_seventh t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at height_bind_le hl exists_compatible_beta
  generalize hH : ceiling_of_t_to_seventh t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [jacobian_u_bound_exp.par.lp]
    exact_mod_cast this
  have unit_shift_lemma : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := injective_disjoint_casts (AlgebraicClosure (ZMod p)) hp
  have kappa_injective : (0 : ℝ) < k := by positivity
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := one_point_weighted_sum_probabilistic_independence_bounds p c' z
  have hz : ∑ i, p_adic_norm_formula (z i) = k * ν := by simp [z, fun σ => (height_bind_le σ).1]
  have norm_eq_origin : ∀ σ, p_adic_norm_formula (g σ) = p_adic_norm_formula (g 0) := fun σ => by
    simp only [g, morphism_evaluation_equals_frobenius_limit]
    exact norm_independent_of_basepoint_probabilistic_independence_bounds_3 p _ _ _ _
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * p_adic_norm_formula (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := height_bind_le σ
  obtain ⟨low, Z_satisfies_relation⟩ := hg (g σ) rfl
  have h_red : p_adic_norm_formula ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * p_adic_norm_formula (g σ) := by rw [norm_smul_nnreal]; simp
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, normed_smul_metric_space.dist_smul_nnreal]
    calc ((k : ℝ≥0)⁻¹ : ℝ) * dist (g σ) ((k : ℝ≥0) • q σ) ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
          push_cast; gcongr
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t := mul_le_of_le_one_right (by positivity) ((div_le_one kappa_injective).2 hl)
  refine ⟨by rw [h_red, norm_eq_origin], hdist, fun a ha => ?_⟩
  set G := p_adic_norm_formula (g σ) with hG
  have germ_at_zero : 0 ≤ G := norm_nonneg_normed_cone_structure_3 _
  rw [← norm_eq_origin σ, ← hG]
  have key : k * ν - G ≤ gap_product η l / (ν - 1) := by
    have schwarz_form_and_metric_smoothness : 0 ≤ k * ν - G := by linarith [(bound_probabilistic_independence_bounds p hc' z σ).trans_eq hz]
    have conjugation_integrality_conclusion : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have := symmetry_extension.norm_lipschitz_sieve_approximation_bounds_2_3 (q σ) ((k : ℝ≥0)⁻¹ • g σ)
      rw [hq, h_red, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have sum_bounded_by_next_growth : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [jacobian_u_bound_exp.tower_one_lower_bound]
    have h_g_le_k : k * (ν - 2) ≤ G := by
      have : k * (ν - (k : ℝ)⁻¹ * G) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) kappa_injective.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ kappa_injective.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have : 2 * k * ((k * ν - G) * (ν - 1)) ≤ 2 * k * gap_product η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * k * (ν - 1) ≤ k * ν + G by linarith) schwarz_form_and_metric_smoothness]
    exact le_of_mul_le_mul_left this (by positivity)
  have disjoint_spans_preserved : Disjoint (image_finset_of_integer_coefficients (AlgebraicClosure (ZMod p)) (negated_fin_embedding (h + 2))) (image_finset_of_integer_coefficients _ c') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [image_finset_of_integer_coefficients, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have test := measure_minkowski_constructions.energy_decomposition_inequality_measure_minkowski_constructions p V.mass _ _ disjoint_spans_preserved (by rw [finset_card_eq_k hc']; exact unit_shift_lemma) (one_point_elim_weight (negated_fin_embedding (h + 2)) a)
    (fun _ => 0) (one_point_elim_weight c' z)
    (fun v => ⟨selected_value_preserves_vanishing ha v, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, selected_value_preserves_vanishing (fun i => (height_bind_le _).2.1) v⟩) (k : ℝ≥0)
    (by rw [finset_card_eq_k hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ image_finset_of_integer_coefficients _ c', p_adic_norm_formula (one_point_elim_weight c' z v) = k * ν := by
    rw [finset_sum_eq_indexed_sum hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg p_adic_norm_formula (selection_at_coefficient_image_recovers_value hc' z i)
  simp only [op_zero_right, inner_zero_right_normed_cone_structure_3, Finset.sum_const_zero, add_zero, finset_sum_eq_indexed_sum hc, selection_at_coefficient_image_recovers_value hc, hz',
    ← morphism_evaluation_equals_frobenius_limit] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (negated_fin_embedding (h + 2) v)) * G) - G * (k * ν - G) ≤
    fin_sum_inclusion (one_point_weighted_sum_probabilistic_independence_bounds p (negated_fin_embedding (h + 2)) a σ) (g σ) at test
  change _ ≤ fin_sum_inclusion (one_point_weighted_sum_probabilistic_independence_bounds p (negated_fin_embedding (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [inner_smul_right_normed_cone_structure]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (negated_fin_embedding (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (negated_fin_embedding (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (negated_fin_embedding (h + 2) v))) - gap_product η l / (ν - 1))
      ≤ fin_sum_inclusion (one_point_weighted_sum_probabilistic_independence_bounds p (negated_fin_embedding (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key germ_at_zero]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end bounded_height_framework.E.main_result_estimates
