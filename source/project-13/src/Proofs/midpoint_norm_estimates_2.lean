import Proofs.main_result_estimates
import Proofs.energy_interpolation_inequality
import Proofs.onepoint_eval_frobenius
import Proofs.shear_matrix_convolution

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant normed_smul_metric_space

namespace midpoint_distance_bounds

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem midpoint_distance_squared_identity (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * norm_from_origin x ^ 2 - norm_from_origin y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [dist_sq_formula_geodesic_square_embedding, norm_smul_normed_cone_structure, bregman_smul_left, hc, inner_product_form]
  ring

theorem midpoint_distance_upper_bound_midpoint_distance_bounds (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ norm_from_origin x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ norm_from_origin x - norm_from_origin y / 2 + e ^ 2 / c := by
  have h4 := midpoint_distance_squared_identity x y
  have hr : norm_from_origin y ≤ norm_from_origin x + dist y x := by
    have := dist_triangle y x 0
    unfold norm_from_origin
    linarith
  have moller_character_formula : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have zero_character_bounded_denominator : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * norm_from_origin x - norm_from_origin y := by linarith
  have iterated_deriv_eq : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ moller_character_formula hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (norm_from_origin x - norm_from_origin y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * norm_from_origin x - norm_from_origin y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA zero_character_bounded_denominator]
    nlinarith [sq_nonneg (norm_from_origin x - norm_from_origin y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end midpoint_distance_bounds

theorem midpoint_norm_inequality_main_result_estimates_3 : midpoint_distance_bounds := fun x y e c hd hc hx => by
  have := midpoint_distance_bounds.midpoint_distance_upper_bound_midpoint_distance_bounds x y e c hd hc hx
  linarith

end bounded_height_framework.E.main_result_estimates

end

end

section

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

private theorem eq_composition_main_result_estimates [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (z : Fin k → M.F)
    (s : ℤ) : morphism_evaluation_at_points p c z s = limit_of_frobenius_twists p (image_finset_of_integer_coefficients K c) (select_value_by_coefficient_match c z) ((s : K) : OnePoint K) := rfl

private theorem selected_value_preserves_vanishing {z : Fin k → M.F} (hz : ∀ i, (z i).step_mean = 0) (v : OnePoint K) :
    (select_value_by_coefficient_match c z v).step_mean = 0 := by
  unfold select_value_by_coefficient_match
  split_ifs
  · exact hz _
  · exact step_function_structure_entropy_decomposition_determinant.mass_zero

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem eval_at_point_main_result_estimates (z : Fin k → M.F) (i : Fin k) :
    select_value_by_coefficient_match c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [select_value_by_coefficient_match, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem finset_sum_eq_indexed_sum {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ image_finset_of_integer_coefficients K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem card_eq_k : (image_finset_of_integer_coefficients K c).card = k := by
  classical
  rw [image_finset_of_integer_coefficients, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e),
      Finset.card_univ,
    Fintype.card_fin]
end indexing_map_density_and_fiber_bounds

private theorem int_coeq_neq_in_char_p {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b)
    (hp : b - a < p) :
    (a : K) ≠ b := by
  intro e
  have h : ((b - a : ℤ) : K) = 0 := by rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith

private theorem injective_coeq_and_separation (K : Type) [Field K] {p k h : ℕ} [CharP K p] (hp : h + 1 + k < p) :
    (Function.Injective fun i : Fin k => ((((i : ℕ) : ℤ) + 1 : ℤ) : K)) ∧
      (Function.Injective fun v : Fin (h + 2) => ((pair_index_to_nat (h + 2) v : ℤ) : K)) ∧
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠
          ((pair_index_to_nat (h + 2) v : ℤ) : K) := by
  refine ⟨fun i j e => ?_, symmetry_extension.pair_index_injective K p (by omega), fun i v e => ?_⟩
  · rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e (int_coeq_neq_in_char_p (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (int_coeq_neq_in_char_p (by omega) (by omega))
  · refine int_coeq_neq_in_char_p (p := p) ?_ ?_ e.symm
    · simp only [pair_index_to_nat]; omega
    · simp only [pair_index_to_nat]; omega

theorem main_result_E_section : existence_of_constant_approximant := by
  intro p _ _ V n t η l ν q lemma_nat_inequality hν flat_case_split
  unfold lattice_approximation_condition at flat_case_split
  have t0 : 0 < t := by linarith [lemma_nat_inequality.lam_ge_100]
  have t1 : 1 ≤ t := by linarith [lemma_nat_inequality.lam_ge_100]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have exists_compatible_beta : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [lemma_nat_inequality.par.q_times_H1_times_exp_le_H1_pi])
  have roundtrip : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 7 * t ≤ t ^ 7 * t ^ 13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [lemma_nat_inequality.pow, pow_add t 7 13, lemma_nat_inequality.lam_ge_100]
  have hh : (exists_dyadic_partition t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at flat_case_split hl exists_compatible_beta
  generalize hH : exists_dyadic_partition t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [lemma_nat_inequality.par.lp]
    exact_mod_cast this
  have unit_shift_lemma : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := injective_coeq_and_separation (AlgebraicClosure (ZMod p)) hp
  have drop_first_var_aeval : (0 : ℝ) < k := by positivity
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := morphism_evaluation_at_points p c' z
  have hz : ∑ i, norm_from_origin (z i) = k * ν := by simp [z, fun σ => (flat_case_split σ).1]
  have norm_eq_origin : ∀ σ, norm_from_origin (g σ) = norm_from_origin (g 0) := fun σ => by
    simp only [g, eq_composition_main_result_estimates]
    exact norm_independent_of_basepoint_probabilistic_independence_bounds_2 p _ _ _ _
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * norm_from_origin (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := flat_case_split σ
  obtain ⟨low, of_target⟩ := hg (g σ) rfl
  have h_red : norm_from_origin ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * norm_from_origin (g σ) := by rw [norm_smul_normed_cone_structure]; simp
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
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [lemma_nat_inequality.lam_ge_100]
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
  have test := measure_minkowski_constructions.energy_inequality_with_auxiliary p V.mass _ _ disjoint_spans_preserved (by rw [card_eq_k hc']; exact unit_shift_lemma)
      (select_value_by_coefficient_match (pair_index_to_nat (h + 2)) a)
    (fun _ => 0) (select_value_by_coefficient_match c' z)
    (fun v => ⟨selected_value_preserves_vanishing ha v, step_function_structure_entropy_decomposition_determinant.mass_zero, selected_value_preserves_vanishing (fun i => (flat_case_split _).2.1) v⟩)
        (k : ℝ≥0)
    (by rw [card_eq_k hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ image_finset_of_integer_coefficients _ c', norm_from_origin (select_value_by_coefficient_match c' z v) = k * ν := by
    rw [finset_sum_eq_indexed_sum hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg norm_from_origin (eval_at_point_main_result_estimates hc' z i)
  simp only [infop_zero_right, inner_zero_left_normed_cone_structure_2, Finset.sum_const_zero, add_zero, finset_sum_eq_indexed_sum hc,
      eval_at_point_main_result_estimates hc, hz',
    ← eq_composition_main_result_estimates] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (pair_index_to_nat (h + 2) v)) * G) - G *
      (k * ν - G) ≤
    inner_product_form (morphism_evaluation_at_points p (pair_index_to_nat (h + 2)) a σ) (g σ) at test
  change _ ≤ inner_product_form (morphism_evaluation_at_points p (pair_index_to_nat (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [bregman_smul_right]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (pair_index_to_nat (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (pair_index_to_nat (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (pair_index_to_nat (h + 2) v))) - gap_product
      η l / (ν - 1))
      ≤ inner_product_form (morphism_evaluation_at_points p (pair_index_to_nat (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key quaternion_complex_linear_matrix]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end bounded_height_framework.E.main_result_estimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (pair_index_to_nat)

namespace norm_metric_bounds

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X]

theorem norm_triangle_inequality_metric_norm_inequalities (x y : X) : norm_from_origin x ≤ norm_from_origin y + dist x y := by
  unfold norm_from_origin
  linarith [dist_triangle x y 0]

theorem metric_bound_by_product (x y : X) : inner_product_form x y ≤ norm_from_origin x * norm_from_origin y := by
  have h₁ := norm_triangle_inequality_metric_norm_inequalities x y
  have h₂ := norm_triangle_inequality_metric_norm_inequalities y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (norm_from_origin x - norm_from_origin y)) * (dist x y + (norm_from_origin x - norm_from_origin y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold inner_product_form
  nlinarith

end norm_metric_bounds

open norm_metric_bounds in
theorem secondary_result_E_section : norm_metric_bounds := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he boolean_component_weight
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have h_t_pos : (0 : ℝ) < t := by linarith [hR.lam_ge_100]
  have h_div_le_one : 3 / t ≤ 1 := by rw [div_le_one h_t_pos]; linarith [hR.lam_ge_100]
  have ratio_nonneg : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := norm_triangle_inequality_metric_norm_inequalities (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have mu_pos : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (pair_index_to_nat _ v))) - gap_product η l / (ν - 1) ≤
      norm_from_origin (morphism_evaluation_at_points p (pair_index_to_nat _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (boolean_component_weight v).2.2.1).trans (metric_bound_by_product _ _)
    rw [(hγ σ).1, mul_comm (norm_from_origin _)] at h
    exact le_of_mul_le_mul_left h mu_pos
  have extended_node_to_base : ∀ v, norm_from_origin (a v) - μ + dist (a v) (γ (pair_index_to_nat _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, fr_implies_property, -, ha⟩ := boolean_component_weight v
    obtain ⟨w_embedding, embedding_negation, -⟩ := hγ (pair_index_to_nat _ v)
    have ext_implies_cohomological_dimension_growth_bound := (hq (pair_index_to_nat _ v)).1
    have h_dist_bound_3 : dist (y v) (γ (pair_index_to_nat _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (pair_index_to_nat _ v)) (γ (pair_index_to_nat _ v)),
          dist_comm (q (pair_index_to_nat _ v)) (γ (pair_index_to_nat _ v))]
    have hay := norm_triangle_inequality_metric_norm_inequalities (a v) (weight_nnratio v • y v)
    have dist_triangle_ineq := dist_triangle (a v) (weight_nnratio v • y v) (γ (pair_index_to_nat _ v))
    unfold weight_nnratio at hay dist_triangle_ineq ha
    split_ifs at hay dist_triangle_ineq ha ⊢ with global_presentation_existence_conjecture_trivial
    · rw [one_smul] at hay dist_triangle_ineq ha
      have hr := norm_triangle_inequality_metric_norm_inequalities (y v) (q (pair_index_to_nat _ v))
      rw [hy, ext_implies_cohomological_dimension_growth_bound] at hr
      rw [hy] at hay
      linarith
    · have half_r_s_eq := hH (γ (pair_index_to_nat _ v)) (y v) e ν (by linarith) (by linarith) (by rw [w_embedding]; linarith)
      rw [normed_smul_metric_space.norm_smul_normed_cone_structure, hy] at hay
      rw [hy] at half_r_s_eq
      push_cast at hay half_r_s_eq
      linarith
  have hsum : ∑ v : Fin (exists_dyadic_partition t + 2), (norm_from_origin (a v) - μ + dist (a v) (γ (pair_index_to_nat _ v))) ≤
      2 * (2 * e + 2 * r₀) + exists_dyadic_partition t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => extended_node_to_base v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, norm_from_origin (a v) - ∑ v, (μ - dist (a v) (γ (pair_index_to_nat _ v))) =
      ∑ v, (norm_from_origin (a v) - μ + dist (a v) (γ (pair_index_to_nat _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h_sq_bound_2 : error_bound_expression_main_result_estimates_3 t η l ν e (2 * r₀) =
      gap_product η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + exists_dyadic_partition t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold error_bound_expression_main_result_estimates_3
    ring
  rw [h_sq_bound_2]
  linarith

end bounded_height_framework.E.main_result_estimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (pair_index_to_nat)

namespace distance_bound_for_transformed_sum

section Field
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem reduces_to_two_term {k : ℕ} {c : Fin (k + 2) → ℤ} (hc : Function.Injective fun i => (c i : K))
    (z : Fin (k + 2) → M.F) (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) (s : ℤ) :
    morphism_evaluation_at_points p c z s = z 0 ⊞₂ z 1 := by
  classical
  have approximation_step_frobenius_approximation_convergence : ∀ i, (if h : ∃ j, ((c j : K) : OnePoint K) =
      ((c i : K) : OnePoint K) then z h.choose else 0) =
      z i := fun i => by
    have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
    simp only [dite_eq_left h]
    rw [hc (OnePoint.coe_injective h.choose_spec)]
  have ne : ((c 0 : K) : OnePoint K) ≠ ((c 1 : K) : OnePoint K) := fun e => by
    have := hc (OnePoint.coe_injective e)
    simp at this
  unfold morphism_evaluation_at_points
  rw [extend_finset_zero (N := {((c 0 : K) : OnePoint K), ((c 1 : K) : OnePoint K)}) p]
  · refine Eq.trans ?_ (congrArg₂ (· ⊞₂ ·) (approximation_step_frobenius_approximation_convergence 0) (approximation_step_frobenius_approximation_convergence 1))
    convert agg_pair_eq_binary_op p _ _ ne
  · intro v boolean_component_weight
    rcases Finset.mem_insert.1 boolean_component_weight with rfl | boolean_component_weight
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.1 boolean_component_weight]
      exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
  · intro v boolean_component_weight hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 boolean_component_weight
    rw [approximation_step_frobenius_approximation_convergence]
    refine hz i ?_
    by_contra hi
    have : i = 0 ∨ i = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases this with rfl | rfl <;> simp at hn
end Field

end distance_bound_for_transformed_sum

open distance_bound_for_transformed_sum in
theorem holds_main_result_estimates_2 : distance_bound_for_transformed_sum := by
  intro p _ _ V k z r σ hk hz
  have hc := symmetry_extension.pair_index_injective (AlgebraicClosure (ZMod p)) p hk
  let z' : Fin (k + 2) → V.M.F := fun v => if 2 ≤ (v : ℕ) then 0 else z v
  have two : morphism_evaluation_at_points p (pair_index_to_nat _) z' σ = z 0 ⊞₂ z 1 := by
    rw [reduces_to_two_term p hc z' (fun v boolean_component_weight => ite_eq_left_iff.2 fun h => absurd boolean_component_weight h) σ]
    simp [z']
  rw [← two]
  refine (eval_lipschitz_in_z_probabilistic_independence_bounds p hc z z' σ).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have tail_span : ∀ i : Fin k, dist (z i.succ.succ) (z' i.succ.succ) ≤ r := fun i => by
    simp only [z', Fin.val_succ, le_add_iff_nonneg_left, zero_le, ite_true]
    exact hz _ (by simp)
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => tail_span i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  simp only [z', Fin.val_zero, Fin.val_succ]
  simp only [show ¬ 2 ≤ 0 from by omega, show ¬ 2 ≤ 0 + 1 from by omega, ite_false, dist_self,
                                                                    zero_add]
  exact sum

end bounded_height_framework.E.main_result_estimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace finite_sum_two_plus_k_half

theorem weight_nnratio_sum (k : ℕ) : ∑ v : Fin (k + 2), (weight_nnratio v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [weight_nnratio, Fin.val_succ]
  ring

end finite_sum_two_plus_k_half

theorem holds_main_result_estimates_3 : finite_sum_two_plus_k_half := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj obtain_extra d_bound
  have ok := hs.ok
  obtain ⟨C', rfl, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework.schanuel_constants_2.sum_rational_approximation (C₀ := 10) hA le_rfl 1
      (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))
  have height_product_bound_height_invariance_and_dependence := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 height_product_bound_height_invariance_and_dependence s ok
  have hw := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 bounded_height_framework.schanuel_constants_2.eventually_satisfies_condition s ok
  have z_sub_x_ne_zero := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 (bounded_height_framework.schanuel_constants_2.lam_dominates_poly_in_t 8 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))
    (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))) s ok
  obtain ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat⟩ := bounded_height_framework.schanuel_constants_2.sc_filter_eventually_iff.1 bounded_height_framework.schanuel_constants_2.ordering_chain_eventually s ok
  rw [pow_one] at z_sub_x_ne_zero
  have hlo : 0 ≤ lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam := by linarith [hw.lower_endpoint_bound]
  have e : (epsilon_bound_lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam : ℝ) = lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam :=
      Real.coe_toNNReal _ hlo
  have left_kernel_of_one_minus_eps : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, h_main_bound_2⟩ := height_product_bound_height_invariance_and_dependence U.y₁ U.y₂ _ _ _ _ U.is_rat_d_y1 U.rat_approximation (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := epsilon_bound_lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (bounded_height_framework.schanuel_constants_2.scale_param s + 1 + (bounded_height_framework.schanuel_constants_2.scale_param s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (exists_dyadic_partition (bounded_height_framework.schanuel_constants_2.scale_param s) + 2), ∃ u, A.finite_step_range_condition u ∧ step_function_periodic_bounded u 1 R ∧
      d.D u ≤ weight_nnratio v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (weight_nnratio v • c • w) ≤
          2 ∧ |u.step_mean| ≤ 2 := by
    intro v
    have boolean_component_weight : (weight_nnratio v : ℝ) ≤ 1 := by unfold weight_nnratio; split_ifs <;> norm_num
    obtain ⟨u, fin, digit_weight, hD, of_target, mean⟩ := (hz.smul hA (weight_nnratio v)).is_unit_modulation hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (bounded_height_framework.schanuel_constants_2.scale_param s + 1 + (bounded_height_framework.schanuel_constants_2.scale_param s + 1) + 1) := by positivity
        nlinarith [(weight_nnratio v).2])
    exact ⟨u, fin, digit_weight, hD, by simpa using of_target, by simpa using mean⟩
  choose u fin digit_weight hD of_target mean using round
  have h_sieve_weight : ∀ v, (weight_nnratio v • U.g v • c • w).step_mean = 0 := fun v => by
    rw [step_function_structure_entropy_decomposition_determinant.mass_smul, (group_action_preserves_moments _ _).2, hz.mean, mul_zero]
  have box_extension_bound : ∀ v, dist (U.g v • u v) (weight_nnratio v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (weight_nnratio v), _root_.dist_smul]
    exact of_target v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, norm_from_origin (c • w), ?_, fun v => ⟨(fin v).map_scalar_mult _,
    bounded_iff.1 ((group_action_preserves_conditions (U.g v)).2 (digit_weight v)), by
      rw [(group_action_preserves_moments _ _).2]; exact mean v, by
        rw [norm_from_origin, norm_from_origin, ← _root_.dist_smul (U.g v) (c • w) 0, smul_zero_eq_zero_indexed_family_kernel_2], box_extension_bound v,
    (proj_distance_le_distance (sub_unit_measure_eq_one A) _ (h_sieve_weight v)).1.trans (box_extension_bound v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.degree_invariant_under_torsor _ (fin v)
      _ ≤ ∑ v, (weight_nnratio v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) :=
          Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, finite_sum_two_plus_k_half.weight_nnratio_sum, e, card_sum_le_nq_pow_100]
        push_cast
        ring
  · have hti : lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam * s.sc_inv_lam_pow_c 1 ≤ 1 := by
      rw [Sc.sc_inv_lam_pow_c, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.lift_single_arg.ramsey_and U.lift₂).ramsey_and h_main_bound_2).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [projection_commutes_with_smul_probabilistic_independence_bounds_2]
    refine symmetry_extension.dist_bound_main (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.h_loc U.loc_y (fun E E' hE h_k_exists => ?_) _
        (U.hat p v).1
      (U.hat p v).2
    rw [symmetry_extension.approximation_step_frobenius_approximation_convergence, dense_embedding_data.map_preserves_nnneg_smul, dense_embedding_data.map_preserves_addition_core_morphism_isometry_2, adelic_structure.proj_smul_x, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, e]
    have h₄ := (dist_triangle _ _ _).trans
        (add_le_add h₃ (shift_isometry _ _ ((𝒮 p).map_2 ((𝒮 p).T.interpolation j 1 E))
      ((𝒮 p).map_2 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' h_k_exists]

end bounded_height_framework.E.main_result_estimates

end

end
