module

public import Proofs.one_point_approximation
import Proofs.degree_norm_inequality

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
open full_equivalence_data
namespace one_point_action_gl_transform
variable (X : full_equivalence_data a)

def one_point_shift_map (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (lmap_domain_finsupp nat_succ_embedding (one_point_to_finsupp i) + r • e p 0)
def one_point_elim_action (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F := t.elim y (one_point_shift_map X i)
def one_point_bilinear_shift (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (one_point_shift_map X OnePoint.infty r') fun s => one_point_shift_map X s (r + s * r')

section admissible_sequence_structure
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem shift_map_preserves_norm (i r) : norm_from_origin (one_point_shift_map X i r) = norm_from_origin (X.f 0) := by
  refine X.square_of_F_d fun h => ?_
  cases i with
  | infty => simpa [one_point_to_finsupp] using congrArg (dual_eval_map p 2) h
  | coe s => simpa [one_point_to_finsupp] using congrArg (dual_eval_map p 1) h
theorem gl_element_sends_infinity_to_zero : ∃ γ : GL (Fin 2) (ZMod p), γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, one_point_elim_action X (X.f 0) i = fun t => X.F (param_to_point (one_point_to_finsupp i) (γ • t)) := by
  obtain ⟨γ, h₁, h₂, h₃⟩ := exists_gl_inversion (p := p)
  refine ⟨γ, h₁, fun i => funext fun t => ?_⟩
  cases t with
  | infty => simp [h₁, one_point_elim_action, param_to_point]
  | coe t =>
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h₂, one_point_elim_action, param_to_point, one_point_shift_map]
    · rw [h₃ t ht, ← X.F_nnreal_smul t _ ht]
      simp [one_point_elim_action, param_to_point, one_point_shift_map, smul_inv_smul₀ ht, add_comm]
theorem bilinear_shift_as_linear_combination (r r' : ZMod p) :
    one_point_bilinear_shift X r r' = fun t => X.F (onepoint_action (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  cases t with
  | infty => simp [one_point_bilinear_shift, one_point_shift_map, onepoint_action, one_point_to_finsupp]
  | coe t =>
    simp only [one_point_bilinear_shift, one_point_shift_map, onepoint_action, one_point_to_finsupp, OnePoint.elim_some, map_add, _root_.map_smul, embed_shift_commutes, nat_succ_embedding_apply]
    congr 1
    module
theorem sum_dist_preserved_under_shift (y y' : M.F) (i) : ∑ t, dist (one_point_elim_action X y i t) (one_point_elim_action X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty _ (by simp)]
  · rfl
  · intro t _ ht
    cases t with
    | infty => exact absurd rfl ht
    | coe t => exact dist_self _
end admissible_sequence_structure

theorem gl_transform_preserves_invariant (g : eventually_basis_fixing_subgroup p) : norm_at_infty (fun s => X.F (onepoint_action (g.1 (e p 0)) (g.1 (e p 1)) s)) = norm_from_origin X.compose_with_map := by
  rw [weight_sum_identity_one_point_action_gl_transform, ← norm_hom_invariant (fun s => X.F (one_point_to_finsupp s)) (a.hom g) (a.log_cubed_bound g Unit)]
  refine congrArg norm_at_infty (funext fun s => ?_)
  rw [← gl_action_commutes_with_onepoint, ← eq_action_of_basis, ← X.module_map_equiv g _ (one_point_map_nonzero_probabilistic_independence_bounds s), group_action_on_matroid.to_module_map]
theorem bilinear_shift_preserves_invariant (r r' : ZMod p) : norm_at_infty (one_point_bilinear_shift X r r') = norm_from_origin X.compose_with_map := by
  obtain ⟨g, h₁, h₂⟩ := exists_gl_mapping_two_points (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0) (i := 1) (k := 2)
    (by simp) (by simp) (by simp) (by simp)
  rw [bilinear_shift_as_linear_combination, ← h₁, ← h₂, gl_transform_preserves_invariant]

namespace approximation_conditions_one_point_action_gl_transform
variable {X} {j : ℕ} {c : pair_with_step_bound M} {η : ℝ} (h : approximation_conditions_one_point_action_gl_transform X j c η)
include h
theorem indexed_shift_preserves_norm (i) : norm_from_origin (scaled_approximation X j c (one_point_to_finsupp i)) = norm_from_origin X.compose_with_map := by
  obtain ⟨g, hg⟩ := exists_gl_mapping_infinity_to_onepoint i
  rw [← hg, ← h.equivariance_under_group g (basis_ne_zero_x 0), group_action_on_matroid.to_module_map, isometry_preserves_norm_probabilistic_independence_bounds_2, at_identity_one_point_action_gl_transform_3]
theorem shift_lower_bound_with_eta (i) : norm_from_origin X.compose_with_map - η ≤ norm_at_infty (one_point_elim_action X (((chain_threshold_structure.iterated_frobenius K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, eq⟩ := gl_element_sends_infinity_to_zero X
  have realized_L_lipschitz := product_norm_lipschitz (one_point_elim_action X (X.f 0) i) (one_point_elim_action X (((chain_threshold_structure.iterated_frobenius K p).Q j)⁻¹ • c.z) i)
  rw [sum_dist_preserved_under_shift, dist_comm, eq, invariant_under_GL2 fun s => X.F (param_to_point (one_point_to_finsupp i) s), ← cocycle_degree_formula _ j (0 : K) c,
    ← scaled_approximation, h.indexed_shift_preserves_norm] at realized_L_lipschitz
  linarith [h.of_target]
theorem dist_bound_by_eta (i) : dist ((lift_to_probabilistic_independence_bounds (one_point_elim_action X (((chain_threshold_structure.iterated_frobenius K p).Q j)⁻¹ • c.z) i)).proj_map_x j OnePoint.infty c)
    (scaled_approximation X j c (one_point_to_finsupp i)) ≤ η := by
  obtain ⟨γ, hγ, eq⟩ := gl_element_sends_infinity_to_zero X
  have fib : scaled_approximation X j c (one_point_to_finsupp i) = (lift_to_probabilistic_independence_bounds (one_point_elim_action X (X.f 0) i)).proj_map_x j OnePoint.infty c := by
    rw [eq, ← ring_hom_preserves_infinity (p := p), cocycle_gl_action_equivariance fun s => X.F (param_to_point (one_point_to_finsupp i) s), hγ, ring_hom_preserves_zero_in_zmod, scaled_approximation]
  rw [fib]
  exact (transcendental_extension_transcendental_valuation_approximation_2.proj_map_dist_nonexpanding ..).trans ((product_dist_bound_one_point_action_gl_transform ..).trans ((sum_dist_preserved_under_shift ..).trans_le h.of_target))
theorem bound_via_eta : norm_from_origin (evaluate_at_infty (fun i => (lift_to_probabilistic_independence_bounds (one_point_elim_action X (((chain_threshold_structure.iterated_frobenius K p).Q j)⁻¹ • c.z) i)).proj_map_x j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((chain_threshold_structure.iterated_frobenius K p).Q j)⁻¹ • c.z') ≤
    norm_at_infty (fun s => scaled_approximation X j c (one_point_to_finsupp s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set δ := ((chain_threshold_structure.iterated_frobenius K p).Q j)⁻¹
  set t : ℝ≥0 := p / (p + 1)
  set H := fun i => (lift_to_probabilistic_independence_bounds (one_point_elim_action X (δ • c.z) i)).proj_map_x j OnePoint.infty c
  have ht : (p + 1) * t = p := mul_div_cancel₀ _ (by positivity)
  have ht' : ((p : ℝ) + 1) * t = p := by exact_mod_cast ht
  have H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (δ • c.z') (δ • c.z) := dist_zero_scalar_mul ((add2_comm _ _).trans c.H_dominates_image) δ
  have step_bound_transfer (i) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (δ • c.z') (δ • c.z) (H i) :=
    (H_dominates_image.step_decomposition_iff _).2 (sieve_parameter_conditions.subrelation_scalar_mult (sieve_parameter_conditions.symm ((c.H_dominates_image.step_decomposition_iff _).1 (transcendental_extension_transcendental_valuation_approximation_2.proj_map_integrality _ _ _ _))) δ)
  have of_target (i) : dist (H i ⊞₂ t • δ • c.z') (scaled_approximation X j c (one_point_to_finsupp i) ⊞₂ t • X.h 0) ≤ η + t * η := by
    refine (shift_isometry ..).trans (add_le_add (h.dist_bound_by_eta i) ?_)
    rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    exact mul_le_mul_of_nonneg_left h.valuation_inequality_via_constant_substitution t.2
  have keep := lift_add_smul_shift H H_dominates_image step_bound_transfer t OnePoint.infty
  rw [ht] at keep
  rw [← keep, ← norm_at_infty]
  refine (product_norm_lipschitz _ _).trans (add_le_add le_rfl ((Finset.sum_le_sum fun i _ => of_target i).trans_eq ?_))
  rw [sum_const_onePoint_zmod_p, mul_add, ← mul_assoc, ht']; ring
theorem squared_norm_inequality_alg_closed : norm_at_infty (fun s => scaled_approximation X j c (one_point_to_finsupp s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * norm_from_origin X.compose_with_map + p * norm_from_origin (X.f 0) := by
  have label (s) : norm_from_origin (scaled_approximation X j c (one_point_to_finsupp s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
      norm_from_origin X.compose_with_map + p / (p + 1) * norm_from_origin (X.f 0) := by
    have := shift_isometry (scaled_approximation X j c (one_point_to_finsupp s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [infop_zero_right, ← norm_from_origin, ← norm_from_origin, ← norm_from_origin, h.indexed_shift_preserves_norm, norm_smul_normed_cone_structure, X.h_phi_norm_eq_f_zero (dual_basis_finite_support 0)] at this
    exact_mod_cast this
  refine (product_norm_subadditive _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq ?_)
  rw [sum_const_onePoint_zmod_p]; field_simp
theorem half_module : (p ^ 2 + p + 1) * (X.scaled_width_nnreal - p * norm_from_origin (X.f 0) ^ 2) ≤
    norm_at_infty (fun s => scaled_approximation X j c (one_point_to_finsupp s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * norm_from_origin X.compose_with_map) + p * (2 * η * norm_from_origin (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * norm_from_origin X.compose_with_map + p * norm_from_origin (X.f 0)) + ((2 * p + 1) * η) ^ 2) := by
  set δ := ((chain_threshold_structure.iterated_frobenius K p).Q j)⁻¹
  have count : ∑ i, norm_from_origin (lift_to_probabilistic_independence_bounds (one_point_elim_action X (δ • c.z) i)) ^ 2 + ∑ r, ∑ r', norm_from_origin (lift_to_probabilistic_independence_bounds (one_point_bilinear_shift X r r')) ^ 2 -
      p * (norm_from_origin (δ • c.z) ^ 2 + ∑ i, ∑ r, norm_from_origin (one_point_shift_map X i r) ^ 2) ≤
      norm_from_origin (evaluate_at_infty (fun i => (lift_to_probabilistic_independence_bounds (one_point_elim_action X (δ • c.z) i)).proj_map_x j OnePoint.infty c) OnePoint.infty ⊞₂
        (p : ℝ≥0) • δ • c.z') ^ 2 := probabilistic_independence_bounds.half_module j c (one_point_shift_map X) OnePoint.infty
  have hη := h.nonneg_s
  have hS := norm_nonneg_normed_cone_structure_2 X.compose_with_map
  have hf := norm_nonneg_normed_cone_structure_2 (X.f 0)
  have hp : (0 : ℝ) ≤ p := by positivity
  have star (i) : norm_from_origin X.compose_with_map ^ 2 - 2 * η * norm_from_origin X.compose_with_map ≤ norm_from_origin (lift_to_probabilistic_independence_bounds (one_point_elim_action X (δ • c.z) i)) ^ 2 := by
    have h₁ := h.shift_lower_bound_with_eta i
    rw [← product_norm_eq] at h₁
    nlinarith [norm_nonneg_normed_cone_structure_2 (lift_to_probabilistic_independence_bounds (one_point_elim_action X (δ • c.z) i)), sq_nonneg (norm_from_origin X.compose_with_map - norm_from_origin (lift_to_probabilistic_independence_bounds (one_point_elim_action X (δ • c.z) i)))]
  have stars := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => star i
  have label : norm_from_origin (δ • c.z) ^ 2 ≤ (norm_from_origin (X.f 0) + η) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) ?_ 2
    unfold norm_from_origin
    linarith [dist_triangle (δ • c.z) (X.f 0) 0, h.of_target]
  have upper := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) h.bound_via_eta 2
  have bound := mul_le_mul_of_nonneg_left h.squared_norm_inequality_alg_closed (show 0 ≤ 2 * ((2 * p + 1) * η) by positivity)
  simp only [product_norm_eq (one_point_bilinear_shift X _ _), bilinear_shift_preserves_invariant, shift_map_preserves_norm, sum_const_onePoint_zmod_p] at count stars
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at count
  rw [scaled_width_nnreal]
  nlinarith [mul_le_mul_of_nonneg_left label hp]
end approximation_conditions_one_point_action_gl_transform

end one_point_action_gl_transform
end entropy_decomposition_determinant.probabilistic_independence_bounds
