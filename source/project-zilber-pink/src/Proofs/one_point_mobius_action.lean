module

public import Proofs.one_point_approximation_construction
import Proofs.height_decomposition_norm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
open full_equivalence_data
namespace one_point_action_gl_transform
variable (X : full_equivalence_data a)
def one_point_shift_map (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (lmap_domain_finsupp nat_succ_embedding (one_point_to_finsupp i) + r • e p 0)
def one_point_elim_f (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F :=
  t.elim y (one_point_shift_map X i)
def one_point_elim_linear_f (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (one_point_shift_map X OnePoint.infty r') fun s => one_point_shift_map X s (r + s * r')
section admissible_sequence_structure
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem has_fixed (i r) : p_adic_norm_formula (one_point_shift_map X i r) = p_adic_norm_formula (X.f 0) := by
  refine X.F_d_equals_f0 fun h0 => ?_
  obtain rfl : r = 0 := by simpa [valuation_of_euler_factorial_zero] using congrArg (dual_eval_map p 0) h0
  rw [zero_smul, add_zero, ← map_zero (lmap_domain_finsupp (p := p) nat_succ_embedding)] at h0
  exact one_point_embedding_nonzero i (shift_embedding_injective nat_succ_embedding h0)
theorem exists_gamma_one_point_action : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, one_point_elim_f X (X.f 0) i = fun t => X.F (param_to_point (one_point_to_finsupp i) (γ • t)) := by
  obtain ⟨γ, hinf, h0, hs⟩ := inversion_matrix_exists (p := p)
  refine ⟨γ, hinf, fun i => funext fun t => ?_⟩
  induction t using OnePoint.rec with
  | infty => simp [one_point_elim_f, hinf, param_to_point]
  | coe s =>
    by_cases hs0 : s = 0
    · subst hs0; simp [one_point_elim_f, one_point_shift_map, h0, param_to_point]
    · rw [hs s hs0]
      simp only [one_point_elim_f, one_point_shift_map, OnePoint.elim_some, param_to_point]
      conv_rhs => rw [← X.f_map_smul s _ hs0]
      rw [smul_add, _root_.smul_smul, mul_inv_cancel₀ hs0, one_smul, add_comm]
theorem affine_line_map_definition (r r' : ZMod p) :
    one_point_elim_linear_f X r r' = fun t => X.F (onepoint_action (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  induction t using OnePoint.rec with
  | infty => simp [one_point_elim_linear_f, one_point_shift_map, onepoint_action, one_point_to_finsupp]
  | coe s =>
    simp only [one_point_elim_linear_f, one_point_shift_map, onepoint_action, one_point_to_finsupp, OnePoint.elim_some, map_add, map_smul, embed_shift_commutes,
      nat_succ_embedding_apply]
    congr 1
    module
theorem dist_sum_equals_dist (y y' : M.F) (i) :
    ∑ t, dist (one_point_elim_f X y i t) (one_point_elim_f X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty (fun t _ ht => ?_) (by simp)]
  · rfl
  · induction t using OnePoint.rec with
    | infty => exact absurd rfl ht
    | coe s => simp [one_point_elim_f]
end admissible_sequence_structure
private theorem norm_of_composed_map_eq_variance (g : eventually_basis_fixing_subgroup p) : norm_at_infty (fun s => a.to_module_map g (X.F (one_point_to_finsupp s))) = p_adic_norm_formula X.compose_with_map :=
  norm_morphism_invariant (fun s => X.F (one_point_to_finsupp s)) (a.hom g) (a.theta_log_map g Unit)
theorem norm_of_affine_map_eq_variance (g : eventually_basis_fixing_subgroup p) :
    norm_at_infty (fun s => X.F (onepoint_action (g.1 (e p 0)) (g.1 (e p 1)) s)) = p_adic_norm_formula X.compose_with_map := by
  rw [← norm_of_composed_map_eq_variance X g]
  congr 1 with s
  rw [X.module_map_equiv g _ (one_point_embedding_nonzero s), one_point_to_sequence, galois_commutes_with_one_point_action_gl_transform]
theorem norm_of_eq_variance_one_point_action_gl_transform (r r' : ZMod p) : norm_at_infty (one_point_elim_linear_f X r r') = p_adic_norm_formula X.compose_with_map := by
  obtain ⟨g, hg0, hg1⟩ := galois_element_two_points (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0)
    (i := 1) (k := 2) (by simp) (by simp) (by simp) (by simp)
  rw [affine_line_map_definition, ← hg0, ← hg1]
  exact norm_of_affine_map_eq_variance X g
private theorem norm_of_onepoint_map_eq_variance (i : OnePoint (ZMod p)) :
    norm_at_infty (fun s => X.F (param_to_point (one_point_to_finsupp i) s)) = p_adic_norm_formula X.compose_with_map := by
  obtain ⟨g, hg⟩ := galois_element_at_one_point (p := p) i
  rw [← norm_of_composed_map_eq_variance X (reindex_hom_x p nat_succ_embedding g)]
  congr 1 with s
  rw [X.module_map_equiv _ _ (one_point_embedding_nonzero s), ← hg, ← embedding_commutes_with_action_one_point_action_gl_transform, euler_factorial_zero_eval]
private theorem main_inequality_bound_one_point_action_gl_transform (j : ℕ) (c : pair_with_step_bound M) :
    ∑ i, norm_at_infty (one_point_elim_f X (((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹ • c.z) i) ^ 2 + ∑ r, ∑ r', norm_at_infty (one_point_elim_linear_f X r r') ^ 2 -
        p * (p_adic_norm_formula (((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹ • c.z) ^ 2 + ∑ i, ∑ r, p_adic_norm_formula (one_point_shift_map X i r) ^ 2) ≤
      p_adic_norm_formula (evaluate_at_infty (fun i => (lift_to_probabilistic_independence_bounds (one_point_elim_f X (((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹ • c.z) i)).proj_map_x j
        OnePoint.infty c) OnePoint.infty ⊞₂ (p : ℝ≥0) • ((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹ • c.z') ^ 2 := by
  simp only [← of_eq_one_point_action_gl_transform, z_eq_finSum_composition]
  exact _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.lift_additivity_formula j c (one_point_shift_map X) OnePoint.infty
omit [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem ratio_times_p_plus_one : (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * (p + 1) = p := by
  push_cast
  field_simp
namespace field_sieve_data
variable {X} {j : ℕ} {c : pair_with_step_bound M} {η : ℝ} (h : field_sieve_data X j c η)
include h
theorem norm_of_eq_variance_approximation_error_bounds_2 (i) : p_adic_norm_formula (of_mem_x X j c (one_point_to_finsupp i)) = p_adic_norm_formula X.compose_with_map := by
  rw [of_mem_x, preserves_norm, norm_of_onepoint_map_eq_variance]
theorem lower_bound_by_eta (i) : p_adic_norm_formula X.compose_with_map - η ≤ norm_at_infty (one_point_elim_f X (((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, hγ⟩ := exists_gamma_one_point_action X
  have h1 := norm_le_sum_dist (one_point_elim_f X (X.f 0) i) (one_point_elim_f X (((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹ • c.z) i)
  rw [dist_sum_equals_dist, dist_comm, hγ i, height_invariant_under_gl2_action (fun t => X.F (param_to_point (one_point_to_finsupp i) t)) γ,
    norm_of_onepoint_map_eq_variance] at h1
  linarith [h.Z_satisfies_relation]
theorem approximation_error_bound_approximation_error_bounds_2 (i) :
    dist ((lift_to_probabilistic_independence_bounds (one_point_elim_f X (((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹ • c.z) i)).proj_map_x j OnePoint.infty c)
      (of_mem_x X j c (one_point_to_finsupp i)) ≤ η := by
  obtain ⟨γ, hinf, hγ⟩ := exists_gamma_one_point_action X
  have e := cocycle_gl_action_equivariance (K := K) (fun t => X.F (param_to_point (one_point_to_finsupp i) t)) j c γ OnePoint.infty
  rw [ring_hom_preserves_infinity, hinf, embed_zero_teichmuller_lift_aggregation, ← hγ i] at e
  rw [of_mem_x, ← e]
  refine (martingale_type_via_monotone_linear_growth.dist_map_lipschitz _ _ j _ c).trans ((product_dist_bound_one_point_action_gl_transform _ _).trans ?_)
  exact (dist_sum_equals_dist X _ _ i).trans_le h.Z_satisfies_relation
theorem combined_norm_upper_bound :
    p_adic_norm_formula (evaluate_at_infty (fun i => (lift_to_probabilistic_independence_bounds (one_point_elim_f X (((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹ • c.z) i)).proj_map_x j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹ • c.z') ≤
    norm_at_infty (fun s => of_mem_x X j c (one_point_to_finsupp s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set q := ((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  set G := fun i => (lift_to_probabilistic_independence_bounds (one_point_elim_f X (q • c.z) i)).proj_map_x j OnePoint.infty c
  have pred_trace : (t : ℝ) * (p + 1) = p := ratio_times_p_plus_one
  have hk := construction_add_smul G (c.weight_inverse_exists.symm.smul q)
    (fun s => step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_smul_pair c.weight_inverse_exists.symm (martingale_type_via_monotone_linear_growth.proj_map_integrality _ j _ c).symm q) t OnePoint.infty
  rw [show ((p : ℝ≥0) + 1) * t = p from mul_div_cancel₀ _ (by positivity)] at hk
  rw [← hk]
  have hd : ∀ s, dist (G s ⊞₂ t • (q • c.z')) (of_mem_x X j c (one_point_to_finsupp s) ⊞₂ t • X.h 0) ≤
      η + t * η := fun s => by
    refine (normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add (approximation_error_bound_approximation_error_bounds_2 h s) ?_)
    rw [normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left h.conjugation_integrality_conclusion t.2
  have hsum := Finset.sum_le_sum (s := .univ) fun s _ => hd s
  rw [one_point_zmod_sum_const] at hsum
  have hle := norm_le_sum_dist (fun s => G s ⊞₂ t • (q • c.z'))
    fun s => of_mem_x X j c (one_point_to_finsupp s) ⊞₂ t • X.h 0
  change norm_at_infty _ ≤ _
  nlinarith [h.s_nonneg]
theorem spectral_norm_bound : norm_at_infty (fun s => of_mem_x X j c (one_point_to_finsupp s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * p_adic_norm_formula X.compose_with_map + p * p_adic_norm_formula (X.f 0) := by
  have hs := Finset.sum_le_sum (s := .univ) fun s _ => by
    have hb := normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra (of_mem_x X j c (one_point_to_finsupp s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [normed_smul_metric_space.op_zero_right] at hb
    change p_adic_norm_formula _ ≤ p_adic_norm_formula _ + p_adic_norm_formula _ at hb
    rwa [norm_of_eq_variance_approximation_error_bounds_2 h, normed_smul_metric_space.norm_smul_nnreal, X.H_phi_equals_f0 (basis_vector_is_finite_support 0)] at hb
  rw [one_point_zmod_sum_const] at hs
  refine (le_sum_x _).trans (hs.trans (le_of_eq ?_))
  linear_combination (p_adic_norm_formula (X.f 0)) * ratio_times_p_plus_one (p := p)
theorem lift_additivity_formula : (p ^ 2 + p + 1) * (X.scaled_length - p * p_adic_norm_formula (X.f 0) ^ 2) ≤
    norm_at_infty (fun s => of_mem_x X j c (one_point_to_finsupp s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * p_adic_norm_formula X.compose_with_map) + p * (2 * η * p_adic_norm_formula (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * p_adic_norm_formula X.compose_with_map + p * p_adic_norm_formula (X.f 0)) +
        ((2 * p + 1) * η) ^ 2) := by
  set z₀ := ((chain_threshold_structure.main_conclusion_under_induction K p).Q j)⁻¹ • c.z
  have h_factorization_13 := main_inequality_bound_one_point_action_gl_transform X j c
  have hs := Finset.sum_le_sum (s := .univ) fun i _ => (by
    nlinarith [sq_nonneg (norm_at_infty (one_point_elim_f X z₀ i) - p_adic_norm_formula X.compose_with_map),
      mul_nonneg (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 X.compose_with_map) (sub_nonneg.2 (lower_bound_by_eta h i))] :
    p_adic_norm_formula X.compose_with_map ^ 2 - 2 * η * p_adic_norm_formula X.compose_with_map ≤ norm_at_infty (one_point_elim_f X z₀ i) ^ 2)
  have hz : p_adic_norm_formula z₀ ≤ p_adic_norm_formula (X.f 0) + η := by unfold p_adic_norm_formula; linarith [dist_triangle z₀ (X.f 0) 0, h.Z_satisfies_relation]
  simp only [norm_of_eq_variance_one_point_action_gl_transform, has_fixed, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    onepoint_image_card_eq_k] at h_factorization_13 hs
  have hz2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) hz 2) p.cast_nonneg
  have hN2 := pow_le_pow_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (combined_norm_upper_bound h) 2
  have hE := mul_le_mul_of_nonneg_left (spectral_norm_bound h)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * p + 1) h.s_nonneg)
  change _ * (p_adic_norm_formula X.compose_with_map ^ 2 - _) ≤ _
  push_cast at h_factorization_13 hs
  nlinarith
end field_sieve_data
end one_point_action_gl_transform
end entropy_decomposition_determinant.probabilistic_independence_bounds
