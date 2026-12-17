module

public import Proofs.frobenius_twist_construction
public import Proofs.step_function_valuation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k k' : ℕ}

theorem one_point_matrix_cross_neq {v w : OnePoint K} (h : v ≠ w) :
    one_point_to_matrix_matrix_step_filtration_foundations v 0 0 * one_point_to_matrix_matrix_step_filtration_foundations w 0 1 ≠ one_point_to_matrix_matrix_step_filtration_foundations v 0 1 * one_point_to_matrix_matrix_step_filtration_foundations w 0 0 := by
  cases v <;> cases w <;> simp_all [one_point_to_matrix_matrix_step_filtration_foundations, eq_comm]

def construct_data_from_embedding (nd : Fin k ↪ OnePoint K) (y : Fin k → weight_support_and_adic_conditions M) (R : ℕ) : matrix_step_function_data_structure M k where
  g v := one_point_to_matrix_matrix_step_filtration_foundations (nd v)
  det v := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero
  reduced_matrix_construction _ _ h := one_point_matrix_cross_neq (nd.injective.ne h)
  z v := step_function_truncate R (y v)
  R _ := R
  int _ := exists_bounded_of_nat R _

theorem constructed_data_vanishes_at_embedding (nd : Fin k ↪ OnePoint K) (y : Fin k → weight_support_and_adic_conditions M) (R : ℕ) (v : Fin k) :
    (construct_data_from_embedding nd y R).linear_2 v (embed_pair_at_index (nd v)) = 0 := (one_point_orthogonality_iff_eq _ _).2 rfl

theorem proportional_rows_from_shared_kernel {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  have cross : g 0 0 * g' 0 1 = g 0 1 * g' 0 0 := by
    rcases ne_or_eq p.1 0 with h₁ | h₁
    · exact mul_right_cancel₀ h₁ (by linear_combination g' 0 1 * h - g 0 1 * h')
    · have h₂ : p.2 ≠ 0 := fun h₂ => hp (Prod.ext h₁ h₂)
      exact mul_right_cancel₀ h₂ (by linear_combination g 0 0 * h' - g' 0 0 * h)
  rw [Matrix.det_fin_two] at hg
  rcases ne_or_eq (g 0 0) 0 with h₀ | h₀
  · refine ⟨g' 0 0 / g 0 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h₀]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination cross
  · have h₁ : g 0 1 ≠ 0 := fun h₁ => hg (by simp [h₀, h₁])
    refine ⟨g' 0 1 / g 0 1, funext fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -cross
    · simp [h₁]

theorem nd_injective_of_val_zero (D : matrix_step_function_data_structure M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.linear_2 v (embed_pair_at_index (nd v)) = 0) :
    Function.Injective nd := fun v w e => by
  by_contra kernel_nonzero
  obtain ⟨c, hc⟩ := proportional_rows_from_shared_kernel (g' := D.g w) (D.det v) (pair_s_one_ne_zero (nd v)) (hg v) (e ▸ hg w)
  refine D.reduced_matrix_construction kernel_nonzero ?_
  simp only [hc, Pi.smul_apply, smul_eq_mul]
  ring

theorem valuation_of_zero_is_zero_embedding_weighted_sum_approximation (R : ℕ) : step_function_truncate R (0 : M.F) = 0 := (is_step_function_matrix_step_filtration_foundations.zero_2.mono R.zero_le).step_function_truncate

theorem valuation_monotone_embedding_weighted_sum_approximation (R : ℕ) {x y : M.F} (h : x ≤ y) : step_function_truncate R x ≤ step_function_truncate R y :=
  fun _ => step_function_structure_entropy_decomposition_determinant.monotone_orthogonal_pair_lattice_steps_2 _ h _

theorem valuation_commutes_with_homomorphism {M' : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := M') (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) (R : ℕ) (x : M.F) :
    finite_strict_complete_distance.cone_maps_to_cone φ hφ (step_function_truncate R x) = step_function_truncate R (finite_strict_complete_distance.cone_maps_to_cone φ hφ x) := by
  rw [step_function_truncate, step_function_truncate, ← finite_strict_complete_distance.isometry_commutes_with_action]
  rfl

variable [Infinite K]

theorem eval_homogeneous_degree_zero (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.linear_2 v (embed_pair_at_index (nd v)) = 0) (hg' : ∀ v, D'.linear_2 (e v) (embed_pair_at_index (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.mk_step_function_data.support_pair (c • p) = D.mk_step_function_data.support_pair p := by
  simpa using scaling_under_embedding_shift D D' e 0 (fun v => proportional_rows_from_shared_kernel (D.det v) (pair_s_one_ne_zero _) (hg v) (hg' v))
    (fun v => by simp [hz]) h0 p c hc

def weighted_sum_eval_embedding_weighted_sum_approximation (nd : Fin k ↪ OnePoint K) (y : Fin k → weight_support_and_adic_conditions M) (R : ℕ) (s : OnePoint K) : weight_support_and_adic_conditions M := (construct_data_from_embedding nd y R).mk_step_function_data.support_pair (embed_pair_at_index s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → weight_support_and_adic_conditions M) (R R' : ℕ) (s : OnePoint K)

theorem diagram_eval_eq_weighted_sum (D : matrix_step_function_data_structure M k) (hg : ∀ v, D.linear_2 v (embed_pair_at_index (nd v)) = 0) (hz : ∀ v, D.z v = step_function_truncate R (y v)) :
    D.mk_step_function_data.support_pair (embed_pair_at_index s) = weighted_sum_eval_embedding_weighted_sum_approximation nd y R s := by
  simpa [weighted_sum_eval_embedding_weighted_sum_approximation] using eval_homogeneous_degree_zero (construct_data_from_embedding nd y R) D (.refl _) (constructed_data_vanishes_at_embedding nd y R) hg hz (fun w hw => (hw ⟨w, rfl⟩).elim)
    (embed_pair_at_index s) one_ne_zero

theorem weighted_sum_embedding_invariance {bilinear_form_nondegenerate_on_S : Fin k' ↪ OnePoint K} {y' : Fin k' → weight_support_and_adic_conditions M} (e : Fin k ↪ Fin k') (hn : ∀ v, bilinear_form_nondegenerate_on_S (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : weighted_sum_eval_embedding_weighted_sum_approximation bilinear_form_nondegenerate_on_S y' R s = weighted_sum_eval_embedding_weighted_sum_approximation nd y R s := by
  simpa [weighted_sum_eval_embedding_weighted_sum_approximation] using eval_homogeneous_degree_zero (construct_data_from_embedding nd y R) (construct_data_from_embedding bilinear_form_nondegenerate_on_S y' R) e (constructed_data_vanishes_at_embedding nd y R)
    (fun v => hn v ▸ constructed_data_vanishes_at_embedding bilinear_form_nondegenerate_on_S y' R (e v))
    (fun v => congrArg (step_function_truncate R) (hy v)) (fun w hw => (congrArg (step_function_truncate R) (h0 w hw)).trans (valuation_of_zero_is_zero_embedding_weighted_sum_approximation R))
    (embed_pair_at_index s) one_ne_zero

theorem weighted_sum_distance_bound_embedding_weighted_sum_approximation : dist (weighted_sum_eval_embedding_weighted_sum_approximation nd y R s) (weighted_sum_eval_embedding_weighted_sum_approximation nd y' R' s) ≤ ∑ v, dist (step_function_truncate R (y v)) (step_function_truncate R' (y' v)) :=
  eval_distance_le_sum_of_distances (construct_data_from_embedding nd y R) (construct_data_from_embedding nd y' R') rfl _ (pair_s_one_ne_zero s)

theorem weighted_sum_seminorm_bound (u : weight_support_and_adic_conditions M) : ∑ v, inner_product_form (step_function_truncate R (y v)) u ≤ inner_product_form (weighted_sum_eval_embedding_weighted_sum_approximation nd y R s) u :=
  rank_by_counting_less (construct_data_from_embedding nd y R) _ (pair_s_one_ne_zero s) u

theorem weighted_sum_degree : (weighted_sum_eval_embedding_weighted_sum_approximation nd y R s).step_mean = ∑ v, (step_function_truncate R (y v)).step_mean := (construct_data_from_embedding nd y R).euclidean_sequence_length_sum (pair_s_one_ne_zero s)

theorem weighted_sum_step_val_independent_of_s (s' : OnePoint K) (a : ℝ) : val ((weighted_sum_eval_embedding_weighted_sum_approximation nd y R s).step a) = val ((weighted_sum_eval_embedding_weighted_sum_approximation nd y R s').step a) :=
  (integral_element_structure.pointwise_equals_global_limit _ (pair_s_one_ne_zero s)).trans (integral_element_structure.pointwise_equals_global_limit _ (pair_s_one_ne_zero s')).symm

theorem weighted_sum_monotone (h : ∀ v, y v ≤ y' v) : weighted_sum_eval_embedding_weighted_sum_approximation nd y R s ≤ weighted_sum_eval_embedding_weighted_sum_approximation nd y' R s := fun a =>
  integral_element_structure.valuation_monotone_in_basis (step_monotonicity_from_z_ordering (construct_data_from_embedding nd y R) (construct_data_from_embedding nd y' R) rfl (fun v => valuation_monotone_embedding_weighted_sum_approximation R (h v)) a) _

theorem weighted_sum_translation (q : Fin k → ℤ) (h : ∀ v, step_function_truncate R' (y' v) = (step_function_truncate R (y v)).bounded_shift (q v)) :
    weighted_sum_eval_embedding_weighted_sum_approximation nd y' R' s = (weighted_sum_eval_embedding_weighted_sum_approximation nd y R s).bounded_shift (∑ v, q v : ℤ) := by
  simpa [weighted_sum_eval_embedding_weighted_sum_approximation] using scaling_under_embedding_shift (construct_data_from_embedding nd y R) (construct_data_from_embedding nd y' R') (.refl _) q (fun v => ⟨1, (one_smul _ _).symm⟩) h
    (fun w hw => (hw ⟨w, rfl⟩).elim) (embed_pair_at_index s) 1 one_ne_zero

theorem weighted_sum_natural_transformation {M' : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := M') (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) :
    weighted_sum_eval_embedding_weighted_sum_approximation nd (fun v => finite_strict_complete_distance.cone_maps_to_cone φ hφ (y v)) R s = finite_strict_complete_distance.cone_maps_to_cone φ hφ (weighted_sum_eval_embedding_weighted_sum_approximation nd y R s) :=
  eval_map_commutes_matrix_step_filtration_foundations φ hφ (construct_data_from_embedding nd y R) (construct_data_from_embedding nd _ R) rfl (fun v => (valuation_commutes_with_homomorphism φ hφ R (y v)).symm) _

theorem weighted_sum_fin_two (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → weight_support_and_adic_conditions M) :
    weighted_sum_eval_embedding_weighted_sum_approximation nd y R s = step_function_truncate R (y 0) ⊞₂ step_function_truncate R (y 1) := eval_decomposition_dim2 (construct_data_from_embedding nd y R) _ (pair_s_one_ne_zero s)

theorem weighted_sum_fin_one (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → weight_support_and_adic_conditions M) : weighted_sum_eval_embedding_weighted_sum_approximation nd y R s = step_function_truncate R (y 0) :=
  eval_equals_component_dim1 (construct_data_from_embedding nd y R) _ (pair_s_one_ne_zero s)

theorem weighted_sum_fin_zero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → weight_support_and_adic_conditions M) : weighted_sum_eval_embedding_weighted_sum_approximation nd y R s = 0 :=
  eval_is_zero_dim0 (construct_data_from_embedding nd y R) _ (pair_s_one_ne_zero s)

omit [Infinite K] in
def move (D : matrix_step_function_data_structure M k) (γ : GL (Fin 2) K) : matrix_step_function_data_structure M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  reduced_matrix_construction v w h e := by
    have hγ := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hγ
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    exact D.reduced_matrix_construction h (mul_right_cancel₀ hγ (by linear_combination e))
  z := D.z
  R := D.R
  int := D.int

theorem weighted_sum_GL_invariance [DecidableEq K] (γ : GL (Fin 2) K) {bilinear_form_nondegenerate_on_S : Fin k ↪ OnePoint K} (h : ∀ v, bilinear_form_nondegenerate_on_S v = γ • nd v) :
    weighted_sum_eval_embedding_weighted_sum_approximation bilinear_form_nondegenerate_on_S y R (γ • s) = weighted_sum_eval_embedding_weighted_sum_approximation nd y R s := by
  rw [← diagram_eval_eq_weighted_sum nd y R s (move (construct_data_from_embedding bilinear_form_nondegenerate_on_S y R) γ) (fun v => ?_) fun _ => rfl,
    step_transform_by_invertible_matrix (construct_data_from_embedding bilinear_form_nondegenerate_on_S y R) (move (construct_data_from_embedding bilinear_form_nondegenerate_on_S y R) γ) γ γ.det_ne_zero (fun _ => rfl) rfl]
  · obtain ⟨c, hc, e⟩ := gl_action_preserves_one_point_rep γ s
    rw [e]
    exact (eval_homogeneous_degree_zero _ _ (.refl _) (constructed_data_vanishes_at_embedding bilinear_form_nondegenerate_on_S y R) (constructed_data_vanishes_at_embedding bilinear_form_nondegenerate_on_S y R) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) _ hc).symm
  · obtain ⟨c, -, e⟩ := gl_action_preserves_one_point_rep γ (nd v)
    have h₀ := constructed_data_vanishes_at_embedding bilinear_form_nondegenerate_on_S y R v
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    rw [← h] at h₁ h₂
    simp only [matrix_step_function_data_structure.linear_2, move, Matrix.mul_apply, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at h₀ h₁ h₂ ⊢
    linear_combination (construct_data_from_embedding bilinear_form_nondegenerate_on_S y R).g v 0 0 * h₁ + (construct_data_from_embedding bilinear_form_nondegenerate_on_S y R).g v 0 1 * h₂ + c * h₀

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem frobenius_up_power_embedding_weighted_sum_approximation_2 (e : ℕ) (a : K) : (chain_threshold_structure.iterated_frobenius K p).up e (a : OnePoint K) = (a ^ p ^ e : K) :=
  congrArg _ (iterate_frobenius p e a)

theorem frobenius_scaling_weighted_sum (e : ℕ) {bilinear_form_nondegenerate_on_S : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (chain_threshold_structure.iterated_frobenius K p).up e (bilinear_form_nondegenerate_on_S v))
    (hz : ∀ v, step_function_truncate R' (y' v) = (p : ℝ≥0) ^ e • step_function_truncate R (y v)) :
    weighted_sum_eval_embedding_weighted_sum_approximation bilinear_form_nondegenerate_on_S y' R' s = (p : ℝ≥0) ^ e • weighted_sum_eval_embedding_weighted_sum_approximation nd y R ((chain_threshold_structure.iterated_frobenius K p).up e s) := by
  have ne : (0 : K) ^ p ^ e = 0 := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have existence_special_eigenvector : embed_pair_at_index ((chain_threshold_structure.iterated_frobenius K p).up e s) = ((embed_pair_at_index s).1 ^ p ^ e, (embed_pair_at_index s).2 ^ p ^ e) := by
    cases s with
    | infty => simp [embed_pair_at_index, chain_threshold_structure.up, ne]
    | coe a => simp [frobenius_up_power_embedding_weighted_sum_approximation_2, embed_pair_at_index]
  rw [weighted_sum_eval_embedding_weighted_sum_approximation, weighted_sum_eval_embedding_weighted_sum_approximation, existence_special_eigenvector]
  refine iterated_frobenius p e (construct_data_from_embedding nd y R) (construct_data_from_embedding bilinear_form_nondegenerate_on_S y' R') _ (pair_s_one_ne_zero s) (fun v a => ?_) hz
  simp only [construct_data_from_embedding, h]
  cases bilinear_form_nondegenerate_on_S v with
  | infty => fin_cases a <;> simp [one_point_to_matrix_matrix_step_filtration_foundations, chain_threshold_structure.up, ne]
  | coe b => fin_cases a <;> simp [frobenius_up_power_embedding_weighted_sum_approximation_2, one_point_to_matrix_matrix_step_filtration_foundations, ← iterateFrobenius_def]

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
