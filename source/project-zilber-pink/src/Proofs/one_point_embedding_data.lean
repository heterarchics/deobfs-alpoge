module
public import Proofs.frobenius_twist_construction
public import Proofs.step_value_cdf_limits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k k' : ℕ}

private theorem one_point_coord_nonzero (s : OnePoint K) : scaled_y0 s ≠ 0 := by
  cases s <;> simp [scaled_y0, Prod.ext_iff]

private theorem one_point_matrix_orthogonality (s : OnePoint K) : one_point_matrix_matrix_step_filtration_foundations s 0 0 * (scaled_y0 s).1 + one_point_matrix_matrix_step_filtration_foundations s 0 1 * (scaled_y0 s).2 = 0 := by
  cases s <;> simp [one_point_matrix_matrix_step_filtration_foundations, scaled_y0]

theorem cross_product_nonzero_onepoint {v w : OnePoint K} (h : v ≠ w) :
    one_point_matrix_matrix_step_filtration_foundations v 0 0 * one_point_matrix_matrix_step_filtration_foundations w 0 1 ≠ one_point_matrix_matrix_step_filtration_foundations v 0 1 * one_point_matrix_matrix_step_filtration_foundations w 0 0 := by
  cases v <;> cases w <;> simp_all [one_point_matrix_matrix_step_filtration_foundations, eq_comm]

def exists_decomposition (nd : Fin k ↪ OnePoint K) (y : Fin k → filtration_structure_filtration_weight_decomposition M) (R : ℕ) : matrix_step_function_data_structure M k where
  g v := one_point_matrix_matrix_step_filtration_foundations (nd v)
  det v := by cases nd v <;> simp [one_point_matrix_matrix_step_filtration_foundations, Matrix.det_fin_two]
  reduced_matrix_construction _ _ h := cross_product_nonzero_onepoint (nd.injective.ne h)
  z v := trunc_id_of_bounded R (y v)
  R _ := R
  int _ := trunc_satisfies_bound _ _

theorem constructed_data_vanishes (nd : Fin k ↪ OnePoint K) (y : Fin k → filtration_structure_filtration_weight_decomposition M) (R : ℕ) (v : Fin k) :
    (exists_decomposition nd y R).linear_combination_of_evaluations v (scaled_y0 (nd v)) = 0 := one_point_matrix_orthogonality (nd v)

theorem proportional_rows_from_common_kernel {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  obtain ⟨p₁, p₂⟩ := p
  simp only at h h'
  rw [Matrix.det_fin_two] at hg
  have hx : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 = 0 := by
    by_contra hx
    refine hp (Prod.mk_eq_zero.2 ⟨mul_left_cancel₀ hx ?_, mul_left_cancel₀ hx ?_⟩)
    · linear_combination g' 0 1 * h - g 0 1 * h'
    · linear_combination g 0 0 * h' - g' 0 0 * h
  refine ⟨(g' 0 0 * g 1 1 - g' 0 1 * g 1 0) / (g 0 0 * g 1 1 - g 0 1 * g 1 0), funext fun j => ?_⟩
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff hg]
  · linear_combination g 1 0 * hx
  · linear_combination g 1 1 * hx

theorem nd_injective (D : matrix_step_function_data_structure M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.linear_combination_of_evaluations v (scaled_y0 (nd v)) = 0) :
    Function.Injective nd := by
  refine fun v w hvw => by_contra fun kernel_nonzero => ?_
  obtain ⟨c, hc⟩ := proportional_rows_from_common_kernel (D.det v) (one_point_coord_nonzero (nd w)) (hvw ▸ hg v) (hg w)
  apply D.reduced_matrix_construction kernel_nonzero
  simp [congrFun hc 0, congrFun hc 1]
  ring

theorem truncation_of_zero (R : ℕ) : trunc_id_of_bounded R (0 : M.F) = 0 := (is_step_function_matrix_step_filtration_foundations.integrable_zero_2.mono (Nat.zero_le R)).trunc_id_of_bounded

theorem truncation_monotone_embedding_weighted_sum_approximation (R : ℕ) {x y : M.F} (h : x ≤ y) : trunc_id_of_bounded R x ≤ trunc_id_of_bounded R y := fun a => by
  simp only [trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq]
  exact step_function_structure_entropy_decomposition_determinant.monotone_orthogonal_pair_lattice_steps_3 _ h _

theorem truncation_commutes_with_hom {M' : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := M') (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) (R : ℕ) (x : M.F) :
    finite_strict_complete_distance.lift_filter_from_submodule φ hφ (trunc_id_of_bounded R x) = trunc_id_of_bounded R (finite_strict_complete_distance.lift_filter_from_submodule φ hφ x) := by
  rw [trunc_id_of_bounded, trunc_id_of_bounded, ← finite_strict_complete_distance.isometry_commutes_with]
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => rfl)

variable [Infinite K]

theorem extended_data_invariance (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.linear_combination_of_evaluations v (scaled_y0 (nd v)) = 0) (hg' : ∀ v, D'.linear_combination_of_evaluations (e v) (scaled_y0 (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.prime_power_vanishing.box_sum_over_finite_set (c • p) = D.prime_power_vanishing.box_sum_over_finite_set p := by
  simpa using shift_under_embedding D D' e (fun _ => 0)
    (fun v => proportional_rows_from_common_kernel (D.det v) (one_point_coord_nonzero (nd v)) (hg v) (hg' v)) (fun v => by simp [hz v]) h0 p c hc

def weighted_sum_eval_embedding_weighted_sum_approximation (nd : Fin k ↪ OnePoint K) (y : Fin k → filtration_structure_filtration_weight_decomposition M) (R : ℕ) (s : OnePoint K) : filtration_structure_filtration_weight_decomposition M := (exists_decomposition nd y R).prime_power_vanishing.box_sum_over_finite_set (scaled_y0 s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → filtration_structure_filtration_weight_decomposition M) (R R' : ℕ) (s : OnePoint K)

theorem diagram_sum_eval_eq (D : matrix_step_function_data_structure M k) (hg : ∀ v, D.linear_combination_of_evaluations v (scaled_y0 (nd v)) = 0) (hz : ∀ v, D.z v = trunc_id_of_bounded R (y v)) :
    D.prime_power_vanishing.box_sum_over_finite_set (scaled_y0 s) = weighted_sum_eval_embedding_weighted_sum_approximation nd y R s := by
  simpa [weighted_sum_eval_embedding_weighted_sum_approximation] using extended_data_invariance (exists_decomposition nd y R) D (.refl _) (constructed_data_vanishes nd y R) hg hz
    (fun w hw => absurd ⟨w, rfl⟩ hw) (scaled_y0 s) one_ne_zero

theorem sum_invariant_under_embedding {bilinear_form_nondegenerate_on_S : Fin k' ↪ OnePoint K} {y' : Fin k' → filtration_structure_filtration_weight_decomposition M} (e : Fin k ↪ Fin k') (hn : ∀ v, bilinear_form_nondegenerate_on_S (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : weighted_sum_eval_embedding_weighted_sum_approximation bilinear_form_nondegenerate_on_S y' R s = weighted_sum_eval_embedding_weighted_sum_approximation nd y R s := by
  simpa [weighted_sum_eval_embedding_weighted_sum_approximation] using extended_data_invariance (exists_decomposition nd y R) (exists_decomposition bilinear_form_nondegenerate_on_S y' R) e (constructed_data_vanishes nd y R)
    (fun v => hn v ▸ constructed_data_vanishes bilinear_form_nondegenerate_on_S y' R (e v)) (fun v => congrArg (trunc_id_of_bounded R) (hy v))
    (fun w hw => (congrArg (trunc_id_of_bounded R) (h0 w hw)).trans (truncation_of_zero R)) (scaled_y0 s) one_ne_zero

theorem sum_distance_bound_embedding_weighted_sum_approximation : dist (weighted_sum_eval_embedding_weighted_sum_approximation nd y R s) (weighted_sum_eval_embedding_weighted_sum_approximation nd y' R' s) ≤ ∑ v, dist (trunc_id_of_bounded R (y v)) (trunc_id_of_bounded R' (y' v)) :=
  eval_pairing_le_sum_of_distances (exists_decomposition nd y R) (exists_decomposition nd y' R') rfl (scaled_y0 s) (one_point_coord_nonzero s)

theorem sum_norm_inequality (u : filtration_structure_filtration_weight_decomposition M) : ∑ v, fin_sum_inclusion (trunc_id_of_bounded R (y v)) u ≤ fin_sum_inclusion (weighted_sum_eval_embedding_weighted_sum_approximation nd y R s) u := matrix_step_filtration_foundations.to_nat_primrec (exists_decomposition nd y R) (scaled_y0 s) (one_point_coord_nonzero s) u

theorem weighted_sum_degree : (weighted_sum_eval_embedding_weighted_sum_approximation nd y R s).step_mean = ∑ v, (trunc_id_of_bounded R (y v)).step_mean := (exists_decomposition nd y R).equals_sum (one_point_coord_nonzero s)

theorem sum_step_val_independent_of_point (s' : OnePoint K) (a : ℝ) : val ((weighted_sum_eval_embedding_weighted_sum_approximation nd y R s).step a) = val ((weighted_sum_eval_embedding_weighted_sum_approximation nd y R s').step a) := by
  simp only [weighted_sum_eval_embedding_weighted_sum_approximation, matrix_step_function_data_structure.step_of_eval_map_decomposition]
  exact (integral_element_structure.norm_of_eq_step_size _ (one_point_coord_nonzero s)).trans (integral_element_structure.norm_of_eq_step_size _ (one_point_coord_nonzero s')).symm

theorem sum_monotone_in_y (h : ∀ v, y v ≤ y' v) : weighted_sum_eval_embedding_weighted_sum_approximation nd y R s ≤ weighted_sum_eval_embedding_weighted_sum_approximation nd y' R s := fun a => by
  simp only [weighted_sum_eval_embedding_weighted_sum_approximation, step_function_structure_matrix_step_filtration_foundations.box_sum_over_finite_set, step_function_props.step_eval_eq]
  exact integral_element_structure.monotone_in_height_filtration_winding_number_lattice (step_monotone_in_z (exists_decomposition nd y R) (exists_decomposition nd y' R) rfl (fun v => truncation_monotone_embedding_weighted_sum_approximation R (h v)) a) _

theorem sum_shift_by_integer_powers (q : Fin k → ℤ) (h : ∀ v, trunc_id_of_bounded R' (y' v) = (trunc_id_of_bounded R (y v)).translate_step (q v)) :
    weighted_sum_eval_embedding_weighted_sum_approximation nd y' R' s = (weighted_sum_eval_embedding_weighted_sum_approximation nd y R s).translate_step (∑ v, q v : ℤ) := by
  simpa [weighted_sum_eval_embedding_weighted_sum_approximation] using shift_under_embedding (exists_decomposition nd y R) (exists_decomposition nd y' R') (.refl _) q (fun v => ⟨1, (one_smul K _).symm⟩) h
    (fun w hw => absurd ⟨w, rfl⟩ hw) (scaled_y0 s) 1 one_ne_zero

theorem sum_commutes_with_homomorphism {M' : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := M') (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) :
    weighted_sum_eval_embedding_weighted_sum_approximation nd (fun v => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (y v)) R s = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (weighted_sum_eval_embedding_weighted_sum_approximation nd y R s) :=
  eval_map_under_hom φ hφ (exists_decomposition nd y R) (exists_decomposition nd (fun v => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (y v)) R) rfl
    (fun v => (truncation_commutes_with_hom φ hφ R (y v)).symm) (scaled_y0 s)

theorem sum_of_two_equals_binary_op (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → filtration_structure_filtration_weight_decomposition M) :
    weighted_sum_eval_embedding_weighted_sum_approximation nd y R s = trunc_id_of_bounded R (y 0) ⊞₂ trunc_id_of_bounded R (y 1) :=
  eval_at_pair_k2 (exists_decomposition nd y R) (scaled_y0 s) (one_point_coord_nonzero s)

theorem sum_of_one_equals_single_term (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → filtration_structure_filtration_weight_decomposition M) : weighted_sum_eval_embedding_weighted_sum_approximation nd y R s = trunc_id_of_bounded R (y 0) := eval_at_pair_k1 (exists_decomposition nd y R) (scaled_y0 s) (one_point_coord_nonzero s)

theorem sum_of_zero_equals_zero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → filtration_structure_filtration_weight_decomposition M) : weighted_sum_eval_embedding_weighted_sum_approximation nd y R s = 0 := eval_at_pair_k0 (exists_decomposition nd y R) (scaled_y0 s) (one_point_coord_nonzero s)

omit [Infinite K] in
def move (D : matrix_step_function_data_structure M k) (γ : GL (Fin 2) K) : matrix_step_function_data_structure M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  reduced_matrix_construction v w h e := D.reduced_matrix_construction h <| by
    have hd := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hd
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hd)
    linear_combination e
  z := D.z
  R := D.R
  int := D.int

omit [Infinite K] in
private theorem homogeneous_in_weights [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (scaled_y0 s).1 + γ 0 1 * (scaled_y0 s).2,
      γ 1 0 * (scaled_y0 s).1 + γ 1 1 * (scaled_y0 s).2) =
      c • scaled_y0 (γ • s) := by
  have hd := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h₀ => hd (by simp [h₀, h]), by simp [h, scaled_y0]⟩
    · refine ⟨γ 1 0, h, ?_⟩
      simp [h, scaled_y0, mul_div_cancel₀]
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h₀ => hd ?_, by simp [h, scaled_y0]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h₀
    · refine ⟨γ 1 0 * a + γ 1 1, h, ?_⟩
      simp [h, scaled_y0, mul_div_cancel₀]

theorem sum_invariant_under_gl2_action [DecidableEq K] (γ : GL (Fin 2) K) {bilinear_form_nondegenerate_on_S : Fin k ↪ OnePoint K} (h : ∀ v, bilinear_form_nondegenerate_on_S v = γ • nd v) :
    weighted_sum_eval_embedding_weighted_sum_approximation bilinear_form_nondegenerate_on_S y R (γ • s) = weighted_sum_eval_embedding_weighted_sum_approximation nd y R s := by
  have hE : ∀ v, (move (exists_decomposition bilinear_form_nondegenerate_on_S y R) γ).linear_combination_of_evaluations v (scaled_y0 (nd v)) = 0 := by
    intro v
    obtain ⟨c, -, hc⟩ := homogeneous_in_weights γ (nd v)
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc
    have boolean_component_weight := one_point_matrix_orthogonality (bilinear_form_nondegenerate_on_S v)
    simp only [matrix_step_function_data_structure.linear_combination_of_evaluations, move, exists_decomposition, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h v] at boolean_component_weight ⊢
    linear_combination one_point_matrix_matrix_step_filtration_foundations (γ • nd v) 0 0 * hc.1 + one_point_matrix_matrix_step_filtration_foundations (γ • nd v) 0 1 * hc.2 + c * boolean_component_weight
  obtain ⟨c, hc₀, hc⟩ := homogeneous_in_weights γ s
  have h₁ := transforms_under_matrix (exists_decomposition bilinear_form_nondegenerate_on_S y R) (move (exists_decomposition bilinear_form_nondegenerate_on_S y R) γ) (↑γ) γ.det_ne_zero (fun _ => rfl) rfl (scaled_y0 s)
  rw [hc] at h₁
  have h₂ := extended_data_invariance (exists_decomposition bilinear_form_nondegenerate_on_S y R) (exists_decomposition bilinear_form_nondegenerate_on_S y R) (.refl _) (constructed_data_vanishes bilinear_form_nondegenerate_on_S y R)
    (constructed_data_vanishes bilinear_form_nondegenerate_on_S y R) (fun _ => rfl) (fun w hw => absurd ⟨w, rfl⟩ hw) (scaled_y0 (γ • s)) hc₀
  rw [← diagram_sum_eval_eq nd y R s _ hE (fun _ => rfl), h₁, h₂]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem frobenius_up_frobenius_power (e : ℕ) (a : K) : (chain_threshold_structure.main_conclusion_under_induction K p).up e (a : OnePoint K) = (a ^ p ^ e : K) := by
  simp [chain_threshold_structure.up, chain_threshold_structure.main_conclusion_under_induction, coe_frobeniusEquiv, iterate_frobenius]

omit [Infinite K] in
private theorem up_one_decomposition (e : ℕ) (s : OnePoint K) :
    ((scaled_y0 s).1 ^ p ^ e, (scaled_y0 s).2 ^ p ^ e) = scaled_y0 ((chain_threshold_structure.main_conclusion_under_induction K p).up e s) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  cases s with
  | infty => simp [scaled_y0, chain_threshold_structure.up, hp]
  | coe a => rw [frobenius_up_frobenius_power]; simp [scaled_y0]

omit [Infinite K] in
private theorem norm_up_pow_mul (e : ℕ) (s : OnePoint K) (i : Fin 2) :
    one_point_matrix_matrix_step_filtration_foundations ((chain_threshold_structure.main_conclusion_under_induction K p).up e s) 0 i = one_point_matrix_matrix_step_filtration_foundations s 0 i ^ p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  cases s with
  | infty => fin_cases i <;> simp [one_point_matrix_matrix_step_filtration_foundations, chain_threshold_structure.up, zero_pow hq]
  | coe a =>
    rw [frobenius_up_frobenius_power]
    fin_cases i
    · simp [one_point_matrix_matrix_step_filtration_foundations]
    · show -a ^ p ^ e = (-a) ^ p ^ e
      rw [neg_pow, neg_one_pow_char_pow, neg_one_mul]

theorem weighted_sum_up_scaling (e : ℕ) {bilinear_form_nondegenerate_on_S : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (chain_threshold_structure.main_conclusion_under_induction K p).up e (bilinear_form_nondegenerate_on_S v))
    (hz : ∀ v, trunc_id_of_bounded R' (y' v) = (p : ℝ≥0) ^ e • trunc_id_of_bounded R (y v)) :
    weighted_sum_eval_embedding_weighted_sum_approximation bilinear_form_nondegenerate_on_S y' R' s = (p : ℝ≥0) ^ e • weighted_sum_eval_embedding_weighted_sum_approximation nd y R ((chain_threshold_structure.main_conclusion_under_induction K p).up e s) := by
  unfold weighted_sum_eval_embedding_weighted_sum_approximation
  rw [← up_one_decomposition]
  exact matrix_step_filtration_foundations.main_conclusion_under_induction p e (exists_decomposition nd y R) (exists_decomposition bilinear_form_nondegenerate_on_S y' R') (scaled_y0 s) (one_point_coord_nonzero s)
    (fun v i => (congrArg (fun t => one_point_matrix_matrix_step_filtration_foundations t 0 i) (h v)).trans (norm_up_pow_mul p e (bilinear_form_nondegenerate_on_S v) i)) hz

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_weighted_sum_approximation
