module

public import Proofs.clipped_linear_map
public import Proofs.shifted_step_cost
import Proofs.lattice_discriminant_bounds
import Proofs.winding_number_monotonicity
import Proofs.lattice_truncation
import Proofs.rank_filtration_monotone
import Proofs.joint_measure_shifts
import Proofs.lattice_valuation_measure
import Proofs.clamp_quantization_l1
import Proofs.sup_convolution_approximation
import Proofs.lattice_step_integral
import Proofs.joint_step_measure
import Proofs.normed_cone_structure
import Proofs.matroid_filtration_valuation

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.clipped_linear_map_construction

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space MeasureTheory
open scoped NNReal

namespace affine_map_convexity_bounds

theorem affine_map_convexity (t : ℝ≥0) (s : ℝ) : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure fun a : ℝ => (t : ℝ) * a + s := by
  refine ⟨fun x y hxy => ?_, ⟨t + |s|, fun a => ?_⟩⟩
  · have : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
    linarith
  · have h1 : |(t : ℝ) * a + s| ≤ t * |a| + |s| := by
      calc |(t : ℝ) * a + s| ≤ |(t : ℝ) * a| + |s| := abs_add_le _ _
        _ = t * |a| + |s| := by rw [abs_mul, NNReal.abs_eq]
    nlinarith [abs_nonneg a, abs_nonneg s, t.2, mul_nonneg (abs_nonneg s) (abs_nonneg a)]

theorem linear_map_convexity (t : ℝ≥0) : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure fun a : ℝ => (t : ℝ) * a := by
  simpa using affine_map_convexity t 0

theorem comp_affine_eq_smul_add {L : Type*} [valued_complete_lattice L] (t : ℝ≥0) (s : ℝ) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_structure_entropy_decomposition_determinant.comp (fun a => (t : ℝ) * a + s) (affine_map_convexity t s) x = (t • x).translate_step s := by
  rw [step_function_structure_entropy_decomposition_determinant.scalar_mult_as_composition t (linear_map_convexity t) x]
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [step_function_structure_entropy_decomposition_determinant.comp_step_formula, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.comp_step_formula]
  refine iSup_congr fun y => ?_
  have e : (a ≤ (t : ℝ) * y + s) ↔ (a - s ≤ (t : ℝ) * y) := by
    constructor <;> intro h <;> linarith
  simp only [Set.mem_setOf_eq, e]

theorem midpoint_squared_distance_bound {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (W O V : X) :
    dist W (O ⊞₂ V) ^ 2 ≤ dist W O ^ 2 + norm_from_origin V ^ 2 - 2 * (inner_product_form W V - inner_product_form O V) := by
  have h1 := normed_smul_metric_space.additive_pairing W O V
  have h2 := normed_smul_metric_space.norm_sq_expansion O V
  have e1 : inner_product_form W (O ⊞₂ V) = (norm_from_origin W ^ 2 + norm_from_origin (O ⊞₂ V) ^ 2 - dist W (O ⊞₂ V) ^ 2) / 2 := rfl
  have e2 : inner_product_form W O = (norm_from_origin W ^ 2 + norm_from_origin O ^ 2 - dist W O ^ 2) / 2 := rfl
  linarith

theorem clamped_affine_measurable (t : ℝ≥0) (s L : ℝ) (hL : 0 ≤ L) :
    step_function_structure_entropy_decomposition_determinant.chain_threshold_structure fun a : ℝ => min (max ((t : ℝ) * a + s) 0) L := by
  refine ⟨fun x y hxy => ?_, ⟨L, fun a => ?_⟩⟩
  · have : (t : ℝ) * x + s ≤ t * y + s := by
      have h : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
      linarith
    exact min_le_min_right _ (max_le_max_right _ this)
  · have h0 : 0 ≤ min (max ((t : ℝ) * a + s) 0) L := le_min (le_max_right _ _) hL
    have h1 : min (max ((t : ℝ) * a + s) 0) L ≤ L := min_le_right _ _
    rw [abs_of_nonneg h0]
    nlinarith [mul_nonneg hL (abs_nonneg a)]

theorem clamp_squared_distance_bound {u v L : ℝ} (cons_le_sum_pairs : 0 ≤ v) (h_minimal_norm : v ≤ L) :
    (u - min (max u 0) L) ^ 2 ≤ (u - v) ^ 2 := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, min_eq_left (cons_le_sum_pairs.trans h_minimal_norm), sub_zero]
    nlinarith [mul_nonneg cons_le_sum_pairs (by linarith : (0 : ℝ) ≤ v - 2 * u)]
  · rw [max_eq_left hu]
    rcases le_total u L with m_log_q_le_k | m_log_q_le_k
    · rw [min_eq_left m_log_q_le_k, sub_self]
      nlinarith [sq_nonneg (u - v)]
    · rw [min_eq_right m_log_q_le_k]
      nlinarith [mul_nonneg (sub_nonneg.2 h_minimal_norm) (by linarith : (0 : ℝ) ≤ 2 * u - v - L)]

theorem floor_clamp_approximation {y θ L : ℝ} {b : ℕ} (hb : 1 ≤ b) (hθ : 0 ≤ θ) (theta_shift_ne_zero : θ < b) :
    |min (max y 0) L - b * ⌊min (max (y + θ) 0) L / b⌋| ≤ b := by
  have h_exponent_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hvu : min (max (y + θ) 0) L ≤ min (max y 0) L + θ := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have huv : min (max y 0) L ≤ min (max (y + θ) 0) L :=
    min_le_min_right _ (max_le_max_right _ (by linarith))
  set v := min (max (y + θ) 0) L with boolean_component_weight
  have h1 := Int.floor_le (v / b)
  have h2 := Int.lt_floor_add_one (v / b)
  have e : (b : ℝ) * (v / b) = v := by field_simp
  have h_coeff_eq_5 : (b : ℝ) * ⌊v / b⌋ ≤ v := by
    have := mul_le_mul_of_nonneg_left h1 h_exponent_pos.le
    linarith
  have h2' : v - b < (b : ℝ) * ⌊v / b⌋ := by
    have := mul_lt_mul_of_pos_left h2 h_exponent_pos
    rw [mul_add, e, mul_one] at this
    linarith
  rw [abs_le]
  constructor <;> linarith

end affine_map_convexity_bounds

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}

theorem nonzero_det_implies_nonzero_map_clipped_linear_map_construction {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) : matrix_to_pair g ≠ 0 := by
  intro h
  simp only [matrix_to_pair, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h
  apply hg
  rw [Matrix.det_fin_two, h.1, h.2]
  ring

theorem scaling_linearity (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0) (q : ℕ) :
    (c.truncation_submodule g hg q).pushforward_measure = (q : ℝ≥0) • (c.support_pair p).pushforward_measure := by
  refine step_function_structure_entropy_decomposition_determinant.marginal_measure_uniqueness _ fun a => ?_
  have e : ((q : ℝ≥0) • (c.support_pair p).pushforward_measure).real (Set.Ici a) = (q : ℝ) * (c.support_pair p).pushforward_measure.real (Set.Ici a) := by
    simp [Measure.real, ENNReal.toReal_mul]
  rw [e, step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold]
  change (q : ℝ) * finite_strict_complete_distance.is_pow_of_succ ((c.step a).support_pair p) = finite_strict_complete_distance.is_pow_of_succ ((c.step a).truncation_submodule g q)
  rw [integral_element_structure.norm_of_eq_step_size _ hp, integral_element_structure.degree_of_group_action (hg := hg)]

theorem limit_is_lipschitz (hM : M.top_val = 1) (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b pair_relation_def : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * pair_relation_def) {θ : ℝ} (hθ : 0 ≤ θ) (theta_shift_ne_zero : θ < b)
    {z : M.F} (hz : is_step_function_matrix_step_filtration_foundations z pair_relation_def) (a' : M.F) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (add_zero_to_composed_map c g hg hκ b pair_relation_def θ q) ≤
        √(q : ℝ) * (2 * (dist z a' + √(norm_from_origin a' ^ 2 + c.cofinite_limit_distance c / κ ^ 2 - 2 * c.lipschitz_extension g a' / κ)) + b + ε q) := by
  set t : ℝ≥0 := ⟨κ⁻¹, (inv_pos.2 hκ).le⟩ with ht
  have pred_trace : (t : ℝ) = κ⁻¹ := rfl
  have h_exponent_pos : (0 : ℝ) < b := by exact_mod_cast hb
  set T : ℝ := norm_from_origin a' ^ 2 + c.cofinite_limit_distance c / κ ^ 2 - 2 * c.lipschitz_extension g a' / κ with hT
  set F : ℕ → ℝ := fun q => norm_from_origin a' ^ 2 + (t : ℝ) ^ 2 * c.cofinite_limit_distance c -
    2 * (t : ℝ) * ((inner_product_form (truncate_sequence_matrix_step_filtration_foundations a' q) (c.truncation_submodule g hg q) - inner_product_form (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (c.truncation_submodule g hg q)) / q) with hF
  have h_obtain_5 : Filter.Tendsto F Filter.atTop (nhds T) := by
    have e1 : T = (norm_from_origin a' ^ 2 + (t : ℝ) ^ 2 * c.cofinite_limit_distance c) - 2 * (t : ℝ) * c.lipschitz_extension g a' := by
      rw [hT, pred_trace]; ring
    rw [e1]
    refine (((step_function_structure_matrix_step_filtration_foundations.evaluation_tendsto hg c a').const_mul (2 * (t : ℝ))).const_sub _).congr (fun q => ?_)
    simp only [hF]
  have hp := nonzero_det_implies_nonzero_map_clipped_linear_map_construction hg
  set f : M.F := c.support_pair (matrix_to_pair g) with hf
  have bilinear_form_add_left_pointwise_product_bilinear_shift : dist (t • f) a' ≤ √T := by
    have h_cofinite_limit_eq : c.cofinite_limit_distance c = norm_from_origin f ^ 2 := step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square c hp
    have hcon : c.lipschitz_extension g a' ≤ inner_product_form a' f := step_function_structure_matrix_step_filtration_foundations.sup_norm_upper_bound hg c a'
    have e1 : inner_product_form a' (t • f) = (norm_from_origin a' ^ 2 + norm_from_origin (t • f) ^ 2 - dist a' (t • f) ^ 2) / 2 := rfl
    rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.norm_smul_nnreal, pred_trace] at e1
    have hk : 0 ≤ κ⁻¹ := (inv_pos.2 hκ).le
    have h3 : κ⁻¹ * c.lipschitz_extension g a' ≤ κ⁻¹ * inner_product_form a' f := mul_le_mul_of_nonneg_left hcon hk
    have e2 : c.cofinite_limit_distance c / κ ^ 2 = (κ⁻¹ * norm_from_origin f) ^ 2 := by rw [h_cofinite_limit_eq]; field_simp
    have eval_rename_sum_inr_eq_aeval_map : 2 * c.lipschitz_extension g a' / κ = 2 * (κ⁻¹ * c.lipschitz_extension g a') := by field_simp
    have hsq : dist (t • f) a' ^ 2 ≤ T := by
      rw [dist_comm, hT, e2, eval_rename_sum_inr_eq_aeval_map]
      nlinarith
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (t • f) a')]
    exact Real.sqrt_le_sqrt hsq
  have hzf : dist (t • f) z ≤ dist z a' + √T := by
    have := dist_triangle (t • f) a' z
    rw [dist_comm a' z] at this
    linarith
  have hzr : ∀ᵐ p ∂(step_function_structure_entropy_decomposition_determinant.joint_step_measure f z), p.2 ∈ Set.Icc (-(pair_relation_def : ℝ)) pair_relation_def := by
    have h1 : z.step (-(pair_relation_def : ℝ)) = ⊤ := hz.2.1
    have h2 : ∀ a > (pair_relation_def : ℝ), z.step a = ⊥ := by
      intro a ha
      rw [hz.1 a]
      have hc : (pair_relation_def : ℤ) + 1 ≤ ⌈a⌉ := by
        rw [Int.add_one_le_iff, Int.lt_ceil]
        exact_mod_cast ha
      have hc' : (pair_relation_def : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast hc
      have := z.anti hc'
      rw [hz.2.2] at this
      exact le_bot_iff.1 this
    have := step_function_structure_entropy_decomposition_determinant.support_bounded_ae_in_interval h1 h2
    rw [← step_function_structure_entropy_decomposition_determinant.product_measure_snd_eq_second f z] at this
    exact ae_of_ae_map measurable_snd.aemeasurable this
  have last_witness := affine_map_convexity_bounds.affine_map_convexity t (pair_relation_def : ℝ)
  have h_span_ideal := affine_map_convexity_bounds.clamped_affine_measurable t (pair_relation_def : ℝ) (2 * (pair_relation_def : ℝ)) (by positivity)
  have det_nonzero : dist (t • f) z ^ 2 = ∫ p, ((t : ℝ) * p.1 - p.2) ^ 2 ∂(step_function_structure_entropy_decomposition_determinant.joint_step_measure f z) := by
    have e := step_function_structure_entropy_decomposition_determinant.sq_eq_integral_diff_sq (step_function_structure_entropy_decomposition_determinant.scaling t f) (step_function_structure_entropy_decomposition_determinant.scaling 1 z)
    rw [step_function_structure_entropy_decomposition_determinant.scaled_product_measure, integral_map (by fun_prop) (by fun_prop)] at e
    rw [step_function_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    conv_lhs => rw [← step_function_structure_entropy_decomposition_determinant.scale_one z]
    simp only [NNReal.coe_one, one_mul] at e
    exact e
  have hint : Integrable (fun p : ℝ × ℝ => ((t : ℝ) * p.1 - p.2) ^ 2) (step_function_structure_entropy_decomposition_determinant.joint_step_measure f z) := by
    have h := (((step_function_structure_entropy_decomposition_determinant.fst_memLp_two_product_measure f z).integrable_sq.const_mul ((t : ℝ) ^ 2)).sub
      ((step_function_structure_entropy_decomposition_determinant.product_coords_integrable f z).const_mul (2 * (t : ℝ)))).add (step_function_structure_entropy_decomposition_determinant.snd_memLp_two_product_measure f z).integrable_sq
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have key : ∀ q : ℕ, dist (step_function_structure_entropy_decomposition_determinant.comp _ last_witness (c.truncation_submodule g hg q)) (step_function_structure_entropy_decomposition_determinant.comp _ h_span_ideal (c.truncation_submodule g hg q)) ≤
      √(q : ℝ) * dist (t • f) z := by
    intro q
    have hd := step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.dist_squared_as_integral_inner_product_integral_identities _ _ last_witness h_span_ideal (c.truncation_submodule g hg q)
    rw [scaling_linearity c hg hp q, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_natCast] at hd
    have hI : ∫ a, ((t : ℝ) * a + pair_relation_def - min (max ((t : ℝ) * a + pair_relation_def) 0) (2 * (pair_relation_def : ℝ))) ^ 2 ∂f.pushforward_measure ≤
        dist (t • f) z ^ 2 := by
      rw [det_nonzero, ← step_function_structure_entropy_decomposition_determinant.joint_measure_fst_marginal_eq f z, integral_map measurable_fst.aemeasurable (by fun_prop)]
      refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) hint (hzr.mono fun p hp2 => ?_)
      have h := affine_map_convexity_bounds.clamp_squared_distance_bound (u := (t : ℝ) * p.1 + pair_relation_def) (v := p.2 + pair_relation_def) (L := 2 * (pair_relation_def : ℝ))
        (by linarith [hp2.1]) (by linarith [hp2.2])
      refine le_of_le_of_eq h ?_
      ring
    have hsq : dist (step_function_structure_entropy_decomposition_determinant.comp _ last_witness (c.truncation_submodule g hg q)) (step_function_structure_entropy_decomposition_determinant.comp _ h_span_ideal (c.truncation_submodule g hg q)) ^ 2 ≤
        (√(q : ℝ) * dist (t • f) z) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), hd]
      exact mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg q)
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (by positivity : 0 ≤ √(q : ℝ) * dist (t • f) z)]
    exact Real.sqrt_le_sqrt hsq
  have h_approx_bound_23 : ∀ q : ℕ, dist (step_function_structure_entropy_decomposition_determinant.comp _ h_span_ideal (c.truncation_submodule g hg q)) (compose_with_clipped_linear c g hg hκ b pair_relation_def θ q) ≤ b * √(q : ℝ) := by
    intro q
    unfold compose_with_clipped_linear
    have hd := step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.dist_squared_as_integral_inner_product_integral_identities _ _ h_span_ideal (clipped_linear_map_is_valid hκ b pair_relation_def θ) (c.truncation_submodule g hg q)
    have graded_eigenvector_fixed := step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.l2_norm_bound_by_sup (μ := (c.truncation_submodule g hg q).pushforward_measure)
      (f := fun a => min (max ((t : ℝ) * a + pair_relation_def) 0) (2 * (pair_relation_def : ℝ)) - clipped_linear_map κ b pair_relation_def θ a) h_exponent_pos.le hd
      (ae_of_all _ fun a => ?_)
    · rw [step_function_structure_entropy_decomposition_determinant.marginal_total_mass, finite_strict_complete_distance.entropy_sub_fintype_card, Fintype.card_fin, hM, mul_one] at graded_eigenvector_fixed
      exact graded_eigenvector_fixed
    · have idempotent_commutes_with_a : (t : ℝ) * a + pair_relation_def = a / κ + pair_relation_def := by rw [pred_trace]; ring
      simp only [clipped_linear_map]
      rw [idempotent_commutes_with_a]
      exact affine_map_convexity_bounds.floor_clamp_approximation hb hθ theta_shift_ne_zero
  refine ⟨fun q => √(F q) - √T, ?_, fun q hq => ?_⟩
  · have h2 := ((Real.continuous_sqrt.tendsto T).comp h_obtain_5).sub_const (√T)
    rw [sub_self] at h2
    exact h2
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : norm_from_origin a' = dist a' 0 := rfl
  have d1 : dist (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (truncate_sequence_matrix_step_filtration_foundations (a'.translate_step pair_relation_def) q) = √(q : ℝ) * dist z a' := by
    rw [step_distance_scaling, step_function_structure_entropy_decomposition_determinant.dist_preserved_under_step_map]
  have d2 : dist (truncate_sequence_matrix_step_filtration_foundations (a'.translate_step pair_relation_def) q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ (t • c.truncation_submodule g hg q).translate_step (pair_relation_def : ℝ)) ≤
      √(q : ℝ) * √(F q) := by
    rw [entropy_decomposition_determinant.matrix_step_filtration_foundations.commutes_with_polynomial_basis_filtration_scaling, normed_smul_metric_space.op_commutativity (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q), step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, step_function_structure_entropy_decomposition_determinant.dist_preserved_under_step_map,
      normed_smul_metric_space.op_commutativity]
    have hsq := affine_map_convexity_bounds.midpoint_squared_distance_bound (truncate_sequence_matrix_step_filtration_foundations a' q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (t • c.truncation_submodule g hg q)
    rw [trunc_distance_scaling a' 0 q, normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.inner_smul_right_normed_cone_structure, mul_pow,
      step_function_structure_matrix_step_filtration_foundations.norm_sq_up_equals_j_times hg c q] at hsq
    have lie_basis_def : (q : ℝ) * F q = q * dist a' 0 ^ 2 + (t : ℝ) ^ 2 * (q * c.cofinite_limit_distance c) -
        2 * ((t : ℝ) * inner_product_form (truncate_sequence_matrix_step_filtration_foundations a' q) (c.truncation_submodule g hg q) - t * inner_product_form (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (c.truncation_submodule g hg q)) := by
      simp only [hF, hn]
      field_simp
    rw [← Real.sqrt_mul zero_character_bounded_denominator.le, ← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (by rw [lie_basis_def]; exact hsq)
  have d3 : dist (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ (t • c.truncation_submodule g hg q).translate_step (pair_relation_def : ℝ))
      (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ step_function_structure_entropy_decomposition_determinant.comp _ h_span_ideal (c.truncation_submodule g hg q)) ≤ √(q : ℝ) * dist (t • f) z := by
    calc _ ≤ dist (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) +
          dist ((t • c.truncation_submodule g hg q).translate_step (pair_relation_def : ℝ)) (step_function_structure_entropy_decomposition_determinant.comp _ h_span_ideal (c.truncation_submodule g hg q)) := normed_smul_metric_space.op_lipschitz _ _ _ _
      _ ≤ √(q : ℝ) * dist (t • f) z := by
        rw [dist_self, zero_add, ← affine_map_convexity_bounds.comp_affine_eq_smul_add]
        exact key q
  have linear_combination_bounded_by_exponential : dist (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ step_function_structure_entropy_decomposition_determinant.comp _ h_span_ideal (c.truncation_submodule g hg q)) (add_zero_to_composed_map c g hg hκ b pair_relation_def θ q) ≤
      b * √(q : ℝ) := by
    unfold add_zero_to_composed_map
    calc _ ≤ dist (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) +
          dist (step_function_structure_entropy_decomposition_determinant.comp _ h_span_ideal (c.truncation_submodule g hg q)) (compose_with_clipped_linear c g hg hκ b pair_relation_def θ q) := normed_smul_metric_space.op_lipschitz _ _ _ _
      _ ≤ b * √(q : ℝ) := by
        rw [dist_self, zero_add]
        exact h_approx_bound_23 q
  have t1 := dist_triangle4 (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (truncate_sequence_matrix_step_filtration_foundations (a'.translate_step pair_relation_def) q)
    (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ (t • c.truncation_submodule g hg q).translate_step (pair_relation_def : ℝ))
    (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ step_function_structure_entropy_decomposition_determinant.comp _ h_span_ideal (c.truncation_submodule g hg q))
  have t2 := dist_triangle (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ step_function_structure_entropy_decomposition_determinant.comp _ h_span_ideal (c.truncation_submodule g hg q))
    (add_zero_to_composed_map c g hg hκ b pair_relation_def θ q)
  have hs0 : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have h5 : √(q : ℝ) * dist (t • f) z ≤ √(q : ℝ) * (dist z a' + √T) := mul_le_mul_of_nonneg_left hzf hs0
  have e : √(q : ℝ) * (2 * (dist z a' + √T) + b + (√(F q) - √T)) =
      √(q : ℝ) * dist z a' + √(q : ℝ) * √(F q) + √(q : ℝ) * (dist z a' + √T) + b * √(q : ℝ) := by ring
  show _ ≤ √(q : ℝ) * (2 * (dist z a' + √T) + b + (√(F q) - √T))
  rw [e]
  linarith

end spectral_character_approximation.arithmetic_geometry_heights.clipped_linear_map_construction
