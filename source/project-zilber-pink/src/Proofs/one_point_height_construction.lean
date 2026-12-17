module
public import Proofs.martingale_eval_projection
public import Proofs.empty_module_17
public import Proofs.riemann_sum_norm_bounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
namespace height_function_weighted_sum_integrability
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

theorem one_point_det_ne_zero (v : OnePoint K) : (one_point_matrix_matrix_step_filtration_foundations v).det ≠ 0 := by
  induction v using OnePoint.rec <;> simp [one_point_matrix_matrix_step_filtration_foundations, Matrix.det_fin_two]

theorem cross_product_nonzero_onepoint {v w : OnePoint K} (h : v ≠ w) :
    one_point_matrix_matrix_step_filtration_foundations v 0 0 * one_point_matrix_matrix_step_filtration_foundations w 0 1 ≠ one_point_matrix_matrix_step_filtration_foundations v 0 1 * one_point_matrix_matrix_step_filtration_foundations w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec <;> simp_all [one_point_matrix_matrix_step_filtration_foundations, eq_comm]

structure finset_enumerated_by (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem finset_enumeration_exists (N : Finset (OnePoint K)) : finset_enumerated_by N fun i : Fin N.card => (N.equivFin.symm i).1 :=
  ⟨fun _ _ e => N.equivFin.symm.injective (Subtype.ext e),
    fun v => ⟨fun boolean_component_weight => ⟨N.equivFin ⟨v, boolean_component_weight⟩, by simp⟩, fun ⟨i, e⟩ => e ▸ (N.equivFin.symm i).2⟩⟩

omit [Field K] in
theorem finset_enumerated_by.sum_over_enumeration {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : finset_enumerated_by N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map ⟨nd, h.inj⟩ by ext; simp [h.mem], Finset.sum_map]
  rfl

def construct_diagram_data {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, is_step_function_matrix_step_filtration_foundations (z v) (R v)) : matrix_step_function_data_structure M k where
  g v := one_point_matrix_matrix_step_filtration_foundations (nd v)
  det _ := one_point_det_ne_zero _
  reduced_matrix_construction _ _ h := cross_product_nonzero_onepoint (inj.ne h)
  z := z
  R := R
  int := int

def basis_defect_sum (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : integral_element_structure M) : ℝ :=
  ∑ v, 𝔟.derivation_image (one_point_matrix_matrix_step_filtration_foundations (nd v)) (z v) - 𝔟.digit_weighted_with_piecewise_gamma

theorem basis_evaluation_independent_of_embedding {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, is_step_function_matrix_step_filtration_foundations (z v) (R v)) (𝔟 : integral_element_structure M) : (construct_diagram_data inj z R int).basis_defect_sum 𝔟 = basis_defect_sum nd z 𝔟 :=
  congrArg (· - 𝔟.digit_weighted_with_piecewise_gamma) <| Finset.sum_congr rfl fun v _ =>
    (integral_element_structure.c_trunc_eq_c_finite (one_point_det_ne_zero (nd v)) 𝔟 (int v)).symm

def shifted_step (θ : ℝ) (z : M.F) : M.F := (z.translate_step θ).quantize_step 1 0 one_pos

theorem shifted_step_eval (θ : ℝ) (z : M.F) (a : ℝ) : (shifted_step θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [shifted_step]

theorem scaled_element_height_bound {z : M.F} {R : ℝ} (h : z.bounded_support_step R) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    is_step_function_matrix_step_filtration_foundations (shifted_step θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by rw [shifted_step_eval, shifted_step_eval, Int.ceil_intCast], ?_, ?_⟩ <;> rw [shifted_step_eval]
  · apply h.low
    simp
    linarith [hθ.1, Nat.le_ceil R, Int.ceil_lt_add_one (-1 + -(⌈R⌉₊ : ℝ))]
  · apply h.high
    simp
    linarith [hθ.2, Nat.le_ceil R]

private theorem basis_function_monotone_in_theta (𝔟 : integral_element_structure M) (v : OnePoint K) (z : M.F) :
    Monotone fun θ => 𝔟.derivation_image (one_point_matrix_matrix_step_filtration_foundations v) (shifted_step θ z) := fun θ θ' hθ =>
  integral_element_structure.beta_monotone_in_step (one_point_det_ne_zero v) 𝔟 fun a => by
    simpa only [shifted_step_eval] using z.anti (by linarith)

private theorem monotone_sum_bilinear_form (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : integral_element_structure M) :
    Monotone fun θ => ∑ v, 𝔟.derivation_image (one_point_matrix_matrix_step_filtration_foundations (nd v)) (shifted_step θ (z v)) := fun _ _ hθ =>
  Finset.sum_le_sum fun v _ => basis_function_monotone_in_theta 𝔟 (nd v) (z v) hθ

theorem interval_integrable_single_term (𝔟 : integral_element_structure M) (v : OnePoint K) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.derivation_image (one_point_matrix_matrix_step_filtration_foundations v) (shifted_step θ z)) volume 0 1 :=
  (basis_function_monotone_in_theta 𝔟 v z).intervalIntegrable

theorem interval_integrable_sum_terms (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : integral_element_structure M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.derivation_image (one_point_matrix_matrix_step_filtration_foundations (nd v)) (shifted_step θ (z v))) volume 0 1 :=
  (monotone_sum_bilinear_form nd z 𝔟).intervalIntegrable

theorem interval_integrable_height_function_weighted_sum_integrability (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : integral_element_structure M) :
    IntervalIntegrable (fun θ => basis_defect_sum nd (fun v => shifted_step θ (z v)) 𝔟) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ hθ => sub_le_sub_right (monotone_sum_bilinear_form nd z 𝔟 hθ) _

theorem integral_representation_height_function_weighted_sum_integrability (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : integral_element_structure M) :
    basis_defect_sum nd z 𝔟 = ∫ θ in (0 : ℝ)..1, basis_defect_sum nd (fun v => shifted_step θ (z v)) 𝔟 := by
  simp [basis_defect_sum, intervalIntegral.integral_sub (interval_integrable_sum_terms nd z 𝔟),
    intervalIntegral.integral_finsetSum fun v _ => interval_integrable_single_term 𝔟 (nd v) (z v)]
  exact Finset.sum_congr rfl fun v _ => integral_element_structure.ergodic_avg_integral_rep (one_point_det_ne_zero _) 𝔟 (z v)

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 approx_extension : integral_element_structure M}

theorem limit_subadditivity (inj : Function.Injective nd) (hz : ∀ v, (z v).bounded_support_step R) (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) :
    basis_defect_sum nd z 𝔟 + basis_defect_sum nd z approx_extension ≤ basis_defect_sum nd z (𝔟.min_add_x approx_extension) + basis_defect_sum nd z (𝔟.good_map_inter approx_extension) := by
  have I := interval_integrable_height_function_weighted_sum_integrability nd z
  simp only [integral_representation_height_function_weighted_sum_integrability nd z, ← intervalIntegral.integral_add (I _) (I _)]
  refine intervalIntegral.integral_mono_on zero_le_one ((I _).add (I _)) ((I _).add (I _)) fun θ hθ => ?_
  simpa only [basis_evaluation_independent_of_embedding] using (construct_diagram_data inj _ _ fun v => scaled_element_height_bound (hz v) hθ).limit_subadditivity h h'

theorem limit_monotone_under_map {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') (inj : Function.Injective nd) (hz : ∀ v, (z v).bounded_support_step R)
    (hz' : ∀ v, (d.to_module_map (z v)).bounded_support_step R) (h : 𝔟.bdd_above_condition) :
    basis_defect_sum nd z 𝔟 ≤ basis_defect_sum nd (fun v => d.to_module_map (z v)) (𝔟.map_gen_x d) := by
  rw [integral_representation_height_function_weighted_sum_integrability, integral_representation_height_function_weighted_sum_integrability]
  refine intervalIntegral.integral_mono_on zero_le_one (interval_integrable_height_function_weighted_sum_integrability _ _ _)
    (interval_integrable_height_function_weighted_sum_integrability _ _ _) fun θ hθ => ?_
  simpa only [basis_evaluation_independent_of_embedding] using (construct_diagram_data inj _ _ fun v => scaled_element_height_bound (hz v) hθ).limit_monotone_under_map d
    (construct_diagram_data inj _ _ fun v => scaled_element_height_bound (hz' v) hθ) rfl rfl (fun _ => rfl) h

variable (Λ : chain_threshold_structure K)

omit [Infinite K] in
theorem lambda_Q_zero_eq_one : Λ.Q 0 = 1 := by simp [chain_threshold_structure.Q]
omit [Infinite K] in
theorem q_succ_eq_q_mul_qf (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [chain_threshold_structure.Q, pow_succ, mul_comm]
omit [Infinite K] in
theorem lambda_injective (f : ℕ) : Function.Injective (Λ.factorization_exponent_stability_result f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

def normalized_degree (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : integral_element_structure M) : ℝ :=
  ∑ v ∈ N, 𝔟.normalized_birkhoff_sum Λ f v (z v) - 𝔟.digit_weighted_with_piecewise_gamma / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
theorem finset_enumerated_by.scaling_formula (hN : finset_enumerated_by N nd) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : integral_element_structure M) :
    normalized_degree Λ N z f 𝔟 = basis_defect_sum (Λ.factorization_exponent_stability_result f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  simp only [normalized_degree, basis_defect_sum, integral_element_structure.normalized_birkhoff_sum, sub_div, Finset.sum_div, hN.sum_over_enumeration]
  rfl

theorem submodular_inequality_height_function_weighted_sum_integrability_3 (hz : ∀ v, (z v).bounded_support_step R) (f : ℕ) (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) :
    normalized_degree Λ N z f 𝔟 + normalized_degree Λ N z f approx_extension ≤ normalized_degree Λ N z f (𝔟.min_add_x approx_extension) + normalized_degree Λ N z f (𝔟.good_map_inter approx_extension) := by
  have hE := finset_enumeration_exists N
  simp only [hE.scaling_formula Λ z f, ← add_div]
  gcongr ?_ / _
  exact limit_subadditivity ((lambda_injective Λ f).comp hE.inj) (fun _ => (hz _).smul (Λ.Q f)) h h'

omit [Infinite K] in
theorem positivity_preserved_under_morphism {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') {y : M.F} (h : y.bounded_support_step R) : (d.to_module_map y).bounded_support_step R :=
  ⟨fun a ha => (congrArg (d.to_onnf_abbrev Unit) (h.low a ha)).trans (d.quotient_top_decomposition Unit),
    fun a ha => (congrArg (d.to_onnf_abbrev Unit) (h.high a ha)).trans d.determinant_bot_eq_bot⟩

theorem monotone_under_morphism_height_function_weighted_sum_integrability_3 {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') (hz : ∀ v, (z v).bounded_support_step R) (f : ℕ) (h : 𝔟.bdd_above_condition) :
    normalized_degree Λ N z f 𝔟 ≤ normalized_degree Λ N (fun v => d.to_module_map (z v)) f (𝔟.map_gen_x d) := by
  have hE := finset_enumeration_exists N
  rw [hE.scaling_formula Λ z f, hE.scaling_formula Λ _ f]
  gcongr
  simpa only [finite_strict_complete_distance.chain_transfer_class.equivariant_map_smul] using limit_monotone_under_map d ((lambda_injective Λ f).comp hE.inj)
    (fun _ => (hz _).smul (Λ.Q f)) (fun _ => positivity_preserved_under_morphism d ((hz _).smul (Λ.Q f))) h

end height_function_weighted_sum_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
