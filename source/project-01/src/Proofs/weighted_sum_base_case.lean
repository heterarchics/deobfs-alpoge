import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.compatible_shift_sequences

theorem base_case_weighted_sum {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (Z : σ → integer_valued_function) (p m : ℝ) (hm : 0 ≤ m) : multiplicative_homomorphism_structure S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.weighted_sum_is_homomorphism P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, normed_smul_metric_space.zero_smul'] at hζ
  have hr := adelic_structure.proj_smul_x P (0 : ℝ≥0) (0 : A.M.F)
  simp only [normed_smul_metric_space.zero_smul'] at hr
  simp [hζ, hr]

theorem opaque_main_result_prop_d : prop_d_sieve_bilinear_intersection_axioms := by
  intro trivial_opaque_structure_instance step_property_witness_weighted_valuation A d n K hN σ _ _
  have hL := step_property_witness_weighted_valuation K hN
  obtain ⟨-, -, -, -, -, -, -, -, -, zeta_measurable_proof, approximation_monotone_increasing_holds, -, -, h_extra_43, approximation_size_perturbation_holds, -, -, -, -, -, -, remaining_condition, -, -,
    term_pchrxu, opaque_instance, -⟩ := trivial_opaque_structure_instance.rep
  obtain ⟨-, -, -, -, -, -, -, -, h_lift_to_qd, -⟩ := trivial_opaque_structure_instance.lift_to_QD
  have hπ : 0 < K.π := hN.normalized_squared_norm.1
  have hμ : 0 ≤ K.μ := hN.mu_one_nonneg_parameter_bounds_inequalities
  have monotonicity_in_set_inclusion_holds : ∀ {Z : σ → integer_valued_function} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ},
      multiplicative_homomorphism_structure K.S Z a y e p m → e ≤ e' → p' ≤ p → m ≤ m' → multiplicative_homomorphism_structure K.S Z a y e' p' m' :=
    fun h he hp hm => approximation_monotone_increasing_holds K.S _ _ _ _ _ _ _ _ _ h he hp hm
  refine
    { mono := ?_, mv := ?_, off := ?_, box := ?_, smul := ?_, card_is_finite := ?_, zero := ?_, ext := ?_, scaled_level_bound_from_approximation := ?_ }
  · intro Z a y e e' i i' c c' h he hi hc
    exact ⟨hL.mono c c' y h.1 hc, monotonicity_in_set_inclusion_holds h.2 he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ)⟩
  · intro Z a y e i c g hloc h
    exact ⟨(hL.mv g y h.1.1).2.2.1 c h.1,
      h_extra_43 K.S Z (fun P E => K.S.ζ P E a) y e _ _ g h.2 (zeta_measurable_proof K.S a).1 hloc⟩
  · intro Z Z' a y e i c hoff h
    refine ⟨h.1, ?_⟩
    have h' := approximation_size_perturbation_holds K.S Z (fun P E => K.S.ζ P E a) y e _ _ Z' K.π h.2 hoff
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = (i : ℝ) * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro Z a b y y' e e' i c c' h h' hcc
    have hlo : K.S.main_arithmetic_geometry_results y := hL.low c y h.1 (le_trans (Nat.le_add_right c c') hcc)
    have h_log_ratio : K.S.main_arithmetic_geometry_results y' := hL.low c' y' h'.1 (le_trans (Nat.le_add_left c' c) hcc)
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, ?_⟩
    exact monotonicity_in_set_inclusion_holds (term_pchrxu K.S Z a b y y' e e' _ _ _ h.2 h'.2 hlo h_log_ratio) (by linarith [hN.measurable_matrix_transpose_bound_by_one]) le_rfl
      (by push_cast; linarith [hN.sieve_constant.2.1])
  · intro Z a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1) (Nat.mul_le_mul_right c (Nat.le_succ N)), ?_⟩
    have h' := opaque_instance K.S Z a y e _ _ (N : ℝ≥0) h.2
    rw [NNReal.coe_natCast] at h'
    have valuation_bound_submodule : (0 : ℝ) ≤ N * c * K.μ := mul_nonneg (by positivity) hμ
    exact monotonicity_in_set_inclusion_holds h' le_rfl le_rfl (by push_cast; linarith)
  · intro Z a y e i hs h
    refine ⟨hL.card_is_finite y h.1.1 hs, ?_⟩
    have h' := opaque_instance K.S Z a y e _ _ (K.k : ℝ≥0) h.2
    rwa [NNReal.coe_natCast] at h'
  · intro Z i
    exact ⟨hL.zero, base_case_weighted_sum K.S Z _ _ (by simp)⟩
  · intro τ _ _ f Z a b y e i c hf hab hoff h
    refine ⟨h.1, remaining_condition K.S ⟨f, hf⟩ Z a y e _ _ ?_ hoff⟩
    have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
    show multiplicative_homomorphism_structure K.S (Z ∘ f) (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
    rw [hb]
    exact h.2
  · intro Z a y e i c h
    have hs := h_lift_to_qd K.S Z Z (fun P E => K.S.ζ P E a) y e _ _ 0 (fun _ => AddMonoidHom.id _) h.2
      (zeta_measurable_proof K.S a).1 ⟨∅, by simp, fun P _ _ => ⟨fun x => ⟨x, rfl⟩, fun ω => rfl⟩⟩
    rwa [add_zero] at hs

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
