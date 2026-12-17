module

public import Proofs.evaluation_projection_bounds
public import Proofs.empty_module_28
public import Proofs.telescoping_integral_bounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
namespace height_function_weighted_sum_integrability
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

theorem complement_det_nonzero (v : OnePoint K) : (one_point_to_matrix_matrix_step_filtration_foundations v).det ≠ 0 := by
  rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]
  exact one_ne_zero

theorem one_point_matrix_cross_neq {v w : OnePoint K} (h : v ≠ w) :
    one_point_to_matrix_matrix_step_filtration_foundations v 0 0 * one_point_to_matrix_matrix_step_filtration_foundations w 0 1 ≠ one_point_to_matrix_matrix_step_filtration_foundations v 0 1 * one_point_to_matrix_matrix_step_filtration_foundations w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec
  · exact absurd rfl h
  · simp [one_point_to_matrix_matrix_step_filtration_foundations]
  · simp [one_point_to_matrix_matrix_step_filtration_foundations]
  · simpa [one_point_to_matrix_matrix_step_filtration_foundations] using fun e => h (congrArg _ e.symm)

structure finset_enumerated_by (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem finset_equiv_fin_enumeration (N : Finset (OnePoint K)) : finset_enumerated_by N fun i : Fin N.card => (N.equivFin.symm i).1 where
  inj := Subtype.val_injective.comp N.equivFin.symm.injective
  mem v := ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

omit [Field K] in
theorem finset_enumerated_by.supported_on_finset_sum_eq {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : finset_enumerated_by N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) :=
  (Finset.sum_bij (fun i _ => nd i) (fun i _ => (h.mem _).2 ⟨i, rfl⟩) (fun _ _ _ _ e => h.inj e)
    (fun v ratio_le_sum_cross => by simpa using (h.mem v).1 ratio_le_sum_cross) fun _ _ => rfl).symm

def mk_configured_data {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, is_step_function_matrix_step_filtration_foundations (z v) (R v)) : matrix_step_function_data_structure M k where
  g v := one_point_to_matrix_matrix_step_filtration_foundations (nd v)
  det _ := complement_det_nonzero _
  reduced_matrix_construction _ _ h := one_point_matrix_cross_neq (inj.ne h)
  z := z
  R := R
  int := int

def basis_defect_sum (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : integral_element_structure M) : ℝ :=
  ∑ v, 𝔟.congruence_bound (one_point_to_matrix_matrix_step_filtration_foundations (nd v)) (z v) - 𝔟.bound_sum_involving_T6

theorem height_function_consistent {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, is_step_function_matrix_step_filtration_foundations (z v) (R v)) (𝔟 : integral_element_structure M) : (mk_configured_data inj z R int).basis_defect_sum 𝔟 = basis_defect_sum nd z 𝔟 := by
  simp only [basis_defect_sum, 𝔟.ergodic_avg_eq_finite_c (complement_det_nonzero _) (int _)]
  rfl

def shifted_step (θ : ℝ) (z : M.F) : M.F := (z.is_unit_translation θ).is_unit_modulation 1 0 one_pos

theorem shifted_step_eval (θ : ℝ) (z : M.F) (a : ℝ) : (shifted_step θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [shifted_step]

theorem shifted_step_integrality_bound {z : M.F} {R : ℝ} (h : z.bounded_support_step R) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    is_step_function_matrix_step_filtration_foundations (shifted_step θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by simp only [shifted_step_eval, Int.ceil_intCast], ?_, ?_⟩ <;> rw [shifted_step_eval]
  · refine h.low _ ?_
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.ceil_intCast]
    push_cast
    linarith [Nat.le_ceil R, hθ.1]
  · refine h.high _ ?_
    have := Int.le_ceil (((⌈R⌉₊ + 1 : ℕ) : ℝ) + 1)
    push_cast at this ⊢
    linarith [Nat.le_ceil R, hθ.2]

theorem local_height_integrable (𝔟 : integral_element_structure M) (v : OnePoint K) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.congruence_bound (one_point_to_matrix_matrix_step_filtration_foundations v) (shifted_step θ z)) volume 0 1 := by
  refine Monotone.intervalIntegrable fun θ θ' h => 𝔟.ergodic_avg_monotone (complement_det_nonzero v) fun a => ?_
  rw [shifted_step_eval, shifted_step_eval]
  exact z.anti (sub_le_sub_left h _)

theorem sum_local_heights_integrable (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : integral_element_structure M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.congruence_bound (one_point_to_matrix_matrix_step_filtration_foundations (nd v)) (shifted_step θ (z v))) volume 0 1 := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ
    fun v _ => local_height_integrable 𝔟 (nd v) (z v)

theorem height_shifted_integrable (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : integral_element_structure M) :
    IntervalIntegrable (fun θ => basis_defect_sum nd (fun v => shifted_step θ (z v)) 𝔟) volume 0 1 :=
  (sum_local_heights_integrable nd z 𝔟).sub intervalIntegrable_const

theorem height_as_integral_of_shifted (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : integral_element_structure M) :
    basis_defect_sum nd z 𝔟 = ∫ θ in (0 : ℝ)..1, basis_defect_sum nd (fun v => shifted_step θ (z v)) 𝔟 := by
  simp only [basis_defect_sum]
  rw [intervalIntegral.integral_sub (sum_local_heights_integrable nd z 𝔟) intervalIntegrable_const,
    intervalIntegral.integral_finsetSum fun v _ => local_height_integrable 𝔟 (nd v) (z v)]
  simp only [𝔟.ergodic_avg_integral_rep (complement_det_nonzero _) (z _), shifted_step, intervalIntegral.integral_const, sub_zero, one_smul]

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 approx_extension_2 : integral_element_structure M}

theorem submodular_inequality_two_elements (inj : Function.Injective nd) (hz : ∀ v, (z v).bounded_support_step R) (h : 𝔟.bdd_above_condition) (h' : approx_extension_2.bdd_above_condition) :
    basis_defect_sum nd z 𝔟 + basis_defect_sum nd z approx_extension_2 ≤ basis_defect_sum nd z (𝔟.merge_two_families approx_extension_2) + basis_defect_sum nd z (𝔟.combine_x approx_extension_2) := by
  simp only [height_as_integral_of_shifted nd z,
    ← intervalIntegral.integral_add (height_shifted_integrable nd z _) (height_shifted_integrable nd z _)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((height_shifted_integrable nd z _).add (height_shifted_integrable nd z _))
    ((height_shifted_integrable nd z _).add (height_shifted_integrable nd z _)) fun θ hθ => ?_
  simpa only [height_function_consistent] using
    (mk_configured_data inj _ _ fun v => shifted_step_integrality_bound (hz v) hθ).submodular_inequality_two_elements h h'

theorem norm_monotone_under_map {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M M') (inj : Function.Injective nd) (hz : ∀ v, (z v).bounded_support_step R)
    (hz' : ∀ v, (d.to_module_map (z v)).bounded_support_step R) (h : 𝔟.bdd_above_condition) :
    basis_defect_sum nd z 𝔟 ≤ basis_defect_sum nd (fun v => d.to_module_map (z v)) (𝔟.map_gen_x d) := by
  rw [height_as_integral_of_shifted, height_as_integral_of_shifted nd fun v => d.to_module_map (z v)]
  refine intervalIntegral.integral_mono_on zero_le_one (height_shifted_integrable nd z _)
    (height_shifted_integrable nd _ _) fun θ hθ => ?_
  simpa only [height_function_consistent] using (mk_configured_data inj _ _ fun v => shifted_step_integrality_bound (hz v) hθ).norm_monotone_under_map d
    (mk_configured_data inj _ _ fun v => shifted_step_integrality_bound (hz' v) hθ) rfl rfl (fun _ => rfl) h

variable (Λ : chain_threshold_structure K)

omit [Infinite K] in
theorem lambda_Q_zero_eq_one : Λ.Q 0 = 1 := by simp [chain_threshold_structure.Q]
omit [Infinite K] in
theorem Q_succ_recurrence (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [chain_threshold_structure.Q, pow_succ']
omit [Infinite K] in
theorem lambda_map_injective (f : ℕ) : Function.Injective (Λ.exists_root_extending_independent_tuple f) := Function.LeftInverse.injective (Λ.up_down_id_one_point f)

def weighted_sum_def_height_function_weighted_sum_integrability (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : integral_element_structure M) : ℝ :=
  ∑ v ∈ N, 𝔟.normalized_birkhoff_sum Λ f v (z v) - 𝔟.bound_sum_involving_T6 / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
theorem finset_enumerated_by.weighted_sum_eq_scaled (hN : finset_enumerated_by N nd) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : integral_element_structure M) :
    weighted_sum_def_height_function_weighted_sum_integrability Λ N z f 𝔟 = basis_defect_sum (Λ.exists_root_extending_independent_tuple f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  rw [weighted_sum_def_height_function_weighted_sum_integrability, basis_defect_sum, hN.supported_on_finset_sum_eq, sub_div, Finset.sum_div]
  rfl

theorem weighted_sum_submodular (hz : ∀ v, (z v).bounded_support_step R) (f : ℕ) (h : 𝔟.bdd_above_condition) (h' : approx_extension_2.bdd_above_condition) :
    weighted_sum_def_height_function_weighted_sum_integrability Λ N z f 𝔟 + weighted_sum_def_height_function_weighted_sum_integrability Λ N z f approx_extension_2 ≤ weighted_sum_def_height_function_weighted_sum_integrability Λ N z f (𝔟.merge_two_families approx_extension_2) + weighted_sum_def_height_function_weighted_sum_integrability Λ N z f (𝔟.combine_x approx_extension_2) := by
  simp only [(finset_equiv_fin_enumeration N).weighted_sum_eq_scaled, ← add_div]
  exact div_le_div_of_nonneg_right (submodular_inequality_two_elements ((lambda_map_injective Λ f).comp (finset_equiv_fin_enumeration N).inj)
    (fun _ => (hz _).smul _) h h') (Λ.Q f).coe_nonneg

omit [Infinite K] in
theorem embedding_preserves_R {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M M') {y : M.F} (h : y.bounded_support_step R) : (d.to_module_map y).bounded_support_step R where
  low a ha := (congrArg (d.subring_of_pairs Unit) (h.low a ha)).trans (d.map_top_is_top Unit)
  high a ha := (congrArg (d.subring_of_pairs Unit) (h.high a ha)).trans (step_function_structure_entropy_decomposition_determinant.map_bot_is_bot_orthogonal_pair_lattice_steps _ (d.length_preserved_by_graded Unit))

theorem weighted_sum_monotone_under_embedding {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M M') (hz : ∀ v, (z v).bounded_support_step R) (f : ℕ) (h : 𝔟.bdd_above_condition) :
    weighted_sum_def_height_function_weighted_sum_integrability Λ N z f 𝔟 ≤ weighted_sum_def_height_function_weighted_sum_integrability Λ N (fun v => d.to_module_map (z v)) f (𝔟.map_gen_x d) := by
  simp only [(finset_equiv_fin_enumeration N).weighted_sum_eq_scaled, finite_strict_complete_distance.submodule_morphism.to_module_map, ← step_function_structure_entropy_decomposition_determinant.projection_smul]
  exact div_le_div_of_nonneg_right (norm_monotone_under_map d ((lambda_map_injective Λ f).comp (finset_equiv_fin_enumeration N).inj)
    (fun _ => (hz _).smul _) (fun _ => embedding_preserves_R d ((hz _).smul _)) h) (Λ.Q f).coe_nonneg

end height_function_weighted_sum_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
