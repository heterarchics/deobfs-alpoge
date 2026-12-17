module
public import Proofs.ultrafilter_sum_approximation
public import Proofs.perturbed_embedding_order
public import Proofs.ultrapower_hom_lift

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
open normed_smul_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4 finite_strict_complete_distance

section Ultra
universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)] {N : Type u} [valued_complete_lattice N]
  (U : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 L N) {x y z : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)} (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x)
include hx

theorem ultrapower_respects_relation (hy : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y) (h : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (x i) (y i)) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (U.ultralimit x) (U.ultralimit y) :=
  (U.lim_add_x hx hy).2.symm.trans ((U.ultralimit_respects_ae_equality (.of_forall h)).trans (U.constant_seq_converges 0).2)

theorem ultrapower_respects_ternary (hy : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y) (hz : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 z) (o : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (x i) (y i))
    (h : ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (x i) (y i) (z i)) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (U.ultralimit x) (U.ultralimit y) (U.ultralimit z) :=
  ((ultrapower_respects_relation U hx hy o).bilinear_form_tau_equivalence _).2 <| tendsto_nhds_unique ((U.binary_op_continuous hz hx).add (U.binary_op_continuous hz hy))
    (tendsto_const_nhds.congr fun i => (((o i).bilinear_form_tau_equivalence _).1 (h i)).symm)

theorem ultrapower_measure_bound {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞)
    (h : ∀ᶠ i in (𝒰 : Filter I), ultraproduct_transfer_framework (x i).measure_m_equals_opaque_constant g m)
    (a : ℝ) : (U.ultralimit x).measure_m_equals_opaque_constant {a} ≤ m := by
  set c := a + g / 2 with hc
  have top : (U.ultralimit x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.ultralimit_step_eq hx a).le.trans (iInf₂_le _ (by simp only [Set.mem_Iio]; linarith))
  have bot : (U.cls fun i => (x i).step c) ≤ (U.ultralimit x).step c := (U.ultralimit_step_eq hx c).ge.trans'
    (le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (Set.mem_Iio.1 hb).le)
  have le : (U.ultralimit x).measure_m_equals_opaque_constant.real (Set.Ico a c) ≤ m.toReal := by
    rw [step_real_interval_eq _ (by linarith [hc])]
    refine (sub_le_sub (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 top) (valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 bot)).trans (le_of_tendsto
      ((U.tendsto_val_of_rep _).sub (U.tendsto_val_of_rep fun i => (x i).step c)) (h.mono fun i hi => ?_))
    rw [← step_real_interval_eq _ (by linarith [hc]), show c = a - g / 2 + g by rw [hc]; ring]
    exact ENNReal.toReal_mono hm (hi _)
  calc (U.ultralimit x).measure_m_equals_opaque_constant {a} ≤ (U.ultralimit x).measure_m_equals_opaque_constant (Set.Ico a c) := measure_mono (by simp [c, hg])
    _ ≤ m := by rw [← ofReal_measureReal, ← ENNReal.ofReal_toReal hm]; exact ENNReal.ofReal_le_ofReal le
end Ultra

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, partial_rref_form p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem type_family_measurable (s : OnePoint K) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun i => (S i).T s := by
  refine step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_of_approximable fun ε hε => ?_
  obtain ⟨A, hA⟩ := step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_of_constant_measure (𝒰 := 𝒰) (x := fun _ => L s) (.of_forall fun _ => rfl) ε hε
  choose y hy hd using fun i => (S i).tail s A
  refine ⟨y, .monotone_bounded_in_class (A + ρ) (.of_forall fun i => step_function_structure_entropy_decomposition_determinant.bounded_support_step.norm_bound_idempotent ((hy i).mono ?_)),
    hA.mono fun i e => (hd i).trans e⟩
  push_cast; linarith [hr i]

include S in
theorem limit_exists_in_imC (lift_to_QD : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), ultraproduct_transfer_framework (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.lift_sum_formula = 1) : ∃ (M' : finite_strict_complete_distance.{0} K) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4)
      (hφ : ∀ A : M.Sub Unit, theta_log_map (M := M') (φ.app Unit A) = theta_log_map A) (L' : OnePoint K → filtration_structure_filtration_weight_decomposition M'),
      separated_section_structure p L' ∧ vanishing_on_special_points p L' ∧ (∀ s, dist (L' s) (lift_filter_from_submodule φ hφ (L s)) ≤ ρ) ∧
      ∀ y, triple_collinearity L y → triple_collinearity L' (lift_filter_from_submodule φ hφ y) := by
  obtain ⟨N, ⟨U⟩⟩ := finite_strict_complete_distance.ultraproduct_existence 𝒰 (fun i => (S i).N) 1 fun i => (S i).mass.le
  have hφ : ∀ A : M.Sub Unit, theta_log_map (M := N) ((U.ultra_limit_torsion_homomorphism fun i => (S i).φ).app Unit A) = theta_log_map A := fun A => by
    rw [U.ultra_limit_torsion_hom_app, U.ultralimit_map_preserves_rank, ultrafilter_limit_congr_entropy_decomposition_determinant_3 (g := fun _ => theta_log_map A) (.of_forall fun i => (S i).log_cubed_invariant_2 A), ultrafilter_limit_constant]
  have is_unit_preserved_under_ring_map (y : filtration_structure_filtration_weight_decomposition M) : lift_filter_from_submodule _ hφ y = U.ultralimit fun i => lift_filter_from_submodule (S i).φ (S i).log_cubed_invariant_2 y :=
    (U.ultraproduct_submodule_lattice_hom Unit).ultrafilter_limit_map_single_source _ _ _ _ _ _ (fun _ => rfl) y
  have scaled_sequence_is_cauchy (y : filtration_structure_filtration_weight_decomposition M) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun i => lift_filter_from_submodule (S i).φ (S i).log_cubed_invariant_2 y :=
    .bounded_of_constant_measure (.of_forall fun i => isometry_preserves_norm_probabilistic_independence_bounds_3 _ _ y)
  have weight_inverse_exists s s' (ne : s ≠ s') :=
    ultrapower_respects_relation (U.ultraproduct_submodule_lattice_hom Unit) (type_family_measurable S hr _) (type_family_measurable S hr _) fun i => (S i).indicator_invfun_summable.weight_inverse_exists s s' ne
  have : ∀ s, IsProbabilityMeasure (L s).measure_m_equals_opaque_constant := fun s =>
    isProbabilityMeasure_iff_real.2 ((step_function_structure_entropy_decomposition_determinant.marginal_total_mass _).trans hM)
  refine ⟨N, _, hφ, fun s => U.ultralimit fun i => (S i).T s, ⟨weight_inverse_exists, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => ?_⟩
  · exact (product_map_commutes_with_ultrafilter_map p _ _ U (fun i => (S i).mass.le) (fun v i => (S i).T v) fun v _ => type_family_measurable S hr v).trans
      (congrArg U.ultralimit (funext fun i => (S i).indicator_invfun_summable.lift_to_non_T_sigma s))
  ·
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)) fun n => ?_)
    obtain ⟨g, hg, h⟩ := lift_to_QD n
    exact ultrapower_measure_bound (U.ultraproduct_submodule_lattice_hom Unit) (type_family_measurable S hr _) hg (ENNReal.pow_ne_top (by norm_num))
      (h.mono fun i e => by rw [(S i).law]; exact e.concentration_convolution_probability _) a
  · rw [is_unit_preserved_under_ring_map]
    exact le_of_tendsto ((U.ultraproduct_submodule_lattice_hom Unit).lift_distance_convergence (type_family_measurable S hr s) (scaled_sequence_is_cauchy _))
      (.of_forall fun i => ((S i).dist_le s).trans (hr i))
  · rw [is_unit_preserved_under_ring_map]
    exact collinear_transfer p fun s s' ne k => ultrapower_respects_ternary _ (type_family_measurable S hr _) (type_family_measurable S hr _) (scaled_sequence_is_cauchy y)
      (fun i => (S i).indicator_invfun_summable.weight_inverse_exists s s' ne) fun i => (S i).transitive_via s s' y ne k
end entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
