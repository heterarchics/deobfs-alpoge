module

public import Proofs.ultrafilter_product_map
public import Proofs.perturbed_embedding_separation
public import Proofs.product_module_homomorphism

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
open normed_smul_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2 finite_strict_complete_distance

section Ultra
universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)] {N : Type u} [valued_complete_lattice N]
  (U : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 L N) {x y z : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)} (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x)
include hx

theorem limit_respects_relation (hy : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y) (h : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (x i) (y i)) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (U.limit_of_bounded_antitone x) (U.limit_of_bounded_antitone y) := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, ← (U.ultrafilter_limit_add hx hy).2, funext h]
  exact (U.ultraprod_const_real 0).2

theorem ultraproduct_preserves_triple_relation (hy : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y) (hz : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 z) (o : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (x i) (y i))
    (h : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (x i) (y i) (z i)) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (U.limit_of_bounded_antitone x) (U.limit_of_bounded_antitone y) (U.limit_of_bounded_antitone z) := by
  have lim := (U.inner_product_tendsto hz hx).add (U.inner_product_tendsto hz hy)
  simp only [fun i => ((o i).step_decomposition_iff (z i)).1 (h i)] at lim
  exact ((limit_respects_relation U hx hy o).step_decomposition_iff _).2 (tendsto_nhds_unique lim tendsto_const_nhds)

theorem ultraproduct_measure_bound {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞) (h : ∀ᶠ i in (𝒰 : Filter I), ultraproduct_transfer_framework (x i).C_measure_equals g m)
    (a : ℝ) : (U.limit_of_bounded_antitone x).C_measure_equals {a} ≤ m := by
  have up : (U.limit_of_bounded_antitone x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.ultrafilter_limit_step_eq_iInf hx a).trans_le (iInf₂_le _ (by simpa using hg))
  have low : (U.cls fun i => (x i).step (a - g / 2 + g)) ≤ (U.limit_of_bounded_antitone x).step (a - g / 2 + g) := by
    rw [U.ultrafilter_limit_step_eq_iInf hx]
    exact le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (le_of_lt hb)
  have bound := le_of_tendsto (b := m.toReal) ((U.tendsto_val fun i => (x i).step (a - g / 2)).sub
    (U.tendsto_val fun i => (x i).step (a - g / 2 + g))) (h.mono fun i hi => by
      rw [← step_real_interval_eq (x i) (by linarith)]
      exact ENNReal.toReal_mono hm (hi _))
  have sub : ({a} : Set ℝ) ⊆ Set.Ico a (a - g / 2 + g) := by simp; linarith
  refine (measure_mono sub).trans ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hm).1 ?_)
  rw [← measureReal_def, step_real_interval_eq _ (by linarith)]
  linarith [step_function_structure_entropy_decomposition_determinant.val_monotone_modular_lattice_metric_2 up, step_function_structure_entropy_decomposition_determinant.val_monotone_modular_lattice_metric_2 low]
end Ultra

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → weight_support_and_adic_conditions M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, partial_rref_form p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem ultraproduct_of_sections_is_measurable (s : OnePoint K) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun i => (S i).T s := fun ε hε => by
  obtain ⟨A, hA⟩ := ((step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps (L s)).eventually (ge_mem_nhds (half_pos hε))).exists
  refine ⟨A + ρ, .of_forall fun i => ?_⟩
  obtain ⟨y, hy, of_target⟩ := (S i).tail s A
  have := step_function_structure_entropy_decomposition_determinant.dist_to_truncation_bound_orthogonal_pair_lattice_steps_2 (x := (S i).T s) (R := A + ρ) (hy.mono (by push_cast; linarith [hr i]))
  linarith

include S in
theorem cone_covering_from_tower (lift_to_QD : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), ultraproduct_transfer_framework (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.top_val = 1) : ∃ (M' : finite_strict_complete_distance.{0} K) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2)
      (hφ : ∀ A : M.Sub Unit, log_cubed_bound (M := M') (φ.app Unit A) = log_cubed_bound A) (L' : OnePoint K → weight_support_and_adic_conditions M'),
      separated_frobenius_compatible p L' ∧ vanishing_on_special_points p L' ∧ (∀ s, dist (L' s) (cone_maps_to_cone φ hφ (L s)) ≤ ρ) ∧
      ∀ y, triple_collinearity L y → triple_collinearity L' (cone_maps_to_cone φ hφ y) := by
  have hC : ∀ i, (S i).N.top_val ≤ 1 := fun i => (S i).mass.le
  obtain ⟨M', ⟨U⟩⟩ := exists_nonempty_module_structure 𝒰 (fun i => (S i).N) 1 hC
  have membership_implies_cauchy := ultraproduct_of_sections_is_measurable (𝒰 := 𝒰) S hr
  have hφ := U.product_linear_map_continuous (.of_forall fun i => measurable_card_app_eq (S i).φ (S i).log_cubed_invariant) Unit
  have h_low_in_hyperfilter : ∀ y, step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 fun i => cone_maps_to_cone (S i).φ (S i).log_cubed_invariant y := fun y =>
    .constant_measure_implies_cauchy (.of_forall fun i => step_function_structure_entropy_decomposition_determinant.map_measure_preserved _ _ _ y)
  have diag : ∀ y, cone_maps_to_cone _ hφ y = U.limit_of_bounded_antitone fun i => cone_maps_to_cone (S i).φ (S i).log_cubed_invariant y := fun y =>
    (U.limit_submodule_lattice_hom Unit).ultraprod_morphism_single_source _ _ _ _ _ _ (fun _ => rfl) y
  refine ⟨M', _, hφ, fun s => U.limit_of_bounded_antitone fun i => (S i).T s, ⟨fun s s' h => ?_, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => triple_separation_transfer p fun s s' h k => ?_⟩
  · exact limit_respects_relation _ (membership_implies_cauchy _) (membership_implies_cauchy _) fun i => (S i).indicator_invfun_surjective.H_dominates_image s s' h
  · rw [product_map_commutes_with_ultrafilter_map p _ _ U hC (fun v i => (S i).T v) fun v _ => membership_implies_cauchy v]
    simp only [fun i => (S i).indicator_invfun_surjective.lift_to_non_T_sigma s]
  · have : IsProbabilityMeasure (L (onepoint_embedding_zmodp_to_k p s)).C_measure_equals := isProbabilityMeasure_iff_real.2 ((step_function_structure_entropy_decomposition_determinant.real_univ_eq_total _).trans hM)
    refine le_zero_iff.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
      fun n => ?_)
    obtain ⟨g, hg, h⟩ := lift_to_QD n
    exact ultraproduct_measure_bound _ (membership_implies_cauchy _) hg (by simp) (h.mono fun i hi => (S i).law _ ▸ hi.convolve_probability_measure_preserves_property _) a
  · rw [diag]
    exact le_of_tendsto' ((U.limit_submodule_lattice_hom Unit).distance_tendsto (membership_implies_cauchy s) (h_low_in_hyperfilter _)) fun i => ((S i).dist_le s).trans (hr i)
  · rw [diag]
    exact ultraproduct_preserves_triple_relation _ (membership_implies_cauchy _) (membership_implies_cauchy _) (h_low_in_hyperfilter y) (fun i => (S i).indicator_invfun_surjective.H_dominates_image s s' h) fun i => (S i).step_bound_transfer s s' y h k
end entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
