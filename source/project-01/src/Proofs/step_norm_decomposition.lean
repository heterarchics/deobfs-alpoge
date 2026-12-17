module

public import Proofs.cone_isometry_preserves
public import Proofs.measure_cell_lattice
import Proofs.conditional_expectation_algebra
import Proofs.submodule_indexed_map_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι : Type} [Fintype ι]
open normed_smul_metric_space
theorem idempotent_decomposition_from_equivalence {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (a : ℝ) (ha : x.ad_equiv_t_scalar_action {a} = 0) :
    ∃ e : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, e * e = e ∧ matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo e ⊤ = x.step a ∧ matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo (1 - e) ⊤ = x'.step (-a) :=
  matroid_structure_entropy_decomposition_determinant_2.compl_submodules_from_idempotent (h.ker_range_is_compl ha)
theorem step_decomposition_iff {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (_hm : x.step_mean = 0) (S : M.Sub Unit) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' S ↔
    ∀ a, x.ad_equiv_t_scalar_action {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := h.stab_iff_stabilizes_all_pi S
def rank_in_subset (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : ℝ := r_log_bound (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo f (⊤ : M.Sub Unit))
theorem step_norm_nonneg (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : 0 ≤ rank_in_subset f := ENNReal.toReal_nonneg
theorem step_norm_eq_zero_iff {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} : rank_in_subset f = 0 ↔ f = 0 :=
  ⟨fun h => submodule_rank_support.sub_map_top_iff_eq_zero.1 (valued_complete_lattice.val_nonpos_eq_bot (L := M.Sub Unit) h.le),
    fun h => by rw [rank_in_subset, submodule_rank_support.sub_map_top_iff_eq_zero.2 h, val_bot_eq_zero_matroid_filtration_valuation]⟩
theorem step_norm_triangle_ineq (f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : rank_in_subset (f + g) ≤ rank_in_subset f + rank_in_subset g :=
  (rank_mono_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_add_le f g ⊤)).trans (submodule_rank_support.rank_sup_le_sum _ _)
theorem step_norm_neg (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : rank_in_subset (-f) = rank_in_subset f := by rw [rank_in_subset, submodule_rank_support.sub_map_neg, rank_in_subset]
theorem step_norm_mul_bound (f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : rank_in_subset (f * g) ≤ rank_in_subset f ∧ rank_in_subset (f * g) ≤ rank_in_subset g :=
  ⟨rank_mono_2 (submodule_rank_support.support_product_le_left f g), by rw [rank_in_subset, matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul]; exact submodule_rank_support.rank_comap_le_rank f _⟩
theorem step_norm_orthogonal_additivity {e e' : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (he : e * e = e) (coroot_commutes_with_other_e : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : rank_in_subset (e + e') = rank_in_subset e + rank_in_subset e' := by
  obtain ⟨sup, inf⟩ := submodule_rank_support.orthogonal_idempotent_support_decomposition (ι := Unit) he coroot_commutes_with_other_e h h'
  rw [rank_in_subset, rank_in_subset, rank_in_subset, ← modular_law, ← sup, inf, val_bot_eq_zero_matroid_filtration_valuation, add_zero]
theorem mul_metric_monotone (f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (S : M.Sub ι) :
    valued_lattice.discr_abs_ge_one (S.map_algEndo f : M.Sub ι) (S.map_algEndo g) ≤ 2 * Fintype.card ι * rank_in_subset (f - g) := by
  have h₁ : _ ≤ _ * rank_in_subset (f - g) := submodule_rank_support.mul_rel_monotone f g S
  have h₂ : _ ≤ _ * rank_in_subset (g - f) := submodule_rank_support.mul_rel_monotone g f S
  rw [← neg_sub, step_norm_neg] at h₂
  rw [valued_lattice.symmetric_rel_decomposition]
  linarith
theorem cauchy_sequence_has_limit_matroid_filtration_valuation (f : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, r_log_bound (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, Tendsto (fun n => r_log_bound (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  submodule_rank_support.bounded_seq_has_limit f h
private def add_group_seminorm_instance (M : finite_strict_complete_distance.{u} R) : AddGroupSeminorm M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra where
  toFun := rank_in_subset
  map_zero' := step_norm_eq_zero_iff.2 rfl
  add_le' := step_norm_triangle_ineq
  neg' := step_norm_neg
theorem summable_family_has_limit {J : Type*} (f : J → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (h : Summable fun j => rank_in_subset (f j)) :
    ∃ g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, Tendsto (fun s : Finset J => rank_in_subset (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let := (add_group_seminorm_instance M).toSeminormedAddCommGroup
  have : CompleteSpace M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := Metric.complete_of_cauchySeq_tendsto fun a ha => by
    simp only [Metric.cauchySeq_iff, dist_eq_norm] at ha
    exact (cauchy_sequence_has_limit_matroid_filtration_valuation a ha).imp fun g hg => tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
theorem exists_hom_from_unit (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) :
    ∃ φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2, preserves_length φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.map_algEndo f.1 := by
  obtain ⟨φ, hφ⟩ := matroid_structure_entropy_decomposition_determinant_2.exists_hom_from_unit f
  have inj : Function.Injective f.1.1 :=
    Function.LeftInverse.injective fun w => LinearMap.congr_fun (congrArg Subtype.val f.inv_mul) w
  exact ⟨φ, fun ι _ A => by rw [hφ, submodule_rank_support.rank_comap_eq_of_injective inj], hφ⟩
theorem measure_extension_existence {Ω : Type*} [MeasurableSpace Ω] (C : measure_cell_structure Ω (M.Sub Unit)) :
    ∃ e : Set Ω → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E + e F) ∧
      (∀ E, MeasurableSet E → matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo (e E) ⊤ = C.cell E) ∧
      ∀ S, C.is_orthogonal_at_level S ↔ ∀ E, MeasurableSet E → matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo (e E) S ≤ S := by
  obtain ⟨e, he⟩ := submodule_rank_support.conditional_expectation_idempotent_decomposition C
  exact ⟨e, submodule_rank_support.conditional_expectation_univ he, fun _ _ => submodule_rank_support.conditional_expectation_multiplicative he, fun _ _ => submodule_rank_support.conditional_expectation_additive he, fun E hE => (he E hE).2.1,
    submodule_rank_support.conditional_expectation_range_characterization he⟩
theorem filter_convergence_preservation {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' U)
    {S : M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι S) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (sub_module_finite_indexed ι x) (sub_module_finite_indexed ι x') S := submodule_rank_support.filter_convergence_preservation h h𝒰 hS
theorem lift_unit_trivial (x : M.F) : sub_module_finite_indexed Unit x = x := submodule_rank_support.lift_unit_trivial x
end finite_strict_complete_distance

end entropy_decomposition_determinant
