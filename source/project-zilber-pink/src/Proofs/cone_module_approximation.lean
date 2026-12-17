module
public import Proofs.entropy_distance_bounds
public import Proofs.cone_decomposition_slices
public import Proofs.moment_double_factorial

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem core_map_commutes_with_finset_sum_additive_combinatorics_sieve_4 {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.core_morphism_map (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun i => c.core_morphism_map (u i) := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => simp [c.zero_probabilistic_independence_bounds]
  | cons x l ih => simp [List.map_cons, List.foldr_cons, c.additive_probabilistic_independence_bounds, ih]

namespace main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem equals_core_cone_construction (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → saturation_set → ZMod ((P : ℕ) ^ n)) :
    w.cone_module_from_family P n a E = (w.core P).core_morphism_map (Cone.cone_module_from_family (w.sys P hP) n a fun o α => E α o) := by
  unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family Cone.cone_module_from_family
  rw [core_map_commutes_with_finset_sum_additive_combinatorics_sieve_4]
  congr 1
  funext α
  simp only [main_construction_data_additive_combinatorics_sieve.span_membership_set, dif_pos hP]

theorem has_zero_mean {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α)) {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)}
    (hE : proper_analytic_action_data fun o α => E α o) : (w.cone_module_from_family P n a E).step_mean = 0 := by
  rw [equals_core_cone_construction w P hP, ((w.core P).map_preserves_components _).2]
  exact is_nonpositive_on_special_set.step_mean ((Cone.transform_preserves_validity (w.sys P hP) ha).valid_implies_well_formed _ hE)

theorem cone_norm_bound {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α)) {ϱ : ℝ≥0}
    (h : ∀ α, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval (P : ℕ), a α 0 μ ≤ ϱ) {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)}
    (hE : proper_analytic_action_data fun o α => E α o) :
    p_adic_norm_formula (w.cone_module_from_family P n a E) ≤ ϱ * Real.sqrt (Fintype.card σ * n * Real.log P) := by
  rw [equals_core_cone_construction w P hP, ((w.core P).embedding_preserves_gram_and_norm _ 0).2]
  exact Cone.cone_norm_bound (w.sys P hP) ha h hE

theorem even_moment_bound {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α)) {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)}
    (hE : proper_analytic_action_data fun o α => E α o) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (w.cone_module_from_family P n a E).measure_m_equals_opaque_constant ∧
      ∫ t, t ^ (2 * k) ∂(w.cone_module_from_family P n a E).measure_m_equals_opaque_constant ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * p_adic_norm_formula (w.cone_module_from_family P n a E) ^ (2 * k) := by
  rw [equals_core_cone_construction w P hP, ((w.core P).map_preserves_components _).1, ((w.core P).embedding_preserves_gram_and_norm _ 0).2]
  exact Cone.satisfies_approximation_property (w.sys P hP) ha hE k

theorem p_power_update_invariance {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval (P : ℕ), a α (m + i) μ ≤ a γ m μ) (β : (ZMod ((P : ℕ) ^ n))ˣ)
    (χ : ZMod ((P : ℕ) ^ n)) {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data fun o α => E α o) :
    w.cone_module_from_family P n a (Function.update E α fun o => β * E α o + ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ (i : ℕ) * χ * E γ o) =
      w.cone_module_from_family P n a E := by
  rw [equals_core_cone_construction w P hP, equals_core_cone_construction w P hP, ← Cone.p_power_update_invariance (w.sys P hP) ha hαγ i h β χ hE]
  congr 2
  funext o β'
  by_cases hb : β' = α
  · subst hb
    simp
  · simp [Function.update_of_ne hb]

theorem transform_distance_formula_cone_evaluation_decomposition {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, decreasing_truncated_sequence_prop n (a α)) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α))
    {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data fun o α => E α o) :
    dist (w.cone_module_from_family P n a E) (w.cone_module_from_family P n b E) ^ 2 = ∑ α, Cone.defect_log (P : ℕ) n (a α) (b α) := by
  rw [equals_core_cone_construction w P hP, equals_core_cone_construction w P hP, (w.core P).core_map_is_isometry.dist_eq]
  exact Cone.transform_distance_formula_cone_evaluation_decomposition (w.sys P hP) ha hb hE
end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve
