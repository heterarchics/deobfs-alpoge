import Proofs.discriminant_local_sections
import Proofs.covering_map_fiber_cardinality

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.covering_map_pullback
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U : structure_with_polynomial_data X n} {π : X' → X}

theorem pull_preserves_property_covering_map_pullback (hU : U.valid_branch_chart) (hπ : U.degree_d_covering π d) : (U.pull π).valid_branch_chart := by
  refine ⟨hU.1, fun z hz => hU.2.1 _ hz, ?_, fun ξ => ?_⟩
  · have hq := covering_map_composition (ϖ := U.Ω.restrictPreimage π) hU.2.2.1
      (fun ξ _ => ((hU.2.2.2 ξ).preimage Subtype.val_injective.injOn).subset fun x hx => ⟨x.2, hx⟩)
      (hπ.1.isCoveringMap_restrictPreimage.isCoveringMapOn.mono (subset_univ _))
    exact hq
  · exact (hU.2.2.2 ξ).preimage' fun x hx => finite_of_encard_eq_coe (hπ.2 x hx.1)

theorem pull_dimension_formula (sh : covering_basic_properties) (hU : U.valid_branch_chart) (hπ : U.degree_d_covering π d) : (U.pull π).degree_2 = d * U.degree_2 := by
  obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero_charZero hU.1
  rw [← (sh n X' _ (pull_preserves_property_covering_map_pullback hU hπ)).2.1 ξ hξ, ← (sh n X U hU).2.1 ξ hξ]
  have h := encard_preimage_finite_fiber (hU.2.2.2 ξ) fun x hx => hπ.2 x hx.1
  have e : (U.pull π).fiber_of_p ξ = π ⁻¹' U.fiber_of_p ξ := rfl
  rw [e, ncard_def, h, ← (hU.2.2.2 ξ).cast_ncard_eq, ← Nat.cast_mul, ENat.toNat_natCast]

theorem pull_preserves_separation (hπ : U.degree_d_covering π d) {O : Set (lifting_data_valuation_ring_axioms n)} {σ : lifting_data_valuation_ring_axioms n → X'} (h : (U.pull π).local_section O σ) :
    U.local_section O (π ∘ σ) :=
  ⟨h.1, hπ.1.continuousOn.comp h.2.1 fun ξ hξ => (h.2.2 ξ hξ).1, h.2.2⟩

theorem pullback_preserves_smooth (hπ : U.degree_d_covering π d) {f : X → ℂ} (hf : U.monodromy_around_circle f) : (U.pull π).monodromy_around_circle (f ∘ π) :=
  fun O _ h => hf O _ (pull_preserves_separation hπ h)

theorem pull_preserves_bounded (hπ : U.degree_d_covering π d) {f : X → ℂ} (hf : U.polynomial_growth_holomorphic f) : (U.pull π).polynomial_growth_holomorphic (f ∘ π) := by
  obtain ⟨V_smoothness_transfer, a, C, h⟩ := hf
  exact ⟨pullback_preserves_smooth hπ V_smoothness_transfer, a, C, fun z hz => h _ hz⟩

theorem pull_preserves_weight_bound (hπ : U.degree_d_covering π d) {B : X → ℝ} (hB : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) : (U.pull π).admissible_data_condition_linear_recurrence_and_polynomial_bounds (B ∘ π) := by
  obtain ⟨r, W, hW, h⟩ := hB
  exact ⟨r, fun i => W i ∘ π, fun i => pull_preserves_bounded hπ (hW i), fun z hz => h _ hz⟩

theorem pull_preserves_potential (hπ : U.degree_d_covering π d) {φ : X → ℝ} (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) : (U.pull π).finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (φ ∘ π) := by
  induction hφ using Submodule.span_induction with
  | mem B hB => exact Submodule.subset_span (pull_preserves_weight_bound hπ hB)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => exact Submodule.smul_mem _ c h

theorem pull_preserves_divisor_condition (hπ : U.degree_d_covering π d) {V : structure_with_polynomial_data X n} {J : X → ℂ} (hd : 0 < d) (hV : U.graded_automorphism V J)
    (hm : ∀ f, (U.pull π).polynomial_growth_holomorphic f → (V.pull π).polynomial_growth_holomorphic f) : (U.pull π).graded_automorphism (V.pull π) (J ∘ π) := by
  obtain ⟨hs, ⟨x, hx⟩, ⟨h, hh, sym_implies, hp⟩, -, left_kernel_of_one_minus_eps, hJ₀, det_bound_divisibility⟩ := hV
  have hsub : V.Ω ⊆ U.Ω := sym_implies ▸ sep_subset _ _
  have h_covering_structure : V.degree_d_covering π d := ⟨hπ.1.mono hsub, fun y hy => hπ.2 y (hsub hy)⟩
  refine ⟨pull_preserves_property_covering_map_pullback hs h_covering_structure, ?_, ⟨h ∘ π, pull_preserves_bounded hπ hh, ?_, fun i => ?_⟩, hm, pull_preserves_bounded h_covering_structure left_kernel_of_one_minus_eps,
    fun z hz => hJ₀ _ hz, fun O σ hσ ξ hξ hz => det_bound_divisibility O _ (pull_preserves_separation hπ hσ) ξ hξ hz⟩
  · obtain ⟨z, hz⟩ : (π ⁻¹' {x}).Nonempty := by
      rw [← encard_pos, h_covering_structure.2 x hx]
      exact_mod_cast hd
    exact ⟨z, show π z ∈ V.Ω from (mem_singleton_iff.mp hz).symm ▸ hx⟩
  · change π ⁻¹' V.Ω = _
    rw [sym_implies]
    rfl
  · obtain ⟨f, hf, he⟩ := hp i
    exact ⟨f ∘ π, pull_preserves_bounded hπ hf, fun z hz => he _ hz⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.covering_map_pullback
