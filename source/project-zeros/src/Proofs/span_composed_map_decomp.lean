module

public import Proofs.weighted_sum_construction
public import Proofs.weighted_sum_cone
public import Proofs.field_encoding_injectivity
public import Proofs.rat_approximation_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.span_decomposition_of_composed_maps
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : main_structure_spectral_character_approximation L}

theorem injectivity_equivalence_of_composed_map (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) (ω ω' : product_finite_type) :
    E.lift_to_power k F.X.select_vector ω = E.lift_to_power k F.X.select_vector ω' ↔ F.X.lift_to_power k ω = F.X.lift_to_power k ω' := by
  have hP : F.S.P = E.P := F.theta_projection_eigenvalue
  simp only [main_structure_spectral_character_approximation.lift_to_power, modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.lift_to_power, modular_action_structure.modular_frame_parameters.reduce_mod_q, funext_iff, basis_repr_to_zmod,
    field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, basis_repr_rounding, Int.cast_natCast]
  refine forall_congr' fun c => ?_
  rw [ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff', hP]

theorem span_of_composed_equals_span_of_original (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) : kernel_quotient_path_construction E.w.W (E.lift_to_power k F.X.select_vector) = kernel_quotient_path_construction E.w.W (F.X.lift_to_power k) :=
  W_eq_of_mutual_equiv (fun ω ω' h => (injectivity_equivalence_of_composed_map F k ω ω').2 h) (fun ω ω' h => (injectivity_equivalence_of_composed_map F k ω ω').1 h)

theorem span_decomposition_of_triple_map (F : E.filtration_data_diophantine_approximation_main_10) (j : ℕ) :
    kernel_quotient_path_construction E.w.W (fun ω => (F.X.lift_to_power (j + 1) ω, F.X.V ω, F.X.A ω)) =
      kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) F.X.select_vector) ⊞₂ (kernel_quotient_path_construction E.w.W F.X.V ⊞₂ kernel_quotient_path_construction E.w.W F.X.A) := by
  have hu := F.X.unit_interval_measure
  obtain ⟨-, h_indep_bound_3, hI⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := F.X.select_vector) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω))).1 hu
  obtain ⟨-, -, hI'⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := F.X.V) (E' := fun ω => (F.X.A ω, F.X.U ω))).1 h_indep_bound_3
  have h1 : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (F.X.lift_to_power (j + 1)) (fun ω => (F.X.V ω, F.X.A ω)) := by
    refine hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.lift_to_power, h]
    · simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2.1]
  have h2 : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep F.X.V F.X.A := hI'.mono (fun ω ω' h => h) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1)
  rw [span_of_composed_equals_span_of_original F (j + 1), ← (indep_pair_map_add_and_orthogonal h2).1, ← (indep_pair_map_add_and_orthogonal h1).1]

theorem existence_of_compact_family_containing_spans {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, product_finite_type → Γ i} (hX : uniform_random_variable (fun o i => X i o)) :
    ∃ 𝒦 : Set E.w.W.M.F, convex_hull_like_set 𝒦 ∧ ∀ i, kernel_quotient_path_construction E.w.W (X i) ∈ 𝒦 := by
  have : E.w.W.IsDense := Ext.is_dense_field_ext _
  obtain ⟨hU, hI⟩ := indep_pi_iff.1 hX
  obtain ⟨𝒦, h, hx, -⟩ := exists_normed_set_containing_family (W := E.w.W) hI (x := fun i => kernel_quotient_path_construction E.w.W (X i))
    fun i => ⟨loc_implies_of_construction (hU i).1, W_Z_satisfies_predicate (hU i).1⟩
  exact ⟨𝒦, h, hx⟩

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums.span_decomposition_of_composed_maps

end
