module
public import Proofs.field_structure_predicates
public import Proofs.shifted_covering_distance
public import Proofs.gluon_element_bounds
public import Proofs.independent_family_density
public import Proofs.galois_orthogonality_threshold
public import Proofs.galois_approximation_lift
public import Proofs.galois_orthogonality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_distance_bound_large_sieve_valuation_limits (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation)
      (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → saturation_set → uniform_ball w.D ω),
      field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W →
    ∀ (k : equiv_relabeling_as_monodromy_matrix) (fast_growth_property global_growth_estimate : partition_block), (∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) → (∀ α, loc_action k (W α) = W α) →
      fast_growth_property.Is (fun o α => X (pos α) o) → global_growth_estimate.Is (fun o α => W α o) → global_growth_estimate.is_compatible_with (fun o γ => X γ o) →
      fast_growth_property.is_compatible_with (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      dist (k • (w.field_map p (Λ.scaled_y0 X) ⊞₂ global_growth_estimate.top (w.A.res p.1.P))) (w.field_map p (Λ.scaled_y0 X) ⊞₂ global_growth_estimate.top (w.A.res p.1.P)) ≤ 50 * sc.e := by
  obtain ⟨c1, h1⟩ := galois_orthogonality_approximation.existence_of_independent_family_galois_orthogonality_approximation (L := L)
  obtain ⟨c2, h2⟩ := galois_orthogonality_approximation.lift_ambient_reindex (L := L)
  obtain ⟨abs_le_one_cases, h3⟩ := galois_orthogonality_approximation.shifted_polynomial_map (L := L)
  refine ⟨c1 + c2 + abs_le_one_cases, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ X pos ω _ W hG k fast_growth_property global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish _ _
  have hE := h1 c (by omega) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X pos ω W hG
  obtain ⟨opaque_X_property_from_group_data, h_case, hlo, z_l_product_formula, h_mem_z_2, hcard⟩ := h2 c (by omega) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X pos ω W hG
  obtain ⟨hXs, h_det_unit, hpr, hfix⟩ := h3 c (by omega) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X pos ω W hG
  have h_k_z_eq : loc_action k (fun o α => W α o) = fun o α => W α o := by
    funext o α
    exact congrFun (local_witness α) o
  have hindep : Indep (fun o γ => X γ o) (fun o α => W α o) :=
    proper_analytic_action_data.indep_2 (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.proper_analytic_action_13
  have hc0 : (Λ.scaled_y0 X).step_mean = 0 := (Λ.combine_satisfies_property h_det_unit).1
  have h_main_bound_2 := galois_orthogonality_approximation.map_preserves_independent_sum w p hfix hc0 hindep z_l_product_formula
  have hF : global_growth_estimate.top (w.A.res p.1.P) = gamma_condition (w.A.res p.1.P) (fun o α => W α o) := h_wronskian_vanish.top
  rw [hF, ← h_main_bound_2]
  have hk : ∀ y : w.W.M.F, k • w.field_map p y = w.field_map p (k • y) := fun y => by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    exact (masking_structure.restriction_commutes_with_map (h := w.tomasking_structure) p k y).symm
  rw [hk]
  refine (masking_structure.map_is_lipschitz_one_lattice_configuration_box_element (h := w.tomasking_structure) p _ _).trans ?_
  rw [smul_add_distributive, W_equivariance k z_l_product_formula, h_k_z_eq, gluon_element_construction.m_smul_in_image Λ X (extend_family_by_positions w X pos W) h_det_unit k k_le_x_pow_nine]
  refine w.shifted_covering_distance_bound opaque_X_property_from_group_data h_case (fun i => (hG.bounded_family_cond.1 i).1) (fun i m μ => (hG.bounded_family_cond.1 i).2.2 m μ)
    (Λ.combine_satisfies_property h_det_unit) (Λ.combine_satisfies_property hXs) z_l_product_formula h_mem_z_2 hcard (fun γ z => galois_orthogonality_approximation.lift_element_via_position w pos γ z)
    (m := 1) one_pos (by exact_mod_cast hlo) (fun γ => hpr γ) hE

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
