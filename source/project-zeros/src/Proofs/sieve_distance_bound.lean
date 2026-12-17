module
public import Proofs.field_structure_module_gen
public import Proofs.shifted_covering_distance
public import Proofs.gluon_element_construction
public import Proofs.field_density_independent_family
public import Proofs.galois_approximation_threshold
public import Proofs.galois_orthogonality_lift
public import Proofs.galois_orthogonality_pairing

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_distance_bound_large_sieve_valuation_limits (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : place_type_measure_minkowski_constructions L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (reindexed_Q : ν → ℕ) [∀ γ, NeZero (reindexed_Q γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation)
      (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → product_finite_type → vec_mod_q w.D ω),
      field_structure_predicates K reindexed_Q a Λ X pos ω W →
    ∀ (k : equiv_relabeling_as_monodromy_matrix) (inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate : partition_block), (∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) → (∀ α, loc_action k (W α) = W α) →
      inductive_hypothesis_statement_inductive_bound_existence.Is (fun o α => X (pos α) o) → global_growth_estimate.Is (fun o α => W α o) → global_growth_estimate.is_compatible_with (fun o γ => X γ o) →
      inductive_hypothesis_statement_inductive_bound_existence.is_compatible_with (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      dist (k • (w.field_map p (Λ.def_height_bounds_and_constructions_3 X) ⊞₂ global_growth_estimate.top (w.A.res p.1.P))) (w.field_map p (Λ.def_height_bounds_and_constructions_3 X) ⊞₂ global_growth_estimate.top (w.A.res p.1.P)) ≤ 50 * sc.e := by
  obtain ⟨c1, h1⟩ := galois_orthogonality_approximation.existence_of_independent_family_galois_orthogonality_approximation (L := L)
  obtain ⟨c2, h2⟩ := galois_orthogonality_approximation.sum_elim_family_construction (L := L)
  obtain ⟨matrix_divisibility_implies_subspace_preservation, h3⟩ := galois_orthogonality_approximation.main_approximation_property_galois_orthogonality_approximation (L := L)
  refine ⟨c1 + c2 + matrix_divisibility_implies_subspace_preservation, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ reindexed_Q _ a delta_mul_preserves_relation Λ X pos ω _ W hG k inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate k_le_x_pow_nine local_witness hBX h_wronskian_vanish _ _
  have hE := h1 c (by omega) cF hcF w sc g r_val σ p κ K ν reindexed_Q a delta_mul_preserves_relation Λ X pos ω W hG
  obtain ⟨opaque_X_property_from_group_data, h_case, hlo, z_l_product_formula, h_mem_z, hcard⟩ := h2 c (by omega) cF hcF w sc g r_val σ p κ K ν reindexed_Q a delta_mul_preserves_relation Λ X pos ω W hG
  obtain ⟨hXs, h_det_unit, hpr, hfix⟩ := h3 c (by omega) cF hcF w sc g r_val σ p κ K ν reindexed_Q a delta_mul_preserves_relation Λ X pos ω W hG
  have h_k_z_eq : loc_action k (fun o α => W α o) = fun o α => W α o := by
    funext o α
    exact congrFun (local_witness α) o
  have hindep : Indep (fun o γ => X γ o) (fun o α => W α o) :=
    uniform_random_variable.indep_2 (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.proper_analytic_action_22
  have hc0 : (Λ.def_height_bounds_and_constructions_3 X).step_mean = 0 := (Λ.combine_satisfies_property h_det_unit).1
  have h_main_bound_3 := galois_orthogonality_approximation.map_preserves_independent_sum w p hfix hc0 hindep z_l_product_formula
  have hF : global_growth_estimate.top (w.A.res p.1.P) = kernel_quotient_path_construction (w.A.res p.1.P) (fun o α => W α o) := h_wronskian_vanish.top
  rw [hF, ← h_main_bound_3]
  have hk : ∀ y : w.W.M.F, k • w.field_map p y = w.field_map p (k • y) := fun y => by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    exact (masking_structure.restriction_commutes_with_map (h := w.tomasking_structure) p k y).symm
  rw [hk]
  refine (masking_structure.restriction_is_contraction (h := w.tomasking_structure) p _ _).trans ?_
  rw [smul_add_distributive, W_equivariance k z_l_product_formula, h_k_z_eq, gluon_element_construction.equivariance_of_gluon_element_construction Λ X (extend_family_by_positions w X pos W) h_det_unit k k_le_x_pow_nine]
  refine w.shifted_covering_distance_bound opaque_X_property_from_group_data h_case (fun i => (hG.bounded_family_cond.1 i).1) (fun i m μ => (hG.bounded_family_cond.1 i).2.2 m μ)
    (Λ.combine_satisfies_property h_det_unit) (Λ.combine_satisfies_property hXs) z_l_product_formula h_mem_z hcard (fun γ z => galois_orthogonality_approximation.lift_element_via_position w pos γ z)
    (m := 1) one_pos (by exact_mod_cast hlo) (fun γ => hpr γ) hE

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
