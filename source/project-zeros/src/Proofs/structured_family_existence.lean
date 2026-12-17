module
public import Proofs.field_structure_module_gen

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_bounded_approximation_element {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation} {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → product_finite_type → vec_mod_q w.D ω} (hG : field_structure_predicates K reindexed_Q a Λ X pos ω W) :
    ∃ (k : equiv_relabeling_as_monodromy_matrix) (inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate : partition_block), (∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) ∧ (∀ α, loc_action k (W α) = W α) ∧
      inductive_hypothesis_statement_inductive_bound_existence.Is (fun o α => X (pos α) o) ∧ global_growth_estimate.Is (fun o α => W α o) ∧ global_growth_estimate.is_compatible_with (fun o γ => X γ o) ∧
      inductive_hypothesis_statement_inductive_bound_existence.is_compatible_with (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) := by
  classical
  obtain ⟨prob_indep_bound_2, h_val_eq_one, h_ratio_le⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hG.proper_analytic_action_22
  let e : (κ → vec_mod_q w.D ω) → (∀ γ, vec_mod_q w.D (reindexed_Q γ)) ≃ (∀ γ, vec_mod_q w.D (reindexed_Q γ)) := fun z =>
    Equiv.piCongrRight fun γ =>
      if h : ∃ α, pos α = γ then Equiv.addRight (basis_repr_to_zmod (w.basis_poly_term 1) (reindexed_Q γ) (lift_vec_to_O (w.basis_poly_term 1) (z h.choose)))
      else Equiv.refl _
  obtain ⟨k, from_membership, transfer_prop_a⟩ := exists_adjusted_element hG.h_proper_analytic_15 h_ratio_le e
  have k_le_x_pow_nine : ∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ := by
    intro γ
    funext o
    have h1 : loc_action k (X γ) o = e (fun α => W α o) (fun γ => X γ o) γ := congrFun (congrFun from_membership o) γ
    rw [h1]
    by_cases h : ∃ α, pos α = γ
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_pos h]
      unfold extend_family_by_positions
      rw [dif_pos h]
      rfl
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_neg h]
      unfold extend_family_by_positions
      rw [dif_neg h]
      rfl
  have local_witness : ∀ α, loc_action k (W α) = W α := fun α => funext fun o => congrFun (congrFun transfer_prop_a o) α
  let sp : ((∀ γ, vec_mod_q w.D (reindexed_Q γ)) × (κ → vec_mod_q w.D ω)) ≃
      ((∀ α, vec_mod_q w.D (reindexed_Q (pos α))) × ((∀ γ : {γ // γ ∉ Set.range pos}, vec_mod_q w.D (reindexed_Q γ.1)) ×
        (κ → vec_mod_q w.D ω))) :=
    ((Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range pos) (fun γ => vec_mod_q w.D (reindexed_Q γ))).prodCongr
      (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.piCongrLeft' (fun γ : Set.range pos => vec_mod_q w.D (reindexed_Q γ.1))
          (Equiv.ofInjective pos hG.inj).symm).prodCongr (Equiv.refl _)))
  have hu : uniform_random_variable (shifted_pair (fun o α => X (pos α) o)
      (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) :=
    independent_family_measure.indep_equiv_map hG.proper_analytic_action_22 sp
  obtain ⟨h_gaussian_step, -, local_hyp⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hu
  obtain ⟨inductive_hypothesis_statement_inductive_bound_existence, hBX, h_galois_stab⟩ := uniform_random_variable.indep_implies_exists_basis h_gaussian_step local_hyp
  obtain ⟨global_growth_estimate, h_wronskian_vanish, h_growth_remainder⟩ := uniform_random_variable.indep_implies_exists_basis h_val_eq_one h_ratio_le.symm
  exact ⟨k, inductive_hypothesis_statement_inductive_bound_existence, global_growth_estimate, k_le_x_pow_nine, local_witness, hBX, h_wronskian_vanish, h_growth_remainder, h_galois_stab⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
