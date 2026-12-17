module
public import Proofs.field_structure_predicates

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_structured_family_field_structure_main_convergence {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation} {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → saturation_set → uniform_ball w.D ω} (hG : field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W) :
    ∃ (k : equiv_relabeling_as_monodromy_matrix) (fast_growth_property global_growth_estimate : partition_block), (∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) ∧ (∀ α, loc_action k (W α) = W α) ∧
      fast_growth_property.Is (fun o α => X (pos α) o) ∧ global_growth_estimate.Is (fun o α => W α o) ∧ global_growth_estimate.is_compatible_with (fun o γ => X γ o) ∧
      fast_growth_property.is_compatible_with (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) := by
  classical
  obtain ⟨prob_indep_bound, h_val_eq_one, h_ratio_le⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hG.proper_analytic_action_13
  let e : (κ → uniform_ball w.D ω) → (∀ γ, uniform_ball w.D (algebraic_closure_Q_in_C γ)) ≃ (∀ γ, uniform_ball w.D (algebraic_closure_Q_in_C γ)) := fun z =>
    Equiv.piCongrRight fun γ =>
      if h : ∃ α, pos α = γ then Equiv.addRight (basis_repr_to_zmod (w.ext_galois_basis 1) (algebraic_closure_Q_in_C γ) (inv_apply_2 (w.ext_galois_basis 1) (z h.choose)))
      else Equiv.refl _
  obtain ⟨k, from_membership, transfer_prop_a⟩ := exists_adjusted_element hG.h_proper_analytic_7 h_ratio_le e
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
  let sp : ((∀ γ, uniform_ball w.D (algebraic_closure_Q_in_C γ)) × (κ → uniform_ball w.D ω)) ≃
      ((∀ α, uniform_ball w.D (algebraic_closure_Q_in_C (pos α))) × ((∀ γ : {γ // γ ∉ Set.range pos}, uniform_ball w.D (algebraic_closure_Q_in_C γ.1)) ×
        (κ → uniform_ball w.D ω))) :=
    ((Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range pos) (fun γ => uniform_ball w.D (algebraic_closure_Q_in_C γ))).prodCongr
      (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.piCongrLeft' (fun γ : Set.range pos => uniform_ball w.D (algebraic_closure_Q_in_C γ.1))
          (Equiv.ofInjective pos hG.inj).symm).prodCongr (Equiv.refl _)))
  have hu : proper_analytic_action_data (pair_height_add (fun o α => X (pos α) o)
      (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) :=
    independent_family_measure.equiv_preserves_valid_config hG.proper_analytic_action_13 sp
  obtain ⟨h_gaussian_step, -, local_hyp⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hu
  obtain ⟨fast_growth_property, hBX, h_galois_stab⟩ := proper_analytic_action_data.dep_surjective_index h_gaussian_step local_hyp
  obtain ⟨global_growth_estimate, h_wronskian_vanish, h_growth_remainder⟩ := proper_analytic_action_data.dep_surjective_index h_val_eq_one h_ratio_le.symm
  exact ⟨k, fast_growth_property, global_growth_estimate, k_le_x_pow_nine, local_witness, hBX, h_wronskian_vanish, h_growth_remainder, h_galois_stab⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
