module
public import Proofs.galois_twist_approximation
public import Proofs.field_isometry_surjection
public import Proofs.weighted_sum_independence
public import Proofs.uniform_fiber_cardinality
public import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.linear_bound_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weighted_sum_over_injective_image_bound (w : main_construction_data_additive_combinatorics_sieve L) (p : transcendental_witness L) {ν : Type} [Fintype ν] [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ}
    [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (hX : proper_analytic_action_data fun o γ => X γ o) {κ : Type} [Fintype κ]
    (pos : κ → ν) (hpos : Function.Injective pos) (s : κ → ℝ≥0) :
    field_surj_onto w.tomasking_structure (convex_combination_probabilistic_independence_bounds_3 w.W (fun α => compose_projection_inclusion p (X (pos α))) s) := by
  classical
  let r : (∀ γ, uniform_ball w.D (algebraic_closure_Q_in_C γ)) →+ (∀ α : κ, uniform_ball w.D (algebraic_closure_Q_in_C (pos α))) :=
    { toFun := fun y α => y (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro z
    refine ⟨fun γ => if h : ∃ α, pos α = γ then h.choose_spec ▸ z h.choose else 0, ?_⟩
    funext α
    have key : ∀ β (e : pos β = pos α), (e ▸ z β : uniform_ball w.D (algebraic_closure_Q_in_C (pos α))) = z α := by
      intro β e
      obtain rfl := hpos e
      rfl
    show (if h : ∃ β, pos β = pos α then h.choose_spec ▸ z h.choose else 0) = z α
    rw [dif_pos ⟨α, rfl⟩]
    exact key _ _
  have hU : proper_analytic_action_data fun o (α : κ) => X (pos α) o := hX.comp (surjective_add_hom_is_measurable r hr)
  have hI : mutually_independent fun α => X (pos α) := (indep_pi_iff.mp hU).2
  have hC : mutually_independent fun α => compose_projection_inclusion p (X (pos α)) :=
    composition_preserves_property_additive_combinatorics_sieve hI (fun _ x => p.1.ι (inv_apply_2 (w.ext_galois_basis 1) x))
  exact weighted_sum_property_preservation (h := w.tomasking_structure) _ hC s

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.linear_bound_transfer
