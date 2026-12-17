module
public import Proofs.galois_twist_weighted
public import Proofs.field_isometry_condition
public import Proofs.weighted_sum_independence
public import Proofs.fiber_cardinality_sieve
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.linear_bound_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weighted_sum_over_injective_image_bound (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {ν : Type} [Fintype ν] [DecidableEq ν] {reindexed_Q : ν → ℕ}
    [∀ γ, NeZero (reindexed_Q γ)] (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (hX : uniform_random_variable fun o γ => X γ o) {κ : Type} [Fintype κ]
    (pos : κ → ν) (hpos : Function.Injective pos) (s : κ → ℝ≥0) :
    field_surj_onto w.tomasking_structure (matrix_patch w.W (fun α => compose_projection_inclusion p (X (pos α))) s) := by
  classical
  let r : (∀ γ, vec_mod_q w.D (reindexed_Q γ)) →+ (∀ α : κ, vec_mod_q w.D (reindexed_Q (pos α))) :=
    { toFun := fun y α => y (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro z
    refine ⟨fun γ => if h : ∃ α, pos α = γ then h.choose_spec ▸ z h.choose else 0, ?_⟩
    funext α
    have key : ∀ β (e : pos β = pos α), (e ▸ z β : vec_mod_q w.D (reindexed_Q (pos α))) = z α := by
      intro β e
      obtain rfl := hpos e
      rfl
    show (if h : ∃ β, pos β = pos α then h.choose_spec ▸ z h.choose else 0) = z α
    rw [dif_pos ⟨α, rfl⟩]
    exact key _ _
  have hU : uniform_random_variable fun o (α : κ) => X (pos α) o := hX.comp (surjective_add_hom_is_measurable r hr)
  have hI : mutually_independent fun α => X (pos α) := (indep_pi_iff.mp hU).2
  have hC : mutually_independent fun α => compose_projection_inclusion p (X (pos α)) :=
    injective_map_composition hI (fun _ x => p.1.ι (lift_vec_to_O (w.basis_poly_term 1) x))
  exact weighted_sum_property_preservation (h := w.tomasking_structure) _ hC s

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.linear_bound_transfer
