module
public import Proofs.basis_repr_zmod_quotient

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.family_update_independence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : Type} [Fintype D] [DecidableEq D]

namespace heq_coordinate_preservation

theorem heq_apply_preserved {m n : ℕ} (hmn : m = n) {F : saturation_set → uniform_ball D m} {G : saturation_set → uniform_ball D n} (h : HEq F G) (o : saturation_set) :
    HEq (F o) (G o) := by
  subst hmn
  cases eq_of_heq h
  rfl

theorem heq_implies_coord_eq {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {m n : ℕ} (hmn : m = n) {x : uniform_ball D m}
    {y : uniform_ball D n} (h : HEq x y) : inv_apply_2 b x = inv_apply_2 b y := by
  subst hmn
  cases eq_of_heq h
  rfl

end heq_coordinate_preservation

def update_family_at_index_family_update_independence {N : κ → ℕ} (AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball D (N α)) (α₀ : κ) {M : ℕ} (X : saturation_set → uniform_ball D M) :
    ∀ α, saturation_set → uniform_ball D (Function.update N α₀ M α) := fun α =>
  if h : α = α₀ then cast (by subst h; rw [Function.update_self]) X
  else cast (by rw [Function.update_of_ne h]) (AuxiliaryDataStructure α)

def proper_subtree {N : κ → ℕ} (AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball D (N α)) (α₀ : κ) : saturation_set → ∀ α : {α // α ≠ α₀}, uniform_ball D (N α) :=
  fun o α => AuxiliaryDataStructure α o

theorem update_preserves_nezero (N : κ → ℕ) [∀ α, NeZero (N α)] (α₀ : κ) (M : ℕ) [NeZero M] (α : κ) :
    NeZero (Function.update N α₀ M α) := by
  rcases eq_or_ne α α₀ with rfl | h
  · rw [Function.update_self]
    infer_instance
  · rw [Function.update_of_ne h]
    infer_instance

theorem update_family_off_index_heq {N : κ → ℕ} (AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball D (N α)) (α₀ : κ) {M : ℕ} (X : saturation_set → uniform_ball D M) {α : κ}
    (h : α ≠ α₀) : HEq (update_family_at_index_family_update_independence AuxiliaryDataStructure α₀ X α) (AuxiliaryDataStructure α) := by
  simp only [update_family_at_index_family_update_independence, dif_neg h]
  exact cast_heq _ _

theorem update_family_at_index_heq {N : κ → ℕ} (AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball D (N α)) (α₀ : κ) {M : ℕ} (X : saturation_set → uniform_ball D M) :
    HEq (update_family_at_index_family_update_independence AuxiliaryDataStructure α₀ X α₀) X := by
  simp only [update_family_at_index_family_update_independence, dif_pos (rfl : α₀ = α₀)]
  exact cast_heq _ _

theorem coord_update_at_index_eq {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {N : κ → ℕ} (AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball D (N α))
    (α₀ : κ) {M : ℕ} (X : saturation_set → uniform_ball D M) :
    (fun o => inv_apply_2 b (update_family_at_index_family_update_independence AuxiliaryDataStructure α₀ X α₀ o)) = fun o => inv_apply_2 b (X o) := by
  funext o
  exact heq_coordinate_preservation.heq_implies_coord_eq b (Function.update_self α₀ M N)
    (heq_coordinate_preservation.heq_apply_preserved (Function.update_self α₀ M N) (update_family_at_index_heq AuxiliaryDataStructure α₀ X) o)

theorem indep_split_by_predicate {N : κ → ℕ} [∀ α, NeZero (N α)] {AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball D (N α)} (α₀ : κ)
    (h : proper_analytic_action_data fun o α => AuxiliaryDataStructure α o) : proper_analytic_action_data (pair_height_add (AuxiliaryDataStructure α₀) (proper_subtree AuxiliaryDataStructure α₀)) :=
  independent_family_measure.equiv_preserves_valid_config h (Equiv.piSplitAt α₀ fun α => uniform_ball D (N α))

theorem independence_with_replaced_index {N : κ → ℕ} [∀ α, NeZero (N α)] (AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : saturation_set → uniform_ball D M} {Γ : Type} [Fintype Γ] {Z : saturation_set → Γ} (h : proper_analytic_action_data (pair_height_add (pair_height_add X Z) (proper_subtree AuxiliaryDataStructure α₀))) :
    haveI := update_preserves_nezero N α₀ M
    proper_analytic_action_data fun o => ((fun α => update_family_at_index_family_update_independence AuxiliaryDataStructure α₀ X α o), Z o) := by
  haveI := update_preserves_nezero N α₀ M
  have hM : uniform_ball D M = uniform_ball D (Function.update N α₀ M α₀) := by rw [Function.update_self]
  have hO : ∀ α : {α // α ≠ α₀}, uniform_ball D (N α) = uniform_ball D (Function.update N α₀ M α) := fun α => by
    rw [Function.update_of_ne α.2]
  let E : (uniform_ball D M × Γ) × (∀ α : {α // α ≠ α₀}, uniform_ball D (N α)) ≃
      (∀ α, uniform_ball D (Function.update N α₀ M α)) × Γ :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr
        ((Equiv.prodCongr (Equiv.cast hM) (Equiv.piCongrRight fun α => Equiv.cast (hO α))).trans
          (Equiv.piSplitAt α₀ fun α => uniform_ball D (Function.update N α₀ M α)).symm) (Equiv.refl _))))
  have h' := independent_family_measure.equiv_preserves_valid_config h E
  convert h' using 1
  funext o
  refine Prod.ext ?_ rfl
  funext α
  apply eq_of_heq
  by_cases hα : α = α₀
  · subst hα
    refine (heq_coordinate_preservation.heq_apply_preserved (Function.update_self α M N) (update_family_at_index_heq AuxiliaryDataStructure α X) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_pos (rfl : α = α)]
    exact (cast_heq _ _).symm
  · refine (heq_coordinate_preservation.heq_apply_preserved (Function.update_of_ne hα M N) (update_family_off_index_heq AuxiliaryDataStructure α₀ X hα) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_neg hα, Equiv.piCongrRight_apply]
    exact (cast_heq _ _).symm

theorem independence_with_restricted_family {N : κ → ℕ} [∀ α, NeZero (N α)] (AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : saturation_set → uniform_ball D M} (h : proper_analytic_action_data (pair_height_add X (proper_subtree AuxiliaryDataStructure α₀))) :
    haveI := update_preserves_nezero N α₀ M
    proper_analytic_action_data fun o α => update_family_at_index_family_update_independence AuxiliaryDataStructure α₀ X α o := by
  haveI := update_preserves_nezero N α₀ M
  have one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (pair_height_add (pair_height_add X fun _ => ()) (proper_subtree AuxiliaryDataStructure α₀)) := by
    have := independent_family_measure.equiv_preserves_valid_config h
      ((Equiv.prodCongr (Equiv.prodPUnit (uniform_ball D M)).symm (Equiv.refl _)))
    exact this
  have := independent_family_measure.equiv_preserves_valid_config (independence_with_replaced_index AuxiliaryDataStructure α₀ (Z := fun _ => ()) one_point_weighted_sum_probabilistic_independence_bounds)
    (Equiv.prodPUnit (∀ α, uniform_ball D (Function.update N α₀ M α)))
  exact this

theorem linear_update_preserves_property {N : κ → ℕ} [∀ α, NeZero (N α)] (AuxiliaryDataStructure : ∀ α, saturation_set → uniform_ball D (N α)) (α₀ : κ)
    {X : saturation_set → uniform_ball D (N α₀)} (h : proper_analytic_action_data (pair_height_add X (proper_subtree AuxiliaryDataStructure α₀))) :
    proper_analytic_action_data fun o α => Function.update AuxiliaryDataStructure α₀ X α o := by
  have h' := independent_family_measure.equiv_preserves_valid_config h (Equiv.piSplitAt α₀ fun α => uniform_ball D (N α)).symm
  convert h' using 1
  funext o α
  by_cases hα : α = α₀
  · subst hα
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hα, proper_subtree, Function.update_of_ne hα]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.family_update_independence
