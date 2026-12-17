module
public import Proofs.basis_repr_zmod_quotient

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.family_update_independence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : Type} [Fintype D] [DecidableEq D]

namespace heq_coordinate_preservation

theorem heq_apply_preserved {m n : ℕ} (hmn : m = n) {F : product_finite_type → vec_mod_q D m} {G : product_finite_type → vec_mod_q D n} (h : HEq F G) (o : product_finite_type) :
    HEq (F o) (G o) := by
  subst hmn
  cases eq_of_heq h
  rfl

theorem heq_implies_coord_eq {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {m n : ℕ} (hmn : m = n) {x : vec_mod_q D m}
    {y : vec_mod_q D n} (h : HEq x y) : lift_vec_to_O b x = lift_vec_to_O b y := by
  subst hmn
  cases eq_of_heq h
  rfl

end heq_coordinate_preservation

def update_family_at_index_family_update_independence {N : κ → ℕ} (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q D (N α)) (α₀ : κ) {M : ℕ} (X : product_finite_type → vec_mod_q D M) :
    ∀ α, product_finite_type → vec_mod_q D (Function.update N α₀ M α) := fun α =>
  if h : α = α₀ then cast (by subst h; rw [Function.update_self]) X
  else cast (by rw [Function.update_of_ne h]) (AuxiliaryDataStructure α)

def proper_subtree {N : κ → ℕ} (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q D (N α)) (α₀ : κ) : product_finite_type → ∀ α : {α // α ≠ α₀}, vec_mod_q D (N α) :=
  fun o α => AuxiliaryDataStructure α o

theorem update_preserves_nezero (N : κ → ℕ) [∀ α, NeZero (N α)] (α₀ : κ) (M : ℕ) [NeZero M] (α : κ) :
    NeZero (Function.update N α₀ M α) := by
  rcases eq_or_ne α α₀ with rfl | h
  · rw [Function.update_self]
    infer_instance
  · rw [Function.update_of_ne h]
    infer_instance

theorem update_family_off_index_heq {N : κ → ℕ} (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q D (N α)) (α₀ : κ) {M : ℕ} (X : product_finite_type → vec_mod_q D M) {α : κ}
    (h : α ≠ α₀) : HEq (update_family_at_index_family_update_independence AuxiliaryDataStructure α₀ X α) (AuxiliaryDataStructure α) := by
  simp only [update_family_at_index_family_update_independence, dif_neg h]
  exact cast_heq _ _

theorem update_family_at_index_heq {N : κ → ℕ} (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q D (N α)) (α₀ : κ) {M : ℕ} (X : product_finite_type → vec_mod_q D M) :
    HEq (update_family_at_index_family_update_independence AuxiliaryDataStructure α₀ X α₀) X := by
  simp only [update_family_at_index_family_update_independence, dif_pos (rfl : α₀ = α₀)]
  exact cast_heq _ _

theorem coord_update_at_index_eq {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {N : κ → ℕ} (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q D (N α))
    (α₀ : κ) {M : ℕ} (X : product_finite_type → vec_mod_q D M) :
    (fun o => lift_vec_to_O b (update_family_at_index_family_update_independence AuxiliaryDataStructure α₀ X α₀ o)) = fun o => lift_vec_to_O b (X o) := by
  funext o
  exact heq_coordinate_preservation.heq_implies_coord_eq b (Function.update_self α₀ M N)
    (heq_coordinate_preservation.heq_apply_preserved (Function.update_self α₀ M N) (update_family_at_index_heq AuxiliaryDataStructure α₀ X) o)

theorem split_preserves_property {N : κ → ℕ} [∀ α, NeZero (N α)] {AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q D (N α)} (α₀ : κ)
    (h : uniform_random_variable fun o α => AuxiliaryDataStructure α o) : uniform_random_variable (shifted_pair (AuxiliaryDataStructure α₀) (proper_subtree AuxiliaryDataStructure α₀)) :=
  independent_family_measure.indep_equiv_map h (Equiv.piSplitAt α₀ fun α => vec_mod_q D (N α))

theorem independence_with_replaced_index {N : κ → ℕ} [∀ α, NeZero (N α)] (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : product_finite_type → vec_mod_q D M} {Γ : Type} [Fintype Γ] {Z : product_finite_type → Γ} (h : uniform_random_variable (shifted_pair (shifted_pair X Z) (proper_subtree AuxiliaryDataStructure α₀))) :
    haveI := update_preserves_nezero N α₀ M
    uniform_random_variable fun o => ((fun α => update_family_at_index_family_update_independence AuxiliaryDataStructure α₀ X α o), Z o) := by
  haveI := update_preserves_nezero N α₀ M
  have hM : vec_mod_q D M = vec_mod_q D (Function.update N α₀ M α₀) := by rw [Function.update_self]
  have hO : ∀ α : {α // α ≠ α₀}, vec_mod_q D (N α) = vec_mod_q D (Function.update N α₀ M α) := fun α => by
    rw [Function.update_of_ne α.2]
  let E : (vec_mod_q D M × Γ) × (∀ α : {α // α ≠ α₀}, vec_mod_q D (N α)) ≃
      (∀ α, vec_mod_q D (Function.update N α₀ M α)) × Γ :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr
        ((Equiv.prodCongr (Equiv.cast hM) (Equiv.piCongrRight fun α => Equiv.cast (hO α))).trans
          (Equiv.piSplitAt α₀ fun α => vec_mod_q D (Function.update N α₀ M α)).symm) (Equiv.refl _))))
  have h' := independent_family_measure.indep_equiv_map h E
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

theorem independence_with_restricted_family {N : κ → ℕ} [∀ α, NeZero (N α)] (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : product_finite_type → vec_mod_q D M} (h : uniform_random_variable (shifted_pair X (proper_subtree AuxiliaryDataStructure α₀))) :
    haveI := update_preserves_nezero N α₀ M
    uniform_random_variable fun o α => update_family_at_index_family_update_independence AuxiliaryDataStructure α₀ X α o := by
  haveI := update_preserves_nezero N α₀ M
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (shifted_pair (shifted_pair X fun _ => ()) (proper_subtree AuxiliaryDataStructure α₀)) := by
    have := independent_family_measure.indep_equiv_map h
      ((Equiv.prodCongr (Equiv.prodPUnit (vec_mod_q D M)).symm (Equiv.refl _)))
    exact this
  have := independent_family_measure.indep_equiv_map (independence_with_replaced_index AuxiliaryDataStructure α₀ (Z := fun _ => ()) one_point_weighted_sum_probabilistic_independence_bounds)
    (Equiv.prodPUnit (∀ α, vec_mod_q D (Function.update N α₀ M α)))
  exact this

theorem independence_via_updated_family {N : κ → ℕ} [∀ α, NeZero (N α)] (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q D (N α)) (α₀ : κ)
    {X : product_finite_type → vec_mod_q D (N α₀)} (h : uniform_random_variable (shifted_pair X (proper_subtree AuxiliaryDataStructure α₀))) :
    uniform_random_variable fun o α => Function.update AuxiliaryDataStructure α₀ X α o := by
  have h' := independent_family_measure.indep_equiv_map h (Equiv.piSplitAt α₀ fun α => vec_mod_q D (N α)).symm
  convert h' using 1
  funext o α
  by_cases hα : α = α₀
  · subst hα
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hα, proper_subtree, Function.update_of_ne hα]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.family_update_independence
