module
public import Proofs.index_pair_compatibility
import Proofs.independent_family_props
import Proofs.independent_rename_partition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rep_ratfunc_extension (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (q : Option ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z : ι, product_finite_type → vec_mod_q E.w.D (q (some z))) (hX : E.family_independence X) :
    ∃ X' : ∀ z, product_finite_type → vec_mod_q E.w.D (q z), E.family_independence X' ∧ ∀ z, X' (some z) = X z := by
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc (fun o (z : ι) => X z o) := hX.1
  obtain ⟨W, hW, sep_implies_finite⟩ := exists_independent_rename (vec_mod_q E.w.D (q none)) one_point_weighted_sum_probabilistic_independence_bounds
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair W (fun o (z : ι) => X z o)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hW, hX, sep_implies_finite⟩
  have h := independent_family_measure.indep_equiv_map h_lift_preserves_pair (Equiv.piOptionEquivProd (β := fun z => vec_mod_q E.w.D (q z))).symm
  exact ⟨fun z o => (Equiv.piOptionEquivProd (β := fun z => vec_mod_q E.w.D (q z))).symm (W o, fun z => X z o) z,
    h, fun z => rfl⟩

theorem restrict_family_removing_element (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)) (hX : E.family_independence X) (x : ι) :
    E.family_independence (fun z : {z // z ≠ x} => X z.1) := by
  have h := independent_family_measure.indep_equiv_map hX (Equiv.piEquivPiSubtypeProd (fun z => z ≠ x) (fun z => vec_mod_q E.w.D (q z)))
  exact independent_family_measure.indep_fst (E := fun o (z : {z // z ≠ x}) => X z.1 o)
    (E' := fun o (z : {z // ¬ z ≠ x}) => X z.1 o) h

theorem empty_index_family_trivially_valid (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)) : E.family_independence X := by
  refine ⟨⟨∅, fun _ _ _ => funext fun i => isEmptyElim i⟩, fun c => ?_⟩
  have hc : ∀ ω : product_finite_type, (fun i => X i ω) = c := fun ω => funext fun i => isEmptyElim i
  simp [probability_x, hc]

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition

end
