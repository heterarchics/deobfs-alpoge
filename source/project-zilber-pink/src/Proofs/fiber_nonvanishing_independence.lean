module
public import Proofs.field_pair_relation
public import Proofs.galois_covering_bound
public import Proofs.weighted_entropy_sections

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sum_elim_fiber_independence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

theorem componentwise {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    {V : ∀ α, saturation_set → Θ α} (hV : proper_analytic_action_data fun o α => V α o) (a : κ) : proper_analytic_action_data (V a) :=
  (indep_pi_iff.mp hV).1 a

theorem fiber_independence {Γ₁ : Type} {W₁ : saturation_set → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, saturation_set → Θ α} (hV : proper_analytic_action_data fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) (a : κ) :
    Indep (V a) (pair_height_add W₁ fun o (β : {β : κ // β ≠ a}) => V β.1 o) := by
  have hsplit : proper_analytic_action_data (pair_height_add (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    independent_family_measure.equiv_preserves_valid_config hV (Equiv.piSplitAt a Θ)
  have h' : Indep (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o := (indep_pair_iff_probabilistic_independence_bounds_3.mp hsplit).2.2
  have h : Indep W₁ (pair_height_add (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    (hVW.mono (fun ω ω' hω => Prod.ext (congrFun hω a) (funext fun β => congrFun hω β.1))
      (independent_family_measure.Z_independent_of_itself W₁)).symm
  exact (h.shift_associativity h').2

end additive_combinatorics_sieve.Field.field_galois_approximation.sum_elim_fiber_independence
