module
public import Proofs.field_pair_relation_properties
public import Proofs.rational_approx_covering
public import Proofs.weighted_entropy_defs

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sum_elim_fiber_independence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

theorem componentwise {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    {V : ∀ α, product_finite_type → Θ α} (hV : uniform_random_variable fun o α => V α o) (a : κ) : uniform_random_variable (V a) :=
  (indep_pi_iff.mp hV).1 a

theorem fiber_independence {Γ₁ : Type} {W₁ : product_finite_type → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, product_finite_type → Θ α} (hV : uniform_random_variable fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) (a : κ) :
    Indep (V a) (shifted_pair W₁ fun o (β : {β : κ // β ≠ a}) => V β.1 o) := by
  have hsplit : uniform_random_variable (shifted_pair (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    independent_family_measure.indep_equiv_map hV (Equiv.piSplitAt a Θ)
  have h' : Indep (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o := (indep_pair_iff_probabilistic_independence_bounds_3.mp hsplit).2.2
  have h : Indep W₁ (shifted_pair (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    (hVW.mono (fun ω ω' hω => Prod.ext (congrFun hω a) (funext fun β => congrFun hω β.1))
      (independent_family_measure.indep_self W₁)).symm
  exact (h.associativity_x h').2

end additive_combinatorics_sieve.Field.field_galois_approximation.sum_elim_fiber_independence
