module
public import Proofs.finset_update_family
public import Proofs.zmod_crt_bijection

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.crt_finset_split_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation

theorem injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] (reindexed_Q : ν → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (X : ∀ γ, product_finite_type → vec_mod_q D (reindexed_Q γ)) (h : uniform_random_variable (fun o γ => X γ o)) : uniform_random_variable (fun o α => X (pos α) o) := by
  let f : (∀ γ, vec_mod_q D (reindexed_Q γ)) →+ (∀ α, vec_mod_q D (reindexed_Q (pos α))) :=
    { toFun := fun x α => x (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if hγ : ∃ a, pos a = γ then
      cast (congrArg (fun γ => vec_mod_q D (reindexed_Q γ)) hγ.choose_spec) (y hγ.choose) else 0, ?_⟩
    funext α
    have key : ∀ (a : κ) (e : pos a = pos α),
        cast (congrArg (fun γ => vec_mod_q D (reindexed_Q γ)) e) (y a) = y α := by
      intro a e
      obtain rfl := hpos e
      rfl
    show (if hγ : ∃ a, pos a = pos α then
      cast (congrArg (fun γ => vec_mod_q D (reindexed_Q γ)) hγ.choose_spec) (y hγ.choose) else 0) = y α
    have hα : ∃ a, pos a = pos α := ⟨α, rfl⟩
    rw [dif_pos hα]
    exact key _ hα.choose_spec
  exact uniform_random_variable.comp h (surjective_add_hom_is_measurable f hf)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.crt_finset_split_transfer
