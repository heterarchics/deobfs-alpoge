module

public import Proofs.zmod_tuple_bijections
public import Proofs.sieve_weight_constructions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.entropy_composition

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

private theorem filter_composition_entropy {Γ β : Type} [Fintype Γ] {X : product_finite_type → Γ} (hX : uniform_random_variable X) (f : Γ → β) :
    H (fun o => f (X o)) = entropy_decomposition_determinant.gl_index_type.H f := by
  classical
  unfold entropy_decomposition_determinant.probabilistic_independence_bounds.H entropy_decomposition_determinant.gl_index_type.H
  have hp : ∀ c, (entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x fun o => f (X o) = c) = entropy_decomposition_determinant.gl_index_type.probability_x fun g => f g = c :=
    fun c => independent_family_measure.probability_of_preimage hX (fun g => f g = c)
  simp_rw [hp]
  apply finsum_eq_sum_of_support_subset
  intro c hc
  rw [Function.mem_support] at hc
  rw [Finset.mem_coe, Finset.mem_image]
  by_contra h
  apply hc
  have h0 : entropy_decomposition_determinant.gl_index_type.probability_x (fun g : Γ => f g = c) = 0 := by
    unfold entropy_decomposition_determinant.gl_index_type.probability_x
    rw [Finset.filter_false_of_mem]
    · simp
    · intro g _ hg
      exact h ⟨g, Finset.mem_univ g, hg⟩
  rw [h0, Real.negMulLog_zero]

private def equiv_product_curry {κ m N : ℕ} (E : Finset (Fin κ → Fin (m + 1) → ℤ)) :
    E × (Fin κ → Fin (m + 1) → ZMod N) ≃ lifted_state (curried_finset_map E) N :=
  Equiv.prodCongr
    ((Equiv.curry (Fin κ) (Fin (m + 1)) ℤ).symm.subtypeEquiv (fun a => by simp [curried_finset_map]))
    (Equiv.curry (Fin κ) (Fin (m + 1)) (ZMod N)).symm

private theorem action_commutes {m : ℕ} (v : Fin 3) (Z : Fin (m + 1) → ℤ) : filter_transform (Q_to_B v) Z = apply_transform v Z := by
  fin_cases v
  · rfl
  · rfl
  · funext j
    simp [filter_transform, apply_transform, reversal_or_binomial_matrix, Q_to_B, Matrix.mulVec, dotProduct]

theorem H_eq_explicit_H {κ m N : ℕ} [NeZero N] (E : Finset (Fin κ → Fin (m + 1) → ℤ))
    (X : product_finite_type → lifted_state (curried_finset_map E) N) (hX : uniform_random_variable X) :
    H X = entropy_decomposition_determinant.gl_index_type.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) := by
  rw [show H X = H (fun o => id (X o)) from rfl, filter_composition_entropy hX,
    ← entropy_decomposition_determinant.gl_index_type.entropy_invariant_under_equiv_finite_probability_entropy_3 (equiv_product_curry (N := N) E) id]
  exact entropy_decomposition_determinant.gl_index_type.entropy_eq_under_bijection (fun ω ω' => by simp)

theorem H_partial_sum_decomposition {κ m N : ℕ} [NeZero N] (E : Finset (Fin κ → Fin (m + 1) → ℤ))
    (X : product_finite_type → lifted_state (curried_finset_map E) N) (hX : uniform_random_variable X) (v : Fin 3) (i : Fin m) :
    H (fun o => filter_truncation (Q_to_B v) (i : ℕ) (lifted_eval (curried_finset_map E) N (X o))) =
      entropy_decomposition_determinant.gl_index_type.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
        fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
          apply_transform v (lift_modular (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) := by
  have key : ∀ (ω : E × (Fin κ → Fin (m + 1) → ZMod N)) (p : Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ (i : ℕ)}),
      filter_truncation (Q_to_B v) (i : ℕ) (lifted_eval (curried_finset_map E) N (equiv_product_curry E ω)) p = apply_transform v (lift_modular (N := N) ω.1.1 ω.2 p.1) p.2.1 := by
    intro ω p
    simp only [filter_truncation, ← action_commutes]
    rfl
  rw [filter_composition_entropy hX (fun g => filter_truncation (Q_to_B v) (i : ℕ) (lifted_eval (curried_finset_map E) N g)),
    ← entropy_decomposition_determinant.gl_index_type.entropy_invariant_under_equiv_finite_probability_entropy_3 (equiv_product_curry (N := N) E)]
  apply entropy_decomposition_determinant.gl_index_type.entropy_eq_under_bijection
  intro ω ω'
  constructor
  · intro h
    funext p
    simp only [Function.comp_apply, key]
    have hp : (p.2.1 : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_of_le p.2.2
    have := congrFun (congrFun h p.1) ⟨p.2.1, hp⟩
    simpa using this
  · intro h
    funext k l
    have hl : ((Fin.castLE (Nat.succ_le_succ i.2.le) l : Fin (m + 1)) : ℕ) ≤ (i : ℕ) := by
      simp only [Fin.val_castLE]
      exact Nat.lt_succ_iff.mp l.2
    have := congrFun h (k, ⟨Fin.castLE (Nat.succ_le_succ i.2.le) l, hl⟩)
    simp only [Function.comp_apply, key] at this
    exact this

end spectral_character_approximation.Filter.entropy_composition
