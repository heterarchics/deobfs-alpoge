module
public import Proofs.cone_pairwise_bounds
public import Proofs.independent_rename_partition
public import Proofs.independence_factorization

@[expose] public section

open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem cone_independent_decomposition {Z : product_finite_type → Γ} {E : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (hE : uniform_random_variable E) (h : measurable_wrt E Z) :
    ∃ (m : ℕ) (Y : product_finite_type → Fin m), Indep E Y ∧ measurable_wrt (shifted_pair E Y) Z ∧ measurable_wrt Z (shifted_pair E Y) := by
  classical
  have hs : Function.Surjective Z := uniform_random_variable.surjective one_point_weighted_sum_probabilistic_independence_bounds
  set f : Γ → Δ := fun a => E (Function.surjInv hs a) with hf
  have h_eq_to_matrix : ∀ ω, E ω = f (Z ω) := fun ω => h _ _ (Function.surjInv_eq hs (Z ω)).symm
  have hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.2 ⟨Z (Classical.arbitrary product_finite_type)⟩
  have hΔ : 0 < Fintype.card Δ := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary product_finite_type)⟩
  have last_component_7 : ∀ d, Fintype.card {a // f a = d} * Fintype.card Δ = Fintype.card Γ := by
    intro d
    have h1 : probability_x (fun ω => E ω = d) = 1 / Fintype.card Δ := hE.2 d
    have h_sum_elim_eq : (fun ω => E ω = d) = fun ω => f (Z ω) = d := funext fun ω => by rw [h_eq_to_matrix ω]
    rw [h_sum_elim_eq, probability_of_preimage one_point_weighted_sum_probabilistic_independence_bounds (fun a => f a = d), gl_index_type.probability_x] at h1
    rw [Fintype.card_subtype]
    have card_pos_3 : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hΓ
    have h_witness_77 : (0 : ℝ) < Fintype.card Δ := by exact_mod_cast hΔ
    rw [div_eq_div_iff card_pos_3.ne' h_witness_77.ne', one_mul] at h1
    exact_mod_cast h1
  set m := Fintype.card Γ / Fintype.card Δ
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left hΔ.ne' (last_component_7 d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : Γ ≃ Δ × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd Δ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  refine ⟨m, fun ω => (Φ (Z ω)).2, ?_, ?_, ?_⟩
  · have hp : shifted_pair E (fun ω => (Φ (Z ω)).2) = fun ω => Φ (Z ω) := by
      funext ω
      exact Prod.ext (by rw [hΦ]; exact h_eq_to_matrix ω) rfl
    have hu : uniform_random_variable (shifted_pair E fun ω => (Φ (Z ω)).2) := by
      rw [hp]
      exact independent_family_measure.indep_equiv_map one_point_weighted_sum_probabilistic_independence_bounds Φ
    exact (indep_pair_iff_probabilistic_independence_bounds_3.1 hu).2.2
  · intro ω ω' hω
    have : E ω = E ω' := h _ _ hω
    simp only [shifted_pair, Prod.mk.injEq]
    exact ⟨this, by rw [hω]⟩
  · intro ω ω' hω
    simp only [shifted_pair, Prod.mk.injEq] at hω
    apply Φ.injective
    refine Prod.ext ?_ hω.2
    rw [hΦ, hΦ, ← h_eq_to_matrix, ← h_eq_to_matrix]
    exact hω.1

end additive_combinatorics_sieve.Cone
