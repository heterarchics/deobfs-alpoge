module
public import Proofs.cone_quadratic_inequality
public import Proofs.independent_rename_partition
public import Proofs.independence_factorization

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem cone_independent_decomposition {Z : saturation_set → Γ} {E : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z) (hE : proper_analytic_action_data E) (h : measurable_wrt E Z) :
    ∃ (m : ℕ) (Y : saturation_set → Fin m), Indep E Y ∧ measurable_wrt (pair_height_add E Y) Z ∧ measurable_wrt Z (pair_height_add E Y) := by
  classical
  have hs : Function.Surjective Z := proper_analytic_action_data.surjective one_point_weighted_sum_probabilistic_independence_bounds
  set f : Γ → Δ := fun a => E (Function.surjInv hs a) with hf
  have h_eq_to_matrix : ∀ ω, E ω = f (Z ω) := fun ω => h _ _ (Function.surjInv_eq hs (Z ω)).symm
  have hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.2 ⟨Z (Classical.arbitrary saturation_set)⟩
  have hΔ : 0 < Fintype.card Δ := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary saturation_set)⟩
  have last_component_5 : ∀ d, Fintype.card {a // f a = d} * Fintype.card Δ = Fintype.card Γ := by
    intro d
    have h1 : probability_x (fun ω => E ω = d) = 1 / Fintype.card Δ := hE.2 d
    have h_sum_elim_eq : (fun ω => E ω = d) = fun ω => f (Z ω) = d := funext fun ω => by rw [h_eq_to_matrix ω]
    rw [h_sum_elim_eq, probability_of_preimage one_point_weighted_sum_probabilistic_independence_bounds (fun a => f a = d), holomorphic_function.probability_x] at h1
    rw [Fintype.card_subtype]
    have card_pos_2 : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hΓ
    have h_witness_98 : (0 : ℝ) < Fintype.card Δ := by exact_mod_cast hΔ
    rw [div_eq_div_iff card_pos_2.ne' h_witness_98.ne', one_mul] at h1
    exact_mod_cast h1
  set m := Fintype.card Γ / Fintype.card Δ
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left hΔ.ne' (last_component_5 d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : Γ ≃ Δ × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd Δ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  refine ⟨m, fun ω => (Φ (Z ω)).2, ?_, ?_, ?_⟩
  · have hp : pair_height_add E (fun ω => (Φ (Z ω)).2) = fun ω => Φ (Z ω) := by
      funext ω
      exact Prod.ext (by rw [hΦ]; exact h_eq_to_matrix ω) rfl
    have hu : proper_analytic_action_data (pair_height_add E fun ω => (Φ (Z ω)).2) := by
      rw [hp]
      exact independent_family_measure.equiv_preserves_valid_config one_point_weighted_sum_probabilistic_independence_bounds Φ
    exact (indep_pair_iff_probabilistic_independence_bounds_3.1 hu).2.2
  · intro ω ω' hω
    have : E ω = E ω' := h _ _ hω
    simp only [pair_height_add, Prod.mk.injEq]
    exact ⟨this, by rw [hω]⟩
  · intro ω ω' hω
    simp only [pair_height_add, Prod.mk.injEq] at hω
    apply Φ.injective
    refine Prod.ext ?_ hω.2
    rw [hΦ, hΦ, ← h_eq_to_matrix, ← h_eq_to_matrix]
    exact hω.1

end additive_combinatorics_sieve.Cone
