module

public import Proofs.automorphism_energy

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.injective_lifting_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation

variable {D : Type} [Fintype D] [DecidableEq D]

theorem exists_injective_lifting {Θ Γ : Type} [Fintype Θ] [DecidableEq Θ] [Fintype Γ] [DecidableEq Γ] (W : product_finite_type → Θ)
    (hW : uniform_random_variable W) (h : Θ → Γ) (hH : uniform_random_variable (fun o => h (W o))) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (C : Θ → Ξ), uniform_random_variable (shifted_pair (fun o => h (W o)) (fun o => C (W o))) ∧
      Function.Injective (fun θ => (h θ, C θ)) := by
  classical
  have last_component_7 : ∀ c : Γ, Fintype.card {t // h t = c} * Fintype.card Γ = Fintype.card Θ := by
    intro c
    have h1 := independent_family_measure.probability_of_preimage hW (fun t => h t = c)
    rw [hH.2 c] at h1
    simp only [gl_index_type.probability_x] at h1
    have hG : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos_iff.2 ⟨c⟩
    have hT : (Fintype.card Θ : ℝ) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h1
      exact (one_div_pos.2 hG).ne' h1
    have h2 : (Fintype.card {t // h t = c} : ℝ) * Fintype.card Γ = Fintype.card Θ := by
      field_simp at h1
      rw [h1, mul_comm, Fintype.card_subtype]
      convert rfl
    exact_mod_cast h2
  have hk : ∀ c : Γ, Fintype.card {t // h t = c} = Fintype.card Θ / Fintype.card Γ := fun c =>
    (Nat.div_eq_of_eq_mul_left (Fintype.card_pos_iff.2 ⟨c⟩) (last_component_7 c).symm).symm
  let e : Θ ≃ Γ × Fin (Fintype.card Θ / Fintype.card Γ) :=
    (Equiv.sigmaFiberEquiv h).symm.trans
      ((Equiv.sigmaCongrRight fun c => Fintype.equivFinOfCardEq (hk c)).trans
        (Equiv.sigmaEquivProd _ _))
  have he : ∀ θ, (e θ).1 = h θ := fun θ => rfl
  refine ⟨Fin (Fintype.card Θ / Fintype.card Γ), inferInstance, fun θ => (e θ).2, ?_, ?_⟩
  · have hU := independent_family_measure.indep_equiv_map hW e
    convert hU using 1
    funext o
    exact Prod.ext (he (W o)).symm rfl
  · intro a b hab
    apply e.injective
    exact Prod.ext ((he a).trans ((congrArg Prod.fst hab).trans (he b).symm)) (congrArg Prod.snd hab)

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.injective_lifting_existence

end
