module
public import Proofs.derivation_extension_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds

open Finset

private def count_unit_absolute_values {F Ξ : Type} [Field F] (w : AbsoluteValue F ℝ) {t : ℕ} (x : Ξ → F)
    (τ : Fin t → Ξ) : ℕ := by
  classical
  exact (univ.filter fun a => w (x (τ a)) = 1).card

private theorem unit_count_increases_on_update {F Ξ : Type} [Field F] (w : AbsoluteValue F ℝ) {t : ℕ}
    (x : Ξ → F) (τ : Fin t → Ξ) (a : Fin t) (f : Ξ) (h1 : w (x f) = 1)
    (h2 : w (x (τ a)) ≠ 1) : count_unit_absolute_values w x (Function.update τ a f) = count_unit_absolute_values w x τ + 1 := by
  classical
  have h_set_eq_singleton : (univ.filter fun b => w (x (Function.update τ a f b)) = 1) =
      insert a (univ.filter fun b => w (x (τ b)) = 1) := by
    ext b
    by_cases hb : b = a
    · subst hb; simp [h1]
    · simp [hb]
  unfold count_unit_absolute_values
  convert (congrArg Finset.card h_set_eq_singleton).trans
    (Finset.card_insert_of_notMem (by simp [h2])) using 2

theorem multivariate_valuation_optimization_main : multivariate_valuation_optimization := by
  intro F Ξ _ _ w t x j hj
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ, j σ ≠ 0 := Function.ne_iff.1 hj
  obtain ⟨μ, -, hμ⟩ := exists_max_image univ (fun τ => w (j τ)) ⟨σ, mem_univ _⟩
  obtain ⟨τ, h_tau_in_s, hτ⟩ := exists_max_image (univ.filter fun τ => w (j τ) = w (j μ))
    (count_unit_absolute_values w x) ⟨μ, by simp⟩
  have h_forall_z : w (j τ) = w (j μ) := (mem_filter.1 h_tau_in_s).2
  refine ⟨τ, ?_, fun a f => ⟨?_, fun h1 h2 => ?_⟩⟩
  · intro h0
    have hle := hμ σ (mem_univ _)
    rw [← h_forall_z, h0, map_zero] at hle
    exact absurd hle (not_le.2 (w.pos hσ))
  · rw [h_forall_z]
    exact hμ _ (mem_univ _)
  · by_contra hlt
    replace hlt := not_lt.1 hlt
    have heq : w (j (Function.update τ a f)) = w (j μ) :=
      le_antisymm (hμ _ (mem_univ _)) (h_forall_z ▸ hlt)
    have hc := hτ (Function.update τ a f) (mem_filter.2 ⟨mem_univ _, heq⟩)
    rw [unit_count_increases_on_update w x τ a f h1 h2] at hc
    omega

end bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
