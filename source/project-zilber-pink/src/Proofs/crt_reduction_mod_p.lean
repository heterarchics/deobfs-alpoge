module
public import Proofs.p_adic_cone_construction
public import Proofs.independence_factorization

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem surjective_pairing {E₁ E₂ : saturation_set → ZMod (p ^ n)} (h : proper_analytic_action_data (pair_height_add E₁ E₂)) (x y : ZMod (p ^ n)) :
    ∃ ω, E₁ ω = x ∧ E₂ ω = y := by
  obtain ⟨ω, hω⟩ := proper_analytic_action_data.surjective h (x, y)
  simp only [pair_height_add, Prod.mk.injEq] at hω
  exact ⟨ω, hω.1, hω.2⟩

theorem matrix_action_decomposition_cone_evaluation_decomposition (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    (E₁ E₂ : saturation_set → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    ∃ α β γ δ : ZMod (p ^ n),
      (∀ ω, linear_combination_of_evaluations (g 0) ![E₁, E₂] ω = α * one_point_linear_combo E₁ E₂ v ω + β * one_point_swap_combo E₁ E₂ v ω) ∧
      (∀ ω, linear_combination_of_evaluations (g 1) ![E₁, E₂] ω = γ * one_point_linear_combo E₁ E₂ v ω + δ * one_point_swap_combo E₁ E₂ v ω) ∧
      IsUnit (α * δ - β * γ) := by
  rw [Matrix.det_fin_two] at hg
  induction v using OnePoint.rec with
  | infty =>
    refine ⟨g 0 1, g 0 0, g 1 1, g 1 0, fun ω => ?_, fun ω => ?_, ?_⟩
    · simp [linear_combination_of_evaluations, one_point_linear_combo, one_point_swap_combo, Fin.sum_univ_two]
      ring
    · simp [linear_combination_of_evaluations, one_point_linear_combo, one_point_swap_combo, Fin.sum_univ_two]
      ring
    · have : g 0 1 * g 1 0 - g 0 0 * g 1 1 = -(g 0 0 * g 1 1 - g 0 1 * g 1 0) := by ring
      rw [this]
      exact hg.neg
  | coe s =>
    refine ⟨g 0 0, g 0 1 - g 0 0 * (s.val : ZMod (p ^ n)), g 1 0, g 1 1 - g 1 0 * (s.val : ZMod (p ^ n)),
      fun ω => ?_, fun ω => ?_, ?_⟩
    · simp [linear_combination_of_evaluations, one_point_linear_combo, one_point_swap_combo, Fin.sum_univ_two]
      ring
    · simp [linear_combination_of_evaluations, one_point_linear_combo, one_point_swap_combo, Fin.sum_univ_two]
      ring
    · have : g 0 0 * (g 1 1 - g 1 0 * (s.val : ZMod (p ^ n))) - (g 0 1 - g 0 0 * (s.val : ZMod (p ^ n))) * g 1 0 =
          g 0 0 * g 1 1 - g 0 1 * g 1 0 := by ring
      rw [this]
      exact hg

theorem teichmuller_char_zero (x : ZMod (p ^ n)) : distribution_concentration_property p 0 x = (x.val : ZMod p) := by
  simp [distribution_concentration_property]

theorem nonzero_mod_p_implies_unit (x : ZMod (p ^ n)) (hx : distribution_concentration_property p 0 x ≠ 0) : IsUnit x := by
  rw [teichmuller_char_zero] at hx
  have hp : p.Prime := Fact.out
  have hnd : ¬ p ∣ x.val := fun h => hx ((ZMod.natCast_eq_zero_iff x.val p).2 h)
  have hcop : Nat.Coprime x.val (p ^ n) :=
    Nat.Coprime.pow_right n ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd))
  have := (ZMod.isUnit_iff_coprime x.val (p ^ n)).2 hcop
  rwa [ZMod.natCast_zmod_val] at this

theorem zero_mod_p_divisible_by_p (x : ZMod (p ^ n)) (hx : distribution_concentration_property p 0 x = 0) : ∃ k : ZMod (p ^ n), x = (p : ZMod (p ^ n)) * k := by
  rw [teichmuller_char_zero] at hx
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff x.val p).1 hx
  refine ⟨(k : ZMod (p ^ n)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hk]
  push_cast
  rfl

end additive_combinatorics_sieve.Cone
