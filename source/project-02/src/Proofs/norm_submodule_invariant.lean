import Proofs.submodule_rank_pair_property
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.norm_invariant_submodule_bounds

open Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem bounded_height_implies_finite_dim {ν : ring_hom_data L t → V → ℝ≥0} {W : Submodule Ω V} (h : admissible_norm ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem exists_spectral_decomp {ν : ring_hom_data L t → V → ℝ≥0} {W : Submodule Ω V} [FiniteDimensional Ω W] {a ε : ℝ}
    (hε : 0 < ε) (ha : 0 ≤ a) (hW : ∀ W' ≤ W, volume_of_submodule ν W' ≤ 0) :
    ∃ U ≤ W, a * (finrank Ω W - finrank Ω U : ℝ) ≤ ε - volume_of_submodule ν W ∧ lipschitz_volume_bound ν U (a + ε) := by
  set S : Set ℝ := {x | ∃ U ≤ W, x = volume_of_submodule ν U + a * finrank Ω U}
  have kernel_nonzero : S.Nonempty := ⟨_, W, le_rfl, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨a * finrank Ω W, ?_⟩
    rintro x ⟨U, hU, rfl⟩
    have h1 := hW U hU
    have h2 : (finrank Ω U : ℝ) ≤ finrank Ω W := by exact_mod_cast Submodule.finrank_mono hU
    nlinarith
  have hmax : ∀ U' ≤ W, volume_of_submodule ν U' + a * finrank Ω U' ≤ sSup S := fun U' hU' =>
    le_csSup hbdd ⟨U', hU', rfl⟩
  obtain ⟨x, ⟨U, hU, rfl⟩, hx⟩ := exists_lt_of_lt_csSup kernel_nonzero (sub_lt_self (sSup S) hε)
  refine ⟨U, hU, ?_, ?_⟩
  · have h1 := hmax W le_rfl
    have h2 := hW U hU
    linarith
  · intro U' hU'
    have h1 := hmax U' (hU'.trans hU)
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    by_cases heq : finrank Ω U' = finrank Ω U
    · have : U' = U := Submodule.eq_of_le_of_finrank_eq hU' heq
      subst this
      simp
    · have hle : finrank Ω U' ≤ finrank Ω U := Submodule.finrank_mono hU'
      have hlt : (finrank Ω U' : ℝ) + 1 ≤ finrank Ω U := by exact_mod_cast lt_of_le_of_ne hle heq
      nlinarith

theorem drop_zero_rank_eq_one (ν : V → ℝ≥0) : ∀ (n : ℕ) (e : Fin n → V), n = 0 → atom_2 Ω ν e = 1 := by
  rintro n e rfl
  simp [atom_2]

theorem norm_bot_eq_zero (hA : combined_axioms_bundle) (hB : transcendental_extension_setup L t) (ν : ring_hom_data L t → V → ℝ≥0) :
    volume_of_submodule ν (⊥ : Submodule Ω V) = 0 := by
  have hM := hA.mean L Ω t hB
  have h : (fun b : ring_hom_data L t => neg_log (atom_2 Ω (ν b) (lift_to_extended_index (⊥ : Submodule Ω V)))) = 0 := by
    funext b
    rw [drop_zero_rank_eq_one _ _ _ (finrank_bot Ω V), valuation_one_eq_zero_reduced_basis_valuation]
    rfl
  unfold volume_of_submodule
  rw [h]
  exact hM.integral_axioms_2.zero_2

theorem norm_invariant_monotone_dominance (hA : combined_axioms_bundle) (hB : transcendental_extension_setup L t) {ν ν' : ring_hom_data L t → V → ℝ≥0} {W : Submodule Ω V}
    {a : ℝ} (hν : admissible_norm ν W) (hν' : admissible_norm ν' W) (hle : ∀ b, ∀ v ∈ W, ν' b v ≤ ν b v) (hN : lipschitz_volume_bound ν W a) :
    lipschitz_volume_bound ν' W a := by
  have hD := hA.degree L Ω t hB V V V
  have hM := hA.mean L Ω t hB
  intro W' hW'
  have hsub := hN W' hW'
  obtain ⟨s1, e1⟩ := hD.drop_eq ν ν' W hν hν'
  obtain ⟨s2, e2⟩ := hD.drop_eq ν ν' W' (hD.sub ν W W' hν hW') (hD.sub ν' W W' hν' hW')
  have hmono : step_mean (fun b => drop (ν b) (ν' b) W) ≤ step_mean (fun b => drop (ν b) (ν' b) W') := by
    refine hM.integral_axioms_2.mono hM.both s1 s2 fun b => ?_
    have h := (hA.norm Ω V V b.1).lattice_valuation_bound (ν b) (ν' b) W W' 1 (hν.1 b) (hν'.1 b) hW' one_pos
      (fun v frame_derivative_formula => by rw [one_mul]; exact hle b v frame_derivative_formula)
    simpa [valuation_one_eq_zero_reduced_basis_valuation] using h
  linarith

theorem optimal_center_energy_bound (hA : combined_axioms_bundle) (hB : transcendental_extension_setup L t) {ν : ring_hom_data L t → V → ℝ≥0} {W : Submodule Ω V}
    (hν : admissible_norm ν W) {a : ℝ} (h : ∀ v ∈ W, v ≠ 0 → norm_of_vector ν v ≤ a) : volume_of_submodule ν W ≤ finrank Ω W * a := by
  have hD := hA.degree L Ω t hB V V V
  have := bounded_height_implies_finite_dim hν
  by_cases hW : W = ⊥
  · subst hW
    rw [norm_bot_eq_zero hA hB, finrank_bot]
    simp
  · have hpos : (0 : ℝ) < finrank Ω W := by
      exact_mod_cast Nat.pos_of_ne_zero fun h0 => hW (Submodule.finrank_eq_zero.mp h0)
    have key : ∀ ε : ℝ, 0 < ε → volume_of_submodule ν W / finrank Ω W ≤ a + ε := by
      intro ε hε
      obtain ⟨v, frame_derivative_formula, cons_le_sum_pairs, hlv⟩ := hD.small ν W ε hν hW hε
      linarith [h v frame_derivative_formula cons_le_sum_pairs]
    have h2 : volume_of_submodule ν W / finrank Ω W ≤ a := le_of_forall_pos_le_add key
    rwa [div_le_iff₀ hpos, mul_comm] at h2

end bounded_height_framework.reduced_basis_valuation.Pair.norm_invariant_submodule_bounds
