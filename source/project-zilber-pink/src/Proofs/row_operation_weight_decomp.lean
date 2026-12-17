module

public import Proofs.lipschitz_sieve_bounds
public import Proofs.perm_homomorphism_commutes

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def decode_equiv {σ : Type} [DecidableEq σ] {m : ℕ} (i j : σ) (hij : i ≠ j) (s : ZMod m) :
    (σ → ZMod m) ≃ (σ → ZMod m) where
  toFun f := Function.update f i (f i + s * f j)
  invFun f := Function.update f i (f i - s * f j)
  left_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne h]
  right_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne h]

theorem row_operation_preserves_condition {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ τ₀ τ' : ℝ}
    {E : σ → saturation_set → ZMod m} {V V' : σ → saturation_set → ℤ} (hE : valid_modular_assignment τ E V) {i j : σ} (hij : i ≠ j) (u : ℤ)
    (h_prob_2 : probability_x (fun ω => V' i ω ≠ V i ω + u * V j ω) ≤ τ₀) (hV' : ∀ α, α ≠ i → V' α = V α)
    (hτ : 2 * τ + τ₀ ≤ τ') (g_nonzero_tau : 0 ≤ τ) : valid_modular_assignment τ' (update_add_multiple_additive_combinatorics_sieve E i j (u : ZMod m)) V' := by
  obtain ⟨hU, hpr⟩ := hE
  have h_tau0_nonneg : 0 ≤ τ₀ := le_trans (independent_family_measure.density_nonneg_equidistribution_zeta_properties_3 _) h_prob_2
  refine ⟨?_, fun α => ?_⟩
  · have h := independent_family_measure.equiv_preserves_valid_config hU (decode_equiv i j hij (u : ZMod m))
    convert h using 1
    funext ω α
    by_cases hα : α = i
    · subst hα; simp [update_add_multiple_additive_combinatorics_sieve, decode_equiv]
    · simp [update_add_multiple_additive_combinatorics_sieve, decode_equiv, Function.update_of_ne hα]
  · by_cases hα : α = i
    · subst hα
      have hsub : {ω | update_add_multiple_additive_combinatorics_sieve E α j (u : ZMod m) α ω ≠ real_span_lie m (V' α) ω} ⊆
          ({ω | E α ω ≠ real_span_lie m (V α) ω} ∪ {ω | E j ω ≠ real_span_lie m (V j) ω}) ∪
            {ω | V' α ω ≠ V α ω + u * V j ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push Not at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply hω
        simp only [update_add_multiple_additive_combinatorics_sieve, Function.update_self, real_span_lie] at h1 h2 ⊢
        rw [h1, h2, h3]
        push_cast
        ring
      calc probability_x (fun ω => update_add_multiple_additive_combinatorics_sieve E α j (u : ZMod m) α ω ≠ real_span_lie m (V' α) ω)
          ≤ e7_structure.real (({ω | E α ω ≠ real_span_lie m (V α) ω} ∪ {ω | E j ω ≠ real_span_lie m (V j) ω}) ∪
              {ω | V' α ω ≠ V α ω + u * V j ω}) := MeasureTheory.measureReal_mono hsub
        _ ≤ e7_structure.real ({ω | E α ω ≠ real_span_lie m (V α) ω} ∪ {ω | E j ω ≠ real_span_lie m (V j) ω}) +
              e7_structure.real {ω | V' α ω ≠ V α ω + u * V j ω} := MeasureTheory.measureReal_union_le _ _
        _ ≤ (e7_structure.real {ω | E α ω ≠ real_span_lie m (V α) ω} + e7_structure.real {ω | E j ω ≠ real_span_lie m (V j) ω}) +
              e7_structure.real {ω | V' α ω ≠ V α ω + u * V j ω} := by
            gcongr; exact MeasureTheory.measureReal_union_le _ _
        _ ≤ (τ + τ) + τ₀ := by
            gcongr
            · exact hpr α
            · exact hpr j
            · exact h_prob_2
        _ ≤ τ' := by linarith
    · have h1 : update_add_multiple_additive_combinatorics_sieve E i j (u : ZMod m) α = E α := by
        simp [update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hα]
      rw [h1, hV' α hα]
      exact (hpr α).trans (by linarith)

theorem main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} [Fintype σ]
    (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → saturation_set → ZMod ((P : ℕ) ^ n)) :
    w.cone_module_from_family P n a E = (w.core P).core_morphism_map (Cone.cone_module_from_family (w.sys P h) n a fun ω α => E α ω) := by
  simp only [main_construction_data_additive_combinatorics_sieve.cone_module_from_family, main_construction_data_additive_combinatorics_sieve.span_membership_set, dite_eq_left, h, Cone.cone_module_from_family]
  rw [core_linear_map]

end additive_combinatorics_sieve
