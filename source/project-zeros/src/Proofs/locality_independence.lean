module
public import Proofs.zmod_tuple_bijections
public import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.independence_and_locality_preservation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem sum_elim_family_construction {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (X₀ : product_finite_type → lifted_state 𝓔 N) (D : product_finite_type → (is_norm_on_R2 κ m → ZMod N₁)) (B' : product_finite_type → ultrametric_germ_davenport (κ := κ) Q)
    (h : uniform_random_variable (fun o => (X₀ o, D o, B' o))) :
    uniform_random_variable (shifted_pair B' (fun o => shift_modular (X₀ o) (D o))) ∧
    Loc X₀ ∧ Loc D ∧ Loc B' ∧ Loc (fun o => shift_by_integer_modulus 1 (B' o) (X₀ o)) ∧
    Indep (shifted_pair X₀ D) B' ∧ Indep X₀ (shifted_pair (fun o => shift_by_integer_modulus 1 (B' o) (X₀ o)) D) ∧
    measurable_wrt (shifted_pair (fun o => shift_by_integer_modulus 1 (B' o) (X₀ o)) X₀) (shifted_pair B' X₀) ∧
    measurable_wrt (shifted_pair B' X₀) (shifted_pair (fun o => shift_by_integer_modulus 1 (B' o) (X₀ o)) X₀) := by
  classical
  have hL : Loc (fun o => (X₀ o, D o, B' o)) := h.1
  have h_rk_apply : ∀ (b : ultrametric_germ_davenport (κ := κ) Q) (x : lifted_state 𝓔 N), shift_by_integer_modulus (-1) (shift_by_integer_modulus 1 b x) x = b := by
    intro b x
    funext α
    simp only [shift_by_integer_modulus]
    push_cast
    ring
  have h_remaining_cond : ∀ (b : ultrametric_germ_davenport (κ := κ) Q) (x : lifted_state 𝓔 N), shift_by_integer_modulus 1 (shift_by_integer_modulus (-1) b x) x = b := by
    intro b x
    funext α
    simp only [shift_by_integer_modulus]
    push_cast
    ring
  let e₁ : lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod N₁) × ultrametric_germ_davenport (κ := κ) Q ≃
      (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) × (is_norm_on_R2 κ m → ZMod N₁) :=
    { toFun := fun p => ((p.2.2, shift_modular p.1 p.2.1), p.2.1)
      invFun := fun q => ((q.1.2.1, fun α => q.1.2.2 α - ((q.2 α).val : ZMod N)), q.2, q.1.1)
      left_inv := by
        rintro ⟨⟨e, r⟩, d, b⟩
        show ((e, fun α => r α + ((d α).val : ZMod N) - ((d α).val : ZMod N)), d, b) = ((e, r), d, b)
        simp only [add_sub_cancel_right]
      right_inv := by
        rintro ⟨⟨b, ⟨e, r⟩⟩, d⟩
        show ((b, (e, fun α => r α - ((d α).val : ZMod N) + ((d α).val : ZMod N))), d) = ((b, (e, r)), d)
        simp only [sub_add_cancel] }
  have h1 : uniform_random_variable (shifted_pair (shifted_pair B' (fun o => shift_modular (X₀ o) (D o))) D) := indep_equiv_map h e₁
  let e₂ : lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod N₁) × ultrametric_germ_davenport (κ := κ) Q ≃
      lifted_state 𝓔 N × ultrametric_germ_davenport (κ := κ) Q × (is_norm_on_R2 κ m → ZMod N₁) :=
    { toFun := fun p => (p.1, shift_by_integer_modulus 1 p.2.2 p.1, p.2.1)
      invFun := fun q => (q.1, q.2.2, shift_by_integer_modulus (-1) q.2.1 q.1)
      left_inv := by
        rintro ⟨x, d, b⟩
        show (x, d, shift_by_integer_modulus (-1) (shift_by_integer_modulus 1 b x) x) = (x, d, b)
        rw [h_rk_apply]
      right_inv := by
        rintro ⟨x, c, d⟩
        show (x, shift_by_integer_modulus 1 (shift_by_integer_modulus (-1) c x) x, d) = (x, c, d)
        rw [h_remaining_cond] }
  have h2 : uniform_random_variable (shifted_pair X₀ (shifted_pair (fun o => shift_by_integer_modulus 1 (B' o) (X₀ o)) D)) := indep_equiv_map h e₂
  have h3 : uniform_random_variable (shifted_pair (shifted_pair X₀ D) B') := indep_equiv_map h (Equiv.prodAssoc _ _ _).symm
  refine ⟨indep_fst h1, Loc.pair_relation_base hL (fun _ _ hh => congrArg Prod.fst hh),
    Loc.pair_relation_base hL (fun _ _ hh => congrArg (fun p => p.2.1) hh),
    Loc.pair_relation_base hL (fun _ _ hh => congrArg (fun p => p.2.2) hh),
    Loc.pair_relation_base hL (fun _ _ hh => congrArg (fun p => shift_by_integer_modulus 1 p.2.2 p.1) hh),
    (indep_pair_iff_probabilistic_independence_bounds_3.1 h3).2.2, (indep_pair_iff_probabilistic_independence_bounds_3.1 h2).2.2, ?_, ?_⟩
  · intro ω ω' hh
    simp only [shifted_pair, Prod.mk.injEq] at hh ⊢
    exact ⟨by rw [hh.1, hh.2], hh.2⟩
  · intro ω ω' hh
    simp only [shifted_pair, Prod.mk.injEq] at hh ⊢
    refine ⟨?_, hh.2⟩
    rw [← h_rk_apply (B' ω) (X₀ ω), hh.1, hh.2, h_rk_apply]

end spectral_character_approximation.Filter.independence_and_locality_preservation
