import Proofs.transcendence_bound
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.computable_transcendence_bounds
open IntermediateField GT Set MvPolynomial
theorem up {p q : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop} {c : ℕ → ℕ} (cc : Computable c) (lc : ∀ σ, σ ≤ c σ) (h : uniform_degree_bound_scheme p)
    (i : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N B : ℕ) (K : Set k) (X : Set (Fin N → k)), N ≤ σ → p (c σ) B K X → q σ B K X) : uniform_degree_bound_scheme q := by
  obtain ⟨G, cG, hG⟩ := h
  exact ⟨_, cG.comp cc, fun k _ _ _ σ N l t a K r X bound_card_product_function_space => i k σ N _ _ X l (hG k (c σ) N (l.trans (lc σ)) t a K (r.trans (Nat.cast_le.2 (lc σ))) X (step_indicator_diff_orthogonal_pair_lattice_steps (lc σ) bound_card_product_function_space))⟩
theorem prod_type_decidable : transcendence_main_conjectures.uniform_valuation_realizable := by
  intro le and_of_pred rational_units_to_U_map co
  obtain ⟨c, cc, lc, hc⟩ := F_b_relation le
  have on : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ) (X : Set (Fin N → k)) e, N ≤ σ → derivation_approximation_framework.field_data.valuation_dominance_condition_main_multivariable_approximation e X → surjective_pair_condition (c σ) X := by
    rintro k _ _ _ σ N X e l ⟨L, _, _, ξ, a, b, W, h1, -, -, h4, h5, gt⟩
    have s : W ≤ adjoin k (range ξ) := h4.le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => div_mem (eval_analytic_at _) (eval_analytic_at _)))
    exact ⟨L, inferInstance, inferInstance, ξ, W, h1, s, h5, hc σ N l ξ W.val (fun w => s w.2) gt⟩
  refine ⟨up cc lc and_of_pred ?_, up cc lc rational_units_to_U_map ?_, up cc lc co ?_⟩
  · rintro k _ _ _ σ N B K X l h ⟨e, d⟩
    exact h (on k σ N X e l d)
  · rintro k _ _ _ σ N B K X l ⟨Z, a, b, h⟩
    exact ⟨Z, a, b, fun Y m => ⟨(h Y m).1, (h Y m).2.1, fun e d => (h Y m).2.2 (on k σ N Y e l d)⟩⟩
  · intro k _ _ _ σ N B K X l h g
    exact h fun L _ _ ξ v => hc σ N l ξ (adjoin k (range ξ)).val (fun w => w.2) (g L ξ v)
end transcendence_main_conjectures.computable_transcendence_bounds
