import Proofs.transcendence_basis_transfer_2
set_option autoImplicit false

namespace transcendence_main_conjectures.delta_integrality_discriminant.V
open IntermediateField reduction_valuation_roth Submodule Set derivation_approximation_framework
theorem loc_scale (tag_of : derivation_approximation_framework.uniform_bounded_property) {k Ω ι κ : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [Fintype ι] [Fintype κ] (z : ι → Ω) (b : κ → Ω) (h : ∀ i, IsAlgebraic (adjoin k (range z)) (b i)) :
    ∃ d ≠ (0 : Ω), ∃ l, ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (O : ValuationSubring L), Over k O →
      O.valuation (algebraMap Ω L d) * ht (algebraMap Ω L ∘ b) O ≤ ht (algebraMap Ω L ∘ z) O ^ l := by
  obtain ⟨d, d0, l, H⟩ := tag_of k Ω ι κ z b h
  refine ⟨d, d0, l, fun L _ _ _ _ O o => ?_⟩
  generalize hf : algebraMap Ω L = f
  have e : (O.comap f).valuation.IsEquiv (O.valuation.comap f) := Valuation.isEquiv_iff_val_le_one.2 (((O.comap f).valuation_le_one_iff _).trans (O.valuation_le_one_iff _).symm)
  have H := H (O.comap f) fun c => ValuationSubring.mem_comap.2 (by rw [← hf, ← IsScalarTower.algebraMap_apply]; exact o c)
  obtain ⟨β, m, -, eβ⟩ := height_attained (b := z) (O := O.comap f)
  obtain ⟨a, m', -, idempotent_commutes_with_a⟩ := height_attained (b := f ∘ b) (O := O)
  have u : ∀ a ∈ insert 1 (range b), O.valuation (f d) * O.valuation (f a) ≤ ht (f ∘ z) O ^ l := fun a p => by
    have q : (O.comap f).valuation (d * a) ≤ (O.comap f).valuation (β ^ l) := by
      rw [map_mul, map_pow, eβ]
      refine le_trans (mul_le_mul' le_rfl ?_) H
      rcases p with rfl | ⟨i, rfl⟩
      exacts [(map_one _).trans_le (height_one_le_derivation_approximation_framework _ _), valuation_le_height _ _ i]
    have r := (e _ _).1 q
    rw [Valuation.comap_apply, Valuation.comap_apply, map_mul, map_mul, map_pow, map_pow] at r
    refine r.trans (pow_le_pow_left' ?_ l)
    rcases m with rfl | ⟨i, rfl⟩
    exacts [by rw [map_one, map_one]; exact height_one_le_derivation_approximation_framework _ _, valuation_le_height (f ∘ z) O i]
  rw [← idempotent_commutes_with_a]
  rcases m' with rfl | ⟨i, rfl⟩
  exacts [by simpa only [map_one] using u 1 (.inl rfl), u _ (.inr ⟨i, rfl⟩)]
theorem support_constraint (tag_of : derivation_approximation_framework.uniform_bounded_property) {k Ω R L τ κ I A : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Field L] [Algebra k Ω] [Algebra Ω R] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Finite A] {t : τ → Ω} {y : κ → R} {ι : I → R →ₐ[Ω] L} {w c l l' : ℕ} {b : Fin l → Ω} (z : Fin l' → Ω)
    (a : Algebra.IsAlgebraic (adjoin k (range z)) Ω) {g : A → L} (h : ∀ J, good_function_structure_probabilistic_independence_bounds k t y ι w c b (g J)) :
    ∃ (U : Submodule k L) (c' : ℕ), U.FG ∧ span Ω U = span Ω (range g) ∧ ∀ f ∈ U, good_function_structure_probabilistic_independence_bounds k t y ι w c' z f := by
  obtain ⟨d, d0, e, H⟩ := loc_scale (k := k) tag_of z b fun i => a.isAlgebraic _
  refine ⟨span k (range fun J => d ^ c • g J), e * c, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (le_antisymm (span_le.2 (range_subset_iff.2 fun J =>
    smul_mem _ _ (subset_span ⟨J, rfl⟩))) (span_le.2 (range_subset_iff.2 fun J => ?_))), fun f q => pred_extension_iff.1 (span_le.2 (range_subset_iff.2 fun J => pred_extension_iff.2 fun D teichmuller_rep_eval O o => ?_) q)⟩
  · rw [← inv_smul_smul₀ (pow_ne_zero c d0) (g J)]
    exact smul_mem _ _ (subset_span ⟨J, rfl⟩)
  · rw [Algebra.smul_def]
    refine (h J D teichmuller_rep_eval O o).smul ?_
    rw [map_pow, map_pow, ← mul_pow]
    exact (pow_le_pow_left' (H L O o.2) c).trans_eq (pow_mul _ _ _).symm
end transcendence_main_conjectures.delta_integrality_discriminant.V
