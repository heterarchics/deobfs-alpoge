module
public import Proofs.derivation_height_nonvanishing
public import Proofs.alg_equiv_ring_lift

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem field_iso_from_ring_aut_extension {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (h_zero_locus_line : algebraic_dependence_transfer_derivation_height_main G) {E Ω₁ ι κ : Type} [Field E]
    [Field Ω₁] [CharZero Ω₁] [Algebra E Ω₁] [Fintype κ] (W : ι → Ω₁) (T' : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T' => W t) (m : ℕ) (hsize : ∀ i, bounded_dependence_with_constant m (fun t : T' => W t) (W i))
    (hcard : Fintype.card T' ≤ m) (hκ : Fintype.card κ ≤ m) (full_theorem_hypotheses_bundle : ι → E) (hspec : def_specialization E W full_theorem_hypotheses_bundle)
    (hrel : ∀ h : MvPolynomial ι ℤ, bounded_height_number_field_structure (G^[50] m) h → aeval full_theorem_hypotheses_bundle h = 0 → aeval W h = 0)
    (σ : E →+* E) (a b : κ → ι) (hab : ∀ j, full_theorem_hypotheses_bundle (b j) = σ (full_theorem_hypotheses_bundle (a j))) : structure_equivalence_under_substitution (W ∘ a) (W ∘ b) := by
  let B : alg_indep_data_algebraic_independence_bounding := { K := Ω₁, τ := T', y := fun t => W t, indep := hind }
  refine h_zero_locus_line B m κ (W ∘ a) ⟨hcard, hκ, fun j => hsize (a j)⟩ Ω₁ (W ∘ b) fun h hb h0 => ?_
  have h1 : aeval (full_theorem_hypotheses_bundle ∘ a) h = 0 := by
    have e1 : aeval W (MvPolynomial.map (algebraMap ℤ E) (rename a h)) = aeval (W ∘ a) h := by
      rw [aeval_map_algebraMap, aeval_rename]
    have e2 : aeval full_theorem_hypotheses_bundle (MvPolynomial.map (algebraMap ℤ E) (rename a h)) = aeval (full_theorem_hypotheses_bundle ∘ a) h := by
      rw [aeval_map_algebraMap, aeval_rename]
    rw [← e2]
    exact hspec _ (by rw [e1, h0])
  have h2 : aeval (full_theorem_hypotheses_bundle ∘ b) h = 0 := by
    have e : (full_theorem_hypotheses_bundle ∘ b) = fun j => σ.toIntAlgHom ((full_theorem_hypotheses_bundle ∘ a) j) := funext fun j => hab j
    rw [e, ← MvPolynomial.comp_aeval_apply]
    simp [h1]
  have h3 := hrel (rename b h) ((hb.mono (hG.lift_iterate_monotone (by norm_num : 1 ≤ 50) le_rfl)).rename b)
    (by rw [aeval_rename]; exact h2)
  rwa [aeval_rename] at h3

theorem exists_subset_norm_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (h_zero_locus_line : algebraic_dependence_transfer_derivation_height_main G) {E Ω₁ ι κ : Type} [Field E]
    [Field Ω₁] [IsAlgClosed Ω₁] [CharZero Ω₁] [Algebra E Ω₁] [Fintype κ] (W : ι → Ω₁) (T' : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T' => W t) (m : ℕ) (hsize : ∀ i, bounded_dependence_with_constant m (fun t : T' => W t) (W i))
    (hcard : Fintype.card T' ≤ m) (hκ : Fintype.card κ ≤ m) (full_theorem_hypotheses_bundle : ι → E) (hspec : def_specialization E W full_theorem_hypotheses_bundle)
    (hrel : ∀ h : MvPolynomial ι ℤ, bounded_height_number_field_structure (G^[50] m) h → aeval full_theorem_hypotheses_bundle h = 0 → aeval W h = 0)
    (σ : E ≃+* E) (a b : κ → ι) (hab : ∀ j, full_theorem_hypotheses_bundle (b j) = σ (full_theorem_hypotheses_bundle (a j))) :
    ∃ s : Ω₁ ≃+* Ω₁, ∀ j, s (W (a j)) = W (b j) :=
  exists_ring_equiv_mapping_points (W ∘ a) (W ∘ b)
    (field_iso_from_ring_aut_extension hG h_zero_locus_line W T' hind m hsize hcard hκ full_theorem_hypotheses_bundle hspec hrel σ a b hab)
    (field_iso_from_ring_aut_extension hG h_zero_locus_line W T' hind m hsize hcard hκ full_theorem_hypotheses_bundle hspec hrel σ.symm.toRingHom b a fun j => by
      rw [hab j]; simp)

end valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
