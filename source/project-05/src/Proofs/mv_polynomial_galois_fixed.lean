module
public import Proofs.valuation_poly_annihilation
public import Proofs.galois_descent_equiv

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.galois_torsion_and_derivations
open bounded_height_framework.V.algebraic_independence_bounding MvPolynomial gluing_data_structure_derivation_height_main

theorem mv_polynomial_map_id_on_coeffs {E n : Type} [CommRing E] (τ : E →+* E) {V : Finset E} (hτ : ∀ t ∈ V, τ t = t)
    {q : MvPolynomial n E} (hq : ∀ α, q.coeff α ∈ V) : map τ q = q := by
  ext α
  rw [coeff_map, hτ _ (hq α)]

theorem aeval_map_preserves_vanishing {E L n : Type} [Field E] [Field L] [Algebra E L] {s : Finset (MvPolynomial n E)}
    {V : Finset E} (hV : ∀ q ∈ s, ∀ α, q.coeff α ∈ V) {b : n → L}
    (hs : ∀ (L' : Type) [Field L'] [Algebra E L'] (x : n → L'), (∀ q ∈ s, aeval x q = 0) ↔ def_specialization E b x)
    (τ : E →+* E) (hτ : ∀ t ∈ V, τ t = t) (q : MvPolynomial n E) (hq : aeval b q = 0) :
    aeval b (map τ q) = 0 := by
  have e : ∀ p : MvPolynomial n E,
      @aeval E L n _ _ ((algebraMap E L).comp τ).toAlgebra b p = aeval b (map τ p) := fun p => by
    show eval₂ ((algebraMap E L).comp τ) b p = _
    rw [aeval_def, eval₂_map]
  have hb : ∀ p ∈ s, aeval b p = 0 := (hs L b).2 fun p hp => hp
  have h := (@hs L _ ((algebraMap E L).comp τ).toAlgebra b).1 fun p hp => by
    rw [e, mv_polynomial_map_id_on_coeffs τ hτ (hV p hp)]
    exact hb p hp
  rw [← e]
  exact h q hq

theorem aeval_rep_vanishes_iff {S : number_field_setup} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    {P : S.G.pointed_stalk_hom L} {x : Fin (S.r + 1) → L} (h : P.compatibility_condition_extension_data_boundedness x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  have := pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset (σ := fun _ : Unit => q) (fun _ => ⟨e, hq⟩) h
  exact ⟨fun h0 => this.1 (fun _ => h0) (), fun h0 => this.2 (fun _ => h0) ()⟩

theorem existence_of_finite_generating_set {G : ℕ → ℕ} (h_param_scheme : polynomial_characterization_of_relation G) {S : number_field_setup} {m : ℕ} {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.pointed_stalk_hom L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L}
    {T : Finset (Fin (S.r + 1))} (hδ : S.good_tuple_condition_transcendence_setup m δ o b T) (hm : 2 * (S.r + 1) ≤ m) :
    ∃ V : Finset S.E, bounded_finset_derivation_height_main (G m) V ∧ ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, τ t = t) →
      ∀ x, x ∈ S.frobenius_twisted_vector δ ↔ S.base_tag_true τ x ∈ S.frobenius_twisted_vector δ := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨-, hb, hind, hsize⟩ := hδ
  have hcard : Fintype.card (Fin (S.r + 1)) + Fintype.card T ≤ m := by
    have hT := T.card_le_univ
    simp only [Fintype.card_fin, Fintype.card_coe] at hT ⊢
    omega
  obtain ⟨V, s, hV, -, hs, h_k_g_snd⟩ := h_param_scheme m (Fin (S.r + 1)) T S.E L (fun t : T => b t) b hcard hind hsize
  have hK : ∀ σ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, σ t = t) → ∀ q, aeval b q = 0 →
      aeval b (map (σ : S.E →+* S.E) q) = 0 := fun σ hσ q hq =>
    aeval_map_preserves_vanishing (fun q hq => (hs q hq).2) h_k_g_snd (σ : S.E →+* S.E) (fun t ht => hσ t ht) q hq
  refine ⟨V, hV, fun τ hτ x => ?_⟩
  have hτ' : ∀ t ∈ V, τ.symm t = t := fun t ht => by
    rw [AlgEquiv.symm_apply_eq, hτ t ht]
  have hx := equivariant_polynomial_map.equiv_preserves_representation S τ x
  constructor
  · intro hl q e hq h0
    have h1 := hK τ.symm hτ' q ((aeval_rep_vanishes_iff hb hq).1 h0)
    have h2 := hl _ e (hq.map _) ((aeval_rep_vanishes_iff hb (hq.map _)).2 h1)
    refine (aeval_rep_vanishes_iff hx hq).2 ?_
    rw [← equivariant_polynomial_map.map_map_symm_eq_id S τ q, equivariant_polynomial_map.aeval_map_equiv_commutes, h2, map_zero]
  · intro hl q e hq h0
    have h1 := hK τ hτ q ((aeval_rep_vanishes_iff hb hq).1 h0)
    have h2 := hl _ e (hq.map _) ((aeval_rep_vanishes_iff hb (hq.map _)).2 h1)
    rw [aeval_rep_vanishes_iff hx (hq.map _), equivariant_polynomial_map.aeval_map_equiv_commutes] at h2
    simpa using h2

end valuation_height_bounds_4.derivation_height_main.galois_torsion_and_derivations
