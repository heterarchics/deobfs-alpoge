import Proofs.submodule_rank_pair_property
import Proofs.paired_linear_independence

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.pair_linear_independent_valuation

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
variable {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

theorem galois_extension_maps_into_larger {N N' : finite_intermediate_fields L t} (hN : N.1 ≤ N'.1) (hG : IsGalois L⟮t⟯ N'.1)
    (σ : Ω ≃ₐ[L⟮t⟯] Ω) {c : Ω} (hc : c ∈ N.1) : σ c ∈ N'.1 := by
  have := hG
  have h := AlgEquiv.restrictNormal_commutes σ N'.1 ⟨c, hN hc⟩
  simp only [IntermediateField.algebraMap_apply] at h
  rw [← h]
  exact SetLike.coe_mem _

theorem galois_automorphism_fixes_larger_field {N' : finite_intermediate_fields L t} (γ : Ω ≃ₐ[N'.1] Ω) {c : Ω} (hc : c ∈ N'.1) : γ c = c := by
  have h := γ.commutes ⟨c, hc⟩
  simpa using h

theorem well_defined_on_agreement_pair_linear_independent_valuation {N N' : finite_intermediate_fields L t} (σ : Ω ≃ₐ[L⟮t⟯] Ω) (hN : N.1 ≤ N'.1)
    (hσ : ∀ c ∈ N.1, σ c ∈ N'.1) {b b' : ring_hom_data L t} (h : ∀ c ∈ N'.1, b'.1 c = b.1 c) :
    galois_invariant_weight N σ b' = galois_invariant_weight N σ b := by
  have hu : b'.stdBasis_x N = b.stdBasis_x N := by
    unfold ring_hom_data.stdBasis_x
    congr 1
    ext s
    constructor <;> rintro ⟨hs, w, hw, hl⟩ <;> refine ⟨hs, w, hw, ?_⟩
    · rwa [h w (hN hw)] at hl
    · rwa [h w (hN hw)]
  have hc : (∀ c ∈ N.1, b'.1 (σ c) = b'.1 c) ↔ ∀ c ∈ N.1, b.1 (σ c) = b.1 c := by
    constructor <;> intro H c hc
    · rw [← h _ (hσ c hc), ← h _ (hN hc)]
      exact H c hc
    · rw [h _ (hσ c hc), h _ (hN hc)]
      exact H c hc
  unfold galois_invariant_weight
  split_ifs with h₁ h₂ h₂
  · exact hu
  · exact absurd (hc.mp h₁) h₂
  · exact absurd (hc.mpr h₂) h₁
  · rfl

theorem membership_transfer_under_galois {N N' : finite_intermediate_fields L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω} {j : V ≃+ V'} {ν : ring_hom_data L t → V → ℝ≥0}
    {ν' : ring_hom_data L t → V' → ℝ≥0} {e : Fin r → V} (hN : N.1 ≤ N'.1) (hσ : ∀ c ∈ N.1, σ c ∈ N'.1)
    (h_semiconj_of_real : ∀ (c : Ω) v, j (c • v) = σ c • j v) (he : LinearIndependent Ω e)
    (poly_subst_rename : LinearIndependent Ω (j ∘ e)) (hν : number_field_p_adic_transfer N' ν e) (hν' : number_field_p_adic_transfer N' ν' (j ∘ e))
    (γ : Ω ≃ₐ[N'.1] Ω) {b b' : ring_hom_data L t} (hm : b.row_op_closed_property γ b') (x y : Fin r → Ω)
    (hp : (∑ i, x i • e i, ∑ i, y i • (j ∘ e) i) ∈ pair_test_set N σ j ν ν' e b') :
    (∑ i, γ (x i) • e i, ∑ i, γ (y i) • (j ∘ e) i) ∈ pair_test_set N σ j ν ν' e b := by
  have h_log_height_bound_14 : ∀ c ∈ N'.1, b'.1 c = b.1 c := fun c hc => by rw [hm c, galois_automorphism_fixes_larger_field γ hc]
  have injective_mod_p := well_defined_on_agreement_pair_linear_independent_valuation σ hN hσ h_log_height_bound_14
  have h1 : ν b (∑ i, γ (x i) • e i) = ν b' (∑ i, x i • e i) := (hν γ b b' hm x).symm
  have h2 : ν' b (∑ i, γ (y i) • (j ∘ e) i) = ν' b' (∑ i, y i • (j ∘ e) i) := (hν' γ b b' hm y).symm
  simp only [pair_test_set, lattice_span_set, Set.mem_union, Set.mem_ofPred_eq] at hp ⊢
  rw [h1, h2, ← injective_mod_p]
  rcases hp with ⟨⟨g, hg, hx⟩, hy, hb1, hb2⟩ | ⟨-, -, hle⟩
  · left
    have hxg : x = g := linear_indep_coeff_unique he hx
    have hjs : j (∑ i, x i • e i) = ∑ i, σ (x i) • (j ∘ e) i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => h_semiconj_of_real _ _
    have hyx : y = fun i => σ (x i) := linear_indep_coeff_unique poly_subst_rename (hy.trans hjs)
    have h_alpha_coord_eq : ∀ i, x i ∈ N.1 := fun i => by rw [hxg]; exact hg i
    have hγx : ∀ i, γ (x i) = x i := fun i => galois_automorphism_fixes_larger_field γ (hN (h_alpha_coord_eq i))
    have gamma_fixes_y : ∀ i, γ (y i) = y i := fun i => by
      rw [hyx]
      exact galois_automorphism_fixes_larger_field γ (hσ _ (h_alpha_coord_eq i))
    simp only [hγx, gamma_fixes_y]
    exact ⟨⟨g, hg, hx⟩, hy, hb1, hb2⟩
  · right
    exact ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), hle⟩

theorem span_covers_both_module {N N' : finite_intermediate_fields L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω} {j : V ≃+ V'} {ν : ring_hom_data L t → V → ℝ≥0}
    {ν' : ring_hom_data L t → V' → ℝ≥0} {e : Fin r → V} (hN : N.1 ≤ N'.1) (hσ : ∀ c ∈ N.1, σ c ∈ N'.1)
    (h_semiconj_of_real : ∀ (c : Ω) v, j (c • v) = σ c • j v) (he : LinearIndependent Ω e)
    (poly_subst_rename : LinearIndependent Ω (j ∘ e)) (hν : number_field_p_adic_transfer N' ν e) (hν' : number_field_p_adic_transfer N' ν' (j ∘ e))
    (h_deformation : ∀ b, Submodule.span Ω (pair_test_set N σ j ν ν' e b) = both Ω j e) :
    number_field_p_adic_transfer N' (pair_norm_function N σ j ν ν' e) (pair_append_embedding j e) := by
  have hsub : ∀ b, pair_test_set N σ j ν ν' e b ⊆ Submodule.span Ω (Set.range (pair_append_embedding j e)) :=
    fun b p hp => by
      rw [pair_span_eq_both, ← h_deformation b]
      exact Submodule.subset_span hp
  have hmem : ∀ b (a : Fin (r + r) → Ω),
      ∑ i, a i • pair_append_embedding j e i ∈ Submodule.span Ω (pair_test_set N σ j ν ν' e b) := fun b a => by
    rw [h_deformation b, ← pair_span_eq_both]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have homogeneous_component_preserved_under_move : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (b b' : ring_hom_data L t), b.row_op_closed_property γ b' → ∀ a : Fin (r + r) → Ω,
      ∑ i, a i • pair_append_embedding j e i ∈ pair_test_set N σ j ν ν' e b' →
        ∑ i, γ (a i) • pair_append_embedding j e i ∈ pair_test_set N σ j ν ν' e b := by
    intro γ b b' hm a ha
    rw [pair_sum_cast_nat_add_decomposition] at ha ⊢
    exact membership_transfer_under_galois hN hσ h_semiconj_of_real he poly_subst_rename hν hν' γ hm _ _ ha
  have hle : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (b b' : ring_hom_data L t), b.row_op_closed_property γ b' → ∀ a : Fin (r + r) → Ω,
      pair_norm_function N σ j ν ν' e b (∑ i, γ (a i) • pair_append_embedding j e i) ≤
        pair_norm_function N σ j ν ν' e b' (∑ i, a i • pair_append_embedding j e i) :=
    fun γ b b' hm a => by
      have hb : ∀ x, b'.1 x = b.1 (γ x) := hm
      have hl := pair_linear_independent_pair_linear_independent_valuation he poly_subst_rename
      have h3 := homogeneous_component_preserved_under_move γ b b' hm
      have h4 := hmem b' a
      have h5 := hsub b'
      have key := valuation_inequality_via_ring_hom_pair_linear_independent_valuation (G := Ω ≃ₐ[N'.1] Ω) γ hb hl h5 h3 a h4
      exact key
  intro γ b b' hm a
  apply le_antisymm
  · have hm' : b'.row_op_closed_property γ.symm b := fun x => by rw [hm, AlgEquiv.apply_symm_apply]
    have h := hle γ.symm b' b hm' fun i => γ (a i)
    have hs : ∑ i, γ.symm ((fun i => γ (a i)) i) • pair_append_embedding j e i = ∑ i, a i • pair_append_embedding j e i :=
      Finset.sum_congr rfl fun i _ => by simp only [AlgEquiv.symm_apply_apply]
    exact (congrArg (pair_norm_function N σ j ν ν' e b') hs.symm).trans_le h
  · exact hle γ b b' hm a

end bounded_height_framework.reduced_basis_valuation.Pair.pair_linear_independent_valuation
