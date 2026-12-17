import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.unramified_frobenius_abelian

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem finite_field_cardinality_bound {F : Type} [Field F] {q : ℕ} (hq : 1 < q)
    (h : ∀ y : F, y ^ q = y) : Finite F ∧ Nat.card F ≤ q := by
  classical
  set P : Polynomial F := Polynomial.X ^ q - Polynomial.X with hP
  have kernel_nonzero : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hq
  have hmem : ∀ y : F, y ∈ P.roots.toFinset := by
    intro y
    rw [Multiset.mem_toFinset, Polynomial.mem_roots kernel_nonzero, Polynomial.IsRoot.def, hP]
    simp [h y]
  have hinj : Function.Injective (fun y : F => (⟨y, hmem y⟩ : {z // z ∈ P.roots.toFinset})) :=
    fun a b hab => congrArg Subtype.val hab
  refine ⟨Finite.of_injective _ hinj, ?_⟩
  calc Nat.card F ≤ Nat.card {z // z ∈ P.roots.toFinset} := Nat.card_le_card_of_injective _ hinj
    _ = P.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
    _ = q := FiniteField.X_pow_card_sub_X_natDegree_eq F hq


private theorem inertia_trivial_transitive {K E L : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L] (Q : Ideal (𝓞 L)) (h : Q.inertia Gal(L/K) = ⊥) :
    Q.inertia Gal(L/E) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  have hg' : g.restrictScalars K ∈ Q.inertia Gal(L/K) := by
    rw [Ideal.mem_inertia] at hg ⊢
    intro x
    exact hg x
  rw [h, Subgroup.mem_bot] at hg'
  exact AlgEquiv.restrictScalars_injective K (hg'.trans rfl)

private theorem ramification_preserved_under_restriction {K E L : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L] [IsGalois K L] [IsGalois E L] {p : Ideal (𝓞 K)}
    (h_diff_det_hyp : ¬ has_ramification_above K L p) (Y : Ideal (𝓞 E)) (hY : Y.under (𝓞 K) = p) :
    ¬ has_ramification_above E L Y := by
  rintro ⟨Q, hQ, h_commute_9, kernel_nonzero⟩
  have hQp : Q.under (𝓞 K) = p := by
    rw [← Ideal.under_under (B := 𝓞 E), h_commute_9, hY]
  have := hQ
  exact kernel_nonzero (inertia_trivial_transitive Q (inertia_trivial_unramified_artin_l_frobenius h_diff_det_hyp Q hQp))


private theorem residue_field_card_equality {K E L : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L] [IsGalois K L] (σ : Gal(L/K)) (hfix : ∀ x : E, σ (algebraMap E L x) = algebraMap E L x)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) = Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) := by
  classical
  set q := Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) with hq
  have : Finite (𝓞 K ⧸ Q.under (𝓞 K)) := AlgHom.IsArithFrobAt.finite_quotient hσ
  have hXm : (Q.under (𝓞 E)).IsMaximal := Ideal.IsMaximal.under (𝓞 E) Q
  have pm_intertwining : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
  have integral_valued_implies_bounded_denominator : 1 < q := Finite.one_lt_card
  have bounded_integral_power_and_root : ∀ y : 𝓞 E ⧸ Q.under (𝓞 E), y ^ q = y := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 := hσ (algebraMap (𝓞 E) (𝓞 L) x)
    have h2 : MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ (algebraMap (𝓞 E) (𝓞 L) x) =
        algebraMap (𝓞 E) (𝓞 L) x := by
      apply RingOfIntegers.ext
      have hc : ((algebraMap (𝓞 E) (𝓞 L) x : 𝓞 L) : L) = algebraMap E L (x : E) := by
        change algebraMap (𝓞 L) L (algebraMap (𝓞 E) (𝓞 L) x) = _
        rw [← IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 E) E L]
      change σ ((algebraMap (𝓞 E) (𝓞 L) x : 𝓞 L) : L) = ((algebraMap (𝓞 E) (𝓞 L) x : 𝓞 L) : L)
      rw [hc, hfix]
    rw [h2, ← map_pow, ← map_sub] at h1
    rw [← map_pow, Ideal.Quotient.eq]
    have h3 : x - x ^ q ∈ Q.under (𝓞 E) := h1
    rw [← neg_sub]
    exact (Q.under (𝓞 E)).neg_mem h3
  let _ : Field (𝓞 E ⧸ Q.under (𝓞 E)) := Ideal.Quotient.field _
  have hfin := finite_field_cardinality_bound (F := 𝓞 E ⧸ Q.under (𝓞 E)) integral_valued_implies_bounded_denominator bounded_integral_power_and_root
  apply le_antisymm hfin.2
  rw [hq, ← Ideal.under_under (B := 𝓞 E) Q]
  have : Finite (𝓞 E ⧸ Q.under (𝓞 E)) := hfin.1
  exact Nat.card_le_card_of_injective
    (Ideal.quotientMap (Q.under (𝓞 E)) (algebraMap (𝓞 K) (𝓞 E)) le_rfl)
    Ideal.quotientMap_injective

theorem abelian_frobenius_relative_norm {K L' : Type} [Field K] [NumberField K] [Field L'] [NumberField L']
    [Algebra K L'] [IsGalois K L'] (hab : ∀ a b : Gal(L'/K), a * b = b * a)
    (H : Subgroup Gal(L'/K)) {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (h_diff_det_hyp : ¬ has_ramification_above K L' p)
    (hF : main_conclusion_under_induction K L' p ∈ H) (P' : Ideal (𝓞 L')) [P'.IsMaximal] (hP' : P'.under (𝓞 K) = p) :
    Ideal.relNorm (𝓞 K) (P'.under (𝓞 (IntermediateField.fixedField H))) = p ∧
      ¬ has_ramification_above (IntermediateField.fixedField H) L' (P'.under (𝓞 (IntermediateField.fixedField H))) ∧
      (main_conclusion_under_induction (IntermediateField.fixedField H) L'
        (P'.under (𝓞 (IntermediateField.fixedField H)))).restrictScalars K = main_conclusion_under_induction K L' p := by
  have hσ : IsArithFrobAt (𝓞 K) (main_conclusion_under_induction K L' p) P' := unramified_frobenius_is_arith_frob hab hp h_diff_det_hyp P' hP'
  have hfix : ∀ x : IntermediateField.fixedField H,
      main_conclusion_under_induction K L' p (algebraMap (IntermediateField.fixedField H) L' x) =
        algebraMap (IntermediateField.fixedField H) L' x :=
    fun x => (IntermediateField.mem_fixedField_iff H _).mp x.2 _ hF
  have hcard := residue_field_card_equality (E := IntermediateField.fixedField H) (main_conclusion_under_induction K L' p) hfix P' hσ
  have opaque_X_property_from_group_data : P'.inertia Gal(L'/K) = ⊥ := inertia_trivial_unramified_artin_l_frobenius h_diff_det_hyp P' hP'
  have h_pow_bound_27 : (P'.under (𝓞 (IntermediateField.fixedField H))).under (𝓞 K) = p := by
    rw [Ideal.under_under, hP']
  refine ⟨?_, ramification_preserved_under_restriction h_diff_det_hyp _ h_pow_bound_27, ?_⟩
  · have : (P'.under (𝓞 (IntermediateField.fixedField H))).LiesOver p := ⟨h_pow_bound_27.symm⟩
    obtain ⟨s, hs⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime
      (P'.under (𝓞 (IntermediateField.fixedField H))) p
    have h1 := Ideal.absNorm_relNorm (𝓞 K) (𝓞 (IntermediateField.fixedField H)) (P'.under (𝓞 (IntermediateField.fixedField H)))
    rw [hs, map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, hcard, hP'] at h1
    have : Finite (𝓞 K ⧸ p) := hP' ▸ AlgHom.IsArithFrobAt.finite_quotient hσ
    have integral_valued_implies_bounded_denominator : 1 < Nat.card (𝓞 K ⧸ p) := Finite.one_lt_card
    have hs1 : s = 1 := Nat.pow_right_injective integral_valued_implies_bounded_denominator (by simpa using h1)
    rw [hs, hs1, pow_one]
  · let τ : Gal(L'/IntermediateField.fixedField H) :=
      AlgEquiv.ofRingEquiv (f := (main_conclusion_under_induction K L' p).toRingEquiv) hfix
    have hτ : τ.restrictScalars K = main_conclusion_under_induction K L' p := AlgEquiv.ext fun _ => rfl
    have h_galois_comm : ∀ a b : Gal(L'/IntermediateField.fixedField H), a * b = b * a :=
      fun a b => AlgEquiv.restrictScalars_injective K (hab (a.restrictScalars K) (b.restrictScalars K))
    have tau_fixes_f : IsArithFrobAt (𝓞 (IntermediateField.fixedField H)) τ P' := by
      intro x
      rw [hcard]
      exact hσ x
    rw [arith_frob_eq_frobenius h_galois_comm P' (inertia_trivial_transitive P' opaque_X_property_from_group_data) τ tau_fixes_f]
    exact hτ

end

end artin_l_frobenius

end invariant_function_structure
