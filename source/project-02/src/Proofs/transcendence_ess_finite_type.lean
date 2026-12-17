import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Localization.Module

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.transcendence_basis_galois_fixed

open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

section Disjoint

variable {K M E ι ι' κ : Type*} [Field K] [Field M] [Field E] [Algebra K M] [Algebra M E]
  [Algebra K E] [IsScalarTower K M E]

theorem aeval_sum_alg_equiv_commute_transcendence_basis_galois_fixed (x : κ → M) (y : ι' → E) (p : MvPolynomial (ι' ⊕ κ) K) :
    aeval (Sum.elim y (algebraMap M E ∘ x)) p =
      aeval y (map (aeval x).toRingHom (sumAlgEquiv K ι' κ p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply K M E]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem linear_independent_preserved_under_extension (x : κ → M) (y : ι' → E) (hy : AlgebraicIndependent M y)
    (v : ι → M) (frame_derivative_formula : LinearIndependent (Algebra.adjoin K (Set.range x)) v) :
    LinearIndependent (Algebra.adjoin K (Set.range (Sum.elim y (algebraMap M E ∘ x))))
      (algebraMap M E ∘ v) := by
  classical
  rw [linearIndependent_iff'] at frame_derivative_formula ⊢
  intro s g hg j hj
  have hP : ∀ i, ∃ p : MvPolynomial (ι' ⊕ κ) K,
      aeval (Sum.elim y (algebraMap M E ∘ x)) p = (g i : E) := by
    intro i
    have h : (g i : E) ∈
        (aeval (R := K) (Sum.elim y (algebraMap M E ∘ x))).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (g i).2
    obtain ⟨q, hq⟩ := h
    exact ⟨q, hq⟩
  choose p hp using hP
  let Q : ι → MvPolynomial ι' M := fun i => map (aeval x).toRingHom (sumAlgEquiv K ι' κ (p i))
  have h_last_hyp : ∀ i, (g i : E) = aeval y (Q i) := fun i => by rw [← hp i, aeval_sum_alg_equiv_commute_transcendence_basis_galois_fixed]
  have hsum : aeval y (∑ i ∈ s, C (v i) * Q i) = aeval y (0 : MvPolynomial ι' M) := by
    simp only [map_sum, map_mul, aeval_C, map_zero, ← h_last_hyp]
    simpa [Subalgebra.smul_def, mul_comm] using hg
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ i ∈ s, C (v i) * Q i = 0 := hy hsum
  have h_good_pair : Q j = 0 := by
    ext m
    have hc : ∀ i, (Q i).coeff m ∈ Algebra.adjoin K (Set.range x) := by
      intro i
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨_, (coeff_map _ _ _).symm⟩
    have key := frame_derivative_formula s (fun i => ⟨(Q i).coeff m, hc i⟩) ?_ j hj
    · simpa using congrArg Subtype.val key
    · have h := congrArg (fun q : MvPolynomial ι' M => q.coeff m) house_zero_eq_zero_house_function_and_theta_polynomials
      simpa [coeff_sum, coeff_C_mul, Subalgebra.smul_def, mul_comm] using h
  apply Subtype.ext
  rw [h_last_hyp, h_good_pair, map_zero]
  rfl

end Disjoint

theorem essFiniteType_of_scalar_tower (K M E : Type*) [Field K] [Field M] [Field E] [Algebra K M]
    [Algebra M E] [Algebra K E] [IsScalarTower K M E] [Algebra.EssFiniteType K E] :
    Algebra.EssFiniteType K M := by
  classical
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K M
  obtain ⟨u, hu⟩ := exists_isTranscendenceBasis M E
  have : Finite t := finite_of_algebraicIndependent (L := E)
    (ht.1.map' (f := IsScalarTower.toAlgHom K M E) (algebraMap M E).injective)
  have hz := ht.sumElim_comp hu
  set z := Sum.elim ((↑) : u → E) (algebraMap M E ∘ ((↑) : t → M)) with z_def
  let F := IntermediateField.adjoin K (Set.range z)
  have : Algebra.IsAlgebraic F E := IntermediateField.isAlgebraic_adjoin_iff_top.mpr hz.isAlgebraic
  have : Algebra.EssFiniteType F E := Algebra.EssFiniteType.of_comp K F E
  have : Module.Finite F E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let L := IntermediateField.adjoin K (Set.range ((↑) : t → M))
  have hrank : Module.rank L M ≤ Module.finrank F E := by
    apply rank_le
    intro s hs
    have h1 : LinearIndependent (Algebra.adjoin K (Set.range ((↑) : t → M)))
        (fun i : s => (i : M)) :=
      (LinearIndependent.iff_fractionRing _ L).mpr hs
    have h2 := linear_independent_preserved_under_extension (K := K) _ _ hu.1 _ h1
    have h3 : LinearIndependent F (algebraMap M E ∘ fun i : s => (i : M)) :=
      (LinearIndependent.iff_fractionRing (Algebra.adjoin K (Set.range z)) F).mp h2
    simpa using h3.fintype_card_le_finrank
  have : Module.Finite L M :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  have : Algebra.EssFiniteType K L :=
    IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
  exact Algebra.EssFiniteType.comp K L M

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.transcendence_basis_galois_fixed
