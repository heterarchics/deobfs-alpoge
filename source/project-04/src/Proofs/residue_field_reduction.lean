import Mathlib
import Proofs.prime_not_divides_prod

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial E291425
noncomputable section

open Classical in
def residue_field_map_reduction_valuation_roth {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (a : Ω) : IsLocalRing.ResidueField W :=
  if h : a ∈ W then IsLocalRing.residue W ⟨a, h⟩ else 0

def residue_compatible_with_algebra_map {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q) (W : ValuationSubring Ω) {Ω' : Type}
    [Field Ω'] [Algebra (residue_field_of_valuation_subring_reduction_valuation_roth V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω') : Prop :=
  ∀ a : dual_algebraic_closure_Q, a ∈ V → algebraMap dual_algebraic_closure_Q Ω a ∈ W ∧ φ (residue_field_map_reduction_valuation_roth W (algebraMap dual_algebraic_closure_Q Ω a)) = algebraMap (residue_field_of_valuation_subring_reduction_valuation_roth V) Ω' (reduce_coeff V a)

def valuation_point_condition (S : graded_system dual_algebraic_closure_Q) {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q) (W : ValuationSubring Ω)
    (u : S.ι → Ω) : Prop :=
  (∀ i, u i ∈ W) ∧ ∀ P : MvPolynomial S.ι dual_algebraic_closure_Q, (∀ m, P.coeff m ∈ V) → (W.valuation (aeval u P) < 1 ↔ reduce_polynomial V P ∈ reduction_ideal S V)

theorem residue_field_map_eq_residue {Ω : Type} [Field Ω] (W : ValuationSubring Ω) {a : Ω} (h : a ∈ W) :
    residue_field_map_reduction_valuation_roth W a = IsLocalRing.residue W ⟨a, h⟩ := by
  simp [residue_field_map_reduction_valuation_roth, h]

theorem residue_hom_commutes_with_polynomial_eval {σ Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q) (W : ValuationSubring Ω) {Ω' : Type}
    [Field Ω'] [Algebra (residue_field_of_valuation_subring_reduction_valuation_roth V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω') (hφ : residue_compatible_with_algebra_map V W φ) (u : σ → Ω)
    (hu : ∀ i, u i ∈ W) (P : MvPolynomial σ dual_algebraic_closure_Q) (hP : ∀ m, P.coeff m ∈ V) :
    φ (residue_field_map_reduction_valuation_roth W (aeval u P)) = aeval (fun i => φ (residue_field_map_reduction_valuation_roth W (u i))) (reduce_polynomial V P) := by
  classical
  have hc : ∀ m, algebraMap dual_algebraic_closure_Q Ω (P.coeff m) ∈ W := fun m => (hφ _ (hP m)).1
  let x : W := ∑ m ∈ P.support,
    (⟨algebraMap dual_algebraic_closure_Q Ω (P.coeff m), hc m⟩ : W) * ∏ i ∈ m.support, (⟨u i, hu i⟩ : W) ^ m i
  have hx : (x : Ω) = aeval u P := by
    rw [aeval_def, eval₂_eq]
    rw [← W.subtype_apply x, map_sum]
    simp only [W.subtype_apply, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
  have hres : residue_field_map_reduction_valuation_roth W (aeval u P) = IsLocalRing.residue W x := by
    rw [← hx]
    exact residue_field_map_eq_residue W x.2
  rw [hres, reduce_polynomial, map_sum]
  simp only [map_sum, map_mul, map_prod, map_pow, aeval_monomial, Finsupp.prod]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← residue_field_map_eq_residue W (hc m), (hφ _ (hP m)).2]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [residue_field_map_eq_residue W (hu i)]

theorem reduction_coeff_commutes {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q)
    (m : σ →₀ ℕ) : (reduce_polynomial V P).coeff m = reduce_coeff V (P.coeff m) := by
  classical
  simp only [reduce_polynomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm]
    simp only [reduce_coeff, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem surjectivity_of_reduction_on_polynomials {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (Q : MvPolynomial σ (residue_field_of_valuation_subring_reduction_valuation_roth V)) :
    ∃ P : MvPolynomial σ dual_algebraic_closure_Q, (∀ m, P.coeff m ∈ V) ∧ reduce_polynomial V P = Q := by
  obtain ⟨P₀, hP₀⟩ := map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective Q
  refine ⟨map V.subtype P₀, fun m => ?_, ?_⟩
  · rw [coeff_map]
    exact (P₀.coeff m).2
  · ext m
    rw [reduction_coeff_commutes, coeff_map, ← hP₀, coeff_map]
    simp only [reduce_coeff, ValuationSubring.subtype_apply, SetLike.coe_mem, ↓reduceDIte]

theorem valuation_point_induces_specialization (S : graded_system dual_algebraic_closure_Q) {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q) (h : reduction_data_reduction_valuation_roth S V)
    (W : ValuationSubring Ω) {Ω' : Type} [Field Ω'] [Algebra (residue_field_of_valuation_subring_reduction_valuation_roth V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω')
    (hφ : residue_compatible_with_algebra_map V W φ) (u : S.ι → Ω) (hu : valuation_point_condition S V W u) : (reduced_formal_scheme S V h).span_relation_weighted_sum_generators (fun i => φ (residue_field_map_reduction_valuation_roth W (u i))) := by
  obtain ⟨hiff_2, hiff⟩ := hu
  have key : ∀ Q, aeval (fun i : S.ι => φ (residue_field_map_reduction_valuation_roth W (u i))) Q = 0 ↔ Q ∈ reduction_ideal S V := by
    intro Q
    obtain ⟨P, prime_lift, rfl⟩ := surjectivity_of_reduction_on_polynomials V Q
    have hmem : aeval u P ∈ W := by
      rw [aeval_def]
      exact eval₂_mem (fun m _ => (hφ _ (prime_lift m)).1) hiff_2
    rw [← hiff P prime_lift, ← residue_hom_commutes_with_polynomial_eval V W φ hφ u hiff_2 P prime_lift, map_eq_zero_iff φ φ.injective]
    simp only [residue_field_map_reduction_valuation_roth, hmem, ↓reduceDIte]
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  ext Q
  exact key Q

