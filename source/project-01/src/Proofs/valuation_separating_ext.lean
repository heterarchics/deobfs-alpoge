module
public import Proofs.valuation_residue_field
public import Proofs.separating_extension_prop
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual IsLocalRing valuation_residue_field modular_ring_type
open scoped NNReal

namespace independence_valuation_equivalence

theorem valuation_unit_bound_separating_extensions_and_derivations {X : Type} [Field X] [Algebra dual_algebraic_closure_Q X] {s : ultrametric_data} {v : Valuation X ℝ≥0} {g : ℕ}
    {U : Fin g → X} (hG : kahler_metric_condition s.v v U) (i : Fin g) : v (U i) ≤ 1 := by
  have := hG (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X', if_pos rfl, map_one] at this
  exact this.le

theorem valuation_compatibility_instance {X : Type} [Field X] [Algebra dual_algebraic_closure_Q X] (s : ultrametric_data) (v : Valuation X ℝ≥0)
    (hc : ∀ c, v (algebraMap dual_algebraic_closure_Q X c) = s.v c) {g : ℕ} (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1)
    (hG : kahler_metric_condition s.v v U) :
    letI := residue_field_map_algebra_instance s v hc
    AlgebraicIndependent (residue_field_of_valuation_subring_valuation_subring_residue_field s) (residue_tuple v U hU) := by
  letI := residue_field_map_algebra_instance s v hc
  rw [algebraicIndependent_iff]
  intro Q hQ
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ residue_surjective Q
  by_contra kernel_nonzero
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 kernel_nonzero
  rw [MvPolynomial.coeff_map, Ne, valuation_residue_field.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties, not_lt] at hd
  have ratio_le_sum_cross := aeval_valuation_equals_one s v U hG P (le_antisymm (P.coeff d).2 hd)
  rw [← multivariate_polynomial_valuation_bound_valuation_subring_residue_field s v hc U hU P ratio_le_sum_cross.le, valuation_residue_field.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties] at hQ
  exact absurd ratio_le_sum_cross (ne_of_lt hQ)

theorem algebraic_independence_residue_field {E Ω : Type} [Field E] [Field Ω] (w : Valuation Ω ℝ≥0) (f : E →+* Ω) {g : ℕ}
    (t : Fin g → Ω) (ht : ∀ i, w (t i) ≤ 1)
    (h : letI := residue_field_comap_algebra w f
      AlgebraicIndependent (ResidueField (w.comap f).valuationSubring) (residue_tuple w t ht)) :
    letI := f.toAlgebra; kahler_metric_condition (w.comap f) w t := by
  letI := residue_field_comap_algebra w f
  letI := f.toAlgebra
  intro P
  by_cases hP : P = 0
  · simp [hP]
  obtain ⟨c, Q, hc0, hPQ, d, hd⟩ := valuation_subring_residue_2.content_scalable_factorization (w.comap f) P hP
  have hcoe : ((MvPolynomial.eval₂ (valuation_subring_map w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) Q :
      w.valuationSubring) : Ω) = MvPolynomial.aeval t (Q.map (w.comap f).valuationSubring.subtype) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype (valuation_subring_map w f) _ Q
  have hres : residue _ (MvPolynomial.eval₂ (valuation_subring_map w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) Q) =
      MvPolynomial.aeval (residue_tuple w t ht) (Q.map (residue _)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  have complex_sign_to_zmod2 : w (MvPolynomial.aeval t (Q.map (w.comap f).valuationSubring.subtype)) = 1 := by
    rw [← hcoe]
    refine valuation_residue_field.nonzero_residue_implies_val_eq_one w _ fun h0 => ?_
    rw [hres] at h0
    have h1 := (algebraicIndependent_iff.1 h) _ h0
    have h2 := congrArg (fun p : MvPolynomial (Fin g) (ResidueField (w.comap f).valuationSubring) => p.coeff d) h1
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [valuation_residue_field.residue_eq_zero_iff_val_lt_one_valuation_residue_field_properties, hd] at h2
    exact lt_irrefl _ h2
  have hcoeff : ∀ d', w.comap f (P.coeff d') = w.comap f c * w.comap f (Q.coeff d' : E) := fun d' => by
    rw [hPQ, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, map_mul] <;> rfl
  conv_lhs => rw [hPQ, map_mul, MvPolynomial.aeval_C, map_mul, complex_sign_to_zmod2, mul_one]
  show w.comap f c = P.support.sup fun d => w.comap f (P.coeff d)
  refine le_antisymm (Finset.le_sup_of_le (b := d) ?_ ?_) (Finset.sup_le fun d' _ => ?_)
  · rw [MvPolynomial.mem_support_iff]
    intro h0
    have := hcoeff d
    rw [hd, mul_one, h0, map_zero] at this
    exact hc0 ((Valuation.zero_iff _).1 this.symm)
  · rw [hcoeff, hd, mul_one]
  · rw [hcoeff]
    exact mul_le_of_le_one_right zero_le (Q.coeff d').2

end independence_valuation_equivalence

open independence_valuation_equivalence in
public theorem separating_extension_property_holds : independence_valuation_equivalence.separating_extension_property := by
  intro F E Ω _ _ _ _ _ _ a b s w hw g g' T T' hT' hG
  letI := residue_field_map_algebra_instance s w hw.1
  letI := residue_field_comap_algebra w (b : E →+* Ω)
  have hAB : ∀ i, w (Fin.append (a ∘ T) (b ∘ T') i) ≤ 1 := valuation_unit_bound_separating_extensions_and_derivations hG
  have hA : ∀ i, w ((a ∘ T) i) ≤ 1 := fun i => by simpa using hAB (Fin.castAdd g' i)
  have hB : ∀ i, w ((b ∘ T') i) ≤ 1 := fun i => hT'.frame.mem i
  have approx_comap_prop : kahler_metric_condition s.v w (b ∘ T') := fun P => by
    have := DFunLike.congr_fun (MvPolynomial.comp_aeval T' b) P
    rw [AlgHom.comp_apply] at this
    rw [show MvPolynomial.aeval (b ∘ T') P = b (MvPolynomial.aeval T' P) from this.symm]
    exact hT'.gauss_norm P
  have hsum : AlgebraicIndependent (residue_field_of_valuation_subring_valuation_subring_residue_field s)
      (Sum.elim (residue_tuple w (a ∘ T) hA) (residue_tuple w (b ∘ T') hB)) := by
    have := (valuation_compatibility_instance s w hw.1 _ hAB hG).comp (Sum.elim (Fin.castAdd g') (Fin.natAdd g))
      finSumFinEquiv.injective
    convert this using 1
    ext (i | j)
    · dsimp only [residue_tuple, Sum.elim_inl, Function.comp_apply]
      congr 1; exact Subtype.ext (by simp)
    · dsimp only [residue_tuple, Sum.elim_inr, Function.comp_apply]
      congr 1; exact Subtype.ext (by simp)
  set L₀ := IntermediateField.adjoin (residue_field_of_valuation_subring_valuation_subring_residue_field s) (Set.range (residue_tuple w (b ∘ T') hB))
  have l_nonneg : AlgebraicIndependent L₀ (residue_tuple w (a ∘ T) hA) :=
    IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 hsum).2
  have sep : ∀ r : (w.comap (b : E →+* Ω)).valuationSubring,
      IsIntegral L₀ (algebraMap (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (ResidueField w.valuationSubring) (residue _ r)) := by
    intro r
    obtain ⟨q, hq, h0, h1⟩ := hT'.separating_polynomial_def r r.2
    have := separable_polynomial_valuation_criterion s w hw.1 (b ∘ T') hB approx_comap_prop (x := (b : E →+* Ω) r) r.2 (q.map (b : E →+* Ω))
      (fun i => by
        rw [Polynomial.coeff_map]
        exact (Subfield.closure_le.2 (by
            rintro _ ⟨j, rfl⟩
            exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) :
          Subfield.closure (Set.range T') ≤
            (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (b ∘ T'))).toSubfield.comap (b : E →+* Ω)) (hq i).1)
      (fun i => by rw [Polynomial.coeff_map]; exact (hq i).2)
      (by rw [Polynomial.eval_map, Polynomial.eval₂_hom]; exact h0)
      (by rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom]; exact h1)
    rw [show algebraMap (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring)
      (residue _ r) = residue _ (valuation_subring_map w (b : E →+* Ω) r) from ResidueField.map_residue _ _]
    exact this.isIntegral
  haveI : Algebra.IsAlgebraic L₀ (IntermediateField.adjoin L₀ (Set.range (algebraMap
      (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring)))) :=
    IntermediateField.isAlgebraic_adjoin (by
      rintro _ ⟨y, rfl⟩
      obtain ⟨r, rfl⟩ := residue_surjective y
      exact sep r)
  have hS := l_nonneg.extendScalars (IntermediateField.adjoin L₀ (Set.range (algebraMap
      (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring))))
  have hκ : AlgebraicIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (residue_tuple w (a ∘ T) hA) := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    let φ := (algebraMap (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
      (ResidueField w.valuationSubring)).codRestrict (IntermediateField.adjoin L₀ (Set.range (algebraMap
        (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring))))
      fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩
    have hφ : (algebraMap (IntermediateField.adjoin L₀ (Set.range (algebraMap
        (ResidueField (w.comap (b : E →+* Ω)).valuationSubring) (ResidueField w.valuationSubring))))
        (ResidueField w.valuationSubring)).comp φ = algebraMap _ _ := RingHom.ext fun _ => rfl
    have h0 : MvPolynomial.aeval (residue_tuple w (a ∘ T) hA) (Q.map φ) = 0 := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hφ, ← MvPolynomial.aeval_def]; exact hQ
    exact MvPolynomial.map_injective φ φ.injective (by rw [(algebraicIndependent_iff.1 hS) _ h0, map_zero])
  exact algebraic_independence_residue_field w (b : E →+* Ω) (a ∘ T) hA hκ

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
