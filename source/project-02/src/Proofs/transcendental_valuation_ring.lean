import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_extension

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace valuation_ring_intersection_cone_result

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem transcendental_element_represents_all (t : Ω) (ht : Transcendental K t) (htop : IntermediateField.adjoin K {t} = ⊤)
    (x : Ω) (hx : ∀ V : ValuationSubring Ω, (∀ a, algebraMap K Ω a ∈ V) → t ∈ V → x ∈ V) :
    ∃ P : Polynomial K, Polynomial.aeval t P = x := by
  have hinj : Function.Injective (Polynomial.aeval (R := K) t) :=
    transcendental_iff_injective.mp ht
  let S : Subalgebra K Ω := (Polynomial.aeval t).range
  have : IsIntegrallyClosed S :=
    IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective (Polynomial.aeval t) hinj).toRingEquiv
  have : FaithfulSMul S Ω :=
    (faithfulSMul_iff_algebraMap_injective S Ω).mpr Subtype.val_injective
  have : IsFractionRing S Ω := by
    refine IsFractionRing.of_field S Ω fun z => ?_
    have hz : z ∈ IntermediateField.adjoin K {t} := by rw [htop]; trivial
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff K z).mp hz
    exact ⟨⟨_, r, rfl⟩, ⟨_, s, rfl⟩, hrs⟩
  have hS : IsIntegrallyClosedIn S Ω :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn Ω).mp inferInstance
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have hxS : x ∉ S.toSubring := fun h => by
    obtain ⟨P, hP⟩ := h
    exact kernel_nonzero P hP
  have : IsIntegrallyClosedIn S.toSubring Ω := hS
  obtain ⟨V, h_surj_9, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxS
  refine hxV (hx V (fun a => h_surj_9 ?_) (h_surj_9 ?_))
  · exact ⟨Polynomial.C a, by simp⟩
  · exact ⟨Polynomial.X, by simp⟩

end valuation_ring_intersection_cone_result

theorem valuation_ring_intersection_cone_result : element_representation_property := by
  intro K Ω _ _ _ u hu
  have hinj : Function.Injective (Polynomial.aeval (R := K) u) :=
    transcendental_iff_injective.mp hu
  refine ⟨fun K₀ P hP i => ?_, fun htop f e hf => ?_⟩
  · have : IsScalarTower K₀ K Ω := inferInstance
    have hle : Subfield.closure (insert u (algebraMap K Ω '' K₀)) ≤
        (IntermediateField.adjoin K₀ {u}).toSubfield := by
      refine Subfield.closure_le.mpr ?_
      rintro y (hy | ⟨k, hk, rfl⟩)
      · exact hy ▸ IntermediateField.mem_adjoin_simple_self K₀ u
      · exact IntermediateField.algebraMap_mem _ (⟨k, hk⟩ : K₀)
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff K₀ _).mp (hle hP)
    rw [← Polynomial.aeval_map_algebraMap K u r, ← Polynomial.aeval_map_algebraMap K u s] at hrs
    by_cases hs : Polynomial.aeval u (s.map (algebraMap K₀ K)) = 0
    · rw [hs, div_zero, ← map_zero (Polynomial.aeval (R := K) u)] at hrs
      rw [hinj hrs]
      simp
    · have hs' : s.map (algebraMap K₀ K) ≠ 0 := fun h => hs (by rw [h, map_zero])
      have hmul : P * s.map (algebraMap K₀ K) = r.map (algebraMap K₀ K) := by
        apply hinj
        rw [map_mul, hrs, div_mul_cancel₀ _ hs]
      have hP' : P = (r / s).map (algebraMap K₀ K) := by
        rw [Polynomial.map_div, ← hmul, mul_div_cancel_right₀ _ hs']
      rw [hP', Polynomial.coeff_map]
      exact ((r / s).coeff i).2
  · obtain ⟨A, hA⟩ := valuation_ring_intersection_cone_result.transcendental_element_represents_all u hu htop f (fun V hK huV => (hf V hK).1 huV)
    have hu0 : u ≠ 0 := hu.ne_zero
    have frame_derivative_formula : Transcendental K u⁻¹ := fun h => hu (by simpa using h.inv)
    have adjoin_eq_top_2 : IntermediateField.adjoin K {u⁻¹} = ⊤ := by
      refine top_le_iff.mp (htop ▸ IntermediateField.adjoin_simple_le_iff.mpr ?_)
      simpa using IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self K u⁻¹)
    obtain ⟨C, hC⟩ := valuation_ring_intersection_cone_result.transcendental_element_represents_all u⁻¹ frame_derivative_formula adjoin_eq_top_2 (f / u ^ e) (fun V hK h_v_exists => by
      by_cases huV : u ∈ V
      · rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem ((hf V hK).1 huV) (pow_mem h_v_exists e)
      · exact (hf V hK).2 huV)
    refine ⟨A, ?_, hA⟩
    by_contra hd
    push Not at hd
    set d := A.natDegree with iterated_deriv_eq
    have : Invertible u := invertibleOfNonzero hu0
    have h1 := Polynomial.eval₂_reflect_mul_pow (algebraMap K Ω) u d A le_rfl
    rw [invOf_eq_inv, ← Polynomial.aeval_def, ← Polynomial.aeval_def, hA] at h1
    have coeff_zero_injective : Function.Injective (Polynomial.aeval (R := K) u⁻¹) :=
      transcendental_iff_injective.mp frame_derivative_formula
    have ceiling_quotient_formula : Polynomial.aeval u⁻¹ (Polynomial.reflect d A) = f * u⁻¹ ^ d := by
      rw [← h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hu0, one_pow, mul_one]
    have degree_formula_local_embedding_approximation : Polynomial.aeval u⁻¹ (C * Polynomial.X ^ (d - e)) = f * u⁻¹ ^ d := by
      rw [map_mul, hC, map_pow, Polynomial.aeval_X, div_eq_mul_inv, ← inv_pow, mul_assoc,
        ← pow_add]
      congr 2
      omega
    have h3 := congrArg (fun p => Polynomial.coeff p 0) (coeff_zero_injective (ceiling_quotient_formula.trans degree_formula_local_embedding_approximation.symm))
    simp only [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le d), Nat.sub_zero,
      Polynomial.coeff_mul_X_pow'] at h3
    simp only [show ¬ d - e ≤ 0 by omega, ite_false] at h3
    have h_poly_coeff_nonneg : A ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at iterated_deriv_eq; omega
    exact h_poly_coeff_nonneg (Polynomial.leadingCoeff_eq_zero.mp h3)

end bounded_height_framework.height_bound_conjectures_2.Cone
