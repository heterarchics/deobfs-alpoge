module
public import Proofs.field_derivations_construction

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization
open MvPolynomial bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization.def_main_prop bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization.Field

variable {S : System} {lead : S.B → S.σ}

theorem minimal_prime_quotient_algebra_map (hl : S.lead_is_section lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)) [p.IsPrime]
    [CharZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))]
    (hp : p ∈ ((relation_ideal S) lead).minimalPrimes) (hΔ : (jacobian_matrix_of_relations S).det ∉ p) :
    (field_structure_field_structure_evaluation S) lead p ((algebraMap (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p)
      (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))).comp (Ideal.Quotient.mk p)) where
  lead_is_section_2 := hl
  minimal := hp
  h_jacobian_det_ne_zero := hΔ
  ker r := by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  fraction_ring_representation y := by
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p) hb, h⟩

def minimal_prime_specialization_data (hl : S.lead_is_section lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (hp : p ∈ ((relation_ideal S) lead).minimalPrimes) (hΔ : (jacobian_matrix_of_relations S).det ∉ p) : S.auxiliary_polynomial_system_height_bound_transcendence lead :=
  haveI : p.IsPrime := hp.1.1
  haveI := algebraRat.charZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))
  (minimal_prime_quotient_algebra_map hl p hp hΔ).make_instance

theorem minimal_prime_specialization_extension (hl : S.lead_is_section lead) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (hp : p ∈ ((relation_ideal S) lead).minimalPrimes) (hΔ : (jacobian_matrix_of_relations S).det ∉ p) {F : Type} [Field F]
    [CharZero F] (x : S.σ ⊕ S.ν → F) (hx : p ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)) :
    ∃ φ : Algebra.adjoin ℚ (Set.range (minimal_prime_specialization_data hl p hp hΔ).X) →ₐ[ℚ] F,
      ∀ l, φ ((minimal_prime_specialization_data hl p hp hΔ).gen l) = x l :=
  have : p.IsPrime := hp.1.1
  have := algebraRat.charZero (FractionRing (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ p))
  (minimal_prime_quotient_algebra_map hl p hp hΔ).algebra_adjoin_extension x hx

end bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization

namespace bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence
open MvPolynomial bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization.def_main_prop bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization.Field

theorem maximal_irreducible_components : minimal_prime_specialization := by
  intro S lead hl
  let T : Set (Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)) :=
    {p | p ∈ ((relation_ideal S) lead).minimalPrimes ∧ (jacobian_matrix_of_relations S).det ∉ p}
  have hT : T.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).subset fun p hp => hp.1
  have := hT.to_subtype
  let e : Fin (Nat.card T) ≃ T := (Finite.equivFin T).symm
  refine ⟨Nat.card T, fun j => minimal_prime_specialization_data hl (e j).1 (e j).2.1 (e j).2.2, ?_⟩
  intro F _ _ x v hx hn
  have hI : (relation_ideal S) lead ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F) := by
    rw [relation_ideal, Ideal.span_le]
    rintro r (⟨i, rfl⟩ | ⟨s, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, (aeval_rho_i S)]
      exact hx.1 i
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [hn.2 s]
  have : (RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨p, hp, hpk⟩ := Ideal.exists_minimalPrimes_le hI
  have hΔ : (jacobian_matrix_of_relations S).det ∉ p := by
    intro h
    apply hx.2.1
    have := hpk h
    rwa [RingHom.mem_ker, (det_aeval_commute S)] at this
  obtain ⟨j, hj⟩ := e.surjective ⟨p, hp, hΔ⟩
  refine ⟨j, ?_⟩
  have hle : (e j).1 ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F) := by
    rw [hj]; exact hpk
  exact minimal_prime_specialization_extension hl (e j).1 (e j).2.1 (e j).2.2 x hle

end bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence
