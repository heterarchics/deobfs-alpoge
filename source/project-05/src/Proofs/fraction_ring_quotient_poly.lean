module
public import Proofs.height_bound_algebraic_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_algebraic_independence
open MvPolynomial

namespace prime_ideal_specialization

variable {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) [I.IsPrime]

abbrev valuation_trace_derivations : Type := FractionRing (MvPolynomial (γ ⊕ σ) ℤ ⧸ I)

theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {τ L S : Type} [CommRing L] [Algebra ℤ L] [SetLike S L] [SubringClass S L] (A : S) (x : τ → L)
    (hx : ∀ i, x i ∈ A) (p : MvPolynomial τ ℤ) : aeval x p ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast (algebraMap ℤ L) a]; exact intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

def lift_to_away_den : γ ⊕ σ → valuation_trace_derivations I :=
  fun i => algebraMap _ _ (Ideal.Quotient.mk I (X i))

theorem aeval_eq_algebra_map_quotient [Algebra ℤ (valuation_trace_derivations I)] (f : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval (lift_to_away_den I) f = algebraMap (MvPolynomial (γ ⊕ σ) ℤ ⧸ I) (valuation_trace_derivations I) (Ideal.Quotient.mk I f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eq_intCast (algebraMap ℤ (valuation_trace_derivations I)) a]
    exact (eq_intCast (((algebraMap (MvPolynomial (γ ⊕ σ) ℤ ⧸ I) (valuation_trace_derivations I)).comp
      (Ideal.Quotient.mk I)).comp C) a).symm
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X]; rfl

theorem aeval_zero_iff_mem_ideal [Algebra ℤ (valuation_trace_derivations I)] (f : MvPolynomial (γ ⊕ σ) ℤ) : aeval (lift_to_away_den I) f = 0 ↔ f ∈ I := by
  rw [aeval_eq_algebra_map_quotient, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem fraction_ring_element_as_quotient (k : valuation_trace_derivations I) :
    ∃ p q : MvPolynomial (γ ⊕ σ) ℤ, k = aeval (lift_to_away_den I) p / aeval (lift_to_away_den I) q := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (γ ⊕ σ) ℤ ⧸ I) k
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨p, q, by rw [aeval_eq_algebra_map_quotient, aeval_eq_algebra_map_quotient]⟩

theorem subfield_contains_all_if_variables {S : Type} [SetLike S (valuation_trace_derivations I)] [SubfieldClass S (valuation_trace_derivations I)] (A : S)
    (h : ∀ i, lift_to_away_den I i ∈ A) (k : valuation_trace_derivations I) : k ∈ A := by
  obtain ⟨p, q, rfl⟩ := fraction_ring_element_as_quotient I k
  exact div_mem (aeval_in_valuation_subring_mv_poly_coefficient_bounds A _ h p) (aeval_in_valuation_subring_mv_poly_coefficient_bounds A _ h q)

theorem char_zero_field_element_as_quotient {K₀ : Type} [Field K₀] [CharZero K₀] (e : σ → K₀)
    (he : IntermediateField.adjoin ℚ (Set.range e) = ⊤) (z : K₀) :
    ∃ p q : MvPolynomial σ ℤ, z = aeval e p / aeval e q := by
  have hz : z ∈ IntermediateField.adjoin ℚ (Set.range e) := he ▸ IntermediateField.mem_top
  change z ∈ (IntermediateField.adjoin ℚ (Set.range e)).toSubfield at hz
  rw [IntermediateField.adjoin_toSubfield] at hz
  have hle : Subfield.closure (Set.range (algebraMap ℚ K₀) ∪ Set.range e) ≤ Subfield.closure (Set.range e) :=
    Subfield.closure_le.mpr (Set.union_subset (by
      rintro _ ⟨q, rfl⟩
      rw [eq_ratCast (algebraMap ℚ K₀) q]
      exact SubfieldClass.ratCast_mem _ q) Subfield.subset_closure)
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp (hle hz)
  have hS : Subring.closure (Set.range e) ≤ (aeval e : MvPolynomial σ ℤ →ₐ[ℤ] K₀).toRingHom.range :=
    Subring.closure_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact RingHom.mem_range.mpr ⟨X i, aeval_X e i⟩)
  obtain ⟨p, rfl⟩ := RingHom.mem_range.mp (hS ha)
  obtain ⟨q, rfl⟩ := RingHom.mem_range.mp (hS hb)
  exact ⟨p, q, rfl⟩

end prime_ideal_specialization

open prime_ideal_specialization in
theorem dual_exists_implies_prime_ideal_specialization : main_implication_height_bound_algebraic_independence := by
  intro dual K₀ _ _ γ σ _ _ e he I hI hdom
  haveI := hI
  let f₀ : MvPolynomial σ ℤ →+* K₀ := (aeval e).toRingHom
  let g : MvPolynomial σ ℤ →+* valuation_trace_derivations I := (aeval fun i => lift_to_away_den I (Sum.inr i)).toRingHom
  have hg : ∀ p, g p = 0 ↔ f₀ p = 0 := fun p => by
    change aeval (fun i => lift_to_away_den I (Sum.inr i)) p = 0 ↔ aeval e p = 0
    rw [show (fun i => lift_to_away_den I (Sum.inr i)) = lift_to_away_den I ∘ Sum.inr from rfl, ← aeval_rename, aeval_zero_iff_mem_ideal]
    exact hdom p
  haveI : (RingHom.ker f₀).IsPrime := RingHom.ker_isPrime f₀
  letI : Algebra (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ := (RingHom.kerLift f₀).toAlgebra
  haveI : FaithfulSMul (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective f₀)
  haveI : IsFractionRing (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨p, q, rfl⟩ := char_zero_field_element_as_quotient e he z
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by
      rw [RingHom.algebraMap_toAlgebra, RingHom.kerLift_mk, RingHom.kerLift_mk]; rfl⟩
  have existence_of_differentiable_determinant_function : ∀ p ∈ RingHom.ker f₀, g p = 0 := fun p hp => (hg p).mpr (RingHom.mem_ker.mp hp)
  have hφ : Function.Injective (Ideal.Quotient.lift (RingHom.ker f₀) g existence_of_differentiable_determinant_function) := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]
    exact (hg p).mp ((Ideal.Quotient.lift_mk _ _ _).symm.trans ha)
  let ι : K₀ →+* valuation_trace_derivations I := IsFractionRing.lift hφ
  have hι : ∀ i, ι (e i) = lift_to_away_den I (Sum.inr i) := fun i => by
    have h1 : algebraMap (MvPolynomial σ ℤ ⧸ RingHom.ker f₀) K₀ (Ideal.Quotient.mk _ (X i)) = e i :=
      (RingHom.kerLift_mk f₀ (X i)).trans (aeval_X e i)
    rw [← h1]
    exact (IsFractionRing.lift_algebraMap hφ _).trans ((Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _ i))
  haveI : CharZero (valuation_trace_derivations I) := charZero_of_injective_ringHom ι.injective
  have hx : Sum.elim (fun j => lift_to_away_den I (Sum.inl j)) (ι ∘ e) = lift_to_away_den I := by
    funext i
    rcases i with j | i
    · rfl
    · exact hι i
  let κ : IntermediateField ℚ (valuation_trace_derivations I) := IntermediateField.adjoin ℚ (Set.range fun j => lift_to_away_den I (Sum.inl j))
  have h_kappa_fg : κ.FG := ⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hfg : (⊤ : IntermediateField κ (valuation_trace_derivations I)).FG := by
    refine ⟨(Set.finite_range (lift_to_away_den I)).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro k _
    exact subfield_contains_all_if_variables I (IntermediateField.adjoin κ (Set.range (lift_to_away_den I)))
      (fun i => IntermediateField.subset_adjoin κ (Set.range (lift_to_away_den I)) ⟨i, rfl⟩) k
  have hmem : ∀ i, lift_to_away_den I i ∈ Algebra.adjoin κ (Set.range fun i : σ => lift_to_away_den I (Sum.inr i)) := by
    rintro (j | i)
    · exact Subalgebra.algebraMap_mem _
        (⟨lift_to_away_den I (Sum.inl j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩ : κ)
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range fun i : σ => lift_to_away_den I (Sum.inr i)))
      (valuation_trace_derivations I) := by
    refine ⟨fun k => ?_⟩
    obtain ⟨p, q, rfl⟩ := fraction_ring_element_as_quotient I k
    have ha := aeval_in_valuation_subring_mv_poly_coefficient_bounds _ _ hmem p
    have hb := aeval_in_valuation_subring_mv_poly_coefficient_bounds _ _ hmem q
    by_cases hq : aeval (lift_to_away_den I) q = 0
    · rw [hq, div_zero]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨_, hb⟩ * Polynomial.X - Polynomial.C ⟨_, ha⟩, fun h0 => hq ?_, ?_⟩
      · have h1 := Polynomial.ext_iff.mp h0 1
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero,
          if_true, one_ne_zero, if_false, sub_zero] at h1
        exact congrArg Subtype.val h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change aeval (lift_to_away_den I) q * (aeval (lift_to_away_den I) p / aeval (lift_to_away_den I) q) - aeval (lift_to_away_den I) p = 0
        rw [mul_comm, div_mul_cancel₀ _ hq, sub_self]
  obtain ⟨t, height_one_spectrum_of_maximal, hbasis⟩ := exists_isTranscendenceBasis_subset (R := κ)
    (Set.range fun i : σ => lift_to_away_den I (Sum.inr i))
  haveI : Finite t := ((Set.finite_range _).subset height_one_spectrum_of_maximal).to_subtype
  have hpre : ∀ j : Fin (Nat.card t), ∃ i : σ,
      lift_to_away_den I (Sum.inr i) = ((Finite.equivFin t).symm j : valuation_trace_derivations I) :=
    fun j => height_one_spectrum_of_maximal ((Finite.equivFin t).symm j).2
  choose T hT using hpre
  have dual_tangent_schmidt : IsTranscendenceBasis κ fun j => lift_to_away_den I (Sum.inr (T j)) := by
    have h2 : (fun j => lift_to_away_den I (Sum.inr (T j))) = Subtype.val ∘ (Finite.equivFin t).symm := funext hT
    rw [h2]
    exact IsTranscendenceBasis.comp_equiv (Finite.equivFin t).symm hbasis
  obtain ⟨D, h_dual_result_2, h_matrix_identity_2⟩ := dual (valuation_trace_derivations I) κ (Nat.card t) _ dual_tangent_schmidt
  let X : transcendence_data_diophantine_approximation_framework_2 :=
    { K := valuation_trace_derivations I
      field := inferInstance
      charZero := inferInstance
      κ := κ
      fg_condition := h_kappa_fg
      fg := hfg
      s := Nat.card t
      T := fun j => lift_to_away_den I (Sum.inr (T j))
      basis := dual_tangent_schmidt
      D := D
      vertical := h_dual_result_2
      dual := h_matrix_identity_2 }
  refine ⟨X, fun j => lift_to_away_den I (Sum.inl j), ι, T, rfl, ?_, ?_, ?_⟩
  · funext j
    exact (hι (T j)).symm
  · rw [hx, eq_top_iff]
    intro k _
    exact subfield_contains_all_if_variables I (IntermediateField.adjoin ℚ (Set.range (lift_to_away_den I)))
      (fun i => IntermediateField.subset_adjoin ℚ (Set.range (lift_to_away_den I)) ⟨i, rfl⟩) k
  · intro f
    rw [hx]
    exact @aeval_zero_iff_mem_ideal _ _ I _ (Ring.toIntAlgebra _) f

end bounded_height_framework.V.height_bound_algebraic_independence
