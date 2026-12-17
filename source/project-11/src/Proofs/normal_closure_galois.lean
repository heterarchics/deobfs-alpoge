import Proofs.galois_discriminant_divisibility
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Ideal.GoingUp

section

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility.normal_closure_fundamentals
open malle_conjecture_number_field_counting NumberField Module IsDedekindDomain IntermediateField

theorem cycle_type_preserved_under_perm_congr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (g : Equiv.Perm α) : (e.permCongr g).cycleType = g.cycleType := by
  have h : e.permCongr g = g.extendDomain
      (e.trans (Equiv.subtypeUnivEquiv (p := fun _ : β => True) fun _ => trivial).symm) := by
    refine Equiv.ext fun b => ?_
    rw [Equiv.Perm.extendDomain_apply_subtype _ _ trivial]
    simp
  rw [h, Equiv.Perm.cycleType_extendDomain]

instance normal_closure_is_number_field (K : finite_dim_number_field) :
    NumberField (normalClosure ℚ K.1 (AlgebraicClosure ℚ)) := {}

theorem index_factors_through_normal_closure (K : finite_dim_number_field) (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    index K τ = galois_ramification_defect K.1 (τ.restrictNormal (normalClosure ℚ K.1 (AlgebraicClosure ℚ))) := by
  classical
  set L := normalClosure ℚ K.1 (AlgebraicClosure ℚ)
  let e := normalClosure.algHomEquiv ℚ K.1 (AlgebraicClosure ℚ)
  have dg_deg_bot_eq : (AlgEquiv.arrowCongr AlgEquiv.refl τ : Equiv.Perm (K.1 →ₐ[ℚ] AlgebraicClosure ℚ)) =
      e.permCongr (AlgEquiv.arrowCongr AlgEquiv.refl (τ.restrictNormal L)) := by
    refine Equiv.ext fun f => AlgHom.ext fun x => ?_
    change τ (f x) = ((τ.restrictNormal L (e.symm f x) : L) : AlgebraicClosure ℚ)
    rw [← IntermediateField.algebraMap_apply, AlgEquiv.restrictNormal_commutes,
      IntermediateField.algebraMap_apply]
    rfl
  unfold index galois_ramification_defect
  rw [dg_deg_bot_eq]
  congr 2
  convert cycle_type_preserved_under_perm_congr e (AlgEquiv.arrowCongr AlgEquiv.refl (τ.restrictNormal L))

theorem prime_in_height_one_spectrum (L : Type) [Field L] [NumberField L] {p : ℕ} (hp : p.Prime) :
    ∃ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal := by
  have prime_int_p : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime prime_int_p.ne_zero).mpr prime_int_p
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
    (Ideal.span {(p : ℤ)}) ⊥ (by
      intro x hx
      have h0 : (x : 𝓞 L) = 0 := by simpa using Ideal.mem_comap.mp hx
      rw [Int.cast_eq_zero.mp h0]
      exact zero_mem _)
  have h1 : (p : ℤ) ∈ Q.under ℤ := by
    rw [hQp]
    exact Ideal.mem_span_singleton_self _
  have hmem : (p : 𝓞 L) ∈ Q := by
    have h2 := Ideal.mem_comap.mp h1
    rwa [map_natCast] at h2
  refine ⟨⟨Q, hQ, ?_⟩, hmem⟩
  rintro rfl
  exact hp.ne_zero (by simpa using hmem)

end multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility.normal_closure_fundamentals

namespace multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility
open malle_conjecture_number_field_counting NumberField IntermediateField normal_closure_fundamentals

theorem main_implication_chain_holds_galois_discriminant_divisibility : normal_closure_fundamentals := by
  intro sieve_swap_invariance le K p hp hpd
  classical
  let L := normalClosure ℚ K.1 (AlgebraicClosure ℚ)
  obtain ⟨w, hw⟩ := prime_in_height_one_spectrum L hp
  have kernel_nonzero : Nonempty (K.1 →ₐ[ℚ] L) :=
    ⟨(normalClosure.algHomEquiv ℚ K.1 (AlgebraicClosure ℚ)).symm K.1.val⟩
  obtain ⟨σ, hσ, h_sigma_exists⟩ := sieve_swap_invariance K.1 L w p kernel_nonzero hp hw hpd
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L)
      (E := AlgebraicClosure ℚ) σ
  refine ⟨τ, ?_, ?_⟩
  · rw [index_factors_through_normal_closure]
    exact h_sigma_exists
  · rw [index_factors_through_normal_closure]
    exact le K.1 L w p _ hp hw hσ

end multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility
