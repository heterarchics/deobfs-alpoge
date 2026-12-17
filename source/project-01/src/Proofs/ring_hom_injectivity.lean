import Proofs.schneider_transcendence_height

noncomputable section

open Polynomial bounded_height_framework_2.V

namespace bounded_height_framework_2.schneider_transcendence_height.valuation_restriction_and_hensel_lifting

private theorem injective_ring_hom_extension {R D L : Type*} [CommRing R] [Nontrivial R]
    [CommRing D] [IsDomain D] [Algebra R D] [Algebra.IsIntegral R D] [Field L] (f : D →+* L)
    (hf : Function.Injective (f.comp (algebraMap R D))) : Function.Injective f := by
  rw [injective_iff_map_eq_zero']
  intro x
  refine ⟨fun hx => ?_, fun hx => hx ▸ map_zero f⟩
  have existence_of_differentiable_determinant_function : (RingHom.ker f).under R = ⊥ := by
    rw [Ideal.under_def, RingHom.comap_ker, ← RingHom.injective_iff_ker_eq_bot]
    exact hf
  have := Ideal.eq_bot_of_under_eq_bot existence_of_differentiable_determinant_function
  rw [← RingHom.mem_ker, this, Ideal.mem_bot] at hx
  exact hx

theorem alg_indep_field_embedding_extension {F K : Type} [Field F] [CharZero F] [Field K] (r : ℕ) (t : Fin r → F) (θ : F)
    (P : Polynomial (MvPolynomial (Fin r) ℚ)) (ψ : MvPolynomial (Fin r) ℚ →+* K) (hψ : Function.Injective ψ)
    (ρ : K) (ht : AlgebraicIndependent ℚ t) (hgen : IntermediateField.adjoin ℚ (insert θ (Set.range t)) = ⊤)
    (hP : P.Monic) (hirr : Irreducible P)
    (hθ : P.eval₂ (MvPolynomial.aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] F).toRingHom θ = 0)
    (hρ : P.eval₂ ψ ρ = 0) : ∃ ι : F →+* K, ι θ = ρ ∧ ∀ i, ι (t i) = ψ (MvPolynomial.X i) := by
  have : IsDomain (AdjoinRoot P) := AdjoinRoot.isDomain_of_prime hirr.prime
  have : Module.Finite (MvPolynomial (Fin r) ℚ) (AdjoinRoot P) := hP.finite_adjoinRoot
  let main_upper_bound_expression : AdjoinRoot P →+* F := AdjoinRoot.lift (MvPolynomial.aeval t).toRingHom θ hθ
  let exponential_growth_bound_height_bound_thue_siegel : AdjoinRoot P →+* K := AdjoinRoot.lift ψ ρ hρ
  have in_tsch_eval : Function.Injective main_upper_bound_expression := by
    refine injective_ring_hom_extension (R := MvPolynomial (Fin r) ℚ) main_upper_bound_expression ?_
    have : main_upper_bound_expression.comp (algebraMap (MvPolynomial (Fin r) ℚ) (AdjoinRoot P)) = (MvPolynomial.aeval t).toRingHom :=
      RingHom.ext fun x => by simp [main_upper_bound_expression, AdjoinRoot.algebraMap_eq]
    rw [this]
    exact ht
  have hfK : Function.Injective exponential_growth_bound_height_bound_thue_siegel := by
    refine injective_ring_hom_extension (R := MvPolynomial (Fin r) ℚ) exponential_growth_bound_height_bound_thue_siegel ?_
    have : exponential_growth_bound_height_bound_thue_siegel.comp (algebraMap (MvPolynomial (Fin r) ℚ) (AdjoinRoot P)) = ψ :=
      RingHom.ext fun x => by simp [exponential_growth_bound_height_bound_thue_siegel, AdjoinRoot.algebraMap_eq]
    rw [this]
    exact hψ
  let L := FractionRing (AdjoinRoot P)
  let j : L →+* F := IsFractionRing.lift in_tsch_eval
  have j_le_theta : j (algebraMap (AdjoinRoot P) L (AdjoinRoot.root P)) = θ := by
    simp [j, main_upper_bound_expression, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_root]
  have j_plus_one_le_t : ∀ i, j (algebraMap (AdjoinRoot P) L (AdjoinRoot.of P (MvPolynomial.X i))) = t i := by
    intro i
    simp [j, main_upper_bound_expression, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_of]
  let E : IntermediateField ℚ F := j.fieldRange.toIntermediateField fun x => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ x
  have hE : IntermediateField.adjoin ℚ (insert θ (Set.range t)) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (rfl | ⟨i, rfl⟩)
    · exact ⟨_, j_le_theta⟩
    · exact ⟨_, j_plus_one_le_t i⟩
  have hsurj : Function.Surjective j := by
    intro y
    have hy : y ∈ E := hE (hgen ▸ IntermediateField.mem_top)
    exact hy
  let e : L ≃+* F := RingEquiv.ofBijective j ⟨j.injective, hsurj⟩
  refine ⟨(IsFractionRing.lift hfK).comp e.symm.toRingHom, ?_, fun i => ?_⟩
  · have : e.symm θ = algebraMap (AdjoinRoot P) L (AdjoinRoot.root P) := by
      rw [e.symm_apply_eq]
      exact j_le_theta.symm
    simp [this, exponential_growth_bound_height_bound_thue_siegel, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_root]
  · have : e.symm (t i) = algebraMap (AdjoinRoot P) L (AdjoinRoot.of P (MvPolynomial.X i)) := by
      rw [e.symm_apply_eq]
      exact (j_plus_one_le_t i).symm
    simp [this, exponential_growth_bound_height_bound_thue_siegel, IsFractionRing.lift_algebraMap, AdjoinRoot.lift_of]

end bounded_height_framework_2.schneider_transcendence_height.valuation_restriction_and_hensel_lifting
