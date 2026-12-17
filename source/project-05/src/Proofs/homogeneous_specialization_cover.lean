module
public import Proofs.equivalence_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.divisibility_closure_condition
open MvPolynomial gluing_data_structure_derivation_height_main
variable (S : number_field_setup)

private theorem aeval_rep_vanishes_iff {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {P : S.G.pointed_stalk_hom L}
    {x : Fin (S.r + 1) → L} (h : P.compatibility_condition_extension_data_boundedness x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul h (pointed_stalk_hom.representative_satisfies_representative_relation P)
  rw [hx, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem surj_units_and_elements (A : Set (S.G.pointed_stalk_hom S.E)) (o : Fin (S.r + 1)) (ho : S.ω.Λ o = ∅)
    (P : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) [P.IsPrime]
    (hA : vanishingIdeal S.E {x : Fin (S.r + 1) → S.E | x o = 1 ∧ ∃ p ∈ A, p.compatibility_condition_extension_data_boundedness x} ≤ P) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra S.k K) (_ : Algebra S.E K) (_ : IsScalarTower S.k S.E K)
      (η : S.G.pointed_stalk_hom K), S.vanishing_condition_transcendence_setup A η ∧
      ∀ (p : S.G.pointed_stalk_hom S.E) (x : Fin (S.r + 1) → S.E), p.compatibility_condition_extension_data_boundedness x → x o = 1 →
        P ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) → p ∈ S.frobenius_twisted_vector η := by
  let B := MvPolynomial (Fin (S.r + 1)) S.E ⧸ P
  let ξ : Fin (S.r + 1) → FractionRing B := fun l => algebraMap B (FractionRing B) (Ideal.Quotient.mk P (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap B (FractionRing B) (Ideal.Quotient.mk P q) := by
    intro q
    have : (IsScalarTower.toAlgHom S.E B (FractionRing B)).comp (Ideal.Quotient.mkₐ S.E P) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  have hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ P := fun q => by
    rw [h1, map_eq_zero_iff _ (IsFractionRing.injective B (FractionRing B)), Ideal.Quotient.eq_zero_iff_mem]
  have h_homogeneous_in_set : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
      (∀ p ∈ A, ∀ x : Fin (S.r + 1) → S.E, p.compatibility_condition_extension_data_boundedness x → x o = 1 → aeval x q = 0) → aeval ξ q = 0 :=
    fun q hq => (hξ q).2 (hA fun x ⟨hxo, p, hp, hx⟩ => hq p hp x hx hxo)
  have h_inr_eq_one : ξ o = 1 := by
    have := h_homogeneous_in_set (X o - 1) fun p _ x _ hxo => by simp [hxo]
    simpa [sub_eq_zero] using this
  have coeff_norm_bound : ∀ i, aeval ξ (S.ρ i) = 0 := fun i => by
    rw [← aeval_map_algebraMap S.E]
    exact h_homogeneous_in_set _ fun p _ x hx _ => by rw [aeval_map_algebraMap]; exact hx.system_aeval_vanishing S.homogeneous i
  obtain ⟨η, hη⟩ := pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous coeff_norm_bound ⟨o, ho, by rw [h_inr_eq_one]; exact one_ne_zero⟩
  refine ⟨FractionRing B, inferInstance, inferInstance, inferInstance, inferInstance, η,
    fun q e hq hA' => ?_, fun p x hx hxo hP => ?_⟩
  · rw [aeval_rep_vanishes_iff S hη hq]
    exact h_homogeneous_in_set q fun p hp x hx _ => (aeval_rep_vanishes_iff S hx hq).1 (hA' p hp)
  · exact (pointed_stalk_hom.base_change_iff_aeval_vanishing hη hx h_inr_eq_one hxo).2 fun q hq => RingHom.mem_ker.1 (hP ((hξ q).1 hq))

theorem surjective_onto_interval (A : Set (S.G.pointed_stalk_hom S.E)) : ∃ (n : ℕ) (C : Fin n → Set (S.G.pointed_stalk_hom S.E)),
    (∀ p ∈ A, ∃ j, p ∈ C j) ∧ ∀ j, ∃ (K : Type) (_ : Field K) (_ : Algebra S.k K) (_ : Algebra S.E K)
      (_ : IsScalarTower S.k S.E K) (η : S.G.pointed_stalk_hom K), S.vanishing_condition_transcendence_setup A η ∧ C j = S.frobenius_twisted_vector η := by
  classical
  let I : Fin (S.r + 1) → Ideal (MvPolynomial (Fin (S.r + 1)) S.E) := fun o =>
    vanishingIdeal S.E {x : Fin (S.r + 1) → S.E | x o = 1 ∧ ∃ p ∈ A, p.compatibility_condition_extension_data_boundedness x}
  let s : Set (Fin (S.r + 1) × Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) :=
    {t | S.ω.Λ t.1 = ∅ ∧ t.2 ∈ (I t.1).minimalPrimes}
  have hs : s.Finite := by
    refine (Set.finite_iUnion fun o =>
      (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (I o)).image (Prod.mk o)).subset ?_
    rintro ⟨o, P⟩ ⟨-, hP⟩
    exact Set.mem_iUnion.2 ⟨o, P, hP, rfl⟩
  have hgen : ∀ t : s, ∃ (K : Type) (_ : Field K) (_ : Algebra S.k K) (_ : Algebra S.E K)
      (_ : IsScalarTower S.k S.E K) (η : S.G.pointed_stalk_hom K), S.vanishing_condition_transcendence_setup A η ∧
      ∀ (p : S.G.pointed_stalk_hom S.E) (x : Fin (S.r + 1) → S.E), p.compatibility_condition_extension_data_boundedness x → x t.1.1 = 1 →
        t.1.2 ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) → p ∈ S.frobenius_twisted_vector η := fun t =>
    haveI := t.2.2.1.1
    surj_units_and_elements S A t.1.1 t.2.1 t.1.2 t.2.2.1.2
  choose K hK hk hE hT η nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hloc using hgen
  haveI := hs.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  refine ⟨n, fun j => S.frobenius_twisted_vector (η (e.symm j)), fun p hp => ?_,
    fun j => ⟨K (e.symm j), hK _, hk _, hE _, hT _, η (e.symm j), nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _, rfl⟩⟩
  obtain ⟨o, x, ⟨ho, hxo, -⟩, hx⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous p
  haveI : (RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E)).IsPrime := RingHom.ker_isPrime _
  have hle : I o ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) :=
    fun q hq => RingHom.mem_ker.2 (hq x ⟨hxo, p, hp, hx⟩)
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨e ⟨(o, P), ho, hP⟩, ?_⟩
  show p ∈ S.frobenius_twisted_vector (η (e.symm (e ⟨(o, P), ho, hP⟩)))
  rw [Equiv.symm_apply_apply]
  exact hloc _ p x hx hxo hPx

end valuation_height_bounds_4.derivation_height_main.divisibility_closure_condition
