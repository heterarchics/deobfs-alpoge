import Proofs.cramer_rule_extension
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Ideal.GoingDown

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
open MvPolynomial

namespace variable_splitting

variable {ι A : Type} [DecidableEq ι] [CommRing A] (T : Finset ι)

def variable_split_equiv : ι ≃ {l // l ∉ T} ⊕ T :=
  (Equiv.sumCompl (· ∈ T)).symm.trans (Equiv.sumComm _ _)

lemma variable_split_equiv_inl (j : {l // l ∉ T}) : variable_split_equiv T j.1 = Sum.inl j := by
  simp [variable_split_equiv, Equiv.sumCompl_symm_apply_of_neg, j.2]

lemma variable_split_equiv_inr (t : T) : variable_split_equiv T t.1 = Sum.inr t := by
  simp [variable_split_equiv, Equiv.sumCompl_symm_apply_of_pos, t.2]

def split : MvPolynomial ι A ≃ₐ[A] MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  (renameEquiv A (variable_split_equiv T)).trans (sumAlgEquiv A _ _)

lemma split_rename_is_C (f : MvPolynomial T A) : split T (rename Subtype.val f) = C f := by
  have h : ((split T).toAlgHom.comp (rename Subtype.val) : MvPolynomial T A →ₐ[A] _) =
      IsScalarTower.toAlgHom A (MvPolynomial T A) _ := by
    ext t
    simp [split, variable_split_equiv_inr, sumAlgEquiv_X_inr]
  simpa using congr($h f)

lemma split_commutes_with_pderiv (j : {l // l ∉ T}) (p : MvPolynomial ι A) :
    pderiv j (split T p) = split T (pderiv (j : ι) p) := by
  simp only [split, AlgEquiv.trans_apply, renameEquiv_apply, pderiv_sumAlgEquiv]
  rw [← variable_split_equiv_inl, pderiv_rename (variable_split_equiv T).injective]

variable [Fintype ι] (ρ : ι → MvPolynomial ι A)

def equations (i : {l // l ∉ T}) : MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  split T (ρ i)

abbrev quotient_ring_def_variable_split_quotient_presentation := MvPolynomial {l // l ∉ T} (MvPolynomial T A) ⧸ Ideal.span
    (Set.range (equations T ρ))

def naive_pre_submersive_presentation : Algebra.PreSubmersivePresentation (MvPolynomial T A) (quotient_ring_def_variable_split_quotient_presentation T ρ)
    {l // l ∉ T} {l // l ∉ T} :=
  .naive id Function.injective_id

lemma jacobian_eq_split :
    (naive_pre_submersive_presentation T ρ).jacobian = Ideal.Quotient.mk _ (split T (complementary_jacobian_determinant T ρ)) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have hM : (naive_pre_submersive_presentation T ρ).jacobiMatrix =
      (Matrix.map (fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)) (split T)).transpose := by
    ext i j : 1
    change _ = split T (pderiv (i : ι) (ρ j))
    simp [naive_pre_submersive_presentation, equations, split_commutes_with_pderiv]
  have h := RingHom.map_det (split T).toRingHom fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)
  rw [hM, Matrix.det_transpose, complementary_jacobian_determinant]
  exact congrArg (Ideal.Quotient.mk _) h.symm

abbrev localization_away_jacobian_variable_splitting := Localization.Away (naive_pre_submersive_presentation T ρ).jacobian

instance flat : Module.Flat (MvPolynomial T A) (localization_away_jacobian_variable_splitting T ρ) := by
  have hunit : IsUnit ((Algebra.PreSubmersivePresentation.localizationAway (localization_away_jacobian_variable_splitting T ρ)
      (naive_pre_submersive_presentation T ρ).jacobian).comp (naive_pre_submersive_presentation T ρ)).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    have h := IsLocalization.map_units (localization_away_jacobian_variable_splitting T ρ)
      (⟨_, 1, pow_one _⟩ : Submonoid.powers (naive_pre_submersive_presentation T ρ).jacobian)
    exact h.mul h
  have : Algebra.IsStandardSmooth (MvPolynomial T A) (localization_away_jacobian_variable_splitting T ρ) :=
    ⟨_, _, inferInstance, inferInstance, ⟨⟨_, hunit⟩⟩⟩
  exact Algebra.Smooth.flat _ _

end variable_splitting
open variable_splitting in
theorem prime_ideal_separation_property_jacobian_specialization_chain_2 : variable_splitting := by
  intro ι A _ _ _ _ T ρ P hP hρ left_kernel_of_one_minus_eps
  let J := Ideal.span (Set.range (equations T ρ))
  let P' : Ideal (MvPolynomial {l // l ∉ T} (MvPolynomial T A)) := P.comap (split T).symm
  have hP' : P'.IsPrime := Ideal.comap_isPrime _ _
  have hJP : J ≤ P' := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simpa [P', equations] using hρ i i.2
  have existence_of_differentiable_determinant_function : RingHom.ker (Ideal.Quotient.mk J) ≤ P' := by rw [Ideal.mk_ker]; exact hJP
  let P'' := P'.map (Ideal.Quotient.mk J)
  have hP'' : P''.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective existence_of_differentiable_determinant_function
  have hcomap : P''.comap (Ideal.Quotient.mk J) = P' := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 existence_of_differentiable_determinant_function]
  have hr : (naive_pre_submersive_presentation T ρ).jacobian ∉ P'' := by
    rw [jacobian_eq_split]
    intro h
    have h' : split T (complementary_jacobian_determinant T ρ) ∈ P' := by rw [← hcomap]; exact h
    exact left_kernel_of_one_minus_eps (by simpa [P'] using h')
  have hdisj : Disjoint (Submonoid.powers (naive_pre_submersive_presentation T ρ).jacobian : Set (quotient_ring_def_variable_split_quotient_presentation T ρ))
      P'' := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ h
    exact hr (hP''.mem_of_pow_mem n h)
  let PB := P''.map (algebraMap (quotient_ring_def_variable_split_quotient_presentation T ρ) (localization_away_jacobian_variable_splitting T ρ))
  have theta_in_nonunits : PB.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ _ hP'' hdisj
  have under_eq_p'' : PB.under (quotient_ring_def_variable_split_quotient_presentation T ρ) = P'' :=
      IsLocalization.under_map_of_isPrime_disjoint _ _ hP'' hdisj
  have : Algebra.HasGoingDown (MvPolynomial T A) (localization_away_jacobian_variable_splitting T ρ) := Algebra.HasGoingDown.of_flat
  obtain ⟨Q, prime_le_pb, hQ, h_q_exists_2⟩ : ∃ Q ≤ PB, Q.IsPrime ∧ Q.under (MvPolynomial T A) = ⊥ := by
    by_cases h : PB.under (MvPolynomial T A) = ⊥
    · exact ⟨PB, le_rfl, theta_in_nonunits, h⟩
    · obtain ⟨Q, prime_le_pb, hQ, ideal_le_lies_over⟩ := Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt
        (p := (⊥ : Ideal (MvPolynomial T A))) PB (bot_lt_iff_ne_bot.2 h)
      exact ⟨Q, prime_le_pb, hQ, ideal_le_lies_over.over.symm⟩
  let φ : MvPolynomial ι A →+* localization_away_jacobian_variable_splitting T ρ :=
    (algebraMap (quotient_ring_def_variable_split_quotient_presentation T ρ) (localization_away_jacobian_variable_splitting T ρ)).comp
        ((Ideal.Quotient.mk J).comp (split T).toRingHom)
  refine ⟨Q.comap φ, Ideal.comap_isPrime _ _, fun x hx => ?_, fun i hi => ?_, fun f hf => ?_⟩
  · have h1 : Ideal.Quotient.mk J (split T x) ∈ P'' := by rw [← under_eq_p'']; exact prime_le_pb hx
    have h2 : split T x ∈ P' := by rw [← hcomap]; exact h1
    simpa [P'] using h2
  · have h0 : Ideal.Quotient.mk J (split T (ρ i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩)
    change algebraMap (quotient_ring_def_variable_split_quotient_presentation T ρ) (localization_away_jacobian_variable_splitting T ρ)
        (Ideal.Quotient.mk J (split T (ρ i))) ∈ Q
    rw [h0, map_zero]
    exact Q.zero_mem
  · have h1 : φ (rename Subtype.val f) = algebraMap (MvPolynomial T A) (localization_away_jacobian_variable_splitting T ρ) f := by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial T A) (quotient_ring_def_variable_split_quotient_presentation T ρ) (localization_away_jacobian_variable_splitting T ρ)]
      change algebraMap (quotient_ring_def_variable_split_quotient_presentation T ρ) (localization_away_jacobian_variable_splitting T ρ)
          (Ideal.Quotient.mk J (split T (rename Subtype.val f))) = _
      rw [split_rename_is_C]
      rfl
    have h2 : f ∈ Q.under (MvPolynomial T A) := by
      rw [Ideal.under, Ideal.mem_comap, ← h1]
      exact hf
    rwa [h_q_exists_2, Ideal.mem_bot] at h2

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
