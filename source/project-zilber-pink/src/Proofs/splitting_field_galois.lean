import Mathlib
import Proofs.idempotent_filtration_decomposition
import Proofs.ultrametric_valuation_frobenius
import Proofs.complex_automorphism_extension
import Proofs.countable_field_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Polynomial Complex ComplexConjugate NumberField

def splitting_field_of_poly (P : ℚ[X]) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)

instance splitting_field_is_splitting_field (P : ℚ[X]) : IsSplittingField ℚ (splitting_field_of_poly P) P :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance splitting_field_finite_dimensional_e7_padic_matrix_and_dense_action_2 (P : ℚ[X]) : FiniteDimensional ℚ (splitting_field_of_poly P) := IsSplittingField.finiteDimensional _ P

instance splitting_field_is_normal_e7_padic_matrix_and_dense_action_2 (P : ℚ[X]) : Normal ℚ (splitting_field_of_poly P) := Normal.of_isSplittingField P

instance splitting_field_is_galois_e7_padic_matrix_and_dense_action_2 (P : ℚ[X]) : IsGalois ℚ (splitting_field_of_poly P) := isGalois_iff.2 ⟨inferInstance, inferInstance⟩

instance splitting_field_is_number_field_e7_padic_matrix_and_dense_action_2 (P : ℚ[X]) : NumberField (splitting_field_of_poly P) := {}

theorem totally_real_if_roots_real (P : ℚ[X]) (h : ∀ z ∈ P.rootSet ℂ, conj z = z) : IsTotallyReal (splitting_field_of_poly P) := by
  have hle : splitting_field_of_poly P ≤ (Complex.ofRealAm.restrictScalars ℚ).fieldRange := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    intro z hz
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (h z hz)
    exact ⟨r, hr.symm⟩
  have hR : ∀ x ∈ splitting_field_of_poly P, conj x = x := by
    intro x hx
    obtain ⟨r, hr⟩ := hle hx
    rw [← hr]
    exact Complex.conj_ofReal r
  constructor
  intro w
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext x
  have hφ := (AlgHom.fieldRange_of_normal (E := splitting_field_of_poly P) w.embedding.toRatAlgHom).le
  have hx : w.embedding x ∈ splitting_field_of_poly P := hφ ⟨x, rfl⟩
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
  exact hR _ hx

theorem real_under_all_rings_implies_algebraic {z : ℂ} (hz : ∀ σ : ℂ ≃+* ℂ, conj (σ z) = σ z) : IsAlgebraic ℚ z := by
  by_contra hna
  let F : IntermediateField ℚ ℂ := ⊥
  have hc : Countable F.toSubfield := by
    have hs : ((F.toSubfield : Subfield ℂ) : Set ℂ) ⊆ Set.range (algebraMap ℚ ℂ) :=
      fun x hx => IntermediateField.mem_bot.1 hx
    exact ((Set.countable_range _).mono hs).to_subtype
  have pred_trace : Transcendental F.toSubfield z := by
    intro ha
    exact hna (IsAlgebraic.restrictScalars (R := ℚ) (S := F) ha)
  have hI : IsIntegral F.toSubfield I := by
    refine ⟨X ^ 2 + 1, ?_, ?_⟩
    · exact (monic_X_pow 2).add_of_left (by rw [degree_one, degree_X_pow]; norm_num)
    · simp
  have h_trace_eq_5 : Transcendental F.toSubfield (z + I) := by
    intro ha
    apply pred_trace
    have := (ha.isIntegral.sub hI)
    simpa using this.isAlgebraic
  obtain ⟨σ, -, hσ⟩ := ((matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main) F.toSubfield hc).1 1 ![z] ![z + I]
    (algebraicIndependent_unique_type_iff.2 pred_trace) (algebraicIndependent_unique_type_iff.2 h_trace_eq_5)
  have h1 : σ z = z + I := by simpa using hσ 0
  have h2 := hz σ
  have h3 := hz (RingEquiv.refl ℂ)
  rw [h1, map_add, Complex.conj_I] at h2
  simp only [RingEquiv.refl_apply] at h3
  have h4 : (2 : ℂ) * I = 0 := by linear_combination h3 - h2
  simp [Complex.I_ne_zero] at h4

theorem minpoly_roots_real_if_invariant {z : ℂ} (hz : ∀ σ : ℂ ≃+* ℂ, conj (σ z) = σ z) (ha : IsIntegral ℚ z) :
    ∀ r ∈ (minpoly ℚ z).rootSet ℂ, conj r = r := by
  intro r hr
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {z}
  haveI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional ha
  have hK : Countable K.toSubfield := by
    show Countable K
    exact (Module.finBasis ℚ K).equivFun.injective.countable
  have hr' : r ∈ (minpoly ℚ z).aroots ℂ := by
    rw [Polynomial.mem_rootSet] at hr
    rw [Polynomial.mem_aroots]
    exact hr
  let ι : K →ₐ[ℚ] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ ha).symm ⟨r, hr'⟩
  obtain ⟨σ, hσ⟩ := (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main K.toSubfield hK).1 ι.toRingHom
  have hg : σ z = r := by
    have h1 := hσ (IntermediateField.AdjoinSimple.gen ℚ z)
    have h2 := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ ha ⟨r, hr'⟩
    exact h1.trans h2
  rw [← hg]
  exact hz σ

theorem diophantine_covering_transfer : transfer_bounded_covering := by
  intro l _ s hs
  obtain ⟨h_intro_56⟩ := almost_complex_lattice_automorphic.E.ultrametric_frobenius_embedding.complex_padic_algcl_ring_equiv (p := l)
  have hz : ∀ c ∈ s, ∀ σ : ℂ ≃+* ℂ, conj (σ (h_intro_56.symm c)) = σ (h_intro_56.symm c) := by
    intro c hc σ
    have := hs (h_intro_56.symm.trans σ) c hc
    rw [Complex.star_def] at this
    simpa using this
  have hint : ∀ c ∈ s, IsIntegral ℚ (h_intro_56.symm c) := fun c hc => (real_under_all_rings_implies_algebraic (hz c hc)).isIntegral
  let P : ℚ[X] := ∏ c ∈ s, minpoly ℚ (h_intro_56.symm c)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun c hc => minpoly.ne_zero (hint c hc)
  have bounded_integral_power_and_root : ∀ z ∈ P.rootSet ℂ, conj z = z := by
    intro z hz'
    rw [Polynomial.mem_rootSet] at hz'
    obtain ⟨-, norm_nonneg_z⟩ := hz'
    have : ∏ c ∈ s, aeval z (minpoly ℚ (h_intro_56.symm c)) = 0 := by
      rw [← map_prod]; exact norm_nonneg_z
    obtain ⟨c, hc, hc0⟩ := Finset.prod_eq_zero_iff.1 this
    exact minpoly_roots_real_if_invariant (hz c hc) (hint c hc) z
      (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (hint c hc), hc0⟩)
  have hmem : ∀ c ∈ s, h_intro_56.symm c ∈ splitting_field_of_poly P := by
    intro c hc
    refine IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.2 ⟨hP0, ?_⟩)
    rw [map_prod]
    exact Finset.prod_eq_zero hc (minpoly.aeval ℚ _)
  refine ⟨splitting_field_of_poly P, inferInstance, totally_real_if_roots_real P bounded_integral_power_and_root, inferInstance,
    h_intro_56.toRingHom.comp (algebraMap (splitting_field_of_poly P) ℂ), ?_⟩
  intro c hc
  refine ⟨⟨h_intro_56.symm c, hmem c hc⟩, ?_⟩
  simp

end almost_complex_lattice_automorphic.E7
