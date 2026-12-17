module
public import Proofs.valuation_extension_complex
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open valuation_independence_main_theorems _root_.bounded_height_framework_2.gaussian_theta_transformations.Dual

namespace algebraic_independence_automorphisms

theorem ratio_fixed_by_automorphism {W ι : Type} {p : W → ι → ℂ} {σ : ℂ ≃+* ℂ} {b : W} (hp : p b ≠ 0)
    (h : equivariant_ratio_condition p σ b b) (i j : ι) : σ (p b i / p b j) = p b i / p b j := by
  obtain ⟨κ, hκ⟩ := h
  have hκ' : ∀ i, σ (p b i) = κ * p b i := fun i => by simpa using congrFun hκ i
  have h_nonneg_expression : κ ≠ 0 := by
    rintro rfl
    exact hp (funext fun i => by simpa using hκ' i)
  rw [map_div₀, hκ', hκ', mul_div_mul_left _ _ h_nonneg_expression]

theorem subfield_fixed_implies {W ι : Type} {p : W → ι → ℂ} {B : Subfield ℂ} {σ : ℂ ≃+* ℂ} (hσ : ∀ y ∈ B, σ y = y) {b : W}
    (hp : p b ≠ 0) (hb : number_field_p_adic_transfer p B b) : equivariant_ratio_condition p σ b b := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hp
  have h_sigma_ne_zero : σ (p b j) ≠ 0 := by simpa using hj
  refine ⟨σ (p b j) / p b j, funext fun i => ?_⟩
  have h := hσ _ (hb i j)
  rw [map_div₀, div_eq_div_iff h_sigma_ne_zero hj] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  linear_combination h

theorem countable_subfield_membership (hA : subfield_is_closed_under_automorphisms_valuation_extension_main_theorems_2) {W ι : Type} {p : W → ι → ℂ} {B : Subfield ℂ} (hB : Countable B)
    {b : W} (hp : p b ≠ 0) (h : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ B, σ y = y) → equivariant_ratio_condition p σ b b) : number_field_p_adic_transfer p B b :=
  fun i j => (hA B hB).2 _ fun σ hσ => ratio_fixed_by_automorphism hp (h σ hσ) i j

theorem algebraic_closure_of_rationals_countable : Countable dual_algebraic_closure_Q := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ dual_algebraic_closure_Q).trans ?_
  simp

theorem adjoin_finset_countable [Algebra dual_algebraic_closure_Q ℂ] {J : Type} [Finite J] (t : J → ℂ) :
    Countable (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range t)) := by
  have := algebraic_closure_of_rationals_countable
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le dual_algebraic_closure_Q (Set.range t)).trans (max_le (max_le ?_ ?_) le_rfl)
  · exact Cardinal.mk_le_aleph0
  · exact (Set.finite_range t).countable.le_aleph0

theorem alg_indep_extension_isomorphism [Algebra dual_algebraic_closure_Q ℂ] (hA : subfield_is_closed_under_automorphisms_valuation_extension_main_theorems_2) {J : Type} [Finite J] {t u : J → ℂ} (ht : AlgebraicIndependent dual_algebraic_closure_Q t)
    (hu : AlgebraicIndependent dual_algebraic_closure_Q u) :
    ∃ σ : ℂ ≃+* ℂ, (∀ c, σ (algebraMap dual_algebraic_closure_Q ℂ c) = algebraMap dual_algebraic_closure_Q ℂ c) ∧ ∀ i, σ (t i) = u i := by
  set E := IntermediateField.adjoin dual_algebraic_closure_Q (Set.range t)
  let φ := ht.aevalEquivField.symm.trans hu.aevalEquivField
  let j : E.toSubfield →+* ℂ := (IntermediateField.val _).toRingHom.comp φ.toRingHom
  have hE : Countable E.toSubfield := adjoin_finset_countable t
  obtain ⟨σ, hσ⟩ := (hA E.toSubfield hE).1 j
  refine ⟨σ, fun c => ?_, fun i => ?_⟩
  · have := hσ ⟨_, E.algebraMap_mem c⟩
    rw [this]
    exact congrArg Subtype.val (φ.commutes c)
  · have hX : (⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : E) =
        ht.aevalEquivField (algebraMap _ _ (MvPolynomial.X i)) :=
      Subtype.ext (by rw [ht.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X])
    have := hσ ⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
    rw [this]
    change (φ ⟨t i, _⟩ : ℂ) = u i
    rw [hX]
    simp [φ, hu.aevalEquivField_algebraMap_apply_coe]

end algebraic_independence_automorphisms

open algebraic_independence_automorphisms

theorem subfield_automorphism_closure_implication : verification_structure_A → subfield_is_closed_under_automorphisms_valuation_extension_main_theorems_2 → countable_subfield_closure_and_independence := by
  intro k hA _ K _ A L _ W ι _ _ G δ n 𝒞
  obtain ⟨hex, existence_special_eigenvector, -, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions⟩ := k.embedding_structure_valuation_independence_properties K ℂ A (lift_to_extended_index K)
  have fixed : ∀ (σ : ℂ ≃+* ℂ) (P : A.morphism_group (lift_to_extended_index K)) (χ : A.function_field_adjoin →+* ℂ), equivalent_under_automorphism σ P P → prime_avoids_spec_image P χ → (σ : ℂ →+* ℂ).comp χ = χ := by
    rintro σ P χ ⟨h, hP⟩ hχ
    have := (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions ℂ (σ : ℂ →+* ℂ) (lift_to_extended_index K) h).2 P χ hχ
    rw [hP] at this
    exact (existence_special_eigenvector P χ hχ).2 _ this
  refine ⟨fun B hB hL => ⟨?_, ?_, ?_⟩, fun u hu => ?_⟩
  · intro b χ hχ hb y
    refine (hA B hB).2 _ fun σ hσ => ?_
    have hs := 𝒞.nonvanishing_at_points σ (fun c => hσ _ (hL c)) b b (subfield_fixed_implies hσ (𝒞.p_ne_zero_padic_valuation_properties b) hb)
    exact congrArg (fun ψ : A.function_field_adjoin →+* ℂ => ψ y) (fixed σ _ χ hs hχ)
  · intro a χ hχ hB'
    refine countable_subfield_membership hA hB (𝒞.p_ne_zero_padic_valuation_properties _) fun σ hσ => 𝒞.decomposition_prop σ (fun c => hσ _ (hL c)) a a ?_
    have h_sigma_fixes_chi : (σ : ℂ →+* ℂ).comp χ = χ := RingHom.ext fun y => hσ _ (hB' y)
    have hK : (σ : ℂ →+* ℂ).comp (lift_to_extended_index K) = lift_to_extended_index K := by
      rw [← (existence_special_eigenvector a χ hχ).1, ← RingHom.comp_assoc, h_sigma_fixes_chi]
    refine ⟨hK, (hex χ (existence_special_eigenvector a χ hχ).1).unique ?_ hχ⟩
    simpa [h_sigma_fixes_chi] using (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions ℂ (σ : ℂ →+* ℂ) (lift_to_extended_index K) hK).2 a χ hχ
  · intro b c hb hc
    refine countable_subfield_membership hA hB (𝒞.p_ne_zero_padic_valuation_properties _) fun σ hσ => ?_
    have hF : is_g_invariant_measurable σ L := fun c => hσ _ (hL c)
    exact 𝒞.decomp_closed_sub σ hF b b c c (subfield_fixed_implies hσ (𝒞.p_ne_zero_padic_valuation_properties b) hb) (subfield_fixed_implies hσ (𝒞.p_ne_zero_padic_valuation_properties c) hc)
  · obtain ⟨b₀, χ₀, kernel_nonzero, hind, hχ₀⟩ := 𝒞.build_monic_poly
    obtain ⟨σ, h_alg_indep_ext, hσ⟩ := alg_indep_extension_isomorphism hA hind hu
    have hF : is_g_invariant_measurable σ L := fun c => h_alg_indep_ext _
    obtain ⟨b, κ, hκ⟩ := 𝒞.decomposition_mono σ hF b₀
    have hκ' : ∀ i, σ (𝒞.p b₀ i) = κ * 𝒞.p b i := fun i => by simpa using congrFun hκ i
    have sigma_nonzero : σ (𝒞.p b₀ (𝒞.f none)) ≠ 0 := by simpa using kernel_nonzero
    have h_nonneg_expression : κ ≠ 0 := fun h => sigma_nonzero (by rw [hκ', h, zero_mul])
    have b_ne_zero_x : 𝒞.p b (𝒞.f none) ≠ 0 := fun h => sigma_nonzero (by rw [hκ', h, mul_zero])
    obtain ⟨h, hP⟩ := 𝒞.nonvanishing_at_points σ hF b₀ b ⟨κ, hκ⟩
    refine ⟨b, (σ : ℂ →+* ℂ).comp χ₀, b_ne_zero_x, funext fun i => ?_, ?_⟩
    · rw [← hσ i]
      simp only [image_of_e_as_finset, boltzmann_factor, map_div₀, hκ', mul_div_mul_left _ _ h_nonneg_expression]
    · rw [← hP]
      exact (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions ℂ (σ : ℂ →+* ℂ) (lift_to_extended_index K) h).2 _ χ₀ hχ₀

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
