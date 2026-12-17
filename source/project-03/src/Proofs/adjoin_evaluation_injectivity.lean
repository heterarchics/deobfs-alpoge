module
public import Proofs.transcendence_basis_decomposition

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.local_valuation_approximation_adjoin
open Polynomial

section scaling_bound_with_height_control
variable {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (u : Fin n → K)

def aeval_to_adjoin_hom : MvPolynomial (Fin n) L →+* IntermediateField.adjoin L (Set.range u) :=
  (MvPolynomial.aeval fun i => (⟨u i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :
    IntermediateField.adjoin L (Set.range u))).toRingHom

theorem aeval_to_adjoin_coeq (P : MvPolynomial (Fin n) L) :
    (aeval_to_adjoin_hom (L := L) u P : K) = MvPolynomial.aeval u P := by
  change (IntermediateField.adjoin L (Set.range u)).val (MvPolynomial.aeval _ P) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

theorem aeval_to_adjoin_injective (hu : AlgebraicIndependent L u) : Function.Injective (aeval_to_adjoin_hom (L := L) u) :=
  fun P Q h => hu (by rw [← aeval_to_adjoin_coeq, ← aeval_to_adjoin_coeq, h])

theorem division_elimination_bound (x : K) (hx : x ∈ IntermediateField.adjoin L (Set.range u)) :
    ∃ P Q : MvPolynomial (Fin n) L, MvPolynomial.aeval u Q ≠ 0 ∧
      MvPolynomial.aeval u Q * x = MvPolynomial.aeval u P := by
  let S : IntermediateField L K :=
    { carrier := {x | ∃ P Q : MvPolynomial (Fin n) L, MvPolynomial.aeval u Q ≠ 0 ∧
        MvPolynomial.aeval u Q * x = MvPolynomial.aeval u P}
      mul_mem' := by
        rintro x y ⟨P₁, Q₁, h₁, e₁⟩ ⟨P₂, Q₂, h₂, e₂⟩
        refine ⟨P₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
        rw [map_mul, map_mul, ← e₁, ← e₂]
        ring
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro x y ⟨P₁, Q₁, h₁, e₁⟩ ⟨P₂, Q₂, h₂, e₂⟩
        refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← e₁, ← e₂]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, by simp, by simp⟩
      inv_mem' := by
        rintro x ⟨P, Q, h, e⟩
        by_cases hx : x = 0
        · exact ⟨0, 1, by simp, by simp [hx]⟩
        refine ⟨Q, P, ?_, ?_⟩
        · rw [← e]
          exact mul_ne_zero h hx
        · rw [← e]
          field_simp }
  have hle : IntermediateField.adjoin L (Set.range u) ≤ S :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩)
  exact hle hx

theorem clear_rational_denominators (s : Finset (IntermediateField.adjoin L (Set.range u))) :
    ∃ Q : MvPolynomial (Fin n) L, aeval_to_adjoin_hom (L := L) u Q ≠ 0 ∧
      ∀ e ∈ s, aeval_to_adjoin_hom (L := L) u Q * e ∈ Set.range (aeval_to_adjoin_hom (L := L) u) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert e s he ih =>
    obtain ⟨Q, hQ, hs⟩ := ih
    obtain ⟨P₁, Q₁, hQ₁, e₁⟩ := division_elimination_bound u (e : K) e.2
    have h_aeval_nonzero_3 : aeval_to_adjoin_hom (L := L) u Q₁ ≠ 0 := by
      intro h
      apply hQ₁
      rw [← aeval_to_adjoin_coeq, h]
      rfl
    have e₁' : aeval_to_adjoin_hom (L := L) u Q₁ * e = aeval_to_adjoin_hom (L := L) u P₁ := by
      apply Subtype.ext
      rw [IntermediateField.coe_mul, aeval_to_adjoin_coeq, aeval_to_adjoin_coeq, e₁]
    refine ⟨Q * Q₁, by rw [map_mul]; exact mul_ne_zero hQ h_aeval_nonzero_3, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨Q * P₁, by rw [map_mul, map_mul, mul_assoc, e₁']⟩
    · obtain ⟨P, hP⟩ := hs x hx
      exact ⟨P * Q₁, by rw [map_mul, map_mul, hP]; ring⟩

end scaling_bound_with_height_control

theorem primitive_element_separating_local_valuation_approximation_adjoin_2 : primitive_element_separating_local_valuation_approximation_adjoin_3 := by
  intro L K _ _ _ _ n u hu hfin
  classical
  set E := IntermediateField.adjoin L (Set.range u) with hE
  set ψ := aeval_to_adjoin_hom (L := L) u with def_psi
  have hψ := aeval_to_adjoin_injective u hu
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  obtain ⟨lattice_height_bound, hθ₀⟩ := Field.exists_primitive_element E K
  have h_is_integral_7 : IsIntegral E lattice_height_bound := .of_finite E lattice_height_bound
  set g := minpoly E lattice_height_bound with hg
  have hgm : g.Monic := minpoly.monic h_is_integral_7
  obtain ⟨Q, hQ, hQs⟩ := clear_rational_denominators u g.coeffs
  set c := ψ Q with hc
  set θ : K := algebraMap E K c * lattice_height_bound with hθ
  set lift_to_zmod_p_pow := g.scaleRoots c with hfE
  have h_monic_5 : lift_to_zmod_p_pow.Monic := (monic_scaleRoots_iff c).2 hgm
  have h_height_nonneg_2 : aeval θ lift_to_zmod_p_pow = 0 := scaleRoots_aeval_eq_zero (minpoly.aeval E lattice_height_bound)
  have coeff_in_range : ∀ i, lift_to_zmod_p_pow.coeff i ∈ Set.range ψ := by
    intro i
    rw [hfE, coeff_scaleRoots]
    by_cases hi : g.coeff i = 0
    · exact ⟨0, by simp [hi]⟩
    rcases Nat.lt_or_ge i g.natDegree with hlt | independent_on_Z
    · obtain ⟨P, hP⟩ := hQs _ (coeff_mem_coeffs hi)
      obtain ⟨k, hk⟩ : ∃ k, g.natDegree - i = k + 1 := ⟨g.natDegree - i - 1, by omega⟩
      refine ⟨P * Q ^ k, ?_⟩
      rw [map_mul, map_pow, hP, ← hc, hk, pow_succ]
      ring
    · have hdi : i = g.natDegree := le_antisymm (le_natDegree_of_ne_zero hi) independent_on_Z
      refine ⟨1, ?_⟩
      rw [map_one, hdi, Nat.sub_self, pow_zero, mul_one, hgm.coeff_natDegree]
  obtain ⟨f, hf⟩ := (mem_lifts lift_to_zmod_p_pow).1 ((lifts_iff_coeff_lifts lift_to_zmod_p_pow).2 coeff_in_range)
  have hfm : f.Monic := monic_of_injective hψ (hf ▸ h_monic_5)
  have hc0 : algebraMap E K c ≠ 0 := (map_ne_zero_iff _ (algebraMap E K).injective).2 hQ
  have adjoin_eq_top_2 : IntermediateField.adjoin E {θ} = ⊤ := by
    rw [eq_top_iff, ← hθ₀, IntermediateField.adjoin_simple_le_iff]
    have h : lattice_height_bound = algebraMap E K c⁻¹ * θ := by
      rw [hθ, map_inv₀, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    rw [h]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self E θ)
  have h_y_prop : IsIntegral E θ := .of_finite E θ
  have exists_orthogonal_nilpotent_element : minpoly E θ = lift_to_zmod_p_pow := by
    obtain ⟨r, hr⟩ := minpoly.dvd E θ h_height_nonneg_2
    have hmm := minpoly.monic h_y_prop
    have hrm : r.Monic := hmm.of_mul_monic_left (hr ▸ h_monic_5)
    have total_coeff_degree : (minpoly E θ).natDegree = lift_to_zmod_p_pow.natDegree := by
      rw [hfE, natDegree_scaleRoots, ← IntermediateField.adjoin.finrank h_y_prop,
        ← IntermediateField.adjoin.finrank h_is_integral_7, adjoin_eq_top_2, hθ₀]
    have hr0 : r.natDegree = 0 := by
      have h := congrArg natDegree hr
      rw [hmm.natDegree_mul hrm] at h
      omega
    rw [hr, eq_one_of_monic_natDegree_zero hrm hr0, mul_one]
  have hsep : lift_to_zmod_p_pow.Separable := exists_orthogonal_nilpotent_element ▸ Algebra.IsSeparable.isSeparable E θ
  obtain ⟨a, b, hab⟩ := hsep
  obtain ⟨D, hD, hDs⟩ := clear_rational_denominators u (a.coeffs ∪ b.coeffs)
  have hlift : ∀ p : E[X], (∀ x ∈ p.coeffs, ψ D * x ∈ Set.range ψ) →
      ∃ P : (MvPolynomial (Fin n) L)[X], P.map ψ = C (ψ D) * p := by
    intro p hp
    refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ?_)
    rw [coeff_C_mul]
    by_cases hi : p.coeff i = 0
    · exact ⟨0, by simp [hi]⟩
    · exact hp _ (coeff_mem_coeffs hi)
  obtain ⟨A, hA⟩ := hlift a fun x hx => hDs x (Finset.mem_union_left _ hx)
  obtain ⟨B, hB⟩ := hlift b fun x hx => hDs x (Finset.mem_union_right _ hx)
  have hcomp : (algebraMap E K).comp ψ = (MvPolynomial.aeval u).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
    · simp [def_psi, aeval_to_adjoin_hom]
    · simp [def_psi, aeval_to_adjoin_hom]
  refine ⟨θ, f, A, B, D, ?_, hfm, ?_, ?_, ?_⟩
  · rw [← IntermediateField.adjoin_adjoin_left, adjoin_eq_top_2, IntermediateField.restrictScalars_top]
  · rw [← hcomp, ← eval₂_map, hf, ← aeval_def]
    exact h_height_nonneg_2
  · apply map_injective ψ hψ
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, hA, hB, hf,
      Polynomial.map_C, mul_assoc, mul_assoc, ← mul_add, hab, mul_one]
  · rintro rfl
    exact hD (map_zero ψ)

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_one_spectrum_transfer.local_valuation_approximation_adjoin
