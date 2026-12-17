import Proofs.eval_ring_hom_axioms
import Proofs.computable_relation_closure
import Proofs.mv_poly_aeval_nonvanishing
import Proofs.recursively_enumerable_predicates
import Proofs.finset_map_decomposition
import Proofs.computable_predicate_class
import Proofs.parametrized_structure_bundle
import Proofs.signed_list_valuation
import Proofs.poly_coefficient_norms

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel
open MvPolynomial

namespace mordell_heights_and_laurent_derivatives

theorem char_zero_countable_field_embeds_complex (K : Type) [Field K] [CharZero K] [Countable K] :
    Nonempty (K →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis ℚ ℂ
  have h' : Cardinal.mk s' = Cardinal.mk ℂ :=
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs'
      Cardinal.mk_le_aleph0 (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm
  have hle : Cardinal.mk s ≤ Cardinal.mk s' := by
    rw [h', Cardinal.mk_complex]
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le
  obtain ⟨g⟩ := (Cardinal.le_def _ _).1 hle
  let e : MvPolynomial s ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ (Set.range ((↑) : s → K)) := hs.1.aevalEquiv
  let ψ : Algebra.adjoin ℚ (Set.range ((↑) : s → K)) →+* ℂ :=
    (MvPolynomial.aeval fun i => ((g i : s') : ℂ)).toRingHom.comp e.symm.toRingEquiv.toRingHom
  have h₁ : Function.Injective
      (MvPolynomial.aeval fun i => ((g i : s') : ℂ) : MvPolynomial s ℚ →ₐ[ℚ] ℂ) :=
    hs'.1.comp _ g.injective
  have hψ : Function.Injective ψ := h₁.comp e.symm.injective
  let _ : Algebra (Algebra.adjoin ℚ (Set.range ((↑) : s → K))) ℂ := ψ.toAlgebra
  have : Module.IsTorsionFree (Algebra.adjoin ℚ (Set.range ((↑) : s → K))) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hψ
  have := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : K →ₐ[Algebra.adjoin ℚ (Set.range ((↑) : s → K))] ℂ).toRingHom⟩

theorem prime_ideal_complex_point {ι : Type} [Countable ι] (P : Ideal (MvPolynomial ι ℚ)) [P.IsPrime] :
    ∃ z : ι → ℂ, ∀ f, aeval z f = 0 ↔ f ∈ P := by
  have : Countable (MvPolynomial ι ℚ) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  have : Countable (MvPolynomial ι ℚ ⧸ P) := Ideal.Quotient.mk_surjective.countable
  have : Countable (FractionRing (MvPolynomial ι ℚ ⧸ P)) :=
    (IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial ι ℚ ⧸ P))).countable
  have : CharZero (MvPolynomial ι ℚ ⧸ P) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  have : CharZero (FractionRing (MvPolynomial ι ℚ ⧸ P)) :=
    charZero_of_injective_algebraMap
      (IsFractionRing.injective (MvPolynomial ι ℚ ⧸ P) (FractionRing (MvPolynomial ι ℚ ⧸ P)))
  obtain ⟨e⟩ := char_zero_countable_field_embeds_complex (FractionRing (MvPolynomial ι ℚ ⧸ P))
  let j : MvPolynomial ι ℚ →+* ℂ :=
    (e.comp (algebraMap _ (FractionRing (MvPolynomial ι ℚ ⧸ P)))).comp (Ideal.Quotient.mk P)
  have hj : (aeval fun i => j (X i)).toRingHom = j :=
    MvPolynomial.ringHom_ext (fun r => DFunLike.congr_fun
      (RingHom.ext_rat ((aeval fun i => j (X i)).toRingHom.comp C) (j.comp C)) r) fun i => by simp
  refine ⟨fun i => j (X i), fun f => ?_⟩
  change (aeval fun i => j (X i)).toRingHom f = 0 ↔ _
  rw [hj]
  simp [j, map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem val_one_eq (hC : eval_ring_homomorphism_properties) {R : Type} [CommRing R] [i : Algebra ℤ R] (x : ℕ → R) (p : signed_nat_list) :
    p.val x = aeval x (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  obtain rfl : i = Ring.toIntAlgebra R := Subsingleton.elim _ _
  exact (hC p p).2.2.2.2.2.1 R x

theorem integral_element_via_factorial {σ : Type} (g : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ g' : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) g' = C (d : ℚ) * g := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (S := ℚ) g.coeffs
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  have : C ((b : ℤ) : ℚ) * g ∈ Set.range (map (σ := σ) (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_C_mul]
    by_cases h0 : g.coeff m = 0
    · rw [h0, mul_zero]
      exact ⟨0, map_zero _⟩
    · obtain ⟨y, hy⟩ := hb _ (coeff_mem_coeffs m h0)
      exact ⟨y, by rw [hy, Algebra.smul_def]; rfl⟩
  obtain ⟨g', hg'⟩ := this
  exact ⟨g', hg'⟩

theorem clear : computable_polynomial_axioms_and_schanuel.cone_lift_transfer_2 := by
  intro hC E T hE
  classical
  let J : Ideal (MvPolynomial ℕ ℚ) := Ideal.span
    ((fun c : signed_nat_list => map (algebraMap ℤ ℚ) (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) c)) '' {c | c ∈ E})
  let ρ : MvPolynomial (Fin T.length) ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ := rename fun l => 2 * T.get l
  let M : Submonoid (MvPolynomial ℕ ℚ) := (nonZeroDivisors (MvPolynomial (Fin T.length) ℚ)).map ρ
  by_cases hd : Disjoint (J : Set (MvPolynomial ℕ ℚ)) M
  · exfalso
    obtain ⟨P, hP, hJP, eq_inv_right⟩ := Ideal.exists_le_prime_disjoint J M hd
    obtain ⟨z, hz⟩ := prime_ideal_complex_point P
    have bilinear_sum_eq : matrix_patch (fun i => z (2 * i)) (fun i => z (2 * i + 1)) = z := by
      funext i
      simp only [matrix_patch]
      split_ifs with h <;> congr 1 <;> omega
    refine hE (fun i => z (2 * i)) ⟨fun i => z (2 * i + 1), fun c hc => ?_⟩ ?_
    · rw [bilinear_sum_eq, val_one_eq hC, ← aeval_map_algebraMap (A := ℚ), hz]
      exact hJP (Ideal.subset_span ⟨c, hc, rfl⟩)
    · rw [good_hypothesis, algebraicIndependent_iff]
      intro g hg
      have hρ : ρ g ∈ P := (hz _).1 (by rw [aeval_rename]; exact hg)
      by_contra hg0
      exact Set.disjoint_left.1 eq_inv_right hρ
        (Submonoid.mem_map.2 ⟨g, mem_nonZeroDivisors_of_ne_zero hg0, rfl⟩)
  · rw [Set.not_disjoint_iff] at hd
    obtain ⟨a, left_kernel_of_one_minus_eps, ha⟩ := hd
    obtain ⟨g, hg0, rfl⟩ := Submonoid.mem_map.1 ha
    obtain ⟨d, moller_character_formula, g', hg'⟩ := integral_element_via_factorial g
    obtain ⟨D, hD, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val g')
    refine ⟨D, ?_, ?_⟩
    · have h_sum_elim_eq_2 : (indicator_one (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ) ∘
          (Fin.val : Fin T.length → ℕ)) = X ∘ (Fin.val : Fin T.length → ℕ) := by
        funext l
        simp [indicator_one, l.2]
      rw [val_one_eq hC, hD, aeval_rename, h_sum_elim_eq_2, ← aeval_rename, aeval_X_left_apply]
      intro h
      have h₀ : g' = 0 := rename_injective _ Fin.val_injective (h.trans (map_zero _).symm)
      rw [h₀, map_zero] at hg'
      rcases mul_eq_zero.1 hg'.symm with h | h
      · exact moller_character_formula (by exact_mod_cast C_eq_zero.1 h)
      · exact nonZeroDivisors.ne_zero hg0 h
    · rintro x ⟨y, hy⟩
      have hJ₀ : J ≤ RingHom.ker (aeval (matrix_patch x y) : MvPolynomial ℕ ℚ →ₐ[ℚ] ℂ).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨c, hc, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aeval_map_algebraMap]
        rw [← val_one_eq hC]
        exact hy c hc
      have h₁ : aeval (matrix_patch x y) (ρ g) = 0 := hJ₀ left_kernel_of_one_minus_eps
      have h_sum_elim_eq_2 : (matrix_patch x y ∘ fun l : Fin T.length => 2 * T.get l) = fun l => x (T.get l) := by
        funext l
        simp [matrix_patch]
      rw [aeval_rename, h_sum_elim_eq_2] at h₁
      have h_matrix_selector_eq : (indicator_one T x ∘ Fin.val : Fin T.length → ℂ) = fun l => x (T.get l) := by
        funext l
        simp [indicator_one]
      rw [val_one_eq hC, hD, aeval_rename, h_matrix_selector_eq, ← aeval_map_algebraMap (A := ℚ), hg', map_mul, h₁,
        mul_zero]

end mordell_heights_and_laurent_derivatives

theorem iterate_satisfies_property : hypotheses :=
  have c := main_theorem_eval_ring_homomorphism
  have e := computability_namespace_instance
  have k := eval_ring_hom_computable_relation_implies_polynomial_axioms c e
  have d := computable_namespace_instance_computable_polynomial_axioms_and_schanuel c k
  have t := computable_predicate_class_instance c k d
  ⟨c, k, e, instance_computable_polynomial_axioms_and_schanuel_2, d, t, instance_computable_polynomial_axioms_and_schanuel_3 c k e d t (mordell_heights_and_laurent_derivatives.clear c), V.algebraic_independence_bounding.bounded_poly_closure_properties_holds⟩

end bounded_height_framework.algebraic_independence_bounding
