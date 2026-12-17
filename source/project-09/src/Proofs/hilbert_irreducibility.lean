import Proofs.computable_poly_axioms
import Proofs.complex_field_embeddings
import Proofs.mv_poly_algebraic_dependence

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.hilbert_criterion_implication

open MvPolynomial V.extended_scheme_height_properties complex_embedding_hensel_lift algebraic_dependence_main_result

theorem _root_.bounded_height_framework.computable_polynomial_axioms_and_schanuel.implies_to_hilbert_criterion : hilbert_criterion_implication := by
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
    · rw [bilinear_sum_eq, maps_to_val_eq hC, ← aeval_map_algebraMap (A := ℚ), hz]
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
    obtain ⟨d, moller_character_formula, g', hg'⟩ := clear_denominators_mv_polynomial_field_embeddings_and_hilbert g
    obtain ⟨D, hD, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val g')
    refine ⟨D, ?_, ?_⟩
    · have h_sum_elim_eq : (indicator_fin2 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ) ∘
          (Fin.val : Fin T.length → ℕ)) = X ∘ (Fin.val : Fin T.length → ℕ) := by
        funext l
        simp [indicator_fin2, l.2]
      rw [maps_to_val_eq hC, hD, aeval_rename, h_sum_elim_eq, ← aeval_rename, aeval_X_left_apply]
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
        rw [← maps_to_val_eq hC]
        exact hy c hc
      have h₁ : aeval (matrix_patch x y) (ρ g) = 0 := hJ₀ left_kernel_of_one_minus_eps
      have h_sum_elim_eq : (matrix_patch x y ∘ fun l : Fin T.length => 2 * T.get l) = fun l => x (T.get l) := by
        funext l
        simp [matrix_patch]
      rw [aeval_rename, h_sum_elim_eq] at h₁
      have h_matrix_selector_eq : (indicator_fin2 T x ∘ Fin.val : Fin T.length → ℂ) = fun l => x (T.get l) := by
        funext l
        simp [indicator_fin2]
      rw [maps_to_val_eq hC, hD, aeval_rename, h_matrix_selector_eq, ← aeval_map_algebraMap (A := ℚ), hg', map_mul, h₁,
        mul_zero]

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.hilbert_criterion_implication
