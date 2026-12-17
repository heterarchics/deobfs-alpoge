import Proofs.shift_aeval_commute

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.algebraic_dependence_main_result

open MvPolynomial V.extended_scheme_height_properties complex_embedding_hensel_lift

theorem mv_polynomial_countable_algebraic_dependence_main_result {ι : Type} [Countable ι] : Countable (MvPolynomial ι ℚ) :=
  Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

theorem clear_denominators_mv_polynomial_field_embeddings_and_hilbert {σ : Type} (g : MvPolynomial σ ℚ) :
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

theorem algebraic_dependence_transfer_algebraic_dependence_main_result {N : ℕ} {η x : ℕ → ℂ} (hB : equiv_structure N η x) (g : MvPolynomial (Fin N) ℚ)
    (hg : aeval (fun i : Fin N => η i) g = 0) : aeval (fun i : Fin N => x i) g = 0 := by
  obtain ⟨d, hd, g', hg'⟩ := clear_denominators_mv_polynomial_field_embeddings_and_hilbert g
  have e : ∀ v : Fin N → ℂ, aeval v g' = d * aeval v g := by
    intro v
    rw [← aeval_map_algebraMap (A := ℚ), hg', map_mul, aeval_C]
    simp
  have := hB g' (by rw [e, hg, mul_zero])
  rw [e] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hd)

theorem is_algebraic_from_relation (hC : eval_ring_homomorphism_properties) (T : List ℕ) (η : ℕ → ℂ) (q : signed_nat_list) (a : ℂ)
    (h : alg_hom_smoothness q a (indicator_fin2 T η)) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))) a := by
  set R₀ := Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))
  have hmem : ∀ l, indicator_fin2 T η l ∈ R₀ := by
    intro l
    by_cases hl : l < T.length
    · have hp : indicator_fin2 T η l = η (T.get ⟨l, hl⟩) := by simp [indicator_fin2, hl]
      rw [hp]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
    · have hp : indicator_fin2 T η l = 0 := by simp [indicator_fin2, hl]
      rw [hp]
      exact R₀.zero_mem
  let v : ℕ → R₀ := fun l => ⟨indicator_fin2 T η l, hmem l⟩
  have hk : ∀ p : MvPolynomial ℕ ℤ, (Polynomial.aeval a).toRingHom
      (aeval (cons_nat Polynomial.X fun l => Polynomial.C (v l)) p) = aeval (cons_nat a (indicator_fin2 T η)) p := by
    intro p
    have hf : (⇑(Polynomial.aeval a).toRingHom ∘ fun l => Polynomial.C (v l)) = indicator_fin2 T η := by
      funext l
      simp [v]
    rw [algHom_commutes_aeval_complex_embedding_hensel_lift, prepend_map_commute, hf]
    simp
  refine ⟨aeval (cons_nat Polynomial.X fun l => Polynomial.C (v l)) (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) q), fun hP => ?_, ?_⟩
  · have := congrArg (fun r => (Polynomial.aeval a).toRingHom (Polynomial.derivative r)) hP
    simp only [derivative_aeval_shift, hk, map_zero] at this
    apply h.2
    rw [maps_to_val_eq hC, val_X_pderiv hC]
    exact this
  · exact (hk _).trans ((maps_to_val_eq hC _ q).symm.trans h.1)

theorem finite_solution_set_algebraic_dependence_main_result (hC : eval_ring_homomorphism_properties) (q : signed_nat_list) (u : ℕ → ℂ) :
    {a | alg_hom_smoothness q a u}.Finite := by
  let P : Polynomial ℂ := aeval (cons_nat Polynomial.X fun l => Polynomial.C (u l)) (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) q)
  have boolean_component_weight : ∀ a, q.val (cons_nat a u) = P.eval a := fun a => by rw [maps_to_val_eq hC, aeval_shift_eval_eq]
  have hd : ∀ a, (q.expand_by_count 0).val (cons_nat a u) = (Polynomial.derivative P).eval a := fun a => by
    rw [maps_to_val_eq hC, val_X_pderiv hC, derivative_aeval_shift, aeval_shift_eval_eq]
  by_cases hP : P = 0
  · refine Set.finite_empty.subset fun a ha => ?_
    apply ha.2
    rw [hd, hP]
    simp
  · exact (Polynomial.finite_setOfPred_isRoot hP).subset fun a ha => by
      simpa [Polynomial.IsRoot, boolean_component_weight] using ha.1

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.algebraic_dependence_main_result
