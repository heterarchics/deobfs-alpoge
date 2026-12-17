import Proofs.witt_vector_p_adic_filtration
import Proofs.homogeneous_dehomogenize

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem homogeneous_poly_witt_factorization (p : ℕ) [Fact p.Prime] (d : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (hd : 1 ≤ d) (hF : F.IsHomogeneous d) (hp : ¬ (p : ℤ) ∣ eval_two_var F 1 0)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) F)) :
    ∃ α β : Fin d → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      MvPolynomial.map (Int.castRingHom (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) F =
        ∏ i, (C (α i) * X 0 + C (β i) * X 1) ∧
      (∀ i, (α i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0 := by
  classical
  have hφ : ∀ x : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), WittVector.constantCoeff x = x.coeff 0 :=
      fun _ => rfl
  have hφc : (WittVector.constantCoeff : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p).comp
      (Int.castRingHom (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) = Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
    RingHom.ext_int _ _
  have hc : (mv_polynomial_two_to_univariate_eval ℤ F).coeff d = eval_two_var F 1 0 := by
    rw [homogeneous_univariate_coeff_liouville_witt_cardinality hF le_rfl, eval_two_var, homogeneous_eval_at_one_zero hF]
    simp
  have hunit : Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (eval_two_var F 1 0) ≠ 0 := by
    rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p]
    exact hp
  obtain ⟨monotone_in_g_independence_valuation, poly_exists_2⟩ : ∃ g : Polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), g = (mv_polynomial_two_to_univariate_eval ℤ F).map
      (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :=
    ⟨_, rfl⟩
  have h_diophantine_result : (MvPolynomial.map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) F).IsHomogeneous d := hF.map _
  have finrank_pos_3 : mv_polynomial_two_to_univariate_eval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) F) =
      monotone_in_g_independence_valuation := by
    rw [dehomogenize_commutes_with_map, poly_exists_2]
  have h_continuous_quotient : Squarefree monotone_in_g_independence_valuation := by rw [← finrank_pos_3]; exact dehomogenize_preserves_squarefree h_diophantine_result hsq
  have h_coeff_ne_zero_3 : monotone_in_g_independence_valuation.coeff d ≠ 0 := by rw [poly_exists_2, Polynomial.coeff_map, hc]; exact hunit
  have h_coeff_degree_2 : monotone_in_g_independence_valuation.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (by rw [← finrank_pos_3]; exact dehomogenize_homogeneous_natDegree_le h_diophantine_result) h_coeff_ne_zero_3
  have hsep : monotone_in_g_independence_valuation.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr h_continuous_quotient
    | exact (PerfectField.separable_iff_squarefree (f := monotone_in_g_independence_valuation)).2 h_continuous_quotient
  have hnd : monotone_in_g_independence_valuation.roots.Nodup := Polynomial.nodup_roots hsep
  have h_coeff_zero_ne : monotone_in_g_independence_valuation ≠ 0 := fun h => h_coeff_ne_zero_3 (by rw [h, Polynomial.coeff_zero])
  have hcard : Multiset.card monotone_in_g_independence_valuation.roots = d := by
    rw [← h_coeff_degree_2]
    first
    | exact IsAlgClosed.card_roots_eq_natDegree
    | exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits monotone_in_g_independence_valuation)
    | exact (Polynomial.splits_iff_x (IsAlgClosed.splits monotone_in_g_independence_valuation)).symm
  have h_card_sum : monotone_in_g_independence_valuation.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  obtain ⟨r, h_def_x3⟩ : ∃ r : Fin d → probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p,
      r = fun i => ((monotone_in_g_independence_valuation.roots.toFinset.equivFinOfCardEq h_card_sum).symm i : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := ⟨_, rfl⟩
  have h_injective_r : Function.Injective r := by
    intro i j h
    rw [h_def_x3] at h
    exact (monotone_in_g_independence_valuation.roots.toFinset.equivFinOfCardEq h_card_sum).symm.injective (Subtype.ext h)
  have all_roots : ∀ i, monotone_in_g_independence_valuation.IsRoot (r i) := by
    intro i
    have hm := ((monotone_in_g_independence_valuation.roots.toFinset.equivFinOfCardEq h_card_sum).symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h_coeff_zero_ne] at hm
    rw [h_def_x3]
    exact hm
  have h_deriv_nonzero : ∀ i, monotone_in_g_independence_valuation.derivative.eval (r i) ≠ 0 := fun i =>
    Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id _) hsep (all_roots i)
  obtain ⟨h_finitely_generated, h_poly_exists_4⟩ : ∃ g : Polynomial (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      g = (mv_polynomial_two_to_univariate_eval ℤ F).map (Int.castRingHom (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) := ⟨_, rfl⟩
  have h_map_const : h_finitely_generated.map WittVector.constantCoeff = monotone_in_g_independence_valuation := by
    rw [h_poly_exists_4, Polynomial.map_map, hφc, poly_exists_2]
  have s_comp_c_eq : h_finitely_generated.coeff d = Int.castRingHom (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (eval_two_var F 1 0) := by
    rw [h_poly_exists_4, Polynomial.coeff_map, hc]
  have coeff_zero_eq_eval : (h_finitely_generated.coeff d).coeff 0 = Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (eval_two_var F 1 0) := by
    rw [s_comp_c_eq, ← hφ, ← RingHom.comp_apply, hφc]
  have coeff_is_unit : IsUnit (h_finitely_generated.coeff d) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ ?_
    rw [coeff_zero_eq_eval]
    exact hunit
  have nat_degree_preserved : h_finitely_generated.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (by rw [h_poly_exists_4]; exact Polynomial.natDegree_map_le.trans (dehomogenize_homogeneous_natDegree_le hF))
          coeff_is_unit.ne_zero
  have h_leading_coeff : h_finitely_generated.leadingCoeff = h_finitely_generated.coeff d := by rw [Polynomial.leadingCoeff, nat_degree_preserved]
  have hlift : ∀ i, ∃ ρ : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), h_finitely_generated.eval ρ = 0 ∧ ρ.coeff 0 = r i := by
    intro i
    refine witt_vector_p_adic.hensel_lift_root_witt_vector p h_finitely_generated (by rw [h_leading_coeff]; exact coeff_is_unit)
        (r i) ?_ ?_
    · rw [h_map_const]; exact all_roots i
    · rw [h_map_const]; exact h_deriv_nonzero i
  choose ρ hρ hρr using hlift
  have h_galois_injective : Function.Injective ρ := fun i j h => h_injective_r (by rw [← hρr i, ← hρr j, h])
  have h_coeff_ne_zero : h_finitely_generated ≠ 0 := fun h => coeff_is_unit.ne_zero (by rw [h, Polynomial.coeff_zero])
  have hle : Finset.univ.val.map ρ ≤ h_finitely_generated.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map h_galois_injective)]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (Polynomial.mem_roots h_coeff_ne_zero).mpr (hρ i)
  have card_fin_arrow : Multiset.card (Finset.univ.val.map ρ) = d := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hroots : h_finitely_generated.roots = Finset.univ.val.map ρ := by
    refine (Multiset.eq_of_le_of_card_le hle ?_).symm
    rw [card_fin_arrow, ← nat_degree_preserved]
    exact Polynomial.card_roots' h_finitely_generated
  have h_log_factorial_bound : h_finitely_generated = Polynomial.C (h_finitely_generated.coeff d) * ∏ i, (Polynomial.X - Polynomial.C (ρ i)) := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := h_finitely_generated)
        (by rw [hroots, card_fin_arrow, nat_degree_preserved])
    rw [hroots, Multiset.map_map, h_leading_coeff] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  obtain ⟨α, hα⟩ : ∃ α : Fin d → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      α = fun i => if i = ⟨0, hd⟩ then h_finitely_generated.coeff d else 1 := ⟨_, rfl⟩
  have hα0 : ∀ i, (α i).coeff 0 ≠ 0 := by
    intro i
    by_cases hi : i = ⟨0, hd⟩
    · have e : α i = h_finitely_generated.coeff d := by rw [hα]; exact if_pos hi
      rw [e, coeff_zero_eq_eval]
      exact hunit
    · have e : α i = 1 := by rw [hα]; exact if_neg hi
      rw [e, ← hφ, map_one]
      exact one_ne_zero
  have h_prod_eq_coeff : ∏ i, α i = h_finitely_generated.coeff d := by
    rw [hα]
    simp [Finset.prod_ite_eq']
  have h_linear_map_2 : ∀ i, mv_polynomial_two_to_univariate_eval (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (C (α i) * X 0 + C (-(α i * ρ i)) * X 1) =
      Polynomial.C (α i) * (Polynomial.X - Polynomial.C (ρ i)) := by
    intro i
    simp [mv_polynomial_two_to_univariate_eval, Polynomial.algebraMap_apply] <;> ring
  refine ⟨α, fun i => -(α i * ρ i), ?_, hα0, ?_⟩
  · refine dehomogenize_homogeneous_injective (hF.map _) ?_ ?_
    · have h := IsHomogeneous.prod Finset.univ
        (fun i => (C (α i) * X 0 + C (-(α i * ρ i)) * X 1 : MvPolynomial (Fin 2)
            (WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))))
        (fun _ => 1)
        (fun i _ => (isHomogeneous_C_mul_X _ (0 : Fin 2)).add (isHomogeneous_C_mul_X _ (1 : Fin 2)))
      simpa using h
    · rw [dehomogenize_commutes_with_map, ← h_poly_exists_4, map_prod]
      simp only [h_linear_map_2]
      rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, h_prod_eq_coeff]
      exact h_log_factorial_bound
  · intro i j hij
    show (α i * -(α j * ρ j) - α j * -(α i * ρ i)).coeff 0 ≠ 0
    have e : α i * -(α j * ρ j) - α j * -(α i * ρ i) = α i * α j * (ρ i - ρ j) := by ring
    rw [e, ← hφ, map_mul, map_mul, map_sub]
    simp only [hφ, hρr]
    exact mul_ne_zero (mul_ne_zero (hα0 i) (hα0 j)) (sub_ne_zero.mpr (h_injective_r.ne hij))

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
