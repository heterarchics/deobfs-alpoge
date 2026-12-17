import Proofs.root_height_bound_aux
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Proofs.mv_poly_l1_norm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
open bounded_height_framework Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition

namespace resultant_height_bounds_3

variable {σ : Type}

theorem degree_one_is_any (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  simpa using height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (σ := σ) (g := g) (m := 1)
      (by simpa using Nat.one_le_two_pow)

theorem height_bound_mul_zero_or_one {g : ℕ} {P z : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (hz : z = 0 ∨ z = 1) :
    main_estimates_and_descent g (P * z) := by
  rcases hz with rfl | rfl
  · simpa using height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x (σ := σ) g
  · simpa using hP

theorem height_bound_sylvester {g m n : ℕ} {f h : Polynomial (MvPolynomial σ ℤ)}
    (hf : ∀ k, main_estimates_and_descent g (f.coeff k))
    (hh : ∀ k, main_estimates_and_descent g (h.coeff k)) (i j : Fin (m + n)) : main_estimates_and_descent g (sylvester f h m n i j) := by
  unfold sylvester
  rw [Matrix.of_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.addCases_left]
    split_ifs
    · exact hh _
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x g
  · rw [Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x g

theorem height_bound_adjugate {g : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, main_estimates_and_descent g (M i j)) (i j : τ) :
    main_estimates_and_descent (Fintype.card τ * (g + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.gheight_matrix_det _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact degree_one_is_any g
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x g
  · exact hM k l

variable {γ ι K : Type} [Field K]

theorem monic_vanishing_implies_nonzero_degree {c : γ → K} {t : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (eval_nonzero : polynomial_eval_via_hom c t ϑ W = 0) : W.natDegree ≠ 0 := by
  intro h
  rw [eq_one_of_monic_natDegree_zero hW h] at eval_nonzero
  simp [polynomial_eval_via_hom] at eval_nonzero

theorem resultant_nonzero_under_evaluation {c : γ → K} {t : ι → K} {ϑ : K}
    {W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (eval_nonzero : polynomial_eval_via_hom c t ϑ W = 0) (exists_orthogonal_nilpotent_element : multivariate_polynomial_homogeneous.recursive_system_structure.polynomial_coefficient_vanishing_integral_over_ideal c t ϑ W)
    (hb : polynomial_eval_via_hom c t ϑ b ≠ 0) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t (resultant W b W.natDegree b.natDegree) ≠ 0 := by
  set N := W.natDegree
  set n := b.natDegree
  set φ := mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t
  set φ' := φ.rangeRestrict
  set s := φ.range.subtype
  have hs_mem : s.comp φ' = φ := RingHom.ext fun _ => rfl
  intro h0
  have hres : resultant (W.map φ') (b.map φ') N n = 0 := by
    rw [resultant_map_map]
    exact Subtype.ext h0
  obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hres
  have hf : (W.map φ').natDegree ≤ N := natDegree_map_le
  have hg : (b.map φ').natDegree ≤ n := natDegree_map_le
  set B₁ := ((degreeLT.basis φ.range N).prod (degreeLT.basis φ.range n)).reindex finSumFinEquiv
  set B₂ := degreeLT.basis φ.range (N + n)
  set L := sylvesterMap (W.map φ') (b.map φ') hf hg
  set Y := B₁.equivFun.symm v
  have hY : L Y = 0 := by
    apply B₂.repr.injective
    rw [map_zero]
    ext i
    have := congrFun (LinearMap.toMatrix_mulVec_repr B₁ B₂ L Y) i
    rw [toMatrix_sylvesterMap'] at this
    rw [← this]
    have hv' : (B₁.repr Y : Fin (N + n) → φ.range) = v := by
      rw [← Module.Basis.equivFun_apply]
      exact B₁.equivFun.apply_symm_apply v
    rw [hv', boolean_component_weight]
    rfl
  have coefficients_realizable_as_mvpolynomials : W.map φ' * (Y.2 : Polynomial φ.range) + b.map φ' *
      (Y.1 : Polynomial φ.range) = 0 := by
    simpa [L] using congrArg Subtype.val hY
  have homogeneous_form_eval_diophantine_approximation_main_2 := congrArg (fun p => (p.map s).eval ϑ) coefficients_realizable_as_mvpolynomials
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, hs_mem, eval_add, eval_mul,
    eval_map, Polynomial.map_zero, eval_zero] at homogeneous_form_eval_diophantine_approximation_main_2
  have h_eval_zero_2 : W.eval₂ φ ϑ = 0 := eval_nonzero
  have hb' : b.eval₂ φ ϑ ≠ 0 := hb
  rw [h_eval_zero_2, zero_mul, zero_add] at homogeneous_form_eval_diophantine_approximation_main_2
  have hr : ((Y.1 : Polynomial φ.range).map s).eval ϑ = 0 := by
    rw [eval_map]
    exact (mul_eq_zero.1 homogeneous_form_eval_diophantine_approximation_main_2).resolve_left hb'
  obtain ⟨a, ha, map_4⟩ := exists_support_eq_of_mem_lifts
    (lifts_iff_coeff_lifts _ |>.2 fun k => φ.rangeRestrict_surjective _ :
        (Y.1 : Polynomial φ.range) ∈ lifts φ')
  have total_coeff_degree : a.degree < W.degree := by
    have h1 : (Y.1 : Polynomial φ.range).degree < N := mem_degreeLT.1 Y.1.2
    rw [degree_eq_natDegree hW.ne_zero]
    unfold degree
    rw [map_4]
    exact h1
  have h_remainder_4 : polynomial_eval_via_hom c t ϑ a = 0 := by
    change a.eval₂ φ ϑ = 0
    rw [← eval_map, ← hs_mem, ← Polynomial.map_map, ha]
    exact hr
  have h_r_bound_le_qy : (Y.1 : Polynomial φ.range) = 0 := by
    ext k
    rw [← ha, coeff_map, coeff_zero]
    exact (exists_orthogonal_nilpotent_element a total_coeff_degree h_remainder_4 k).trans (ZeroMemClass.coe_zero _).symm
  have h_bound_plus_kappa : (Y.2 : Polynomial φ.range) = 0 := by
    rw [h_r_bound_le_qy, mul_zero, add_zero] at coefficients_realizable_as_mvpolynomials
    exact ((hW.map φ').mul_right_eq_zero_iff).1 coefficients_realizable_as_mvpolynomials
  apply cons_le_sum_pairs
  have log_height_nonneg_2 : Y = 0 := Prod.ext (Subtype.ext h_r_bound_le_qy) (Subtype.ext h_bound_plus_kappa)
  have : B₁.equivFun Y = v := B₁.equivFun.apply_symm_apply v
  rw [← this, log_height_nonneg_2, map_zero]

theorem resultant_bezout_with_height_bound {g : ℕ} {W b : Polynomial (MvPolynomial σ ℤ)} (hN : W.natDegree ≠ 0)
    (hW : ∀ k, main_estimates_and_descent g (W.coeff k)) (hb : ∀ k, main_estimates_and_descent g (b.coeff k)) :
    ∃ p r : Polynomial (MvPolynomial σ ℤ), r.natDegree ≤ W.natDegree ∧
      (∀ k, main_estimates_and_descent ((W.natDegree + b.natDegree) * (g + (W.natDegree + b.natDegree)) +
        (W.natDegree + b.natDegree) + (W.natDegree + b.natDegree)) (r.coeff k)) ∧
      W * p + b * r = C (resultant W b W.natDegree b.natDegree) := by
  set N := W.natDegree
  set n := b.natDegree
  have H : N ≠ 0 ∨ n ≠ 0 := Or.inl hN
  set v : (MvPolynomial σ ℤ)[X]_(N + n) := ⟨1, by simpa [Polynomial.mem_degreeLT,
    ← Nat.cast_add, Nat.pos_iff_ne_zero, not_and_or, -not_and] using H⟩
  set Y := adjSylvester (m := N) (n := n) W b v
  have key : (sylvesterMap W b le_rfl le_rfl Y).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester W b (m := N) (n := n) le_rfl le_rfl) v).1)
  refine ⟨Y.2, Y.1, natDegree_le_of_degree_le (mem_degreeLT.1 Y.1.2).le, fun k => ?_,
    by simpa [Algebra.smul_def, v] using key⟩
  set A := (sylvester W b N n).adjugate
  set B₁ := ((degreeLT.basis (MvPolynomial σ ℤ) N).prod
      (degreeLT.basis (MvPolynomial σ ℤ) n)).reindex
    finSumFinEquiv
  set B₂ := degreeLT.basis (MvPolynomial σ ℤ) (N + n)
  have hA : ∀ i j, main_estimates_and_descent ((N + n) * (g + (N + n))) (A i j) := fun i j => by
    simpa using height_bound_adjugate _ (height_bound_sylvester (m := N) (n := n) hW hb) i j
  have height_zero_one_bound : ∀ i, B₂.repr v i = 0 ∨ B₂.repr v i = 1 := fun i => by
    rw [degreeLT.basis_repr, coeff_one]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hx : ∀ j, main_estimates_and_descent ((N + n) * (g + (N + n)) + (N + n)) (Matrix.mulVec A (B₂.repr v) j) :=
      fun j => by
    simpa [Matrix.mulVec, dotProduct] using
      height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_polynomial_norm_height_bounds Finset.univ _
          fun i _ => height_bound_mul_zero_or_one (hA j i) (height_zero_one_bound i)
  have hz : ∀ j, ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 0 ∨
      ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 1 := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show B₁ (Fin.castAdd n i) = _ from degreeLT.basisProd_castAdd
        (R := MvPolynomial σ ℤ) N n i, degreeLT.basis_val, coeff_X_pow]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [show B₁ (Fin.natAdd N i) = _ from degreeLT.basisProd_natAdd (R := MvPolynomial σ ℤ) N n i]
      exact Or.inl (by simp)
  have hY : (Y.1 : Polynomial (MvPolynomial σ ℤ)).coeff k =
      ∑ j, Matrix.mulVec A (B₂.repr v) j * ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k := by
    simp only [Y, adjSylvester, Matrix.toLin_apply, Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum,
      Submodule.coe_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
    rfl
  rw [hY]
  simpa using height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_polynomial_norm_height_bounds Finset.univ _
      fun j _ => height_bound_mul_zero_or_one (hx j) (hz j)

theorem g_lower_bound_cubic {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (g : ℕ) : (g + 2) ^ 3 ≤ G' g := by
  have h_growth_axioms : (g + 2) ^ 3 ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := by
    unfold tower_growth_function_number_field_approximation_and_witt_vectors
    calc (g + 2) ^ 3 ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
            (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  have hG : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (h.1.2 x)
    unfold tower_growth_function_number_field_approximation_and_witt_vectors
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have is_match_at : ∀ k, g ≤ G^[k] g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)
  have h_sub_ne_zero : G g ≤ G^[9] g := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_succ_apply']
    exact h.1.1 (is_match_at 8)
  exact h_growth_axioms.trans ((h.1.2 g).trans (h_sub_ne_zero.trans (h.2 g)))

end resultant_height_bounds_3

open resultant_height_bounds_3 in
theorem auxiliary_polynomial_vanishing_from_nonvanishing_denominator : auxiliary_vanishing_via_nonvanishing_denominator := by
  intro a G G' reduce_polynomial_identity_to_S g K γ ι _ c t ϑ W b hW h_first_2 hbg eval_nonzero exists_orthogonal_nilpotent_element hb
  have hN := monic_vanishing_implies_nonzero_degree hW eval_nonzero
  obtain ⟨p, r, hr, hrc, fiber_product_construction⟩ := resultant_bezout_with_height_bound hN h_first_2.2 hbg.2
  have hs : W.natDegree + b.natDegree ≤ 2 * g := by
    have := h_first_2.1
    have := hbg.1
    omega
  have h_poly_ineq := g_lower_bound_cubic reduce_polynomial_identity_to_S g
  set s := W.natDegree + b.natDegree
  have hsize : s * (g + s) + s + s ≤ G' g := by
    refine le_trans ?_ h_poly_ineq
    have h1 := Nat.mul_le_mul hs (Nat.add_le_add_left hs g)
    have h2 : 2 * g * (g + 2 * g) + 2 * g + 2 * g ≤ (g + 2) ^ 3 := by ring_nf; nlinarith
    omega
  refine ⟨resultant W b W.natDegree b.natDegree, r, ?_, ⟨?_,
      fun k => height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 hsize (hrc k)⟩,
    resultant_height_bounds_3.resultant_nonzero_under_evaluation hW eval_nonzero exists_orthogonal_nilpotent_element hb, ?_⟩
  · refine height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (le_trans
      (by omega : s * (g + s) ≤ s * (g + s) + s + s) hsize) ?_
    unfold resultant
    simpa [s] using height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.gheight_matrix_det _ (height_bound_sylvester (m :=
        W.natDegree)
        (n := b.natDegree) h_first_2.2 hbg.2)
  · have := h_first_2.1
    have : g ≤ (g + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    omega
  · have h := congrArg (eval₂ (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t) ϑ) fiber_product_construction
    simp only [eval₂_add, eval₂_mul, eval₂_C] at h
    unfold polynomial_eval_via_hom at eval_nonzero ⊢
    rw [eval_nonzero, zero_mul, zero_add] at h
    rw [← h, mul_comm]

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
