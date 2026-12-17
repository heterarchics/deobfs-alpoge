module
public import Proofs.partial_derivative_expansion

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution.subst_degree_bounds
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution.partial_derivative_expansion

section Degrees
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r))
  (matrix_map_K_to_C : γ → k)

omit [Fintype γ] in
theorem eval2_hom_total_degree_bound_subst_degree_bounds (b : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (eval₂Hom (Int.castRingHom (MvPolynomial (Option (Fin s)) k))
      (Sum.elim (fun g => C (matrix_map_K_to_C g)) (fun i => X (some i))) b).totalDegree ≤ b.totalDegree := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((Int.castRingHom (MvPolynomial (Option (Fin s)) k)) (b.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : k →+* MvPolynomial (Option (Fin s)) k), totalDegree_C]
  rw [h1, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => totalDegree_pow _ _).trans ?_)
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd)
  show _ ≤ d i
  calc d i * (Sum.elim (fun g => C (matrix_map_K_to_C g)) (fun i => (X (some i) : MvPolynomial (Option (Fin s)) k)) i).totalDegree
      ≤ d i * 1 := by
        gcongr
        rcases i with g | i
        · simp
        · simp [totalDegree_X]
    _ = d i := mul_one _

omit [Fintype γ] in
theorem subst_total_degree_bound (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (e : ℕ)
    (he : ∀ n, h.coeff n ≠ 0 → n + (h.coeff n).totalDegree ≤ e) : (subst matrix_map_K_to_C h).totalDegree ≤ e := by
  rw [subst, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun n hn => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have hn' := he n (Polynomial.mem_support_iff.mp hn)
  have := eval2_hom_total_degree_bound_subst_degree_bounds matrix_map_K_to_C (h.coeff n)
  have hX : ((X none : MvPolynomial (Option (Fin s)) k) ^ n).totalDegree ≤ n :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  omega

omit [Fintype γ] in
theorem subst_degree_bound_from {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : bounded_univariate_poly_of_mv g h) : (subst matrix_map_K_to_C h).totalDegree ≤ 2 * g := by
  refine subst_total_degree_bound matrix_map_K_to_C h _ fun n hn => ?_
  have h1 : n ≤ g := (Polynomial.le_natDegree_of_ne_zero hn).trans hh.1
  have h2 := (hh.2 n).1
  omega

omit [Fintype γ] in
theorem derivative_subst_degree_bound {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : bounded_univariate_poly_of_mv g h) : (subst matrix_map_K_to_C (Polynomial.derivative h)).totalDegree ≤ 2 * g := by
  refine subst_total_degree_bound matrix_map_K_to_C _ _ fun n hn => ?_
  rw [Polynomial.coeff_derivative] at hn ⊢
  have hn1 : h.coeff (n + 1) ≠ 0 := fun h0 => hn (by simp [h0])
  have h1 : n + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero hn1).trans hh.1
  have h2 : (h.coeff (n + 1) * ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1)).totalDegree ≤ g := by
    refine (totalDegree_mul _ _).trans ?_
    have : ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1).totalDegree = 0 := by
      rw [show ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1) = C ((n : ℤ) + 1) by simp, totalDegree_C]
    rw [this, add_zero]
    exact (hh.2 (n + 1)).1
  omega

theorem pderiv_total_degree_bound_subst_degree_bounds {τ : Type} (m : τ) (b : MvPolynomial τ ℤ) :
    (pderiv m b).totalDegree ≤ b.totalDegree := by
  classical
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hd))
  change Finsupp.degree (d - Finsupp.single m 1) ≤ Finsupp.degree d
  exact Finsupp.degree_mono tsub_le_self

omit [Fintype γ] in
theorem pderiv_coeff_commute_subst_degree_bounds (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (m : γ ⊕ Fin s) (n : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (pderiv m b)).coeff n = pderiv m (h.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]

omit [Fintype γ] in
theorem pderiv_subst_degree_bound {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : bounded_univariate_poly_of_mv g h)
    (m : γ ⊕ Fin s) : (subst matrix_map_K_to_C (h.sum fun n b => Polynomial.monomial n (pderiv m b))).totalDegree ≤ 2 * g := by
  refine subst_total_degree_bound matrix_map_K_to_C _ _ fun n hn => ?_
  rw [pderiv_coeff_commute_subst_degree_bounds] at hn ⊢
  have hn1 : h.coeff n ≠ 0 := fun h0 => hn (by simp [h0])
  have h1 : n ≤ g := (Polynomial.le_natDegree_of_ne_zero hn1).trans hh.1
  have h2 := (pderiv_total_degree_bound_subst_degree_bounds m (h.coeff n)).trans (hh.2 n).1
  omega

theorem degree_bound_subst_degree_bounds_2 {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : bounded_univariate_poly_of_mv g h)
    (ζ : γ ⊕ Fin s → k) : (partial_derivative_sum matrix_map_K_to_C ζ h).totalDegree ≤ 2 * g := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact pderiv_subst_degree_bound matrix_map_K_to_C hh m

omit [Fintype σ] [DecidableEq σ] in
theorem degree_bound_subst_degree_bounds_3 {g : ℕ} (hW : bounded_univariate_poly_of_mv g 𝒮.W) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : bounded_univariate_poly_of_mv g h) (ζ : γ ⊕ Fin s → k) : (quotient_rule_numerator 𝒮 matrix_map_K_to_C ζ h).totalDegree ≤ 4 * g := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have := degree_bound_subst_degree_bounds_2 matrix_map_K_to_C hh ζ
    have := derivative_subst_degree_bound matrix_map_K_to_C hW
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have := derivative_subst_degree_bound matrix_map_K_to_C hh
    have := degree_bound_subst_degree_bounds_2 matrix_map_K_to_C hW ζ
    omega

omit [Fintype γ] [DecidableEq σ] in
theorem degree_bound_subst_degree_bounds_4 {g : ℕ} (hW : bounded_univariate_poly_of_mv g 𝒮.W) (hB : bounded_univariate_poly_of_mv g 𝒮.B)
    (hA : ∀ l, bounded_univariate_poly_of_mv g (𝒮.A l)) : (discriminant_denominator 𝒮 matrix_map_K_to_C).totalDegree ≤ (card (σ ⊕ Fin r) + 2) * (2 * g) := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_mul (subst matrix_map_K_to_C (Polynomial.derivative 𝒮.W)) (subst matrix_map_K_to_C 𝒮.B)
  have h2 := derivative_subst_degree_bound matrix_map_K_to_C hW
  have h3 := subst_degree_bound_from matrix_map_K_to_C hB
  have h4 : (∏ l, subst matrix_map_K_to_C (𝒮.A l)).totalDegree ≤ card (σ ⊕ Fin r) * (2 * g) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => subst_degree_bound_from matrix_map_K_to_C (hA l)).trans ?_
    simp
  nlinarith

theorem degree_bound_subst_degree_bounds_5 {g : ℕ} (hW : bounded_univariate_poly_of_mv g 𝒮.W) (hB : bounded_univariate_poly_of_mv g 𝒮.B)
    (hA : ∀ l, bounded_univariate_poly_of_mv g (𝒮.A l)) (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) :
    (wronskian_style_cross_term 𝒮 matrix_map_K_to_C ζ l).totalDegree ≤ (card (σ ⊕ Fin r) + 2) * (2 * g) := by
  have hN : 1 ≤ card (σ ⊕ Fin r) := Fintype.card_pos_iff.mpr ⟨l⟩
  obtain ⟨N, hN'⟩ : ∃ N, card (σ ⊕ Fin r) = N + 1 := ⟨_, (Nat.sub_add_cancel hN).symm⟩
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (quotient_rule_numerator 𝒮 matrix_map_K_to_C ζ (𝒮.A l) * subst matrix_map_K_to_C 𝒮.B - quotient_rule_numerator 𝒮 matrix_map_K_to_C ζ 𝒮.B * subst matrix_map_K_to_C (𝒮.A l)).totalDegree ≤
      6 * g := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := degree_bound_subst_degree_bounds_3 𝒮 matrix_map_K_to_C hW (hA l) ζ
      have := subst_degree_bound_from matrix_map_K_to_C hB
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := degree_bound_subst_degree_bounds_3 𝒮 matrix_map_K_to_C hW hB ζ
      have := subst_degree_bound_from matrix_map_K_to_C (hA l)
      omega
  have h2 : (∏ l' ∈ Finset.univ.erase l, subst matrix_map_K_to_C (𝒮.A l')).totalDegree ≤ N * (2 * g) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun l' _ => subst_degree_bound_from matrix_map_K_to_C (hA l')).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hN', smul_eq_mul]
    simp
  rw [hN']
  nlinarith

theorem degree_bound_subst_degree_bounds_6 {g : ℕ} (hW : bounded_univariate_poly_of_mv g 𝒮.W) (hB : bounded_univariate_poly_of_mv g 𝒮.B)
    (hA : ∀ l, bounded_univariate_poly_of_mv g (𝒮.A l)) (I : Fin s → σ ⊕ Fin r) :
    (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I).totalDegree ≤ s * ((card (σ ⊕ Fin r) + 2) * (2 * g)) := by
  rw [jacobian_determinant_partial_derivative_expansion, Matrix.det_apply']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h0 : ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Option (Fin s)) k).totalDegree = 0 := by
    rw [← map_intCast (C : k →+* MvPolynomial (Option (Fin s)) k), totalDegree_C]
  rw [h0, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => degree_bound_subst_degree_bounds_5 𝒮 matrix_map_K_to_C hW hB hA _ _).trans ?_
  simp

theorem arithmetic_degree_inequality {a g s N : ℕ} (hs : s ≤ a) (hN : N ≤ a) :
    (N + 2) * (2 * g) + s * ((N + 2) * (2 * g)) ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := by
  have h1 : (N + 2) * (2 * g) + s * ((N + 2) * (2 * g)) = (s + 1) * (N + 2) * (2 * g) := by ring
  have h2 : (s + 1) * (N + 2) * (2 * g) ≤ (a + 2) * (a + 2) * ((g + 2) * (g + 2)) := by
    gcongr
    · omega
    · omega
    · nlinarith
  have h3 : (a + 2) * (g + 2) ≤ (a + g + 2) ^ 2 := by nlinarith
  have h4 : (a + 2) * (a + 2) * ((g + 2) * (g + 2)) ≤ (a + g + 2) ^ 4 := by
    calc (a + 2) * (a + 2) * ((g + 2) * (g + 2)) = ((a + 2) * (g + 2)) ^ 2 := by ring
      _ ≤ ((a + g + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (a + g + 2) ^ 4 := by ring
  have h5 : (a + g + 2) ^ 4 ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  rw [h1]
  exact h2.trans (h4.trans (h5.trans (le_of_eq rfl)))

theorem total_degree_bounds_for_substitutions {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {a g : ℕ} (hg : 𝒮.size_bound_class ρ g) (hs : s ≤ card σ)
    (ha : card σ + r ≤ a) (seminorm_vanishes_on_j : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    (subst matrix_map_K_to_C 𝒮.W).totalDegree ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g ∧ (discriminant_denominator 𝒮 matrix_map_K_to_C * jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I).totalDegree ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g ∧
      (cofactor_expansion_partial_derivative_expansion 𝒮 matrix_map_K_to_C seminorm_vanishes_on_j I l).totalDegree ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := by
  obtain ⟨-, hW, hB, hA, -⟩ := hg
  have hN : card (σ ⊕ Fin r) ≤ a := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have h_growth_axioms := arithmetic_degree_inequality (g := g) (hs.trans (by omega)) hN
  have hD := degree_bound_subst_degree_bounds_4 𝒮 matrix_map_K_to_C hW hB hA
  have hM := fun I => degree_bound_subst_degree_bounds_6 𝒮 matrix_map_K_to_C hW hB hA I
  have hL := fun ζ l => degree_bound_subst_degree_bounds_5 𝒮 matrix_map_K_to_C hW hB hA ζ l
  refine ⟨?_, ?_, ?_⟩
  · refine (subst_degree_bound_from matrix_map_K_to_C hW).trans (le_trans ?_ h_growth_axioms)
    nlinarith
  · exact (totalDegree_mul _ _).trans ((add_le_add hD (hM I)).trans h_growth_axioms)
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans ((add_le_add (hL _ l) (hM I)).trans h_growth_axioms)
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      exact (totalDegree_mul _ _).trans ((add_le_add (hL _ (I i)) (hM _)).trans h_growth_axioms)
end Degrees
end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution.subst_degree_bounds
