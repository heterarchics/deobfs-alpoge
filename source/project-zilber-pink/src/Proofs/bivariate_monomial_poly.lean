import Mathlib
import Proofs.normalized_log_height
import Proofs.log_height_invariance

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.G.bivariate_coefficient_bounds

open Height MvPolynomial AdmissibleAbsValues

noncomputable section

variable {K : Type*} [Field K]

def monomial_two_var (a b : ℕ) (c : K) : MvPolynomial (Fin 2) K :=
  monomial (Finsupp.single 0 a + Finsupp.single 1 b) c

theorem monomial_two_var_homogeneous (a b : ℕ) (c : K) : (monomial_two_var a b c).IsHomogeneous (a + b) :=
  isHomogeneous_monomial c (by simp)

theorem monomial_two_var_eval (a b : ℕ) (c : K) (x : Fin 2 → K) :
    eval x (monomial_two_var a b c) = c * x 0 ^ a * x 1 ^ b := by
  rw [monomial_two_var, eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [mul_assoc]

theorem eq_norm_x (v : AbsoluteValue K ℝ) (p : MvPolynomial (Fin 2) K) :
    (AddMonoidAlgebra.coeff p).sum (fun _ c => v c) = ∑ s ∈ p.support, v (p.coeff s) := rfl

theorem abs_val_sum_le_add (v : AbsoluteValue K ℝ) (p q : MvPolynomial (Fin 2) K) :
    ∑ s ∈ (p + q).support, v ((p + q).coeff s) ≤
      ∑ s ∈ p.support, v (p.coeff s) + ∑ s ∈ q.support, v (q.coeff s) := by
  classical
  have h1 : ∑ s ∈ (p + q).support, v ((p + q).coeff s) =
      ∑ s ∈ p.support ∪ q.support, v ((p + q).coeff s) :=
    Finset.sum_subset support_add (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  have h2 : ∑ s ∈ p.support, v (p.coeff s) = ∑ s ∈ p.support ∪ q.support, v (p.coeff s) :=
    Finset.sum_subset Finset.subset_union_left
      (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  have h3 : ∑ s ∈ q.support, v (q.coeff s) = ∑ s ∈ p.support ∪ q.support, v (q.coeff s) :=
    Finset.sum_subset Finset.subset_union_right
      (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => by rw [MvPolynomial.coeff_add]; exact v.add_le _ _

theorem monomial_coeff_sum_le (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) :
    ∑ s ∈ (monomial_two_var a b c).support, v ((monomial_two_var a b c).coeff s) ≤ v c := by
  classical
  calc ∑ s ∈ (monomial_two_var a b c).support, v ((monomial_two_var a b c).coeff s)
      ≤ ∑ s ∈ {Finsupp.single 0 a + Finsupp.single 1 b}, v ((monomial_two_var a b c).coeff s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (support_monomial_subset) (fun _ _ _ => v.nonneg _)
    _ = v c := by rw [Finset.sum_singleton, monomial_two_var, coeff_monomial, if_pos rfl]

theorem monomial_coeff_le (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) (s : Fin 2 →₀ ℕ) :
    v ((monomial_two_var a b c).coeff s) ≤ v c := by
  classical
  rw [monomial_two_var, coeff_monomial]
  split_ifs
  · exact le_rfl
  · rw [map_zero]; exact v.nonneg _

def poly_p : MvPolynomial (Fin 2) K :=
  monomial_two_var 6 0 (256 : K) + monomial_two_var 5 1 (-768) + monomial_two_var 4 2 1536 + monomial_two_var 3 3 (-1792) + monomial_two_var 2 4 1536 +
    monomial_two_var 1 5 (-768) + monomial_two_var 0 6 256

def poly_q : MvPolynomial (Fin 2) K :=
  monomial_two_var 4 2 (1 : K) + monomial_two_var 3 3 (-2) + monomial_two_var 2 4 1

def pp : Fin 2 → MvPolynomial (Fin 2) K := ![poly_p, poly_q]

theorem pair_polys_homogeneous : ∀ i, (pp (K := K) i).IsHomogeneous 6 := by
  intro i
  fin_cases i
  · simp only [pp, Fin.zero_eta, Matrix.cons_val_zero, poly_p]
    exact (((((((monomial_two_var_homogeneous 6 0 _).add (monomial_two_var_homogeneous 5 1 _)).add (monomial_two_var_homogeneous 4 2 _)).add
      (monomial_two_var_homogeneous 3 3 _)).add (monomial_two_var_homogeneous 2 4 _)).add (monomial_two_var_homogeneous 1 5 _)).add (monomial_two_var_homogeneous 0 6 _))
  · simp only [pp, Fin.mk_one, Matrix.cons_val_one, poly_q]
    exact ((monomial_two_var_homogeneous 4 2 _).add (monomial_two_var_homogeneous 3 3 _)).add (monomial_two_var_homogeneous 2 4 _)

theorem coeff_sum_add_bound (v : AbsoluteValue K ℝ) {p q : MvPolynomial (Fin 2) K} {A B : ℝ}
    (hp : ∑ s ∈ p.support, v (p.coeff s) ≤ A) (hq : ∑ s ∈ q.support, v (q.coeff s) ≤ B) :
    ∑ s ∈ (p + q).support, v ((p + q).coeff s) ≤ A + B :=
  (abs_val_sum_le_add v p q).trans (add_le_add hp hq)

theorem monomial_nat_coeff_sum_le (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (monomial_two_var a b (n : K)).support, v ((monomial_two_var a b (n : K)).coeff s) ≤ n :=
  (monomial_coeff_sum_le v a b _).trans (v.apply_nat_le_self n)

theorem binomial_coeff_sum_absval_bound (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (monomial_two_var a b (-(n : K))).support, v ((monomial_two_var a b (-(n : K))).coeff s) ≤ n :=
  (monomial_coeff_sum_le v a b _).trans (by rw [map_neg_eq_map]; exact v.apply_nat_le_self n)

theorem binomial_expansion_bivariate_coefficient_bounds_2 : (poly_p : MvPolynomial (Fin 2) K) =
    monomial_two_var 6 0 ((256 : ℕ) : K) + monomial_two_var 5 1 (-((768 : ℕ) : K)) + monomial_two_var 4 2 ((1536 : ℕ) : K) +
      monomial_two_var 3 3 (-((1792 : ℕ) : K)) + monomial_two_var 2 4 ((1536 : ℕ) : K) + monomial_two_var 1 5 (-((768 : ℕ) : K)) +
      monomial_two_var 0 6 ((256 : ℕ) : K) := by
  simp only [poly_p, Nat.cast_ofNat]

theorem binomial_expansion_bivariate_coefficient_bounds_3 : (poly_q : MvPolynomial (Fin 2) K) =
    monomial_two_var 4 2 ((1 : ℕ) : K) + monomial_two_var 3 3 (-((2 : ℕ) : K)) + monomial_two_var 2 4 ((1 : ℕ) : K) := by
  simp only [poly_q, Nat.cast_ofNat, Nat.cast_one]

theorem pp_coeff_sum_absval_bound (v : AbsoluteValue K ℝ) (j : Fin 2) :
    ∑ s ∈ (pp (K := K) j).support, v ((pp j).coeff s) ≤ 6912 := by
  fin_cases j
  · show ∑ s ∈ (poly_p : MvPolynomial (Fin 2) K).support, v (poly_p.coeff s) ≤ 6912
    rw [binomial_expansion_bivariate_coefficient_bounds_2]
    have := coeff_sum_add_bound v (coeff_sum_add_bound v (coeff_sum_add_bound v (coeff_sum_add_bound v (coeff_sum_add_bound v (coeff_sum_add_bound v
      (monomial_nat_coeff_sum_le v 6 0 256) (binomial_coeff_sum_absval_bound v 5 1 768)) (monomial_nat_coeff_sum_le v 4 2 1536))
      (binomial_coeff_sum_absval_bound v 3 3 1792)) (monomial_nat_coeff_sum_le v 2 4 1536)) (binomial_coeff_sum_absval_bound v 1 5 768))
      (monomial_nat_coeff_sum_le v 0 6 256)
    refine this.trans (le_of_eq ?_)
    norm_num
  · show ∑ s ∈ (poly_q : MvPolynomial (Fin 2) K).support, v (poly_q.coeff s) ≤ 6912
    rw [binomial_expansion_bivariate_coefficient_bounds_3]
    have := coeff_sum_add_bound v (coeff_sum_add_bound v (monomial_nat_coeff_sum_le v 4 2 1) (binomial_coeff_sum_absval_bound v 3 3 2))
      (monomial_nat_coeff_sum_le v 2 4 1)
    refine this.trans ?_
    norm_num

theorem nonarch_coeff_sum_closed_under_addition {v : AbsoluteValue K ℝ} (boolean_component_weight : IsNonarchimedean v) {p q : MvPolynomial (Fin 2) K}
    (hp : ∀ s, v (p.coeff s) ≤ 1) (hq : ∀ s, v (q.coeff s) ≤ 1) :
    ∀ s, v ((p + q).coeff s) ≤ 1 :=
  fun s => by rw [MvPolynomial.coeff_add]; exact (boolean_component_weight _ _).trans (max_le (hp s) (hq s))

theorem binomial_coeff_absval_le_one {v : AbsoluteValue K ℝ} (boolean_component_weight : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((monomial_two_var a b (n : K)).coeff s) ≤ 1 :=
  fun s => (monomial_coeff_le v a b _ s).trans (boolean_component_weight.apply_natCast_le_one (by simp) (by simp))

theorem binomial_neg_coeff_absval_le_one {v : AbsoluteValue K ℝ} (boolean_component_weight : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((monomial_two_var a b (-(n : K))).coeff s) ≤ 1 :=
  fun s => (monomial_coeff_le v a b _ s).trans (by rw [map_neg_eq_map]; exact boolean_component_weight.apply_natCast_le_one (by simp) (by simp))

theorem pp_coeff_absval_le_one {v : AbsoluteValue K ℝ} (boolean_component_weight : IsNonarchimedean v) (j : Fin 2) :
    ∀ s, v ((pp (K := K) j).coeff s) ≤ 1 := by
  fin_cases j
  · show ∀ s, v ((poly_p : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [binomial_expansion_bivariate_coefficient_bounds_2]
    exact nonarch_coeff_sum_closed_under_addition boolean_component_weight (nonarch_coeff_sum_closed_under_addition boolean_component_weight (nonarch_coeff_sum_closed_under_addition boolean_component_weight (nonarch_coeff_sum_closed_under_addition boolean_component_weight (nonarch_coeff_sum_closed_under_addition boolean_component_weight (nonarch_coeff_sum_closed_under_addition boolean_component_weight
      (binomial_coeff_absval_le_one boolean_component_weight 6 0 256) (binomial_neg_coeff_absval_le_one boolean_component_weight 5 1 768)) (binomial_coeff_absval_le_one boolean_component_weight 4 2 1536))
      (binomial_neg_coeff_absval_le_one boolean_component_weight 3 3 1792)) (binomial_coeff_absval_le_one boolean_component_weight 2 4 1536)) (binomial_neg_coeff_absval_le_one boolean_component_weight 1 5 768)) (binomial_coeff_absval_le_one boolean_component_weight 0 6 256)
  · show ∀ s, v ((poly_q : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [binomial_expansion_bivariate_coefficient_bounds_3]
    exact nonarch_coeff_sum_closed_under_addition boolean_component_weight (nonarch_coeff_sum_closed_under_addition boolean_component_weight (binomial_coeff_absval_le_one boolean_component_weight 4 2 1) (binomial_neg_coeff_absval_le_one boolean_component_weight 3 3 2)) (binomial_coeff_absval_le_one boolean_component_weight 2 4 1)

theorem growth_bound_square (L : Type*) [Field L] [NumberField L] :
    mulHeightBound (pp (K := L)) ≤ 6912 ^ totalWeight L := by
  rw [mulHeightBound_eq]
  have hn : ∏ᶠ v : nonarchAbsVal (K := L),
      ⨆ j, max (⨆ s : (pp (K := L) j).support, v.val ((pp j).coeff s)) 1 = 1 := by
    refine (finprod_congr (g := fun _ => (1 : ℝ)) fun v => ?_).trans finprod_one
    have boolean_component_weight := isNonarchimedean _ v.prop
    exact le_antisymm (ciSup_le fun j => max_le (Real.iSup_le (fun s => pp_coeff_absval_le_one boolean_component_weight j s) zero_le_one)
      le_rfl) (Finite.le_ciSup_of_le 0 (le_max_right _ _))
  rw [hn, mul_one]
  calc (archAbsVal.map fun v ↦ ⨆ j, (AddMonoidAlgebra.coeff (pp (K := L) j)).sum
        (fun _ c ↦ v c)).prod
      ≤ (archAbsVal.map fun _ ↦ (6912 : ℝ)).prod :=
        Multiset.prod_map_le_prod_map₀ _ _
          (fun v _ => Real.iSup_nonneg fun j => by
            rw [eq_norm_x]; exact Finset.sum_nonneg fun _ _ => v.nonneg _)
          (fun v _ => ciSup_le fun j => by rw [eq_norm_x]; exact pp_coeff_sum_absval_bound v j)
    _ = 6912 ^ totalWeight L := by simp [totalWeight]

theorem pp_eval_at_g_one (g : K) :
    (fun j => eval ![g, 1] (pp j)) = ![256 * (g ^ 2 - g + 1) ^ 3, g ^ 2 * (g - 1) ^ 2] := by
  funext j
  fin_cases j
  · simp [pp, poly_p, monomial_two_var_eval]; ring
  · simp [pp, poly_q, monomial_two_var_eval]; ring

theorem logHeight_rational_function_bound (L : Type*) [Field L] [NumberField L] (g : L) :
    logHeight₁ (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 + 6 * logHeight₁ g := by
  have h := logHeight_eval_le (pair_polys_homogeneous (K := L)) ![g, 1]
  rw [pp_eval_at_g_one, ← logHeight₁_div_eq_logHeight, ← logHeight₁_eq_logHeight] at h
  have hm : max (mulHeightBound (pp (K := L))) 1 ≤ 6912 ^ totalWeight L :=
    max_le (growth_bound_square L) (one_le_pow₀ (by norm_num))
  have hb : Real.log (max (mulHeightBound (pp (K := L))) 1) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 := by
    calc Real.log (max (mulHeightBound (pp (K := L))) 1) ≤ Real.log (6912 ^ totalWeight L) :=
          Real.log_le_log (by positivity) hm
      _ = _ := by rw [Real.log_pow, NumberField.totalWeight_eq_finrank]
  push_cast at h
  linarith

theorem rational_function_bound_bivariate_coefficient_bounds (L : Type) [Field L] [NumberField L] (g : L) :
    weighted_sum_sieve_parameters_and_approximation (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤ 6 * weighted_sum_sieve_parameters_and_approximation g + Real.log 6912 := by
  have h := logHeight_rational_function_bound L g
  rw [log_height_degree_scaling_proof L, log_height_degree_scaling_proof L] at h
  have hd : (0 : ℝ) < Module.finrank ℚ L := by
    have := Module.finrank_pos (R := ℚ) (M := L); exact_mod_cast this
  refine le_of_mul_le_mul_left ?_ hd
  linarith

end

end elliptic_torsion_conjecture.G.bivariate_coefficient_bounds


namespace elliptic_torsion_conjecture.G

open NumberField IntermediateField

theorem height_inequality_rational_function_holds : equivariant_function_space := by
  intro F _ _ t height_of_finite_family_nonneg main_hypothesis_bundle_instance
  by_cases hi : IsIntegral ℚ t
  · have : FiniteDimensional ℚ ℚ⟮t⟯ := adjoin.finiteDimensional hi
    have : NumberField ℚ⟮t⟯ := {}
    have hg : algebraMap ℚ⟮t⟯ F (AdjoinSimple.gen ℚ t) = t := AdjoinSimple.algebraMap_gen ℚ t
    have key := bivariate_coefficient_bounds.rational_function_bound_bivariate_coefficient_bounds ℚ⟮t⟯ (AdjoinSimple.gen ℚ t)
    have e1 := absolute_value_ring_hom_invariant_proof ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F)
      (256 * (AdjoinSimple.gen ℚ t ^ 2 - AdjoinSimple.gen ℚ t + 1) ^ 3 /
        (AdjoinSimple.gen ℚ t ^ 2 * (AdjoinSimple.gen ℚ t - 1) ^ 2))
    have e2 := absolute_value_ring_hom_invariant_proof ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F) (AdjoinSimple.gen ℚ t)
    simp only [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, hg] at e1 e2
    rw [e1, e2]
    exact key
  · have h0 : weighted_sum_sieve_parameters_and_approximation t = 0 := by
      show absLogHeight₁ t = 0
      unfold absLogHeight₁ absMulHeight₁
      rw [dif_neg hi, Real.log_one]
    rw [h0, mul_zero, zero_add]
    set j := 256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2) with h_j_def_2
    by_cases hj : IsIntegral ℚ j
    · exfalso
      apply hi
      have : FiniteDimensional ℚ ℚ⟮j⟯ := adjoin.finiteDimensional hj
      have : Algebra.IsAlgebraic ℚ ℚ⟮j⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮j⟯
      have hden : t ^ 2 * (t - 1) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg) (pow_ne_zero _ (sub_ne_zero.mpr main_hypothesis_bundle_instance))
      have hrel : j * (t ^ 2 * (t - 1) ^ 2) = 256 * (t ^ 2 - t + 1) ^ 3 := by
        rw [h_j_def_2]; exact div_mul_cancel₀ _ hden
      have halg : IsAlgebraic ℚ⟮j⟯ t := by
        refine ⟨Polynomial.C 256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
          Polynomial.C (AdjoinSimple.gen ℚ j) * (Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2), ?_, ?_⟩
        · intro h
          have h' := congrArg (Polynomial.eval 0) h
          norm_num at h'
        · simp only [map_sub, map_mul, map_pow, map_add, map_one, Polynomial.aeval_C,
            Polynomial.aeval_X, AdjoinSimple.algebraMap_gen, map_ofNat]
          linear_combination -hrel
      exact (halg.restrictScalars ℚ).isIntegral
    · show absLogHeight₁ j ≤ Real.log 6912
      unfold absLogHeight₁ absMulHeight₁
      rw [dif_neg hj, Real.log_one]
      exact Real.log_nonneg (by norm_num)

end elliptic_torsion_conjecture.G
