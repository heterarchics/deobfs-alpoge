module
public import Proofs.algebraic_independence_bounding

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

private def sum_abs_coeffs_bounded_complexity_framework {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem sum_coeff_extends_over_support_subset {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) : sum_abs_coeffs_bounded_complexity_framework P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors {σ : Type} (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [sum_coeff_extends_over_support_subset (P + Q) support_add, sum_coeff_extends_over_support_subset P Finset.subset_union_left,
    sum_coeff_extends_over_support_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem weight_sum_le_sum_weight_bounded_complexity_framework {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ s, P i) ≤ ∑ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (P i) :=
  Finset.le_sum_of_subadditive sum_abs_coeffs_bounded_complexity_framework (by simp [sum_abs_coeffs_bounded_complexity_framework]) nat_abs_sum_add_le_number_field_approximation_and_witt_vectors s P

private theorem nat_abs_sum_monomial_bound {σ : Type} (a : σ →₀ ℕ) (r : ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (monomial a r) ≤ r.natAbs := by
  classical
  exact ((sum_coeff_extends_over_support_subset _ support_monomial_subset).trans (by simp [coeff_monomial])).le

private theorem maxCoeff_mul_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
  calc sum_abs_coeffs_bounded_complexity_framework (P * Q) = sum_abs_coeffs_bounded_complexity_framework (∑ a ∈ P.support, ∑ b ∈ Q.support,
        monomial a (P.coeff a) * monomial b (Q.coeff b)) := by
          conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
          refine (weight_sum_le_sum_weight_bounded_complexity_framework _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          refine (weight_sum_le_sum_weight_bounded_complexity_framework _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [monomial_mul_monomial]
          exact (nat_abs_sum_monomial_bound _ _).trans_eq (Int.natAbs_mul _ _)
    _ = sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by rw [sum_abs_coeffs_bounded_complexity_framework, sum_abs_coeffs_bounded_complexity_framework, Finset.sum_mul_sum]

private theorem maxCoeff_pow_le {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) :
    sum_abs_coeffs_bounded_complexity_framework (P ^ n) ≤ sum_abs_coeffs_bounded_complexity_framework P ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1, C_apply]
    exact nat_abs_sum_monomial_bound _ _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (maxCoeff_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem one_is_approximable_at_every_degree {σ : Type} (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, le_trans ?_ Nat.one_le_two_pow⟩
  change sum_abs_coeffs_bounded_complexity_framework (1 : MvPolynomial σ ℤ) ≤ 1
  rw [← C_1, C_apply]
  exact nat_abs_sum_monomial_bound _ _

private theorem coeff_bounded_mul_pow {σ : Type} {g n : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P)
    (hQ : bounded_height_number_field_structure g Q) (hn : n ≤ g) : bounded_height_number_field_structure (g * g + g) (P * Q ^ n) := by
  have hng : n * g ≤ g * g := Nat.mul_le_mul_right g hn
  refine ⟨(totalDegree_mul _ _).trans ?_, (maxCoeff_mul_le _ _).trans ?_⟩
  · linarith [hP.1, (totalDegree_pow Q n).trans (Nat.mul_le_mul hn hQ.1)]
  · calc sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework (Q ^ n) ≤ 2 ^ g * (2 ^ g) ^ n :=
          Nat.mul_le_mul hP.2 ((maxCoeff_pow_le Q n).trans (Nat.pow_le_pow_left hQ.2 n))
      _ ≤ 2 ^ (g * g + g) := by
          rw [← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right two_pos (by nlinarith)

private theorem degree_bound_coeff_option {σ : Type} {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : bounded_height_number_field_structure g H) (k : ℕ) : bounded_height_number_field_structure g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ H k).trans hH.1, le_trans ?_ hH.2⟩
  have hinj : Function.Injective (Finsupp.optionElim k : (σ →₀ ℕ) → Option σ →₀ ℕ) :=
    fun m m' h => Finsupp.ext fun i => by
      simpa using DFunLike.congr_fun h (some i)
  calc ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support,
        (((optionEquivLeft ℤ σ H).coeff k).coeff m).natAbs
      = ∑ n ∈ ((optionEquivLeft ℤ σ H).coeff k).support.image (Finsupp.optionElim k),
          (H.coeff n).natAbs := by
        rw [Finset.sum_image fun m _ m' _ h => hinj h]
        simp_rw [optionEquivLeft_coeff_coeff]
    _ ≤ ∑ n ∈ H.support, (H.coeff n).natAbs := by
        refine Finset.sum_le_sum_of_subset fun n hn => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        rwa [mem_support_iff, ← optionEquivLeft_coeff_coeff, ← mem_support_iff]

private theorem eval_optionEquivLeft_aeval {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom x =
      aeval (fun o => o.elim x y) H := by
  rw [AlgHom.toRingHom_eq_coe]
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem monic_poly_root_factorization {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom) {x : K}
    (hx : x ∈ IntermediateField.adjoin ℚ (Set.range y)) (c : MvPolynomial σ ℤ)
    {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic)
    (hWx : W.eval₂ (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom
      ((aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom c * x) = 0) :
    ∃ q : MvPolynomial σ ℤ, (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom q =
      (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom c * x := by
  obtain ⟨φ, hφ⟩ : ∃ φ : FractionRing (MvPolynomial σ ℤ) →+* K,
      φ.comp (algebraMap _ _) = (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom :=
    ⟨IsFractionRing.lift hy, RingHom.ext fun a =>
      IsFractionRing.lift_algebraMap (K := FractionRing (MvPolynomial σ ℤ)) hy a⟩
  obtain ⟨z, rfl⟩ : x ∈ φ.fieldRange := by
    refine (IntermediateField.adjoin_le_iff
      (T := φ.fieldRange.toIntermediateField fun r => ?_)).mpr ?_ hx
    · rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ r
    · rintro _ ⟨i, rfl⟩
      exact ⟨algebraMap _ _ (X i), (RingHom.congr_fun hφ (X i)).trans (aeval_X y i)⟩
  have hint : IsIntegral (MvPolynomial σ ℤ) (algebraMap _ (FractionRing _) c * z) := by
    refine ⟨W, hW, φ.injective ?_⟩
    rw [Polynomial.hom_eval₂, hφ, map_mul, ← RingHom.comp_apply φ, hφ, hWx, map_zero]
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨q, ?_⟩
  rw [← hφ, RingHom.comp_apply, hq, map_mul, ← RingHom.comp_apply φ]

theorem lift_preserves_bounded_in_adjoin : lift_preserves_prop_e_bounded_complexity_framework := by
  rintro G G' ⟨⟨hmono, size_bound_2⟩, hG'⟩ bounded_integral_power_and_root E g x hcard hx ⟨H, h_alg_indep_apply, h_prod_nonneg, h_remaining_13⟩
  set f : MvPolynomial E.τ ℤ →+* E.K := (aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K).toRingHom
  have hf : Function.Injective f := algebraicIndependent_iff_injective_aeval.mp
    (E.indep.restrictScalars (R := ℤ) (K := ℚ) (algebraMap ℤ ℚ).injective_int)
  set W := optionEquivLeft ℤ E.τ H
  have h_w_nonneg : W ≠ 0 := (optionEquivLeft ℤ E.τ).injective.ne h_alg_indep_apply |>.trans_eq (map_zero _)
  have hWx : W.eval₂ f x = 0 := (eval_optionEquivLeft_aeval E.y x H).trans h_remaining_13
  have main_theorem_assembly_3 : W.natDegree ≤ g :=
    (natDegree_optionEquivLeft ℤ H).trans_le ((degreeOf_le_totalDegree H none).trans h_prod_nonneg.1)
  have hd : 1 ≤ W.natDegree := by
    by_contra! h
    have h0 := Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp h)
    rw [h0, Polynomial.eval₂_C] at hWx
    exact h_w_nonneg (h0.trans (by rw [hf (hWx.trans f.map_zero.symm), map_zero]))
  set c := W.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h_w_nonneg
  have eval_norm_zero : W.integralNormalization.eval₂ f (f c * x) = 0 := by
    rw [Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd, hWx, mul_zero]
  obtain ⟨q, hfq⟩ :=
    monic_poly_root_factorization hf hx c (Polynomial.monic_integralNormalization h_w_nonneg) eval_norm_zero
  have zero_character_bounded_denominator : W.integralNormalization.eval q = 0 :=
    hf (by rw [← Polynomial.eval₂_hom, hfq, eval_norm_zero, map_zero])
  have hcg : bounded_height_number_field_structure g c := degree_bound_coeff_option h_prod_nonneg _
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : poly_of_mv_poly_bounded_bounded_model_framework (g * g + g) W.integralNormalization := by
    refine ⟨Polynomial.natDegree_integralNormalization.trans_le (main_theorem_assembly_3.trans (Nat.le_add_left _ _)),
      fun i => ?_⟩
    rw [Polynomial.integralNormalization_coeff]
    split_ifs
    · exact one_is_approximable_at_every_degree _
    · exact coeff_bounded_mul_pow (degree_bound_coeff_option h_prod_nonneg i) hcg
        ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans main_theorem_assembly_3))
  have hqb := bounded_integral_power_and_root (g * g + g) E.τ W.integralNormalization q (hcard.trans (Nat.le_add_left _ _))
    (Polynomial.monic_integralNormalization h_w_nonneg) homogeneous_poly_eval_bound_galois_valuation_analytic_structure zero_character_bounded_denominator
  have h_g_dominates : g * g + g ≤ G g :=
    calc g * g + g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := size_bound_2 g
  have tower_growth_result := hmono.monotone_iterate_of_le_map ((Nat.le_add_left g (g * g)).trans h_g_dominates)
  refine ⟨q, c, poly_degree_monotone_algebraic_independence_bounding ?_ hqb, poly_degree_monotone_algebraic_independence_bounding ?_ hcg, fun h => hc (hf ?_), ?_⟩
  · exact (hmono h_g_dominates).trans ((tower_growth_result (show 2 ≤ 99 by norm_num)).trans (hG' g))
  · exact (Nat.le_add_left g (g * g)).trans
      (h_g_dominates.trans ((tower_growth_result (show 1 ≤ 99 by norm_num)).trans (hG' g)))
  · exact h.trans f.map_zero.symm
  · exact hfq.symm

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
