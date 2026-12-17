module

public import Proofs.transcendental_monic_polynomial_bound
public import Proofs.mv_poly_height_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence

open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation

namespace homogeneous_degree_bounds

theorem aeval_homogeneous_scaling_weighted_dehomogenization_cone {K L σ : Type} [Fintype σ] [Field K] [Field L] [Algebra K L] {e : ℕ}
    {φ : MvPolynomial σ ℤ} (hφ : φ.IsHomogeneous e) (Z : L) (b : σ → K) :
    aeval (fun j => Z * algebraMap K L (b j)) φ = Z ^ e * algebraMap K L (aeval b φ) := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have h := hφ (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree, map_mul, map_prod, map_pow,
    eq_intCast, map_intCast]
  ring


theorem height_homogeneous_component {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (N : ℕ) :
    bounded_height_number_field_conditions g (homogeneousComponent N P) := by
  classical
  have hsub : (homogeneousComponent N P).support ⊆ P.support := by
    rw [support_homogeneousComponent]; exact Finset.filter_subset _ _
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  calc ∑ a ∈ (homogeneousComponent N P).support, ((homogeneousComponent N P).coeff a).natAbs
      ≤ ∑ a ∈ (homogeneousComponent N P).support, (P.coeff a).natAbs := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [coeff_homogeneousComponent]; split_ifs <;> simp
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs := Finset.sum_le_sum_of_subset hsub

theorem option_eval2_eq_aeval {L : Type} [CommRing L] {m : ℕ} (t : Fin m → L) (x : L)
    (p : MvPolynomial (Option (Fin m)) ℤ) :
    (optionEquivLeft ℤ (Fin m) p).eval₂ (aeval t).toRingHom x = aeval (fun o => o.elim x t) p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul, aeval_X]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem option_equiv_left_symm_C_eq_rename {m : ℕ} (r : MvPolynomial (Fin m) ℤ) :
    (optionEquivLeft ℤ (Fin m)).symm (Polynomial.C r) = rename some r := by
  induction r using MvPolynomial.induction_on with
  | C x => simp [optionEquivLeft_symm_C_C]
  | add p q hp hq => rw [Polynomial.C_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [Polynomial.C_mul, map_mul, map_mul, hp, optionEquivLeft_symm_C_X, rename_X]

theorem finsupp_weight_option_elim_additive {m : ℕ} (D : ℕ) (d : Fin m →₀ ℕ) :
    Finsupp.weight 1 (d.optionElim D) = D + Finsupp.weight 1 d := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
  simp [Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some]

theorem transcendental_degree_bound_main {K L : Type} [Field K] [Field L] [Algebra K L] {Z : L}
    (morphism_evaluation_at_points : Transcendental K Z) {m g : ℕ} (a : Fin m → K) (c : K) (Q : MvPolynomial (Option (Fin m)) ℤ)
    (hind : Function.Injective (aeval (fun j => Z * algebraMap K L (a j)) : MvPolynomial (Fin m) ℤ →ₐ[ℤ] L))
    (hQb : bounded_height_number_field_conditions g Q)
    (h_log_height_nonneg_2 : aeval (fun o => o.elim (Z * algebraMap K L c) fun j => Z * algebraMap K L (a j)) Q = 0)
    (h_q_plus_one_bound : aeval (fun o => o.elim (Z * algebraMap K L c) fun j => Z * algebraMap K L (a j)) (pderiv none Q) ≠ 0) :
    ∃ (e : ℕ) (h : MvPolynomial (Fin m) ℤ) (W : Polynomial (MvPolynomial (Fin m) ℤ)), e ≤ g ∧ h.IsHomogeneous e ∧
      bounded_height_number_field_conditions g h ∧ aeval (fun j => Z * algebraMap K L (a j)) h ≠ 0 ∧ W.Monic ∧ bounded_univariate_poly_of_mv ((g + 1) ^ 2) W ∧
      W.eval₂ (aeval fun j => Z * algebraMap K L (a j)).toRingHom
        (aeval (fun j => Z * algebraMap K L (a j)) h * (Z * algebraMap K L c)) = 0 := by
  classical
  set t : Fin m → L := fun j => Z * algebraMap K L (a j) with ht
  set x : L := Z * algebraMap K L c with hx
  set v : Option (Fin m) → L := fun o => o.elim x t with ratio_le_sum_cross
  set b : Option (Fin m) → K := fun o => o.elim c a with hb
  have hvb : v = fun o => Z * algebraMap K L (b o) := by funext o; cases o <;> rfl
  have hcomp : ∀ N, aeval v (homogeneousComponent N Q) = Z ^ N * algebraMap K L (aeval b (homogeneousComponent N Q)) :=
    fun N => by rw [hvb]; exact aeval_homogeneous_scaling_weighted_dehomogenization_cone (homogeneousComponent_isHomogeneous N Q) Z b
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ N, aeval v (homogeneousComponent N Q) = 0 := by
    set S := Finset.range (Q.totalDegree + 1)
    set p : Polynomial K := ∑ N ∈ S, Polynomial.monomial N (aeval b (homogeneousComponent N Q)) with hp
    have hp0 : Polynomial.aeval Z p = 0 := by
      rw [← h_log_height_nonneg_2]
      conv_rhs => rw [← sum_homogeneousComponent Q]
      rw [hp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun N _ => ?_
      rw [hcomp, Polynomial.aeval_monomial, mul_comm]
    have hp1 : p = 0 := (transcendental_iff.mp morphism_evaluation_at_points) p hp0
    intro N
    by_cases hN : N ∈ S
    · have h1 := congrArg (fun q : Polynomial K => q.coeff N) hp1
      simp only [hp, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hN,
        if_true, Polynomial.coeff_zero] at h1
      rw [hcomp, h1, map_zero, mul_zero]
    · rw [homogeneousComponent_eq_zero _ _ (by simp [S] at hN; omega), map_zero]
  obtain ⟨N₀, hn_mem, hN₀⟩ : ∃ N ∈ Finset.range (Q.totalDegree + 1),
      aeval v (pderiv none (homogeneousComponent N Q)) ≠ 0 := by
    refine Finset.exists_ne_zero_of_sum_ne_zero ?_
    rw [← map_sum, ← map_sum, sum_homogeneousComponent]
    exact h_q_plus_one_bound
  set Q₀ := homogeneousComponent N₀ Q with prod_monic
  set R := optionEquivLeft ℤ (Fin m) Q₀ with hR
  have hRb : bounded_univariate_poly_of_mv g R :=
    (bounded_poly_closure_properties_holds (Fin m) (Fin m) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 Q₀ (height_homogeneous_component hQb N₀)
  have eval_at_x_zero : R.eval₂ (aeval t).toRingHom x = 0 := by rw [hR, option_eval2_eq_aeval]; exact house_zero_eq_zero_house_function_and_theta_polynomials N₀
  have hD : 1 ≤ R.natDegree := by
    by_contra hlt
    push_neg at hlt
    have main_result_ref : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have h_coeff_zero_eq : Q₀ = rename some (R.coeff 0) := by
      rw [← option_equiv_left_symm_C_eq_rename, ← main_result_ref, hR, AlgEquiv.symm_apply_apply]
    apply hN₀
    rw [h_coeff_zero_eq, pderiv_eq_zero_of_notMem_vars, map_zero]
    intro hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
    exact Option.some_ne_none j hj
  have r_nonneg : R ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  set h := R.leadingCoeff with hh
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr r_nonneg
  have h_n0_le_g : N₀ ≤ g := by
    have := Finset.mem_range.mp hn_mem; have := hQb.1; omega
  refine ⟨N₀ - R.natDegree, h, R.integralNormalization, by omega, ?_, hRb.2 _, ?_,
    Polynomial.monic_integralNormalization r_nonneg, ⟨?_, fun i => ?_⟩, ?_⟩
  ·
    intro d hd
    have h1 : Q₀.coeff (d.optionElim R.natDegree) ≠ 0 := by
      rw [← optionEquivLeft_coeff_coeff]; exact hd
    have h2 := homogeneousComponent_isHomogeneous N₀ Q h1
    rw [finsupp_weight_option_elim_additive] at h2
    omega
  · intro h0; exact height_bound_with_discriminant_height_and_lattice_definitions (hind (by rw [h0, map_zero]))
  · rw [Polynomial.natDegree_integralNormalization]
    exact hRb.1.trans (by nlinarith)
  · rw [Polynomial.integralNormalization_coeff]
    split_ifs
    · exact mv_poly_height_constant 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    · refine mv_poly_height_mono ?_ (isDiv_mul (hRb.2 i) (isDiv_pow (hRb.2 R.natDegree) (R.natDegree - 1 - i)))
      have : R.natDegree - 1 - i ≤ g := by have := hRb.1; omega
      nlinarith
  · have h1 := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD (aeval t).toRingHom x
    rw [eval_at_x_zero, mul_zero] at h1
    exact h1

end homogeneous_degree_bounds

open homogeneous_degree_bounds in
public theorem transcendental_derivative_nonvanishing_main : homogeneous_degree_bounds := by
  intro K L _ _ _ _ Z morphism_evaluation_at_points m g a c P hind hPb hP0 hP1
  classical
  set σ : Fin m ⊕ Unit → Option (Fin m) := Sum.elim some fun _ => none with hσ
  have hσi : Function.Injective σ := by
    rintro (i | ⟨⟩) (j | ⟨⟩) h <;> simp_all [hσ]
  have hcomp : (fun o : Option (Fin m) => o.elim (Z * algebraMap K L c) fun j => Z * algebraMap K L (a j)) ∘ σ =
      Sum.elim (fun j => Z * algebraMap K L (a j)) fun _ => Z * algebraMap K L c := by
    funext i; rcases i with i | ⟨⟩ <;> rfl
  have aeval_injective : Function.Injective (aeval (fun j => Z * algebraMap K L (a j)) : MvPolynomial (Fin m) ℤ →ₐ[ℤ] L) :=
    (hind.restrictScalars (R := ℤ) (Int.cast_injective (α := ℚ)) :)
  refine transcendental_degree_bound_main morphism_evaluation_at_points a c (rename σ P) aeval_injective
    ((bounded_poly_closure_properties_holds _ _ g g P P).2.2.2.2.2.2.2.2.2.1 hPb σ) ?_ ?_
  · rw [aeval_rename, hcomp]; exact hP0
  · have : (none : Option (Fin m)) = σ (Sum.inr ()) := rfl
    rw [this, pderiv_rename hσi, aeval_rename, hcomp]
    exact hP1

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence
