import Proofs.composite_algebraic_frame

noncomputable section

open Set Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent

variable {k d n : ℕ}

private lemma coeff_reconstruction_of_monic_poly {D : ℕ} {P : ℂ[X]} (hP : P.Monic) (hD : P.natDegree = D) :
    pad_with_N (fun i : Fin D => P.coeff i) = P := by
  conv_rhs => rw [hP.as_sum, hD]
  rw [pad_with_N, ← Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i) D]

private lemma coeff_poly_is_monic_degree_d (b : Fin d → ℂ) : (pad_with_N b).Monic ∧ (pad_with_N b).natDegree = d := by
  have h := degree_sum_fin_lt b
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [pad_with_N, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa using h

private lemma factorization_via_extended_coefficients (u : resolution_configuration_properties k d n) :
    pad_with_N (pair_multiset_count (d + n) u) = pad_with_N u.1.2 * ∏ i, (X - C (u.2 i).1) := by
  obtain ⟨hm, hd⟩ := coeff_poly_is_monic_degree_d u.1.2
  have hp : (∏ i, (X - C (u.2 i).1)).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  refine coeff_reconstruction_of_monic_poly (hm.mul hp) ?_
  rw [hm.natDegree_mul hp, hd, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp

private def analytic_polynomial_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ[X]) : Prop :=
  ∀ j, AnalyticOnNhd ℂ (fun u => (f u).coeff j) univ

private lemma analytic_polynomial_family.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℂ[X]) :
    analytic_polynomial_family (fun _ : E => p) := fun _ => analyticOnNhd_const

private lemma analytic_polynomial_family.C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g univ) : analytic_polynomial_family (fun u => C (g u)) := by
  intro j
  simp only [coeff_C]
  split_ifs
  · exact hg
  · exact analyticOnNhd_const

private lemma analytic_polynomial_family.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : analytic_polynomial_family f) (hg : analytic_polynomial_family g) : analytic_polynomial_family (fun u => f u + g u) := by
  intro j
  simp only [coeff_add]
  exact (hf j).add (hg j)

private lemma analytic_polynomial_family.sub_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : analytic_polynomial_family f) (hg : analytic_polynomial_family g) : analytic_polynomial_family (fun u => f u - g u) := by
  intro j
  simp only [coeff_sub]
  exact (hf j).sub (hg j)

private lemma analytic_polynomial_family.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : analytic_polynomial_family f) (hg : analytic_polynomial_family g) : analytic_polynomial_family (fun u => f u * g u) := by
  intro j
  simp only [coeff_mul]
  exact Finset.analyticOnNhd_fun_sum _ fun x _ => (hf x.1).mul (hg x.2)

private lemma analytic_polynomial_family.growth_bound_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    {f : ι → E → ℂ[X]} (hf : ∀ i ∈ s, analytic_polynomial_family (f i)) : analytic_polynomial_family (fun u => ∑ i ∈ s, f i u) := by
  intro j
  simp only [finsetSum_coeff]
  exact Finset.analyticOnNhd_fun_sum s fun i hi => hf i hi j

private lemma analytic_polynomial_family.finprod_2 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    {f : ι → E → ℂ[X]} (hf : ∀ i ∈ s, analytic_polynomial_family (f i)) : analytic_polynomial_family (fun u => ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analytic_polynomial_family.const (E := E) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma analytic_on_coefficients (D : ℕ) : AnalyticOnNhd ℂ (pair_multiset_count D : resolution_configuration_properties k d n → Fin D → ℂ) univ := by
  have hm : analytic_polynomial_family (fun u : resolution_configuration_properties k d n => pad_with_N u.1.2) := by
    unfold pad_with_N
    refine (analytic_polynomial_family.const _).add (analytic_polynomial_family.growth_bound_finset_sum _ fun i _ => ?_)
    refine (analytic_polynomial_family.C ?_).mul (analytic_polynomial_family.const _)
    intro u _
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  have hp : analytic_polynomial_family (fun u : resolution_configuration_properties k d n => ∏ i, (X - C (u.2 i).1)) := by
    refine analytic_polynomial_family.finprod_2 _ fun i _ => (analytic_polynomial_family.const _).sub_2 (analytic_polynomial_family.C ?_)
    intro u _
    exact analyticAt_fst.comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ × ℂ) i).analyticAt _ |>.comp analyticAt_snd)
  exact AnalyticOnNhd.pi fun i => (hm.mul hp) i

private lemma separable_product_roots (gram_fibre_conditions : root_continuation_monodromy.gram_and_fibre_conditions) (hk : 0 < k) (u : resolution_configuration_properties k d n)
    (hu : u.good_function_structure_probabilistic_independence_bounds) : (pad_with_N u.1.2 * ∏ i, (X - C (u.2 i).1)).Separable := by
  obtain ⟨⟨hnorm, hsep⟩, hon, hinj⟩ := hu
  refine hsep.mul ((separable_prod_X_sub_C_iff).2 hinj) (IsCoprime.prod_right fun i _ => ?_)
  have hF : (u.1.F (u.2 i).1).Separable := (hon i).2.1
  have commutator_in_r := (gram_fibre_conditions k d hk).2.2 u.1 |>.2.2.2.1 _ hF
  obtain ⟨m, hm, main_conjunction_third_group_holds⟩ := hnorm (u.2 i).1
  obtain ⟨r, h1, h2⟩ := (hm.and commutator_in_r).exists
  have h_nonzero_conductor : (pad_with_N u.1.2).rootMultiplicity (u.2 i).1 = 0 := by omega
  have bounded_integral_power_and_root : ¬(pad_with_N u.1.2).IsRoot (u.2 i).1 := fun h =>
    (coeff_poly_is_monic_degree_d u.1.2).1.ne_zero (rootMultiplicity_eq_zero_iff.1 h_nonzero_conductor h)
  exact ((irreducible_X_sub_C _).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).symm

private lemma scaling_preserves_factorization {D : ℕ} (hD : D = d + n) (l : ℂ) (b : Fin d → ℂ) (a : Fin n → ℂ)
    (y : Fin D → ℂ) (h : pad_with_N b * ∏ i, (X - C (a i)) = ∏ i, (X - C (y i))) :
    pad_with_N (fun i : Fin d => l ^ (d - i : ℕ) * b i) * ∏ i, (X - C (l * a i)) = ∏ i, (X - C (l * y i)) := by
  subst hD
  rcases eq_or_ne l 0 with rfl | hl
  · have hb : (fun i : Fin d => (0 : ℂ) ^ (d - i : ℕ) * b i) = 0 := by
      ext i
      simp [Nat.sub_ne_zero_of_lt i.2]
    rw [hb]
    simp [pad_with_N, pow_add]
  · set q : ℂ[X] := C l⁻¹ * X
    have h_linear_map_2 : ∀ c : ℂ, X - C (l * c) = C l * (X - C c).comp q := fun c => by
      simp only [q, sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1,
        one_mul]
    have h_nat_degree_bound_3 : pad_with_N (fun i : Fin d => l ^ (d - i : ℕ) * b i) = C l ^ d * (pad_with_N b).comp q := by
      rw [pad_with_N, pad_with_N, add_comp, X_pow_comp, sum_comp, mul_add, Finset.mul_sum]
      congr 1
      · simp only [q, ← mul_assoc, ← mul_pow, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comp, C_comp, X_pow_comp, pow_sub₀ l hl i.2.le]
        have e : C l ^ d * (C (b i) * q ^ (i : ℕ)) = C (l ^ d * b i * l⁻¹ ^ (i : ℕ)) * X ^ (i : ℕ) := by
          simp only [q, map_mul, map_pow, mul_pow]
          ring
        rw [e, inv_pow]
        congr 2
        ring
    have hcomp : (pad_with_N b).comp q * ∏ i, (X - C (a i)).comp q = ∏ i, (X - C (y i)).comp q := by
      rw [← prod_comp, ← prod_comp, ← mul_comp, h]
    simp_rw [h_nat_degree_bound_3, h_linear_map_2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hcomp]
    ring

theorem main_module_cond_a_implies_b : composite_algebraic_properties_imply_polynomial_analytic_separable := by
  intro forall_transfer k d n D hk hD
  subst hD
  refine ⟨analytic_on_coefficients _, fun u => ⟨factorization_via_extended_coefficients u, fun hu => ?_, fun κ y hy => ?_⟩⟩
  · rw [factorization_via_extended_coefficients]
    exact separable_product_roots forall_transfer.gram_fibre_conditions hk u hu
  · rw [factorization_via_extended_coefficients] at hy ⊢
    have := scaling_preserves_factorization rfl (κ ^ k) u.1.2 (fun i => (u.2 i).1) y hy
    simpa [resolution_configuration_properties.loc_scale, integral_data.loc_scale, pow_mul] using this

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
