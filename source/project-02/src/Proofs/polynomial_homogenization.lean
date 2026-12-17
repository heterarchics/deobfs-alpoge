import Proofs.valuation_wronskian_implications

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module

namespace bounded_height_framework.schneider_transcendence_height.polynomial_homogenization

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def double_variable_polynomial_map {n : ℕ} (D : ℕ) (A : MvPolynomial (Fin (n + 1)) k) : MvPolynomial (Fin (n + 1)) k :=
  ∑ j ∈ Finset.range (D + 1), X 0 ^ (D - j) * homogeneousComponent j A

theorem homogenize_to_degree_e_is_homogeneous {n : ℕ} (D : ℕ) (A : MvPolynomial (Fin (n + 1)) k) :
    (double_variable_polynomial_map D A).IsHomogeneous D := by
  apply IsHomogeneous.sum
  intro j hj
  have hj : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h := (isHomogeneous_X_pow (R := k) (0 : Fin (n + 1)) (D - j)).mul
    (homogeneousComponent_isHomogeneous j A)
  rwa [Nat.sub_add_cancel hj] at h

theorem aeval_double_variable_splitting_identity {n : ℕ} (x : Fin (n + 1) → K) (hx : x 0 = 1) {D : ℕ}
    (A : MvPolynomial (Fin (n + 1)) k) (hD : A.totalDegree ≤ D) : aeval x (double_variable_polynomial_map D A) = aeval x A := by
  have hsum : ∑ j ∈ Finset.range (D + 1), homogeneousComponent j A = A := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hD))
      (fun j _ hj => homogeneousComponent_eq_zero j A (by simp at hj; omega))]
    exact sum_homogeneousComponent A
  conv_rhs => rw [← hsum]
  simp [double_variable_polynomial_map, map_sum, hx]

theorem local_representation_via_evaluation (Y : auxiliary_polynomial_system_height_bound_transcendence k K) (z : K) : ∃ a b : MvPolynomial (Fin (Y.M + 1)) k,
    aeval Y.x b ≠ 0 ∧ aeval Y.x a = aeval Y.x b * z := by
  have hz : z ∈ IntermediateField.adjoin k (Set.range Y.x) := Y.adjoin_eq_top_4 ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hs
  by_cases hb : aeval Y.x b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, (mul_div_cancel₀ _ hb).symm⟩

theorem dual_basis_of_independent {p : ℕ} (Y : auxiliary_polynomial_system_height_bound_transcendence k K) (f : Fin (p + 1) → K) :
    ∃ (e : ℕ) (q : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k) (c : K), c ≠ 0 ∧
      ∀ i, (q i).IsHomogeneous e ∧ aeval Y.x (q i) = c * f i := by
  choose a b hb hab using fun i => local_representation_via_evaluation Y (f i)
  let A : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k := fun i => a i * ∏ j ∈ Finset.univ.erase i, b j
  have hA : ∀ i, aeval Y.x (A i) = (∏ j, aeval Y.x (b j)) * f i := by
    intro i
    simp only [A, map_mul, map_prod, hab, ← Finset.mul_prod_erase _ (fun j => aeval Y.x (b j))
      (Finset.mem_univ i)]
    ring
  refine ⟨Finset.univ.sup fun i => (A i).totalDegree, fun i => double_variable_polynomial_map _ (A i), ∏ j, aeval Y.x (b j),
    Finset.prod_ne_zero_iff.mpr fun j _ => hb j, fun i => ⟨homogenize_to_degree_e_is_homogeneous _ _, ?_⟩⟩
  rw [aeval_double_variable_splitting_identity Y.x Y.x_zero _ (Finset.le_sup (f := fun i => (A i).totalDegree) (Finset.mem_univ i)), hA]

def polynomial_homogenization_3 {n : ℕ} (μ : Polynomial k) (U V : MvPolynomial (Fin (n + 1)) k) :
    MvPolynomial (Fin (n + 1)) k :=
  ∑ i ∈ Finset.range (μ.natDegree + 1), C (μ.coeff i) * U ^ i * V ^ (μ.natDegree - i)

theorem polynomial_homogenization_is_homogeneous {n e : ℕ} (μ : Polynomial k) {U V : MvPolynomial (Fin (n + 1)) k}
    (hU : U.IsHomogeneous e) (hV : V.IsHomogeneous e) :
    (polynomial_homogenization_3 μ U V).IsHomogeneous (e * μ.natDegree) := by
  apply IsHomogeneous.sum
  intro i hi
  have hi : i ≤ μ.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := ((isHomogeneous_C _ (μ.coeff i)).mul (hU.pow i)).mul (hV.pow (μ.natDegree - i))
  rwa [zero_add, ← mul_add, Nat.add_sub_cancel' hi] at h

theorem polynomial_homogenization_eval_formula {n : ℕ} {A : Type} [Field A] [Algebra k A] (z : Fin (n + 1) → A) (μ : Polynomial k)
    (U V : MvPolynomial (Fin (n + 1)) k) (hV : aeval z V ≠ 0) :
    aeval z (polynomial_homogenization_3 μ U V) = aeval z V ^ μ.natDegree * Polynomial.aeval (aeval z U / aeval z V) μ := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  simp only [polynomial_homogenization_3, map_sum, map_mul, map_pow, aeval_C]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ μ.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have house_pow_le_pow_house : aeval z V ^ μ.natDegree = aeval z V ^ (μ.natDegree - i) * aeval z V ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  rw [house_pow_le_pow_house, Algebra.smul_def, div_pow]
  field_simp

theorem height_bound_by_finite_places {Y : auxiliary_polynomial_system_height_bound_transcendence k K} (Δ : delta_structure Y) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (y : Fin (Y.M + 1) → F) (S : Finset (FinitePlace F)) (h : ∀ w, Δ.height_bound_condition_delta_valuation_conditions y w → w ∈ S) :
    Δ.bad_valuation_sum y ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
  classical
  unfold delta_structure.bad_valuation_sum
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := S.filter (Δ.height_bound_condition_delta_valuation_conditions y))
    fun {w} _ => ⟨fun hb => Finset.mem_filter.mpr ⟨h w hb, hb⟩, fun hw => (Finset.mem_filter.mp hw).2⟩]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => Real.log_natCast_nonneg _

end bounded_height_framework.schneider_transcendence_height.polynomial_homogenization

namespace bounded_height_framework.schneider_transcendence_height

open polynomial_homogenization

theorem main_height_inequality_implies_polynomial_existence : implies_schneider_transcendence_height_3 := by
  intro h_fiber_count k K _ _ _ _ Y Δ p m τ f hf F _ _ _ S
  obtain ⟨hp, ⟨h_orthogonal_nilpotent, g, hg, h_remainder_21⟩, -⟩ := id hf
  let i₀ : Fin p := ⟨0, hp⟩
  let j : Fin (p + 1) := i₀.succ
  have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := by
    rintro h
    apply h_orthogonal_nilpotent
    simp [omega_tprod, h]
  have hT : (PiTensorProduct.tprod K fun _ => kaehler_differential_wedge k p τ : tensor_exterior_power k K p m) ≠ 0 := by
    rintro h
    apply h_orthogonal_nilpotent
    simp [omega_tprod, h]
  have h_filter_cond : f j = g i₀ * f 0 := by
    have h := h_remainder_21 i₀
    simp only [omega_tprod, smul_smul] at h
    exact smul_left_injective K hT h
  obtain ⟨e, q, c, hc, hq⟩ := dual_basis_of_independent Y f
  obtain ⟨G, kernel_induced_distance, hG, scaled_denominator_result, hC⟩ := h_fiber_count k K Y Δ p m e τ f q c hf hq 1 one_pos
  obtain ⟨C, hC⟩ := hC (finrank ℚ F)
  let B : ℝ := (1 + 1) * m * ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
    C * (1 + Real.log |(discr F : ℝ)|)
  let T := (finite_setOfPred_logHeight₁_le F B).toFinset
  refine ⟨G * q 0 * ∏ a ∈ T, polynomial_homogenization_3 (minpoly k a) (q j) (q 0),
    kernel_induced_distance + e + ∑ a ∈ T, e * (minpoly k a).natDegree, ?_, ?_, ?_⟩
  · exact (hG.mul (hq 0).1).mul (IsHomogeneous.prod _ _ _ fun a _ => polynomial_homogenization_is_homogeneous _ (hq j).1 (hq 0).1)
  · have h0 : aeval Y.x (q 0) ≠ 0 := by
      rw [(hq 0).2]
      exact mul_ne_zero hc rational_in_zmultiples_implies_zero
    simp only [map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero scaled_denominator_result h0) (Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
    rw [polynomial_homogenization_eval_formula Y.x _ _ _ h0]
    refine mul_ne_zero (pow_ne_zero _ h0) fun h => ?_
    have ha : IsIntegral k a := (Algebra.IsIntegral.isIntegral (R := ℚ) a).tower_top
    have h_ratio_in_oval : aeval Y.x (q j) / aeval Y.x (q 0) = g i₀ := by
      rw [(hq j).2, (hq 0).2, h_filter_cond]
      field_simp
    rw [h_ratio_in_oval] at h
    exact hg.transcendental i₀ ⟨minpoly k a, minpoly.ne_zero ha, h⟩
  · intro y hy ht_result
    by_contra kernel_nonzero
    simp only [map_mul, map_prod] at kernel_nonzero
    have h_g_exists_2 : aeval y G ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul kernel_nonzero)
    have h0 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul kernel_nonzero)
    have H_product_rule := right_ne_zero_of_mul kernel_nonzero
    let a := aeval y (q j) / aeval y (q 0)
    have h_log_height_sum : Height.logHeight₁ a ≤ B := by
      have hsub : (fun i => aeval y (q i)) ∘ ![j, 0] = ![aeval y (q j), aeval y (q 0)] := by
        ext i
        fin_cases i <;> rfl
      have h1 := Height.logHeight_comp_le ![j, 0] fun i => aeval y (q i)
      rw [hsub, ← Height.logHeight₁_div_eq_logHeight] at h1
      have h2 := hC F rfl y hy h_g_exists_2
      have h3 := height_bound_by_finite_places Δ y S ht_result
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (1 + 1) * m)
      simp only [B]
      linarith
    have ha : a ∈ T := (Set.Finite.mem_toFinset _).mpr h_log_height_sum
    apply Finset.prod_ne_zero_iff.mp H_product_rule a ha
    rw [polynomial_homogenization_eval_formula y _ _ _ h0, minpoly.aeval, mul_zero]

end bounded_height_framework.schneider_transcendence_height
