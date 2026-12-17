import Proofs.dehomog_bezout_height
import Proofs.algebraic_height_properties
import Proofs.house_bound_embeddings

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial

namespace shear_polynomial_properties

variable {R : Type} [CommRing R]

lemma polynomial_derivative_at_zero (j : R) : shear_map j (X 0) = X 0 - C j * X 1 := by
  simp [shear_map]

lemma shear_fixes_var1 (j : R) : shear_map j (X 1) = X 1 := by
  simp [shear_map]

lemma shear_fixes_constant (j a : R) : shear_map j (C a) = C a := by
  simp [shear_map, algebraMap_eq]

lemma eval_at_j_additive (j : R) (p q : MvPolynomial (Fin 2) R) : shear_map j (p + q) =
    shear_map j p + shear_map j q := by
  simp [shear_map]

lemma eval_at_j_multiplicative (j : R) (p q : MvPolynomial (Fin 2) R) : shear_map j (p * q) =
    shear_map j p * shear_map j q := by
  simp [shear_map]

lemma eval_aeval_commute_shear_polynomial_properties (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma shear_eval_linear_change (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    eval_two_var_poly (shear_map j G) (x + j * y) y = eval_two_var_poly G x y := by
  unfold eval_two_var_poly shear_map
  rw [eval_aeval_commute_shear_polynomial_properties]
  congr 2
  funext i
  fin_cases i <;> simp

lemma shear_eval_special_point (j : R) (G : MvPolynomial (Fin 2) R) :
    eval_two_var_poly (shear_map j G) 0 1 = eval_two_var_poly G (-j) 1 := by
  have h := shear_eval_linear_change j G (-j) 1
  simpa using h

lemma eval_preserves_homogeneity (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (shear_map j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1)
      (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold shear_map
  exact h

lemma shear_commutes_with_map {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (shear_map j G) = shear_map (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shear_fixes_constant]
  | add p q hp hq => simp [eval_at_j_additive, hp, hq]
  | mul_X p n hp =>
    rw [eval_at_j_multiplicative, map_mul, hp, map_mul, eval_at_j_multiplicative, map_X]
    fin_cases n <;> simp [polynomial_derivative_at_zero, shear_fixes_var1]

lemma shear_neg_sheared_var0 (j : R) : shear_map (-j) (shear_map j (X 0)) = X 0 := by
  rw [polynomial_derivative_at_zero]
  simp [shear_map, algebraMap_eq]

lemma shear_is_involution (j : R) (G : MvPolynomial (Fin 2) R) : shear_map (-j) (shear_map j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shear_fixes_constant]
  | add p q hp hq => simp [eval_at_j_additive, hp, hq]
  | mul_X p n hp =>
    rw [eval_at_j_multiplicative, eval_at_j_multiplicative, hp]
    fin_cases n
    · show p * shear_map (-j) (shear_map j (X 0)) = p * X 0
      rw [shear_neg_sheared_var0]
    · simp [shear_fixes_var1]

end shear_polynomial_properties

open shear_polynomial_properties in
theorem shear_is_ring_homomorphism : bounded_height_framework.height_bound_framework.shear_polynomial_properties := by
  intro R _ j G
  exact ⟨eval_preserves_homogeneity j G, shear_eval_linear_change j G, shear_eval_special_point j G,
    fun S _ f => shear_commutes_with_map f j G, shear_is_involution j G⟩

end bounded_height_framework.height_bound_framework

end

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

def bounded_bezout_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → eval_two_var_poly G 0 1 ≠ 0 →
      0 ≤ B' →
    (∀ i, log_house (G.coeff i) ≤ B') →
    ∃ (h_delta_2 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_delta_2 ≠ 0 ∧
      u * bivariate_to_univariate G + w * Polynomial.derivative (bivariate_to_univariate G) = Polynomial.C h_delta_2 ∧
      log_house h_delta_2 ≤ 8 * q ^ 2 * (B' + 1)

def map_discriminant_log_house : Prop := dehomogenize_mvpoly_fundamental → dehomogenized_squarefree_separable → bezout_identity_bound → bounded_bezout_statement

end bounded_height_framework.height_bound_framework

end

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F

namespace coeff_extraction_log_bounds

theorem homogeneous_coeff_extraction_coeff_extraction_log_bounds {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : eval_two_var_poly G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [eval_two_var_poly, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm kernel_nonzero
    have total_coeff_degree : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply kernel_nonzero
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

end coeff_extraction_log_bounds

end bounded_height_framework.height_bound_framework

end

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial

namespace dehomogenize_preserves_ring_structure

theorem eval_at_j_multiplicative {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    shear_map j (a * b) = shear_map j a * shear_map j b := by
  unfold shear_map
  exact map_mul _ a b

theorem dehomogenize_preserves_divisibility {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    shear_map j a ∣ shear_map j b := by
  unfold shear_map
  exact map_dvd _ h

theorem dehomogenize_preserves_units {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (shear_map j a) := by
  unfold shear_map
  exact h.map _

end dehomogenize_preserves_ring_structure

open dehomogenize_preserves_ring_structure in
theorem main_result_26 : dehomogenize_preserves_ring_structure := by
  intro hA K _ j G hG x hx
  have hinv : shear_map j (shear_map (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have h_rk_apply : shear_map (-j) (shear_map j G) = G := (hA K j G).2.2.2.2
  have hd : shear_map (-j) x * shear_map (-j) x ∣ G := by
    rw [← eval_at_j_multiplicative, ← h_rk_apply]
    exact dehomogenize_preserves_divisibility (-j) hx
  rw [← hinv]
  exact dehomogenize_preserves_units j (hG _ hd)

end bounded_height_framework.height_bound_framework

end

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial

namespace dehomogenize_mvpoly_fundamental

theorem to_univariate_in_x1 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    bivariate_to_univariate G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [bivariate_to_univariate, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem to_univariate_coeff_dehomogenize_mvpoly_fundamental {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (bivariate_to_univariate G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [to_univariate_in_x1, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)

theorem finsupp_decomposition_total_q {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp

theorem commutes_with_map_dehomogenize_mvpoly_fundamental {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    bivariate_to_univariate (map f G) = (bivariate_to_univariate G).map f := by
  rw [bivariate_to_univariate, bivariate_to_univariate, aeval_def, aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom,
      hom_eval₂]
  congr 1
  · ext a
    simp
  · funext j
    fin_cases j <;> simp

end dehomogenize_mvpoly_fundamental

open dehomogenize_mvpoly_fundamental in
theorem reversal_coefficient_formula_holds : dehomogenize_mvpoly_fundamental := by
  intro R _ q G hG
  refine ⟨fun i => ?_, fun S _ f => commutes_with_map_dehomogenize_mvpoly_fundamental f G⟩
  have total_coeff_degree : ∀ m ∈ G.support, m 0 + m 1 = q := fun m hm => by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [to_univariate_coeff_dehomogenize_mvpoly_fundamental]
  split_ifs with hi
  · have key : ∀ m ∈ G.support, (if m 1 = i then G.coeff m else 0) =
        if Finsupp.single 0 (q - i) + Finsupp.single 1 i = m then G.coeff m else 0 := fun m hm => by
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [finsupp_decomposition_total_q m (total_coeff_degree m hm), h]
      · simp [← h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := total_coeff_degree m hm
    simp [show m 1 ≠ i by omega]

end bounded_height_framework.height_bound_framework

end

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial

private lemma aeval_swap_eq_conjugate {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = bivariate_to_univariate G := by
  rw [bivariate_to_univariate, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma swap_swap_id {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have fiber_product_construction : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [fiber_product_construction, rename_id_apply]

private lemma homogenize_swap_homogeneous {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (bivariate_to_univariate G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (aeval_swap_eq_conjugate G)

private lemma eval_homogenize_at_zero_height_bound_framework_4 {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ exists_compatible_beta kernel_nonzero
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp

theorem dehomogenized_squarefree_is_separable : dehomogenized_squarefree_separable := by
  intro K _ _ q G hG hsq height_zero_one_bound
  have hH := homogenize_swap_homogeneous hG
  have hc : (bivariate_to_univariate G).coeff q ≠ 0 := by
    rw [← eval_homogenize_at_zero_height_bound_framework_4, hH]
    rw [eval_two_var_poly, ← swap_swap_id G, eval_rename] at height_zero_one_bound
    convert height_zero_one_bound using 3
    funext i
    fin_cases i <;> simp
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    simp [eval_two_var_poly] at height_zero_one_bound
  have hle : (bivariate_to_univariate G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree h_min_spec).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [bivariate_to_univariate] using h
  have total_coeff_degree : (bivariate_to_univariate G).natDegree = q :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨total_coeff_degree, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have rational_in_zmultiples_implies_zero : bivariate_to_univariate G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← total_coeff_degree, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0,
        Polynomial.natDegree_mul hp0 hp0]
  have H_product_rule : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      swap_swap_id]
  have hunit := (hsq _ ⟨_, H_product_rule⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [swap_swap_id] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map
      (aeval ![Polynomial.X, (1 : Polynomial K)])

end bounded_height_framework.height_bound_framework

end

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system bounded_height_framework.F

namespace map_discriminant_log_house

theorem map_commutes_with_discriminant_instance {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : eval_two_var_poly (map f G) 0 1 = f (eval_two_var_poly G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [eval_two_var_poly, eval_two_var_poly, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem log_house_zero_is_zero {F : Type} [Field F] [NumberField F] : log_house (0 : 𝓞 F) = 0 := by
  simp [log_house, house]

end map_discriminant_log_house

open map_discriminant_log_house in
theorem main_result_16 : map_discriminant_log_house := by
  intro hAC analytic_bound h_nm F _ _ q G B' hq hG hsq height_zero_one_bound hB' h_deg
  obtain ⟨h_exists_3, theta_exists⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have h_sigma_prop : eval_two_var_poly (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [map_commutes_with_discriminant_instance]
    exact fun h => height_zero_one_bound (hinj (h.trans (map_zero _).symm))
  obtain ⟨total_coeff_degree, hsep⟩ := analytic_bound F q _ (hG.map _) hsq h_sigma_prop
  rw [theta_exists] at total_coeff_degree hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at total_coeff_degree
  refine h_nm F q (bivariate_to_univariate G) B' hq total_coeff_degree hsep hB' fun i => ?_
  rw [h_exists_3 i]
  split_ifs
  · exact h_deg _
  · rw [log_house_zero_is_zero]; exact hB'

end bounded_height_framework.height_bound_framework

end

noncomputable section
namespace bounded_height_framework.height_bound_framework
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F

namespace infinite_place_height_identity

variable {F : Type} [Field F] [NumberField F]

theorem sum_log_places_norm (y : 𝓞 F) (hy : y ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) = normalized_norm y := by
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  rw [← h2] at h1
  push_cast at h1
  unfold normalized_norm
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hy').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

omit [NumberField F] in
theorem log_valuation_additive_identity (w : InfinitePlace F) (x y : F) (hy : y ≠ 0) :
    Real.log (w y) + Real.log (max 1 (w (x / y))) = Real.log (max (w x) (w y)) := by
  have hwy : 0 < w y := InfinitePlace.pos_iff.2 hy
  rw [← Real.log_mul hwy.ne' (lt_of_lt_of_le one_pos (le_max_left _ _)).ne', map_div₀,
    mul_max_of_nonneg _ _ hwy.le, mul_one, mul_div_cancel₀ _ hwy.ne', max_comm]

end infinite_place_height_identity

open infinite_place_height_identity in
theorem trivial_identity_placeholder : infinite_place_height_identity := by
  intro h_log_norm_identity F _ _ x y hy
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  rw [h_log_norm_identity F x y hy, ← sum_log_places_norm y hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_add, log_valuation_additive_identity w _ _ hy']

end bounded_height_framework.height_bound_framework

end
