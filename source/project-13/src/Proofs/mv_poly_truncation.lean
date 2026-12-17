import Proofs.integral_trace_approximation
import Proofs.minkowski_lattice_bound

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial

section combinatorial_structure_probabilistic_independence_bounds_2
variable {R : Type} [CommRing R] {r : ℕ}

private lemma mv_polynomial_coeff_add (p q : MvPolynomial (Fin r) R) (μ : Fin r →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  simp

private lemma zero_mv_poly_coeff (μ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by
  simp

private lemma aeval_preserves_degree_zero {m : ℕ} (f : Fin r → MvPolynomial (Fin r) R)
    (hf : ∀ j, (f j).IsHomogeneous 1) {p : MvPolynomial (Fin r) R} (hp : mv_poly_agree_up_to_degree m p 0) :
    mv_poly_agree_up_to_degree m (aeval f p) 0 := by
  intro ν hν
  simp only [zero_mv_poly_coeff]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have total_coeff_degree : m ≤ μ.degree := by
    by_contra h
    have := hp μ (not_le.mp h)
    simp only [zero_mv_poly_coeff] at this
    exact (mem_support_iff.mp hμ) this
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  have hhom : (∏ j, f j ^ μ j).IsHomogeneous μ.degree := by
    have := IsHomogeneous.prod Finset.univ (fun j => f j ^ μ j) (fun j => 1 * μ j)
      (fun j _ => (hf j).pow (μ j))
    simpa [Finsupp.degree_eq_sum] using this
  rw [algebraMap_eq, coeff_C_mul, hhom.coeff_eq_zero (by omega), mul_zero]

private lemma linear_form_minus_is_homogeneous (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j - C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).sub (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma linear_form_plus_is_homogeneous (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    (X j + C (a j) * X i₁ : MvPolynomial (Fin r) R).IsHomogeneous 1 :=
  (isHomogeneous_X R j).add (by simpa using (isHomogeneous_C _ (a j)).mul (isHomogeneous_X R i₁))

private lemma aeval_linear_forms_inverse (i₁ : Fin r) (a : Fin r → R) (ha : a i₁ = 0)
    (p : MvPolynomial (Fin r) R) :
    aeval (fun j => X j - C (a j) * X i₁) (aeval (fun j => X j + C (a j) * X i₁) p) = p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  conv_rhs => rw [← aeval_X_left_apply p]
  refine congrArg (fun f => aeval f p) (funext fun j => ?_)
  simp [ha]

private def trunc_apply_coeffwise (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) : MvPolynomial (Fin r) R :=
  ∑ μ ∈ g.support.filter (fun μ => μ.degree < m), monomial μ (f (g.coeff μ))

private lemma trunc_apply_coeff_formula (g : MvPolynomial (Fin r) R) (m : ℕ) (f : R → R) (ν : Fin r →₀ ℕ) :
    (trunc_apply_coeffwise g m f).coeff ν = if ν ∈ g.support.filter (fun μ => μ.degree < m) then f (g.coeff ν)
      else 0 := by
  rw [trunc_apply_coeffwise, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']

private lemma trunc_apply_total_degree_lt (g : MvPolynomial (Fin r) R) {m : ℕ} (hm : 0 < m)
    (f : R → R) : (trunc_apply_coeffwise g m f).totalDegree < m := by
  refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
  refine (Finset.sup_lt_iff hm).mpr fun μ hμ => ?_
  exact lt_of_le_of_lt (totalDegree_monomial_le _ _) (Finset.mem_filter.mp hμ).2

end combinatorial_structure_probabilistic_independence_bounds_2

section valuation_transfer_main
variable {F : Type} [Field F] [NumberField F]
open mixedEmbedding

private lemma height_one_pos : 0 < approximation_constant F := by
  unfold approximation_constant
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity

private lemma infinitePlace_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x, house, ← canonicalEmbedding.apply_at]
  exact norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private lemma house_bound_from_places (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hB : 0 ≤ B := (apply_nonneg w x).trans (h w)
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma approximation_by (γ : 𝓞 F) (hγ : γ ≠ 0) (c : 𝓞 F) (x : mixedSpace F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F,
      normAtPlace w (x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F)) ≤ approximation_constant F * w (γ : F) := by
  have hγ' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hγ'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hγ'
  have hnorm :
      ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, boolean_component_weight, h_approx_bound_5⟩ :=
    main_result_approximation_property F I (fun w => w (γ : F)) hI0 hN hnorm (x - mixedEmbedding F (c : F))
  obtain ⟨t, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp boolean_component_weight
  refine ⟨t, fun w => ?_⟩
  have he : x - mixedEmbedding F (c : F) - mixedEmbedding F (t • (γ : F)) =
      x - mixedEmbedding F ((c + γ * t : 𝓞 F) : F) := by
    rw [sub_sub, ← map_add]
    congr 2
    simp [Algebra.smul_def, mul_comm]
  have h := h_approx_bound_5 w
  rwa [he] at h

private lemma finite_place_bound_exp {γ : 𝓞 F} {β : ℝ} (hβ : approximation_constant F * house (γ : F) ≤ Real.exp β)
    (w : InfinitePlace F) : approximation_constant F * w (γ : F) ≤ Real.exp β :=
  (mul_le_mul_of_nonneg_left (infinitePlace_le_house w _) height_one_pos.le).trans hβ

private lemma house_approximation (γ : 𝓞 F) (hγ : γ ≠ 0) {β : ℝ}
    (hβ : approximation_constant F * house (γ : F) ≤ Real.exp β) (c : 𝓞 F) :
    ∃ t : 𝓞 F, house ((c + γ * t : 𝓞 F) : F) ≤ Real.exp β := by
  obtain ⟨t, ht⟩ := approximation_by γ hγ c 0
  refine ⟨t, house_bound_from_places _ fun w => ?_⟩
  have h := ht w
  rw [zero_sub, normAtPlace_neg, normAtPlace_apply] at h
  exact h.trans (finite_place_bound_exp hβ w)

private lemma place_approximation_exp_bound (γ : 𝓞 F) (hγ : γ ≠ 0) {β A : ℝ}
    (hβ : approximation_constant F * house (γ : F) ≤ Real.exp β) (beta_le_a : β ≤ A) (c : 𝓞 F) :
    ∃ t : 𝓞 F, ∀ w : InfinitePlace F, Real.exp A ≤ w ((c + γ * t : 𝓞 F) : F) ∧
      w ((c + γ * t : 𝓞 F) : F) ≤ 3 * Real.exp A := by
  set y := mixedSpaceOfRealSpace (fun _ : InfinitePlace F => 2 * Real.exp A) with hy
  obtain ⟨t, ht⟩ := approximation_by γ hγ c y
  refine ⟨t, fun w => ?_⟩
  set z := ((c + γ * t : 𝓞 F) : F) with hz
  have hyw : normAtPlace w y = 2 * Real.exp A :=
    normAtPlace_mixedSpaceOfRealSpace (by positivity)
  have hzw : normAtPlace w (mixedEmbedding F z) = w z := normAtPlace_apply w z
  have h_approx_bound_5 : normAtPlace w (y - mixedEmbedding F z) ≤ Real.exp A :=
    (ht w).trans ((finite_place_bound_exp hβ w).trans (Real.exp_le_exp.mpr beta_le_a))
  have h1 := normAtPlace_add_le w (y - mixedEmbedding F z) (mixedEmbedding F z)
  have h2 := normAtPlace_add_le w y (-(y - mixedEmbedding F z))
  rw [sub_add_cancel, hyw, hzw] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hyw, normAtPlace_neg, hzw] at h2
  constructor <;> linarith

end valuation_transfer_main

theorem main_theorem_auxiliary_data_existence : existence_of_filtration_statement := by
  intro F _ _ r m s i₁ i₂ γ β A hm kernel_nonzero hγ h_sum_eq_3 h_linear_map_2 hβ beta_le_a
  choose a₀ P₀ hP₀ using h_linear_map_2
  choose τ hτ using house_approximation γ hγ hβ
  obtain ⟨t₂, ht₂⟩ := place_approximation_exp_bound γ hγ hβ beta_le_a (a₀ i₂)
  let t : Fin r → 𝓞 F := fun i => if i = i₂ then t₂ else τ (a₀ i)
  let a : Fin r → 𝓞 F := fun i => if i = i₁ then 0 else a₀ i + γ * t i
  have ha₁ : a i₁ = 0 := by simp [a]
  have hai : ∀ i, i ≠ i₁ → a i = a₀ i + γ * t i := fun i hi => by simp [a, hi]
  let L : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j - C (a j) * X i₁
  let L' : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun j => X j + C (a j) * X i₁
  let q : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    polynomial_evaluation_shift s (P₀ i) - (X i - C (a₀ i) * X i₁)
  let g : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => aeval L' (q i)
  let h : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i =>
    if i = i₁ then 0 else trunc_apply_coeffwise (g i) m (fun c => c + γ * τ c)
  let U : Fin r → MvPolynomial (Fin r) (𝓞 F) := fun i => trunc_apply_coeffwise (g i) m (fun c => -τ c)
  have norm_inv_two_rat_le_one : ∀ i, mv_poly_agree_up_to_degree 2 (q i) 0 := fun i μ hμ => by
    simp only [q, coeff_sub, hP₀ i μ hμ, sub_self, zero_mv_poly_coeff]
  have hg2 : ∀ i, mv_poly_agree_up_to_degree 2 (g i) 0 := fun i => aeval_preserves_degree_zero L' (linear_form_plus_is_homogeneous i₁ a) (norm_inv_two_rat_le_one i)
  have h_indicator_sum : ∀ i, aeval L (g i) = q i := fun i => aeval_linear_forms_inverse i₁ a ha₁ (q i)
  have hD : ∀ i, i ≠ i₁ → mv_poly_agree_up_to_degree m (g i - h i - C γ * U i) 0 := by
    intro i hi ν hν
    simp only [h, hi, ite_false, U, coeff_sub, coeff_C_mul, trunc_apply_coeff_formula,
      zero_mv_poly_coeff]
    by_cases hν' : ν ∈ (g i).support.filter fun μ => μ.degree < m
    · simp only [hν', ite_true]; ring
    · simp only [hν', ite_false]
      have hc : (g i).coeff ν = 0 := by
        by_contra hc
        exact hν' (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hc, hν⟩)
      simp [hc]
  have first_map_eq : a i₁ = 0 ∧ h i₁ = 0 := ⟨ha₁, by simp [h]⟩
  refine ⟨{ a := a
            h := h
            first := first_map_eq
            a_prime_bound := ?_
            place_bound_exp_a := ?_
            truncation_degree_bound := ?_
            h_le := ?_
            rel := ?_ }⟩
  · intro i norm_inv_two_i_complex_le_one
    by_cases hi1 : i = i₁
    · subst hi1
      rw [ha₁]
      simp [house, (Real.exp_pos β).le]
    · rw [hai i hi1]
      simp only [t, norm_inv_two_i_complex_le_one, ite_false]
      exact hτ (a₀ i)
  · intro w
    rw [hai i₂ kernel_nonzero.symm]
    simpa [t] using ht₂ w
  · intro i
    by_cases hi : i = i₁
    · simp only [h, hi, ite_true]
      refine ⟨fun ν _ => rfl, ?_⟩
      simp only [totalDegree_zero]
      omega
    · simp only [h, hi, ite_false]
      refine ⟨fun ν hν => ?_, trunc_apply_total_degree_lt _ (by omega) _⟩
      rw [trunc_apply_coeff_formula]
      split_ifs with hmem
      · exact ((mem_support_iff.mp (Finset.mem_filter.mp hmem).1) (by simpa using hg2 i ν hν)).elim
      · rfl
  · intro i μ
    by_cases hi : i = i₁
    · simp [h, hi, house, (Real.exp_pos β).le]
    · simp only [h, hi, ite_false, trunc_apply_coeff_formula]
      split_ifs
      · exact hτ _
      · simp [house, (Real.exp_pos β).le]
  · intro i hi
    obtain ⟨P', hP'⟩ := h_sum_eq_3 (-(C (t i) * X i₁) - aeval L (U i))
    refine ⟨P₀ i + P', ?_⟩
    have hDL := aeval_preserves_degree_zero L (linear_form_minus_is_homogeneous i₁ a) (hD i hi)
    have v_le_bound_expr : coordinate_change_map i₁ a h i = polynomial_evaluation_shift s (P₀ i) + C γ * (-(C (t i) * X i₁) - aeval L (U i)) -
        aeval L (g i - h i - C γ * U i) := by
      have e1 : coordinate_change_map i₁ a h i = L i + aeval L (h i) := by
        simp [coordinate_change_map, L]
      rw [e1, map_sub, map_sub, h_indicator_sum, map_mul, aeval_C, algebraMap_eq]
      simp only [L, q, hai i hi, map_add, map_mul]
      ring
    have e2 : polynomial_evaluation_shift s (P₀ i + P') = polynomial_evaluation_shift s (P₀ i) + polynomial_evaluation_shift s P' := by
      simp [polynomial_evaluation_shift, map_add]
    intro ν hν
    have h0 := hDL ν hν
    simp only [zero_mv_poly_coeff] at h0
    rw [e2, v_le_bound_expr, coeff_sub, mv_polynomial_coeff_add, mv_polynomial_coeff_add, hP' ν hν, h0, sub_zero]

theorem auxiliary_data_existence_via_opaque : existence_of_filtration_statement := main_theorem_auxiliary_data_existence

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def ideal_of_low_degree_polys (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}
  add_mem' := by
    intro p q hp hq μ hμ
    simp [hp μ hμ, hq μ hμ]
  zero_mem' := by intro μ _; simp
  smul_mem' := by
    intro c p hp μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
    rw [hp x.2 (by omega), mul_zero]

private lemma mem_ideal_iff_coeff_zero {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ ideal_of_low_degree_polys R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl

private lemma equiv_mod_degree_lt_iff {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    mv_poly_agree_up_to_degree m p q ↔ p - q ∈ ideal_of_low_degree_polys R r m := by
  simp only [mv_poly_agree_up_to_degree, mem_ideal_iff_coeff_zero, coeff_sub, sub_eq_zero]

private lemma ideal_monotone_decreasing {k l : ℕ} (exists_compatible_beta : k ≤ l) : ideal_of_low_degree_polys R r l ≤ ideal_of_low_degree_polys R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ exists_compatible_beta)

private lemma all_polys_in_zero_ideal (p : MvPolynomial (Fin r) R) : p ∈ ideal_of_low_degree_polys R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)

private lemma ideal_mul_degree_additivity {k l : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : p ∈ ideal_of_low_degree_polys R r k) (hq : q ∈ ideal_of_low_degree_polys R r l) : p * q ∈ ideal_of_low_degree_polys R r (k + l) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree k with h | h
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma variable_in_augmentation_ideal_one (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ ideal_of_low_degree_polys R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i

private lemma constant_coeff_zero_in_aug_one {p : MvPolynomial (Fin r) R} (hp : p ∈ ideal_of_low_degree_polys R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)

private lemma power_in_aug_ideal_mul {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ ideal_of_low_degree_polys R r k)
    (n : ℕ) : p ^ n ∈ ideal_of_low_degree_polys R r (n * k) := by
  induction n with
  | zero => simpa using all_polys_in_zero_ideal (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ideal_mul_degree_additivity ih hp

private lemma product_in_aug_ideal_sum {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ ideal_of_low_degree_polys R r 1) (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j ∈ ideal_of_low_degree_polys R r (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using all_polys_in_zero_ideal (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := power_in_aug_ideal_mul (hA j) (d j)
    rw [mul_one] at h
    exact ideal_mul_degree_additivity h ih

private lemma bind_preserves_aug_ideal {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ ideal_of_low_degree_polys R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ ideal_of_low_degree_polys R r k) : bind₁ A p ∈ ideal_of_low_degree_polys R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (ideal_monotone_decreasing ?_ (product_in_aug_ideal_sum hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma diff_pow_in_aug_ideal_succ {a x : MvPolynomial (Fin r) R}
    (ha : a ∈ ideal_of_low_degree_polys R r 1) (hx : x ∈ ideal_of_low_degree_polys R r 1) (hax : a - x ∈ ideal_of_low_degree_polys R r 2)
    (n : ℕ) : a ^ n - x ^ n ∈ ideal_of_low_degree_polys R r (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - x ^ (n + 1) = (a - x) * a ^ n + x * (a ^ n - x ^ n) := by ring
    rw [e]
    refine Ideal.add_mem _ (ideal_monotone_decreasing ?_ (ideal_mul_degree_additivity hax (power_in_aug_ideal_mul ha n)))
      (ideal_monotone_decreasing ?_ (ideal_mul_degree_additivity hx ih)) <;> omega

private lemma diff_prod_monomials_aug_ideal {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ ideal_of_low_degree_polys R r 1) (h_mul_le_5 : ∀ j, A j - X j ∈ ideal_of_low_degree_polys R r 2)
    (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j - ∏ j ∈ s, X j ^ d j ∈ ideal_of_low_degree_polys R r (∑ j ∈ s, d j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : A j ^ d j * ∏ i ∈ s, A i ^ d i - X j ^ d j * ∏ i ∈ s, X i ^ d i =
        (A j ^ d j - X j ^ d j) * ∏ i ∈ s, A i ^ d i +
          X j ^ d j * (∏ i ∈ s, A i ^ d i - ∏ i ∈ s, X i ^ d i) := by ring
    rw [e]
    have h1 := diff_pow_in_aug_ideal_succ (hA j) (variable_in_augmentation_ideal_one j) (h_mul_le_5 j) (d j)
    have h2 := power_in_aug_ideal_mul (variable_in_augmentation_ideal_one (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (ideal_monotone_decreasing ?_ (ideal_mul_degree_additivity h1 (product_in_aug_ideal_sum hA s d)))
      (ideal_monotone_decreasing ?_ (ideal_mul_degree_additivity h2 ih)) <;> omega

private lemma bind_minus_id_aug_ideal_succ {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ ideal_of_low_degree_polys R r 1) (h_mul_le_5 : ∀ j, A j - X j ∈ ideal_of_low_degree_polys R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ ideal_of_low_degree_polys R r k) :
    bind₁ A p - p ∈ ideal_of_low_degree_polys R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (ideal_monotone_decreasing ?_ (diff_prod_monomials_aug_ideal hA h_mul_le_5 _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma bind_congruent_mod_ideal {I : Ideal (MvPolynomial (Fin r) R)}
    {A B : Fin r → MvPolynomial (Fin r) R} (hAB : ∀ i, A i - B i ∈ I)
    (p : MvPolynomial (Fin r) R) : bind₁ A p - bind₁ B p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, bind₁_X_right, bind₁_X_right,
      show bind₁ A p * A i - bind₁ B p * B i =
        (bind₁ A p - bind₁ B p) * A i + bind₁ B p * (A i - B i) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hAB i))

private def recursive_weight (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap

private lemma identity_minus_bind_apply (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    recursive_weight A p = p - bind₁ A p := rfl

private lemma iterate_identity_minus_bind_aug {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ ideal_of_low_degree_polys R r 1) (h_mul_le_5 : ∀ j, A j - X j ∈ ideal_of_low_degree_polys R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ ideal_of_low_degree_polys R r k) (n : ℕ) :
    (recursive_weight A ^ n) p ∈ ideal_of_low_degree_polys R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, identity_minus_bind_apply, ← neg_sub, ← add_assoc]
    exact neg_mem (bind_minus_id_aug_ideal_succ hA h_mul_le_5 ih)

private def partial_inverse_partial_sum (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, recursive_weight A ^ n) (X i)

private lemma partial_inverse_in_aug_one {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ ideal_of_low_degree_polys R r 1) (h_mul_le_5 : ∀ j, A j - X j ∈ ideal_of_low_degree_polys R r 2) (m : ℕ)
    (i : Fin r) : partial_inverse_partial_sum A m i ∈ ideal_of_low_degree_polys R r 1 := by
  rw [partial_inverse_partial_sum, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    ideal_monotone_decreasing (by omega) (iterate_identity_minus_bind_aug hA h_mul_le_5 (variable_in_augmentation_ideal_one i) n)

private lemma bind_partial_inverse_close_to_id {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ ideal_of_low_degree_polys R r 1) (h_mul_le_5 : ∀ j, A j - X j ∈ ideal_of_low_degree_polys R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (partial_inverse_partial_sum A m i) - X i ∈ ideal_of_low_degree_polys R r m := by
  have key := mul_neg_geom_sum (recursive_weight A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - recursive_weight A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [partial_inverse_partial_sum, h, sub_sub_cancel_left]
  simpa using neg_mem (iterate_identity_minus_bind_aug hA h_mul_le_5 (all_polys_in_zero_ideal (X i)) m)

private lemma bind_partial_inverse_composition_close {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ ideal_of_low_degree_polys R r 1) (h_mul_le_5 : ∀ j, A j - X j ∈ ideal_of_low_degree_polys R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (partial_inverse_partial_sum A m) y) - y ∈ ideal_of_low_degree_polys R r m := by
  have h := bind_congruent_mod_ideal (A := fun i => bind₁ A (partial_inverse_partial_sum A m i)) (B := X)
    (bind_partial_inverse_close_to_id hA h_mul_le_5 m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h

private lemma bind1_preserves_ideal_membership {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ ideal_of_low_degree_polys R r 1) (h_mul_le_5 : ∀ j, A j - X j ∈ ideal_of_low_degree_polys R r 2) {m : ℕ}
    {x : MvPolynomial (Fin r) R} (hx : bind₁ A x ∈ ideal_of_low_degree_polys R r m) : x ∈ ideal_of_low_degree_polys R r m := by
  suffices ∀ k ≤ m, x ∈ ideal_of_low_degree_polys R r k from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => all_polys_in_zero_ideal x
  | succ k ih =>
    intro hk
    have e : x = bind₁ A x - (bind₁ A x - x) := by ring
    rw [e]
    exact Ideal.sub_mem _ (ideal_monotone_decreasing hk hx)
      (bind_minus_id_aug_ideal_succ hA h_mul_le_5 (ih (by omega)))

private lemma bind1_composition_approximates_identity {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ ideal_of_low_degree_polys R r 1) (h_mul_le_5 : ∀ j, A j - X j ∈ ideal_of_low_degree_polys R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (partial_inverse_partial_sum A m) (bind₁ A y) - y ∈ ideal_of_low_degree_polys R r m := by
  refine bind1_preserves_ideal_membership hA h_mul_le_5 ?_
  rw [map_sub]
  exact bind_partial_inverse_composition_close hA h_mul_le_5 m (bind₁ A y)

private def shear_map (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁

private lemma linear_change_inverse {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (shear_map i₁ a) (bind₁ (shear_map i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (shear_map i₁ a) (shear_map i₁ (-a) i)) = X := by
    funext i
    simp only [shear_map, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]

private lemma linear_change_in_first_ideal_power (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    shear_map i₁ a j ∈ ideal_of_low_degree_polys R r 1 :=
  Ideal.sub_mem _ (variable_in_augmentation_ideal_one j) (Ideal.mul_mem_left _ _ (variable_in_augmentation_ideal_one i₁))

private lemma aeval_equals_bind1_composition (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (coordinate_change_map i₁ a h) η = bind₁ (shear_map i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl

theorem factorization_existence_algebraic_number_theory_minkowski_3 : inverse_pair_existence_statement := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ ideal_of_low_degree_polys R r 2 := fun i => by simpa using equiv_mod_degree_lt_iff.1 (hh i)
  have h_bound_37 : ∀ i, F i - X i ∈ ideal_of_low_degree_polys R r 2 := fun i => by simpa [hF] using h2 i
  have spectrum_map_composition_2 : ∀ i, F i ∈ ideal_of_low_degree_polys R r 1 := fun i =>
    Ideal.add_mem _ (variable_in_augmentation_ideal_one i) (ideal_monotone_decreasing (by omega) (h2 i))
  have hΨ := partial_inverse_in_aug_one spectrum_map_composition_2 h_bound_37 m
  refine ⟨fun i => bind₁ (partial_inverse_partial_sum F m) (shear_map i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact constant_coeff_zero_in_aug_one (bind_preserves_aug_ideal hΨ (linear_change_in_first_ideal_power i₁ (-a) i))
  · exact constant_coeff_zero_in_aug_one (bind_preserves_aug_ideal (linear_change_in_first_ideal_power i₁ a) (spectrum_map_composition_2 i))
  · have e := linear_change_inverse (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [equiv_mod_degree_lt_iff, aeval_equals_bind1_composition, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact bind1_composition_approximates_identity spectrum_map_composition_2 h_bound_37 m η
  · have key := bind_preserves_aug_ideal (linear_change_in_first_ideal_power i₁ a)
      (bind_partial_inverse_composition_close spectrum_map_composition_2 h_bound_37 m (bind₁ (shear_map i₁ (-a)) η))
    rw [map_sub, linear_change_inverse ha] at key
    rw [equiv_mod_degree_lt_iff, aeval_equals_bind1_composition, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key

end bounded_height_framework.algebraic_number_theory_minkowski

end
