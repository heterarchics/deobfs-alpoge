module
public import Proofs.modified_derivative_jacobian
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3.valuation_height_estimates
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.adelic_transcendence_setup (weighted_norm_adelic_transcendence_setup)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}


variable {τ K : Type} [Field K] {w : τ → K}

theorem monotone_in_g_iteration_height_bounds {g g' : ℕ} {x : K} (h : g ≤ g') (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := hx
  exact ⟨a, b, polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding h ha, polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding h hb, corollary_Q, hab⟩

theorem valuation_one_ge_one (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial τ ℤ) := by
  have := polynomial_l1_norm_height.int_coeff_bounded (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  simpa using this

theorem aeval_preserves_approximation {g : ℕ} {P : MvPolynomial τ ℤ} (hP : main_estimates_and_descent g P) : bounded_rational_expression g w (aeval w P) :=
  ⟨P, 1, hP, valuation_one_ge_one g, by simp, by simp⟩

theorem valuation_variable_ge_one (i : τ) : bounded_rational_expression 1 w (w i) := by
  simpa using aeval_preserves_approximation (w := w) (polynomial_l1_norm_height.variable_has_bounded_coeff i)

theorem valuation_zero_ge_all (g : ℕ) : bounded_rational_expression g w (0 : K) := by
  simpa using aeval_preserves_approximation (w := w) (polynomial_l1_norm_height.coeff_bound_zero_coefficient_bound_shift (σ := τ) g)

theorem valuation_mul_add_valuation_height_estimates {g g' : ℕ} {x y : K} (hx : bounded_rational_expression g w x) (hy : bounded_rational_expression g' w y) :
    bounded_rational_expression (g + g') w (x * y) := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := hx
  obtain ⟨a', b', ha', hb', b_zero_eq, hab'⟩ := hy
  refine ⟨a * a', b * b', polynomial_l1_norm_height.coeff_bound_mul_coefficient_bound_shift ha ha', polynomial_l1_norm_height.coeff_bound_mul_coefficient_bound_shift hb hb', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero corollary_Q b_zero_eq
  · rw [map_mul, map_mul, ← hab, ← hab']; ring

theorem valuation_add_min {g g' : ℕ} {x y : K} (hx : bounded_rational_expression g w x) (hy : bounded_rational_expression g' w y) :
    bounded_rational_expression (g + g' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := hx
  obtain ⟨a', b', ha', hb', b_zero_eq, hab'⟩ := hy
  have h1 := polynomial_l1_norm_height.coeff_bound_mul_coefficient_bound_shift ha hb'
  have h2 := polynomial_l1_norm_height.coeff_bound_mul_coefficient_bound_shift ha' hb
  rw [add_comm g' g] at h2
  refine ⟨a * b' + a' * b, b * b', polynomial_l1_norm_height.add_height_succ h1 h2,
    polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (Nat.le_succ _) (polynomial_l1_norm_height.coeff_bound_mul_coefficient_bound_shift hb hb'), ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero corollary_Q b_zero_eq
  · rw [map_mul, map_add, map_mul, map_mul, ← hab, ← hab']; ring

theorem height_neg_valuation_height_estimates {g : ℕ} {x : K} (hx : bounded_rational_expression g w x) : bounded_rational_expression g w (-x) := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := hx
  exact ⟨-a, b, polynomial_l1_norm_height.neg_ball_containment_algebraic_dependence ha, hb, corollary_Q, by rw [map_neg, ← hab]; ring⟩

theorem height_sub_valuation_height_estimates {g g' : ℕ} {x y : K} (hx : bounded_rational_expression g w x) (hy : bounded_rational_expression g' w y) :
    bounded_rational_expression (g + g' + 1) w (x - y) := by
  simpa [sub_eq_add_neg] using valuation_add_min hx (height_neg_valuation_height_estimates hy)

theorem approximation_division_by_nonzero {g g' : ℕ} {x y : K} (hx : bounded_rational_expression g w x) (hy : bounded_rational_expression g' w y) (hy0 : y ≠ 0) :
    bounded_rational_expression (g + g') w (x / y) := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := hx
  obtain ⟨a', b', ha', hb', b_zero_eq, hab'⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero b_zero_eq hy0
  refine ⟨a * b', b * a', polynomial_l1_norm_height.coeff_bound_mul_coefficient_bound_shift ha hb', polynomial_l1_norm_height.coeff_bound_mul_coefficient_bound_shift hb ha', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero corollary_Q ha0
  · rw [map_mul, map_mul, ← hab, ← hab']; field_simp

theorem height_pow_valuation_height_estimates {g : ℕ} {x : K} (hx : bounded_rational_expression g w x) (k : ℕ) : bounded_rational_expression (k * g) w (x ^ k) := by
  obtain ⟨a, b, ha, hb, corollary_Q, hab⟩ := hx
  refine ⟨a ^ k, b ^ k, polynomial_l1_norm_height.pow_ball_containment_algebraic_dependence ha k, polynomial_l1_norm_height.pow_ball_containment_algebraic_dependence hb k, ?_, ?_⟩
  · rw [map_pow]; exact pow_ne_zero _ corollary_Q
  · rw [map_pow, map_pow, ← hab]; ring

theorem approx_sum_bound {ι : Type} {g : ℕ} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, bounded_rational_expression g w (f i)) :
    bounded_rational_expression (S.card * (g + 1)) w (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using valuation_zero_ge_all (w := w) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine monotone_in_g_iteration_height_bounds (le_of_eq (by ring)) (valuation_add_min (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem eval_mv_eq_aeval_rename {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ)
    (hφ : w ∘ φ = Sum.elim c t) (Q : MvPolynomial (γ' ⊕ ι) ℤ) : bounded_height_framework.V.eval_at_derivation c t Q = aeval w (rename φ Q) := by
  rw [aeval_rename, hφ]
  simp [bounded_height_framework.V.eval_at_derivation, aeval_def, algebraMap_int_eq]

theorem eval_mv_height_bound {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {Q : MvPolynomial (γ' ⊕ ι) ℤ} (hQ : main_estimates_and_descent m Q) : bounded_rational_expression m w (bounded_height_framework.V.eval_at_derivation c t Q) := by
  rw [eval_mv_eq_aeval_rename c t φ hφ]
  exact aeval_preserves_approximation (polynomial_l1_norm_height.rename_preserves_bound_admissible_structure_main_existence hQ φ)

theorem height_composed_eval {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {ϑ : K} (h_threshold_pos : bounded_rational_expression m w ϑ) {P : Polynomial (MvPolynomial (γ' ⊕ ι) ℤ)} (hP : bounded_univariate_poly_of_mv m P) :
    bounded_rational_expression ((m + 1) ^ 3) w (bounded_height_framework.V.poly_eval_via_split_hom c t ϑ P) := by
  unfold bounded_height_framework.V.poly_eval_via_split_hom
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP.1)]
  refine monotone_in_g_iteration_height_bounds ?_ (approx_sum_bound (g := m + m * m) _ _ fun i hi => ?_)
  · rw [Finset.card_range]
    have : m + m * m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    calc (m + 1) * (m + m * m + 1) ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ = (m + 1) ^ 3 := by ring
  · have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact monotone_in_g_iteration_height_bounds (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi') _)
      (valuation_mul_add_valuation_height_estimates (eval_mv_height_bound c t φ hφ (hP.2 i)) (height_pow_valuation_height_estimates h_threshold_pos i))

theorem derivative_doubles_bound {ι : Type} {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)} (hP : bounded_univariate_poly_of_mv m P) :
    bounded_univariate_poly_of_mv (2 * m) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := hP.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hn : n + 1 ≤ m
  · have hC : ((n : MvPolynomial ι ℤ) + 1) = C ((n : ℤ) + 1) := by simp
    rw [hC, two_mul]
    refine polynomial_l1_norm_height.coeff_bound_mul_coefficient_bound_shift (hP.2 _) (polynomial_l1_norm_height.int_coeff_bounded ?_)
    have : n + 1 < 2 ^ m := lt_of_le_of_lt hn Nat.lt_two_pow_self
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), zero_mul]
    exact polynomial_l1_norm_height.coeff_bound_zero_coefficient_bound_shift _

theorem pderiv_coeff_sum_monomial {ι : Type} (k : ι) (P : Polynomial (MvPolynomial ι ℤ)) (j : ℕ) :
    (P.sum fun n b => Polynomial.monomial n (pderiv k b)).coeff j = pderiv k (P.coeff j) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem pderiv_degree_bound_valuation_height_estimates {ι : Type} (k : ι) {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (hP : bounded_univariate_poly_of_mv m P) : bounded_univariate_poly_of_mv (2 * m) (P.sum fun n b => Polynomial.monomial n (pderiv k b)) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [pderiv_coeff_sum_monomial, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), map_zero]
  · rw [pderiv_coeff_sum_monomial]
    exact polynomial_l1_norm_height.pderiv_height (hP.2 j) k

omit [Fintype σ] [DecidableEq σ] in
theorem height_main_estimate (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ ⊕ Fin s → K)
    (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t) {g₀ : ℕ} (hz : ∀ k, bounded_rational_expression 1 w (z k))
    (h_threshold_pos : bounded_rational_expression g₀ w ϑ) {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : bounded_univariate_poly_of_mv g₀ f)
    (hW : bounded_univariate_poly_of_mv g₀ 𝒮.W) (h_w_nonneg : bounded_height_framework.V.poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) :
    bounded_rational_expression (2 * ((card γ + s) * ((2 * g₀ + 1) ^ 3 + 2)) + 2 * (2 * g₀ + 1) ^ 3 + 1) w
      (𝒮.ratio_mod_p c t ϑ z f) := by
  set H := (2 * g₀ + 1) ^ 3 with hH
  have h_eval_split_def : bounded_rational_expression (2 * g₀) w ϑ := monotone_in_g_iteration_height_bounds (by omega) h_threshold_pos
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), bounded_univariate_poly_of_mv g₀ h →
      bounded_rational_expression ((card γ + s) * (H + 2)) w
        (∑ k, z k * bounded_height_framework.V.poly_eval_via_split_hom c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))) := by
    intro h hh
    have := approx_sum_bound (g := 1 + H) Finset.univ _ fun k _ =>
      valuation_mul_add_valuation_height_estimates (hz k) (height_composed_eval c t φ hφ h_eval_split_def (pderiv_degree_bound_valuation_height_estimates k hh))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    exact monotone_in_g_iteration_height_bounds (le_of_eq (by ring)) this
  have hE : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), bounded_univariate_poly_of_mv g₀ h →
      bounded_rational_expression H w (bounded_height_framework.V.poly_eval_via_split_hom c t ϑ (Polynomial.derivative h)) := fun h hh =>
    height_composed_eval c t φ hφ h_eval_split_def (derivative_doubles_bound hh)
  have key := height_sub_valuation_height_estimates (hd f hf) (approximation_division_by_nonzero (valuation_mul_add_valuation_height_estimates (hE f hf) (hd _ hW)) (hE _ hW) h_w_nonneg)
  exact monotone_in_g_iteration_height_bounds (le_of_eq (by ring)) key

omit [Fintype σ] [DecidableEq σ] in
theorem height_rational_estimate {τ : Type} (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ)
    (z : γ → ℚ) (l : σ ⊕ Fin r) (w : τ → ℚ) (g₀ : ℕ) (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t)
    (ζ : γ → τ) (hζ : w ∘ ζ = z) (i : τ) (hW : bounded_univariate_poly_of_mv g₀ 𝒮.W) (hB : bounded_univariate_poly_of_mv g₀ 𝒮.B)
    (hA : bounded_univariate_poly_of_mv g₀ (𝒮.A l)) (h_threshold_pos : bounded_rational_expression g₀ w ϑ) (hreg : 𝒮.place_good_condition c t ϑ) :
    bounded_rational_expression (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim z 0) l) := by
  have hz : ∀ k, bounded_rational_expression 1 w (Sum.elim z (0 : Fin s → ℚ) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using valuation_variable_ge_one (w := w) (ζ k)
    · exact valuation_zero_ge_all 1
  have hypothesis_name := hreg.2.2 l
  unfold structure_submodule_embedding_data.var_image at hypothesis_name
  have h_poly_coeff_nonneg : bounded_height_framework.V.poly_eval_via_split_hom c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at hypothesis_name; exact hypothesis_name rfl
  have hB0 : bounded_height_framework.V.poly_eval_via_split_hom c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at hypothesis_name; exact hypothesis_name rfl
  have subalgebra_le_e := monotone_in_g_iteration_height_bounds (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (height_composed_eval c t φ hφ h_threshold_pos hA)
  have hb_applied := monotone_in_g_iteration_height_bounds (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (height_composed_eval c t φ hφ h_threshold_pos hB)
  have hsA := height_main_estimate 𝒮 c t ϑ _ φ hφ hz h_threshold_pos hA hW hreg.2.1
  have hsB := height_main_estimate 𝒮 c t ϑ _ φ hφ hz h_threshold_pos hB hW hreg.2.1
  have key := valuation_mul_add_valuation_height_estimates (valuation_variable_ge_one (w := w) i)
    (height_sub_valuation_height_estimates (approximation_division_by_nonzero hsA subalgebra_le_e h_poly_coeff_nonneg) (approximation_division_by_nonzero hsB hb_applied hB0))
  refine monotone_in_g_iteration_height_bounds ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3.valuation_height_estimates
