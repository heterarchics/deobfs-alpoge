import Proofs.ideal_sheaf_implication_chain
import Proofs.poly_evaluation_maps

noncomputable section

open MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation.tensor_product_denominator_clearing

open bounded_height_framework.main_multivariable_approximation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem denominator_clearing_finite_family (A : Subalgebra k K) (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x * b = a)
    {E : Type} [Finite E] (x : E → K) : ∃ h ∈ A, h ≠ 0 ∧ ∀ e, h * x e ∈ A := by
  classical
  have := Fintype.ofFinite E
  choose a ha b hb corollary_Q hab using hA
  refine ⟨∏ e, b (x e), Subalgebra.prod_mem _ fun e _ => hb _,
    Finset.prod_ne_zero_iff.2 fun e _ => corollary_Q _,
    fun e => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), mul_comm (b (x e)), mul_assoc,
    mul_comm _ (x e), hab]
  exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun e _ => hb _) (ha _)

def mv_poly_eval_into_subalgebra (R : Subalgebra k K) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R) :
    Polynomial (MvPolynomial (Fin n) k) →+* R :=
  Polynomial.eval₂RingHom (aeval fun i => (⟨ξ i, hξ i⟩ : R) :
    MvPolynomial (Fin n) k →ₐ[k] R).toRingHom ⟨t, ht⟩

theorem mv_poly_eval_into_subalgebra_coeq (R : Subalgebra k K) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : (mv_poly_eval_into_subalgebra R hξ ht S : K) = eval_poly_at_point_lift_preservation_main_theorems ξ t S := by
  have : R.val.toRingHom.comp (mv_poly_eval_into_subalgebra R hξ ht) = mv_eval_at_point ξ t := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [mv_poly_eval_into_subalgebra, mv_eval_at_point, RingHom.comp_apply,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact MvPolynomial.comp_aeval_apply (fun i => (⟨ξ i, hξ i⟩ : R)) R.val a
    · simp [mv_poly_eval_into_subalgebra, mv_eval_at_point]
  rw [← eval_poly_over_mv_poly_eq_alt, ← this]
  rfl

theorem aeval_nonvanishing [Algebra k ℂ] {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : implicit_function_data_main_multivariable_approximation n}
    (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) {h : MvPolynomial (Fin n) k} (hh : h ≠ 0) : aeval ξ h ≠ 0 := by
  obtain ⟨-, ⟨P, hP, -, hdvd⟩, -⟩ := morphism_evaluation_at_points
  intro h0
  have log_height_division_bound : P ∣ Polynomial.C h := (hdvd _).1 (by rw [eval_poly_over_mv_poly_on_C, h0])
  have total_coeff_degree : 0 < P.natDegree := by
    have := Z.degree_pos
    rw [hP, map_polynomial_to_complex] at this
    exact this.trans_le (Polynomial.natDegree_map_le)
  have := Polynomial.natDegree_le_of_dvd log_height_division_bound (Polynomial.C_ne_zero.2 hh)
  rw [Polynomial.natDegree_C] at this
  omega

theorem bounded_point_existence [Algebra k ℂ] {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : implicit_function_data_main_multivariable_approximation n}
    (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) (R : Subalgebra k K) (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (hΔ : (aeval ξ Δ)⁻¹ ∈ R)
    (w : R →ₐ[k] ℂ) : ∃ p ∈ Z.cone_set, ∀ S, point_map_additive p S = w (mv_poly_eval_into_subalgebra R hξ ht S) := by
  set p : complex_vector_main_multivariable_approximation n × ℂ := (fun i => w ⟨ξ i, hξ i⟩, w ⟨t, ht⟩)
  have hpS : ∀ S, point_map_additive p S = w (mv_poly_eval_into_subalgebra R hξ ht S) := by
    intro S
    have : (point_map_additive p : Polynomial (MvPolynomial (Fin n) k) →+* ℂ) =
        w.toRingHom.comp (mv_poly_eval_into_subalgebra R hξ ht) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [point_map_additive, mv_poly_eval_into_subalgebra, p, RingHom.comp_apply,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        exact (MvPolynomial.comp_aeval_apply (fun i => (⟨ξ i, hξ i⟩ : R)) w a).symm
      · simp [point_map_additive, mv_poly_eval_into_subalgebra, p]
    rw [this]
    rfl
  have h_ne_zero_right : aeval ξ Δ ≠ 0 := aeval_nonvanishing morphism_evaluation_at_points (fun h0 => Z.period_pair_discriminant_nonzero (by rw [morphism_evaluation_at_points.1, h0, map_zero]))
  refine ⟨p, ⟨?_, ?_⟩, hpS⟩
  · obtain ⟨-, ⟨P, hP, -, hdvd⟩, -⟩ := morphism_evaluation_at_points
    rw [hP, ← complex_eval_eq_map_then_eval, hpS]
    have : mv_poly_eval_into_subalgebra R hξ ht P = 0 := Subtype.ext (by rw [mv_poly_eval_into_subalgebra_coeq]; exact (hdvd P).2 dvd_rfl)
    rw [this, map_zero]
  · rw [← morphism_evaluation_at_points.complex_eval_of_constant_delta, hpS]
    intro h0
    have h1 : mv_poly_eval_into_subalgebra R hξ ht (Polynomial.C Δ) * ⟨(aeval ξ Δ)⁻¹, hΔ⟩ = 1 :=
      Subtype.ext (by simp [mv_poly_eval_into_subalgebra_coeq, eval_poly_over_mv_poly_on_C, mul_inv_cancel₀ h_ne_zero_right])
    have := congrArg w h1
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this

theorem denominator_clearing_from_inverses [Algebra k ℂ] {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : implicit_function_data_main_multivariable_approximation n}
    (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) (A : Subalgebra k K) (hξ : ∀ i, ξ i ∈ A ∨ (ξ i)⁻¹ ∈ A)
    (ht : t ∈ A ∨ t⁻¹ ∈ A) :
    ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x * b = a := by
  set E := IntermediateField.adjoin k (A : Set K)
  have hmem : ∀ y : K, y ∈ A ∨ y⁻¹ ∈ A → y ∈ E := by
    rintro y (hy | hy)
    · exact IntermediateField.subset_adjoin _ _ hy
    · simpa using E.inv_mem (IntermediateField.subset_adjoin _ _ hy)
  have h_in_subalgebra : ∀ i, ξ i ∈ E.toSubalgebra := fun i => hmem _ (hξ i)
  have all_t_in_e : t ∈ E.toSubalgebra := hmem _ ht
  intro x
  have hxE : x ∈ E := by
    obtain ⟨S, h, hh, hx⟩ := morphism_evaluation_at_points.2.2 x
    have h0 := aeval_nonvanishing morphism_evaluation_at_points hh
    have hx' : x = eval_poly_at_point_lift_preservation_main_theorems ξ t S / aeval ξ h := by rw [← hx, mul_div_cancel_right₀ _ h0]
    rw [hx']
    refine E.div_mem ?_ ?_
    · have := (mv_poly_eval_into_subalgebra E.toSubalgebra h_in_subalgebra all_t_in_e S).2
      rwa [mv_poly_eval_into_subalgebra_coeq] at this
    · have := (mv_poly_eval_into_subalgebra E.toSubalgebra h_in_subalgebra all_t_in_e (Polynomial.C h)).2
      rwa [mv_poly_eval_into_subalgebra_coeq, eval_poly_over_mv_poly_on_C] at this
  rw [IntermediateField.mem_adjoin_iff_div] at hxE
  obtain ⟨r, hr, s, hs, rfl⟩ := hxE
  rw [Algebra.adjoin_eq] at hr hs
  by_cases hs0 : s = 0
  · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [hs0]⟩
  · exact ⟨r, hr, s, hs, hs0, div_mul_cancel₀ r hs0⟩

theorem free_module_additive_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (c y : ι → ℂ) (B : ℝ)
    (hy : ∑ a, c a * y a ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ (x : ι → ℂ) (x' : κ → ℂ), (∀ a, ‖x a - y a‖ < ε) → (∀ j, ‖x' j‖ < ε) →
      B * squared_norm_sum_main_multivariable_approximation x' < ‖∑ a, c a * x a‖ ^ 2 := by
  set D := ‖∑ a, c a * y a‖ with hD
  have hD0 : 0 < D := norm_pos_iff.2 hy
  set C := ∑ a, ‖c a‖ with hC
  have valuation_compat_4 : 0 ≤ C := Finset.sum_nonneg fun a _ => norm_nonneg _
  set M := |B| * (Fintype.card κ : ℝ) with hM
  have omega1_relation : 0 ≤ M := by positivity
  set ε := min 1 (min (D / (2 * (C + 1))) (D ^ 2 / (8 * (M + 1)))) with hε
  have hε0 : 0 < ε := by positivity
  have epsilon_minus_one_mem : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ D / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have h_eps_cubed_le_eps : ε ≤ D ^ 2 / (8 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε0, fun x x' hx hx' => ?_⟩
  have h1 : ‖∑ a, c a * x a - ∑ a, c a * y a‖ ≤ C * ε := by
    rw [← Finset.sum_sub_distrib, hC, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hx a).le (norm_nonneg _)
  have hCe : C * ε ≤ D / 2 := by
    have : (C + 1) * ε ≤ D / 2 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * (C + 1))] at hε2
      nlinarith
    nlinarith
  have h2 : D / 2 ≤ ‖∑ a, c a * x a‖ := by
    have := norm_sub_norm_le (∑ a, c a * y a) (∑ a, c a * x a)
    rw [norm_sub_rev] at this
    linarith
  have h3 : squared_norm_sum_main_multivariable_approximation x' ≤ Fintype.card κ * ε ^ 2 := by
    unfold squared_norm_sum_main_multivariable_approximation
    calc ∑ j, ‖x' j‖ ^ 2 ≤ ∑ _j : κ, ε ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hx' j).le 2
      _ = Fintype.card κ * ε ^ 2 := by simp
  have quadratic_form_real_part_nonnegativity : 0 ≤ squared_norm_sum_main_multivariable_approximation x' := Finset.sum_nonneg fun j _ => by positivity
  have h4 : B * squared_norm_sum_main_multivariable_approximation x' ≤ M * ε ^ 2 := by
    calc B * squared_norm_sum_main_multivariable_approximation x' ≤ |B| * squared_norm_sum_main_multivariable_approximation x' := mul_le_mul_of_nonneg_right (le_abs_self B) quadratic_form_real_part_nonnegativity
      _ ≤ |B| * (Fintype.card κ * ε ^ 2) := mul_le_mul_of_nonneg_left h3 (abs_nonneg B)
      _ = M * ε ^ 2 := by ring
  have h5 : M * ε ^ 2 ≤ D ^ 2 / 8 := by
    have : (M + 1) * ε ≤ D ^ 2 / 8 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 8 * (M + 1))] at h_eps_cubed_le_eps
      nlinarith
    have : ε ^ 2 ≤ ε := by nlinarith
    nlinarith
  have reduction_coordinate_height_dichotomy : (D / 2) ^ 2 ≤ ‖∑ a, c a * x a‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  nlinarith

end bounded_height_framework.main_multivariable_approximation.tensor_product_denominator_clearing
