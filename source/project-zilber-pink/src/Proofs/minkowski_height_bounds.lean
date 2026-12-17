import Proofs.minkowski_diophantine_approx

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
open NumberField Module MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski

variable {F : Type} [Field F] [NumberField F]

private theorem homogeneous_eval_scaling_group_action_height_bounds {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have total_coeff_degree : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra kernel_nonzero
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero kernel_nonzero)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem eval_nonzero_proportional_diophantine_approximation_minkowski_2 {R : Type} [CommRing R] [IsDomain R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a) (boolean_component_weight : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have discrete_gaussian_lattice : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [discrete_gaussian_lattice]
  rw [homogeneous_eval_scaling_group_action_height_bounds hG, homogeneous_eval_scaling_group_action_height_bounds hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) boolean_component_weight h1.symm

private theorem height_bound_by_sup_place {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    log_house x ≤ Real.log B := by
  unfold log_house
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem height_bound_by_house_diophantine_approximation_minkowski {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) : log_house x ≤ H := by
  unfold log_house
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem diophantine_approximation_height_bound_under_minkowski_hypotheses (hB : ideal_span_norm_properties) (hC : minkowski_hypotheses) (hSC : bounded_height_framework.height_bound_framework.infinite_place_poly_bounds)
    (hSA : bounded_height_framework.height_bound_framework.shear_polynomial_properties) (hSK : bounded_height_framework.height_bound_framework.substituted_coefficient_height_bound) (hV : bounded_height_framework.height_bound_framework.bivariate_house_mahler_bounds)
    (hR : bounded_height_framework.height_bound_framework.height_one_prime_valuations) (hTS : bounded_height_framework.height_bound_framework.evaluation_height_invariance)
    (mult_eval_graded_ideal : bounded_height_framework.height_bound_framework.evaluation_height_substitution_invariance) : auxiliary_height_bound_existence_diophantine_approximation_minkowski := by
  intro F _ _ q G H a b hG hH hcoeff hb boolean_component_weight hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, pos_log_bound, hnorm⟩ := hB F a b hb
  set h := diophantine_approximation_height_bounds.ht ((a : F) / b)
  set μ := approximation_constant F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have h_min_spec : G ≠ 0 := by rintro rfl; simp at boolean_component_weight
  have mu_pos : 0 < μ := by linarith
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_disc_identity : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have l_pos : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
  have log_b_nonneg : Real.log (3 * μ * Real.exp h) = minkowski_log_constant F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp height_bound_with_discriminant_height_and_lattice_definitions]
  have h_log_max_bound : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul mu_pos.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (pos_log_bound w).1
  obtain ⟨j, hj, h_eval_split_2, hwx⟩ := hSC F q G h_min_spec hG a₁ b₁ _ h_log_max_bound
  obtain ⟨-, h_sa_property, h_sa_result, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have complex_sign_to_zmod2 : eval ![a₁ + j * b₁, b₁] (shifted_polynomial_algebraic_number_theory_minkowski j G) = eval ![a₁, b₁] G := h_sa_property a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := eval_nonzero_proportional_diophantine_approximation_minkowski_2 hG hb₁ hab boolean_component_weight
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have h_deformation : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have h_j_lt_bound : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have finrank_pos_3 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have house_log_bound : ∀ i, log_house (G.coeff i) ≤ H := fun i => height_bound_by_house_diophantine_approximation_minkowski hH (hcoeff i)
  have h_j_bound_2 : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → log_house c ≤ h + minkowski_log_constant F :=
    fun c hc => (height_bound_by_sup_place hB1 hc).trans log_b_nonneg.le |>.trans (by linarith)
  have ha₁ : log_house a₁ ≤ h + minkowski_log_constant F := h_j_bound_2 a₁ fun w => (le_max_left _ _).trans (pos_log_bound w).2
  have h_log_house_bound_14 : log_house b₁ ≤ h + minkowski_log_constant F := h_j_bound_2 b₁ fun w => (le_max_right _ _).trans (pos_log_bound w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, h_log_house_bound_14, ?_, ?_, ?_, ?_⟩
  · show bounded_height_framework.height_bound_framework.eval_two_var_poly (bounded_height_framework.height_bound_framework.apply_equiv_x (j : 𝓞 F) G) 0 1 ≠ 0
    rw [h_sa_result]
    exact h_eval_split_2
  · rw [complex_sign_to_zmod2]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤ ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (pos_log_bound w).2
      have h_extra_bound_2 := (le_max_right _ _).trans (pos_log_bound w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (height_bound_by_sup_place (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), log_b_nonneg]
    linarith [Real.log_le_log (by positivity) h_j_lt_bound]
  · rw [h_deformation]; exact hnorm
  · rw [complex_sign_to_zmod2]
    refine (hV F q G H a₁ b₁ hG hH house_log_bound).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ h_log_house_bound_14]
  · have delta_bound_hypothesis := hR F q (bounded_height_framework.height_bound_framework.apply_equiv_x (j : 𝓞 F) G) _ _ hb₁
      (show bounded_height_framework.height_bound_framework.eval_two_var_poly _ _ _ ≠ 0 by rw [h_sa_property]; exact hv₁)
    rw [mult_eval_graded_ideal, hTS F q G a b a₁ b₁ hG hb hb₁ hab, h_deformation] at delta_bound_hypothesis
    rw [div_le_iff₀ finrank_pos_3]
    have : valuation_sum_over_height_one_spectrum q G a b = bounded_height_framework.height_bound_framework.height_sum_def q G a b := rfl
    rw [this]
    exact delta_bound_hypothesis.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH house_log_bound i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h_j_lt_bound (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
