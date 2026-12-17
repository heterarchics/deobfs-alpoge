import Mathlib
import Proofs.analytic_closure_props
set_option autoImplicit false

noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex

variable {ι : Type} [Fintype ι]

private lemma add_mul_single_index_vector_analyticity (s t : ℝ) : e_anticommutation (s + t) = e_anticommutation s * e_anticommutation t := by
  unfold e_anticommutation; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma theta_integer_periodicity (t : ℝ) (k : ℤ) : e_anticommutation (t + k) = e_anticommutation t := by
  rw [add_mul_single_index_vector_analyticity]
  have : e_anticommutation k = 1 := by
    unfold e_anticommutation
    rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring
  rw [this, mul_one]

private lemma theta_negation_inverse (t : ℝ) : e_anticommutation (-t) * e_anticommutation t = 1 := by
  rw [← add_mul_single_index_vector_analyticity, neg_add_cancel]; unfold e_anticommutation; simp

private lemma bilinear_form_add_left_first (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    sigma_ratio E (x + y) z = sigma_ratio E x z + sigma_ratio E y z := by
  simp [sigma_ratio, add_dotProduct]

private lemma bilinear_form_add_right_second (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    sigma_ratio E x (y + z) = sigma_ratio E x y + sigma_ratio E x z := by
  simp [sigma_ratio, mulVec_add, dotProduct_add]

private lemma bilinear_form_smul_left_bilinear_form_shift_operator (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    sigma_ratio E (c • x) y = c * sigma_ratio E x y := by
  simp [sigma_ratio, smul_dotProduct]

private lemma bilinear_form_smul_right_bilinear_form_shift_operator (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    sigma_ratio E x (c • y) = c * sigma_ratio E x y := by
  simp [sigma_ratio, mulVec_smul, dotProduct_smul]

private lemma bilinear_form_antisymmetric_bilinear_form_shift_operator_3 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : sigma_ratio E x y = -sigma_ratio E y x := by
  unfold sigma_ratio
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, ← transpose_map, hE,
    Matrix.map_neg _ (fun a => Int.cast_neg a), neg_mulVec, dotProduct_neg]

private lemma bilinear_form_integer_embedding (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    sigma_ratio E (evaluate_over_D a) (evaluate_over_D b) = ((a ⬝ᵥ (E *ᵥ b) : ℤ) : ℝ) := by
  simp [sigma_ratio, evaluate_over_D, dotProduct, mulVec]

private lemma theta_eigenvalue_shift_formula {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : periodicity_data_structure E (evaluate_over_D a) θ = s • θ) (q : ι → ℝ) :
    θ (q + evaluate_over_D a) = s * e_anticommutation (-sigma_ratio E (evaluate_over_D a) q / 2) * θ q := by
  have h := congrFun hs q
  simp only [periodicity_data_structure, Pi.smul_apply, smul_eq_mul] at h
  rw [neg_div]
  linear_combination e_anticommutation (-(sigma_ratio E (evaluate_over_D a) q / 2)) * h - θ (q + evaluate_over_D a) * theta_negation_inverse (sigma_ratio E (evaluate_over_D a) q / 2)

private lemma theta_double_shift_formula (hA : index_type_main) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : relation_data_fast_growing_bounds_algebraic E J θ) (μ : ι → ℤ) (p : ι → ℝ) :
    θ (p + (2 : ℝ) • evaluate_over_D μ) = e_anticommutation (-sigma_ratio E (evaluate_over_D μ) p) * θ p := by
  have hT : periodicity_data_structure E (evaluate_over_D μ) (periodicity_data_structure E (evaluate_over_D μ) θ) = θ := by
    rcases hθ.affine_transform μ with h | h <;> rw [h]
    · exact h
    · have : periodicity_data_structure E (evaluate_over_D μ) (-θ) = -periodicity_data_structure E (evaluate_over_D μ) θ := by funext x; simp [periodicity_data_structure]
      rw [this, h, neg_neg]
  have h1 := (hA ι E J).1 (evaluate_over_D μ) (evaluate_over_D μ) θ
  have h0 : sigma_ratio E (evaluate_over_D μ) (evaluate_over_D μ) = 0 := by
    have := bilinear_form_antisymmetric_bilinear_form_shift_operator_3 hθ.map_aeval_2.perm_congr_left_right (evaluate_over_D μ) (evaluate_over_D μ); linarith
  rw [hT, h0, zero_div, show e_anticommutation 0 = 1 by unfold e_anticommutation; simp, one_smul] at h1
  have h3 := congrFun h1 p
  simp only [periodicity_data_structure] at h3
  rw [bilinear_form_add_left_first, show (sigma_ratio E (evaluate_over_D μ) p + sigma_ratio E (evaluate_over_D μ) p) / 2 = sigma_ratio E (evaluate_over_D μ) p by ring] at h3
  rw [two_smul, h3, ← mul_assoc, theta_negation_inverse, one_mul]

omit [Fintype ι] in
private lemma zmod_lift_val_is_mod (N : ℕ) (hN : 0 < N) (a : ι → ℤ) :
    ∃ c : ι → ℤ, ∀ i, (((subgroup_map N a i).val : ℕ) : ℤ) = a i + 2 * (N : ℤ) ^ 2 * c i := by
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  refine ⟨fun i => -(a i / (2 * (N : ℤ) ^ 2)), fun i => ?_⟩
  simp only [subgroup_map]
  rw [ZMod.val_intCast]
  push_cast
  linear_combination Int.emod_add_mul_ediv (a i) (2 * (N : ℤ) ^ 2)

private lemma operator_invariant_under_modular_shift (hA : index_type_main) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : relation_data_fast_growing_bounds_algebraic E J θ) (N : ℕ) (hN : 0 < N) (a b mv_poly_add_coeff tuple_x : ι → ℤ) :
    periodicity_data_structure E (adjugate_matrix_from_b N (a + (2 * (N : ℤ) ^ 2) • mv_poly_add_coeff)) θ (adjugate_matrix_from_b N (b + (2 * (N : ℤ) ^ 2) • tuple_x)) =
      periodicity_data_structure E (adjugate_matrix_from_b N a) θ (adjugate_matrix_from_b N b) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hx : ∀ u c : ι → ℤ,
      adjugate_matrix_from_b N (u + (2 * (N : ℤ) ^ 2) • c) = (N : ℝ)⁻¹ • evaluate_over_D u + (2 * N : ℝ) • evaluate_over_D c := by
    intro u c; funext i; simp [adjugate_matrix_from_b, evaluate_over_D]; field_simp
  have hf : ∀ u : ι → ℤ, adjugate_matrix_from_b N u = (N : ℝ)⁻¹ • evaluate_over_D u := by
    intro u; funext i; simp [adjugate_matrix_from_b, evaluate_over_D, div_eq_inv_mul]
  set μ : ι → ℤ := fun i => N * (mv_poly_add_coeff i + tuple_x i)
  have hμ : evaluate_over_D μ = (N : ℝ) • (evaluate_over_D mv_poly_add_coeff + evaluate_over_D tuple_x) := by funext i; simp [μ, evaluate_over_D]
  have pair_fst_arg : (N : ℝ)⁻¹ • evaluate_over_D b + (2 * N : ℝ) • evaluate_over_D tuple_x + ((N : ℝ)⁻¹ • evaluate_over_D a + (2 * N : ℝ) • evaluate_over_D mv_poly_add_coeff)
      = ((N : ℝ)⁻¹ • evaluate_over_D b + (N : ℝ)⁻¹ • evaluate_over_D a) + (2 : ℝ) • evaluate_over_D μ := by
    rw [hμ]; funext i; simp; ring
  rw [hx, hx, hf, hf]
  simp only [periodicity_data_structure]
  rw [pair_fst_arg, theta_double_shift_formula hA hθ, ← mul_assoc]
  congr 1
  conv_rhs => rw [← theta_integer_periodicity _ (a ⬝ᵥ (E *ᵥ tuple_x) + 2 * (N : ℤ) ^ 2 * (mv_poly_add_coeff ⬝ᵥ (E *ᵥ tuple_x))
    - mv_poly_add_coeff ⬝ᵥ (E *ᵥ a) - tuple_x ⬝ᵥ (E *ᵥ b) - tuple_x ⬝ᵥ (E *ᵥ a))]
  rw [← add_mul_single_index_vector_analyticity, hμ]
  congr 1
  simp only [bilinear_form_add_left_first, bilinear_form_add_right_second, bilinear_form_smul_left_bilinear_form_shift_operator, bilinear_form_smul_right_bilinear_form_shift_operator, bilinear_form_integer_embedding]
  push_cast
  field_simp
  ring

private lemma theta_general_shift_formula {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : periodicity_data_structure E (evaluate_over_D a) θ = s • θ) (p y : ι → ℝ) (k : ℤ) (hk : sigma_ratio E y (evaluate_over_D a) = k) :
    periodicity_data_structure E y θ (p + evaluate_over_D a) = s * e_anticommutation (-sigma_ratio E (evaluate_over_D a) p / 2) * periodicity_data_structure E y θ p := by
  simp only [periodicity_data_structure]
  rw [add_right_comm, theta_eigenvalue_shift_formula hs]
  have key : e_anticommutation (sigma_ratio E y (p + evaluate_over_D a) / 2) * e_anticommutation (-sigma_ratio E (evaluate_over_D a) (p + y) / 2)
      = e_anticommutation (-sigma_ratio E (evaluate_over_D a) p / 2) * e_anticommutation (sigma_ratio E y p / 2) := by
    conv_rhs => rw [← add_mul_single_index_vector_analyticity, ← theta_integer_periodicity _ k]
    rw [← add_mul_single_index_vector_analyticity]; congr 1
    rw [bilinear_form_add_right_second, bilinear_form_add_right_second, bilinear_form_antisymmetric_bilinear_form_shift_operator_3 hE (evaluate_over_D a) y, hk]; ring
  linear_combination (s * θ (p + y)) * key

theorem connected_component_from_hypothesis_group_action_analytic_solution : index_type_main → connected_component_subgroup := by
  intro hA ι _ _ E J θ hθ
  refine ⟨fun N hN a b => ?_, fun L p a ha => ?_, fun L N' y hN' hL hy => ?_⟩
  · obtain ⟨mv_poly_add_coeff, hca⟩ := zmod_lift_val_is_mod N hN a
    obtain ⟨tuple_x, hcb⟩ := zmod_lift_val_is_mod N hN b
    have a_prime_decomposition : (fun i => (((subgroup_map N a i).val : ℕ) : ℤ)) = a + (2 * (N : ℤ) ^ 2) • mv_poly_add_coeff := by
      funext i; simp [hca i]
    have b_prime_decomposition : (fun i => (((subgroup_map N b i).val : ℕ) : ℤ)) = b + (2 * (N : ℤ) ^ 2) • tuple_x := by
      funext i; simp [hcb i]
    simp only [local_height]
    rw [a_prime_decomposition, b_prime_decomposition]
    exact operator_invariant_under_modular_shift hA hθ N hN a b mv_poly_add_coeff tuple_x
  · rcases hθ.affine_transform a with h | h
    · refine ⟨1 * e_anticommutation (-sigma_ratio E (evaluate_over_D a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact theta_general_shift_formula hθ.map_aeval_2.perm_congr_left_right (by rw [h, one_smul]) p y k hk
    · refine ⟨-1 * e_anticommutation (-sigma_ratio E (evaluate_over_D a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact theta_general_shift_formula hθ.map_aeval_2.perm_congr_left_right (by rw [h, neg_one_smul]) p y k hk
  · have h_idempotent : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hθ.map_aeval_2.teichm_ller_lift
    have hR : E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ) = 1 := by
      have h := congrArg (Int.castRingHom ℝ).mapMatrix h_idempotent
      rwa [map_mul, map_one] at h
    have hz : ∀ j, ∃ z : ℤ, sigma_ratio E y (evaluate_over_D (N' • Pi.single j 1)) = z := fun j => hy _ (hL _)
    choose z hz using hz
    have ratio_le_sum_cross : (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ)) = evaluate_over_D z := by
      funext j
      have hs : evaluate_over_D (N' • Pi.single j 1 : ι → ℤ) = (N' : ℝ) • Pi.single j 1 := by
        funext i; simp [evaluate_over_D, Pi.single_apply]
      rw [Pi.smul_apply, smul_eq_mul]
      simp only [evaluate_over_D] at hz ⊢
      rw [← hz j]
      change _ = sigma_ratio E y (evaluate_over_D (N' • Pi.single j 1 : ι → ℤ))
      rw [hs, bilinear_form_smul_right_bilinear_form_shift_operator]
      unfold sigma_ratio
      rw [dotProduct_mulVec, dotProduct_single, mul_one]
    refine ⟨vecMul z E⁻¹, ?_⟩
    have hy' : (N' : ℝ) • y = evaluate_over_D (vecMul z E⁻¹) := by
      calc (N' : ℝ) • y
          = (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [hR, vecMul_one]
        _ = vecMul ((N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ))) ((E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [← vecMul_vecMul, smul_vecMul]
        _ = evaluate_over_D (vecMul z E⁻¹) := by
            rw [ratio_le_sum_cross]; funext k; simp [evaluate_over_D, vecMul, dotProduct]
    have big_ineq_result : (N' : ℝ) ≠ 0 := by positivity
    funext i
    have := congrFun hy' i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [adjugate_matrix_from_b]
    rw [← show (evaluate_over_D (vecMul z E⁻¹)) i = ((vecMul z E⁻¹ i : ℤ) : ℝ) from rfl, ← this]
    field_simp

end bilinear_form_shift_operator
