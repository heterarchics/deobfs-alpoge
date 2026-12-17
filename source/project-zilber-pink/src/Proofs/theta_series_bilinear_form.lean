import Mathlib
import Proofs.analytic_closure_props
set_option autoImplicit false

noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex

variable {ι : Type} [Fintype ι]

private lemma add_mul_single_index_vector_analyticity (s t : ℝ) : exp_decay_factor (s + t) = exp_decay_factor s * exp_decay_factor t := by
  unfold exp_decay_factor; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma theta_integer_periodicity (t : ℝ) (k : ℤ) : exp_decay_factor (t + k) = exp_decay_factor t := by
  rw [add_mul_single_index_vector_analyticity]
  have : exp_decay_factor k = 1 := by
    unfold exp_decay_factor
    rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring
  rw [this, mul_one]

private lemma theta_negation_inverse (t : ℝ) : exp_decay_factor (-t) * exp_decay_factor t = 1 := by
  rw [← add_mul_single_index_vector_analyticity, neg_add_cancel]; unfold exp_decay_factor; simp

private lemma bilinear_form_add_left_first (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    alternating_bilinear_form_siegel_parabolic_covering E (x + y) z = alternating_bilinear_form_siegel_parabolic_covering E x z + alternating_bilinear_form_siegel_parabolic_covering E y z := by
  simp [alternating_bilinear_form_siegel_parabolic_covering, add_dotProduct]

private lemma bilinear_form_add_right_second (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    alternating_bilinear_form_siegel_parabolic_covering E x (y + z) = alternating_bilinear_form_siegel_parabolic_covering E x y + alternating_bilinear_form_siegel_parabolic_covering E x z := by
  simp [alternating_bilinear_form_siegel_parabolic_covering, mulVec_add, dotProduct_add]

private lemma bilinear_form_smul_left_bilinear_form_shift_operator (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    alternating_bilinear_form_siegel_parabolic_covering E (c • x) y = c * alternating_bilinear_form_siegel_parabolic_covering E x y := by
  simp [alternating_bilinear_form_siegel_parabolic_covering, smul_dotProduct]

private lemma bilinear_form_smul_right_bilinear_form_shift_operator (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    alternating_bilinear_form_siegel_parabolic_covering E x (c • y) = c * alternating_bilinear_form_siegel_parabolic_covering E x y := by
  simp [alternating_bilinear_form_siegel_parabolic_covering, mulVec_smul, dotProduct_smul]

private lemma antisymmetry_of_J_dot_product {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : alternating_bilinear_form_siegel_parabolic_covering E x y = -alternating_bilinear_form_siegel_parabolic_covering E y x := by
  unfold alternating_bilinear_form_siegel_parabolic_covering
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, ← transpose_map, hE,
    Matrix.map_neg _ (fun a => Int.cast_neg a), neg_mulVec, dotProduct_neg]

private lemma bilinear_form_integer_embedding (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D a) (evaluate_over_D b) = ((a ⬝ᵥ (E *ᵥ b) : ℤ) : ℝ) := by
  simp [alternating_bilinear_form_siegel_parabolic_covering, evaluate_over_D, dotProduct, mulVec]

private lemma theta_eigenvalue_shift_formula {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : structure_morphism_data E (evaluate_over_D a) θ = s • θ) (q : ι → ℝ) :
    θ (q + evaluate_over_D a) = s * exp_decay_factor (-alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D a) q / 2) * θ q := by
  have h := congrFun hs q
  simp only [structure_morphism_data, Pi.smul_apply, smul_eq_mul] at h
  rw [neg_div]
  linear_combination exp_decay_factor (-(alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D a) q / 2)) * h - θ (q + evaluate_over_D a) * theta_negation_inverse (alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D a) q / 2)

private lemma theta_double_shift_formula (hA : tree_edge) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : section_retraction_structure E J θ) (μ : ι → ℤ) (p : ι → ℝ) :
    θ (p + (2 : ℝ) • evaluate_over_D μ) = exp_decay_factor (-alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D μ) p) * θ p := by
  have hT : structure_morphism_data E (evaluate_over_D μ) (structure_morphism_data E (evaluate_over_D μ) θ) = θ := by
    rcases hθ.affine_transform μ with h | h <;> rw [h]
    · exact h
    · have : structure_morphism_data E (evaluate_over_D μ) (-θ) = -structure_morphism_data E (evaluate_over_D μ) θ := by funext x; simp [structure_morphism_data]
      rw [this, h, neg_neg]
  have h1 := (hA ι E J).1 (evaluate_over_D μ) (evaluate_over_D μ) θ
  have h0 : alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D μ) (evaluate_over_D μ) = 0 := by
    have := antisymmetry_of_J_dot_product hθ.to_mvpolynomial.ad_L_anticommutes_with (evaluate_over_D μ) (evaluate_over_D μ); linarith
  rw [hT, h0, zero_div, show exp_decay_factor 0 = 1 by unfold exp_decay_factor; simp, one_smul] at h1
  have h3 := congrFun h1 p
  simp only [structure_morphism_data] at h3
  rw [bilinear_form_add_left_first, show (alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D μ) p + alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D μ) p) / 2 = alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D μ) p by ring] at h3
  rw [two_smul, h3, ← mul_assoc, theta_negation_inverse, one_mul]

omit [Fintype ι] in
private lemma red_preserves_value (N : ℕ) (hN : 0 < N) (a : ι → ℤ) :
    ∃ c : ι → ℤ, ∀ i, (((truncated_composition_in_kernel N a i).val : ℕ) : ℤ) = a i + 2 * (N : ℤ) ^ 2 * c i := by
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  refine ⟨fun i => -(a i / (2 * (N : ℤ) ^ 2)), fun i => ?_⟩
  simp only [truncated_composition_in_kernel]
  rw [ZMod.val_intCast]
  push_cast
  linear_combination Int.emod_add_mul_ediv (a i) (2 * (N : ℤ) ^ 2)

private lemma operator_invariant_under_modular_shift (hA : tree_edge) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : section_retraction_structure E J θ) (N : ℕ) (hN : 0 < N) (a b action_preserves_C tuple_x : ι → ℤ) :
    structure_morphism_data E (apply_group_element_at_index N (a + (2 * (N : ℤ) ^ 2) • action_preserves_C)) θ (apply_group_element_at_index N (b + (2 * (N : ℤ) ^ 2) • tuple_x)) =
      structure_morphism_data E (apply_group_element_at_index N a) θ (apply_group_element_at_index N b) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hx : ∀ u c : ι → ℤ,
      apply_group_element_at_index N (u + (2 * (N : ℤ) ^ 2) • c) = (N : ℝ)⁻¹ • evaluate_over_D u + (2 * N : ℝ) • evaluate_over_D c := by
    intro u c; funext i; simp [apply_group_element_at_index, evaluate_over_D]; field_simp
  have hf : ∀ u : ι → ℤ, apply_group_element_at_index N u = (N : ℝ)⁻¹ • evaluate_over_D u := by
    intro u; funext i; simp [apply_group_element_at_index, evaluate_over_D, div_eq_inv_mul]
  set μ : ι → ℤ := fun i => N * (action_preserves_C i + tuple_x i)
  have hμ : evaluate_over_D μ = (N : ℝ) • (evaluate_over_D action_preserves_C + evaluate_over_D tuple_x) := by funext i; simp [μ, evaluate_over_D]
  have pair_fst_arg : (N : ℝ)⁻¹ • evaluate_over_D b + (2 * N : ℝ) • evaluate_over_D tuple_x + ((N : ℝ)⁻¹ • evaluate_over_D a + (2 * N : ℝ) • evaluate_over_D action_preserves_C)
      = ((N : ℝ)⁻¹ • evaluate_over_D b + (N : ℝ)⁻¹ • evaluate_over_D a) + (2 : ℝ) • evaluate_over_D μ := by
    rw [hμ]; funext i; simp; ring
  rw [hx, hx, hf, hf]
  simp only [structure_morphism_data]
  rw [pair_fst_arg, theta_double_shift_formula hA hθ, ← mul_assoc]
  congr 1
  conv_rhs => rw [← theta_integer_periodicity _ (a ⬝ᵥ (E *ᵥ tuple_x) + 2 * (N : ℤ) ^ 2 * (action_preserves_C ⬝ᵥ (E *ᵥ tuple_x))
    - action_preserves_C ⬝ᵥ (E *ᵥ a) - tuple_x ⬝ᵥ (E *ᵥ b) - tuple_x ⬝ᵥ (E *ᵥ a))]
  rw [← add_mul_single_index_vector_analyticity, hμ]
  congr 1
  simp only [bilinear_form_add_left_first, bilinear_form_add_right_second, bilinear_form_smul_left_bilinear_form_shift_operator, bilinear_form_smul_right_bilinear_form_shift_operator, bilinear_form_integer_embedding]
  push_cast
  field_simp
  ring

private lemma theta_general_shift_formula {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : structure_morphism_data E (evaluate_over_D a) θ = s • θ) (p y : ι → ℝ) (k : ℤ) (hk : alternating_bilinear_form_siegel_parabolic_covering E y (evaluate_over_D a) = k) :
    structure_morphism_data E y θ (p + evaluate_over_D a) = s * exp_decay_factor (-alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D a) p / 2) * structure_morphism_data E y θ p := by
  simp only [structure_morphism_data]
  rw [add_right_comm, theta_eigenvalue_shift_formula hs]
  have key : exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E y (p + evaluate_over_D a) / 2) * exp_decay_factor (-alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D a) (p + y) / 2)
      = exp_decay_factor (-alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D a) p / 2) * exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E y p / 2) := by
    conv_rhs => rw [← add_mul_single_index_vector_analyticity, ← theta_integer_periodicity _ k]
    rw [← add_mul_single_index_vector_analyticity]; congr 1
    rw [bilinear_form_add_right_second, bilinear_form_add_right_second, antisymmetry_of_J_dot_product hE (evaluate_over_D a) y, hk]; ring
  linear_combination (s * θ (p + y)) * key

theorem connected_component_from_hypothesis_group_action_analytic_solution : tree_edge → connected_component_subgroup := by
  intro hA ι _ _ E J θ hθ
  refine ⟨fun N hN a b => ?_, fun L p a ha => ?_, fun L N' y hN' hL hy => ?_⟩
  · obtain ⟨action_preserves_C, hca⟩ := red_preserves_value N hN a
    obtain ⟨tuple_x, hcb⟩ := red_preserves_value N hN b
    have idempotent_commutes_with_a : (fun i => (((truncated_composition_in_kernel N a i).val : ℕ) : ℤ)) = a + (2 * (N : ℤ) ^ 2) • action_preserves_C := by
      funext i; simp [hca i]
    have prime_bound : (fun i => (((truncated_composition_in_kernel N b i).val : ℕ) : ℤ)) = b + (2 * (N : ℤ) ^ 2) • tuple_x := by
      funext i; simp [hcb i]
    simp only [epsilon_lift]
    rw [idempotent_commutes_with_a, prime_bound]
    exact operator_invariant_under_modular_shift hA hθ N hN a b action_preserves_C tuple_x
  · rcases hθ.affine_transform a with h | h
    · refine ⟨1 * exp_decay_factor (-alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact theta_general_shift_formula hθ.to_mvpolynomial.ad_L_anticommutes_with (by rw [h, one_smul]) p y k hk
    · refine ⟨-1 * exp_decay_factor (-alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact theta_general_shift_formula hθ.to_mvpolynomial.ad_L_anticommutes_with (by rw [h, neg_one_smul]) p y k hk
  · have h_idempotent : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hθ.to_mvpolynomial.teichm_ller_lift
    have hR : E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ) = 1 := by
      have h := congrArg (Int.castRingHom ℝ).mapMatrix h_idempotent
      rwa [map_mul, map_one] at h
    have hz : ∀ j, ∃ z : ℤ, alternating_bilinear_form_siegel_parabolic_covering E y (evaluate_over_D (N' • Pi.single j 1)) = z := fun j => hy _ (hL _)
    choose z hz using hz
    have boolean_component_weight : (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ)) = evaluate_over_D z := by
      funext j
      have hs : evaluate_over_D (N' • Pi.single j 1 : ι → ℤ) = (N' : ℝ) • Pi.single j 1 := by
        funext i; simp [evaluate_over_D, Pi.single_apply]
      rw [Pi.smul_apply, smul_eq_mul]
      simp only [evaluate_over_D] at hz ⊢
      rw [← hz j]
      change _ = alternating_bilinear_form_siegel_parabolic_covering E y (evaluate_over_D (N' • Pi.single j 1 : ι → ℤ))
      rw [hs, bilinear_form_smul_right_bilinear_form_shift_operator]
      unfold alternating_bilinear_form_siegel_parabolic_covering
      rw [dotProduct_mulVec, dotProduct_single, mul_one]
    refine ⟨vecMul z E⁻¹, ?_⟩
    have hy' : (N' : ℝ) • y = evaluate_over_D (vecMul z E⁻¹) := by
      calc (N' : ℝ) • y
          = (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [hR, vecMul_one]
        _ = vecMul ((N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ))) ((E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [← vecMul_vecMul, smul_vecMul]
        _ = evaluate_over_D (vecMul z E⁻¹) := by
            rw [boolean_component_weight]; funext k; simp [evaluate_over_D, vecMul, dotProduct]
    have big_ineq_result : (N' : ℝ) ≠ 0 := by positivity
    funext i
    have := congrFun hy' i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [apply_group_element_at_index]
    rw [← show (evaluate_over_D (vecMul z E⁻¹)) i = ((vecMul z E⁻¹ i : ℤ) : ℝ) from rfl, ← this]
    field_simp

end bilinear_form_shift_operator
