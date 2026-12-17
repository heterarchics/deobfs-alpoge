import Proofs.analytic_equiv_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
variable {g : ℕ}

theorem posdef_matrix_inequality {n : Type} [Fintype n] [DecidableEq n] (covering_property_fast_growing_bounds_algebraic eigenvalue_condition_pullback : Matrix n n ℝ) (h0 : covering_property_fast_growing_bounds_algebraic.PosDef) (h1 : eigenvalue_condition_pullback.PosDef)
    (κ : ℝ) (hκ : 0 < κ) (h : ∀ y, y ⬝ᵥ covering_property_fast_growing_bounds_algebraic *ᵥ y ≤ κ * (y ⬝ᵥ eigenvalue_condition_pullback *ᵥ y)) (p : n → ℝ) :
    p ⬝ᵥ eigenvalue_condition_pullback⁻¹ *ᵥ p ≤ κ * (p ⬝ᵥ covering_property_fast_growing_bounds_algebraic⁻¹ *ᵥ p) := by
  have e1 : eigenvalue_condition_pullback *ᵥ (eigenvalue_condition_pullback⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h1.det_pos.ne'.isUnit, one_mulVec]
  have e0 : covering_property_fast_growing_bounds_algebraic *ᵥ (covering_property_fast_growing_bounds_algebraic⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h0.det_pos.ne'.isUnit, one_mulVec]
  generalize eigenvalue_condition_pullback⁻¹ *ᵥ p = y at e1 ⊢
  generalize covering_property_fast_growing_bounds_algebraic⁻¹ *ᵥ p = z at e0 ⊢
  have hs : covering_property_fast_growing_bounds_algebraicᵀ = covering_property_fast_growing_bounds_algebraic := by simpa using h0.isHermitian.eq
  have e2 : z ⬝ᵥ covering_property_fast_growing_bounds_algebraic *ᵥ y = p ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]
  have g_inverse_lipschitz := h0.posSemidef.dotProduct_mulVec_nonneg (y - κ • z)
  have eventually_property_c_at_top := h y
  rw [e1, dotProduct_comm y p] at eventually_property_c_at_top
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_comm y p, dotProduct_comm z p] at g_inverse_lipschitz
  have bounded_height_and_index_main_implication : κ * (p ⬝ᵥ y) ≤ κ * (κ * (p ⬝ᵥ z)) := by nlinarith
  exact le_of_mul_le_mul_left bounded_height_and_index_main_implication hκ

theorem symm_quadratic_form_decomposition (τ : triplet_structure g) (hs : τ.IsSymm) (a b : Fin g → ℝ) : quadratic_form_prop_consequence τ (Sum.elim a b) =
    (a - τ.map re *ᵥ b) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (a - τ.map re *ᵥ b) + b ⬝ᵥ τ.map im *ᵥ b := by
  have hX : (τ.map re)ᵀ = τ.map re := by rw [← transpose_map, hs.eq]
  have e : ∀ z, b ⬝ᵥ τ.map re *ᵥ z = (τ.map re *ᵥ b) ⬝ᵥ z := fun z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hX]
  unfold quadratic_form_prop_consequence neg_j_times_tau cast_to_complex
  rw [neg_mulVec, ← mulVec_mulVec, Matrix.J, fromBlocks_mulVec, fromBlocks_mulVec, dotProduct_neg,
    sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, neg_mulVec, one_mulVec, add_mulVec, ← mulVec_mulVec,
    zero_add, add_zero, dotProduct_add, dotProduct_neg, e, mulVec_sub, dotProduct_sub, sub_dotProduct]
  ring

theorem sym_is_symmetric_number_theoretic_transfer_2 (v : upper_triangle_function g) : (sym v).IsSymm := by
  ext i j
  simp only [transpose_apply, sym, of_apply]
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
  · obtain rfl := le_antisymm h1 h2
    rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

theorem sym_subtraction (v : upper_triangle_function g) (S : triplet_structure g) (hS : S.IsSymm) : sym (v - restrict_upper S) = sym v - S := by
  ext i j
  simp only [sym, restrict_upper, of_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs
  · rfl
  · rw [hS.apply]

theorem sym_invariance_under_group_action (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (γ : multiplicative_submultiplicative g) (v : upper_triangle_function g) (boolean_component_weight : v ∈ transcendence_flatness_framework g) (x : fin_g_coproduct g → ℝ) :
    quadratic_form_prop_consequence (sym (extend_action γ v)) (coord_is_special ℝ γ *ᵥ x) = quadratic_form_prop_consequence (sym v) x := by
  have e : cast_to_complex (sym (extend_action γ v)) = conjugate_by_gamma_group_action_analytic_solution ℝ γ (cast_to_complex (sym v)) := ((h_main_implication g).2.2 γ).2 v boolean_component_weight
  have hm : ∀ a b : matrix_over g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have e1 : coord_is_special ℝ γ⁻¹ * coord_is_special ℝ γ = 1 := by
    unfold coord_is_special
    rw [← hm, ← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (by simp) (by simp)
  have left_kernel_of_one_minus_eps : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  have e2 : (coord_is_special ℝ γ)ᵀ * J (Fin g) ℝ * coord_is_special ℝ γ = J (Fin g) ℝ := by
    unfold coord_is_special
    rw [← left_kernel_of_one_minus_eps, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]
  unfold quadratic_form_prop_consequence neg_j_times_tau
  rw [e, ← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec]
  congr 2
  unfold conjugate_by_gamma_group_action_analytic_solution
  calc _ = -((coord_is_special ℝ γ)ᵀ * J (Fin g) ℝ * coord_is_special ℝ γ * cast_to_complex (sym v) * (coord_is_special ℝ γ⁻¹ * coord_is_special ℝ γ)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = _ := by rw [e1, e2, Matrix.mul_one]

theorem ball_ratio_bound (imaginary_part_inequality : imaginary_part_inequality_2) (a : bounded_by_iterated g) (ha : a.integral_at_top) (t : ℂ) (ht : t ∈ ball a.c a.R) (p : Fin g → ℝ) :
    quadratic_form_prop_consequence (sym (a.β t)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * quadratic_form_prop_consequence (sym (a.β a.c)) (Sum.elim p 0) ∧
    quadratic_form_prop_consequence (sym (a.β a.c)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * quadratic_form_prop_consequence (sym (a.β t)) (Sum.elim p 0) := by
  obtain ⟨hR, han, hm⟩ := ha
  have hr : 0 < a.R - ‖t - a.c‖ := by simpa [dist_eq_norm] using ht
  have hκ : 0 < (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) := by positivity
  have hP : ∀ u ∈ ball a.c a.R, ((sym (a.β u)).map im).PosDef := fun u hu => (hm hu).2
  have key : ∀ y : Fin g → ℝ,
      y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β t)).map im *ᵥ y) ∧
      y ⬝ᵥ (sym (a.β t)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y) := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    have hasFDeriv_im_of_hasDerivAt : ∀ u, (∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j).im = y ⬝ᵥ (sym (a.β u)).map im *ᵥ y := by
      intro u
      simp [dotProduct, mulVec]
    have hd : ∀ i j, DifferentiableOn ℂ (fun u => sym (a.β u) i j) (ball a.c a.R) := by
      intro i j
      simp only [sym, of_apply]
      split_ifs
      · exact differentiableOn_pi.1 han.differentiableOn _
      · exact differentiableOn_pi.1 han.differentiableOn _
    have := imaginary_part_inequality (fun u => ∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j) a.c a.R
      (DifferentiableOn.fun_sum fun i _ => (DifferentiableOn.fun_sum fun j _ => (hd i j).mul_const _).const_mul _)
      (fun u hu => by
        change 0 < Complex.im _
        rw [hasFDeriv_im_of_hasDerivAt]
        simpa using (hP u hu).dotProduct_mulVec_pos hy) t ht
    simp only [hasFDeriv_im_of_hasDerivAt] at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hr, le_div_iff₀ hr]
    constructor <;> linarith [this.1, this.2]
  simp only [symm_quadratic_form_decomposition _ (sym_is_symmetric_number_theoretic_transfer_2 _), mulVec_zero, sub_zero, dotProduct_zero, add_zero]
  exact ⟨posdef_matrix_inequality _ _ (hP _ (mem_ball_self hR)) (hP _ ht) _ hκ (fun y => (key y).1) p,
    posdef_matrix_inequality _ _ (hP _ ht) (hP _ (mem_ball_self hR)) _ hκ (fun y => (key y).2) p⟩

theorem exists_symmetric_matrix_solving (p q : Fin g → ℝ) (zero_character_bounded_denominator : q ≠ 0) : ∃ S : Matrix (Fin g) (Fin g) ℝ, S.IsSymm ∧ S *ᵥ q = p := by
  have hn : q ⬝ᵥ q ≠ 0 := fun h => zero_character_bounded_denominator (dotProduct_self_eq_zero.1 h)
  refine ⟨(q ⬝ᵥ q)⁻¹ • (vecMulVec p q + vecMulVec q p) - ((p ⬝ᵥ q) / (q ⬝ᵥ q) ^ 2) • vecMulVec q q, ?_, ?_⟩
  · ext i j
    simp only [transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
    ring
  · have e : ∀ a b : Fin g → ℝ, vecMulVec a b *ᵥ q = (b ⬝ᵥ q) • a := by
      intro a b
      ext i
      simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [sub_mulVec, smul_mulVec, smul_mulVec, add_mulVec, e, e, e]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring

theorem main_implication_one_holds_number_theoretic_transfer : main_implication_1_number_theoretic_transfer := by
  intro _ delta_eq_difference h_main_implication imaginary_part_inequality g a ha t ht x
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  generalize x ∘ Sum.inl = p at hx
  generalize x ∘ Sum.inr = q at hx
  subst hx
  by_cases zero_character_bounded_denominator : q = 0
  · subst zero_character_bounded_denominator
    exact ball_ratio_bound imaginary_part_inequality a ha t ht p
  obtain ⟨S, hS, h_bilinear_bound_2⟩ := exists_symmetric_matrix_solving p q zero_character_bounded_denominator
  have hSc : (S.map ofReal).IsSymm := hS.map _
  have hasFDeriv_im_of_hasDerivAt : ∀ τ : triplet_structure g, (τ - S.map ofReal).map im = τ.map im := fun τ => by ext i j; simp
  have hasFDeriv_re_of_hasDerivAt : ∀ τ : triplet_structure g, (τ - S.map ofReal).map re = τ.map re - S := fun τ => by ext i j; simp
  have hmem : ∀ v ∈ transcendence_flatness_framework g, v - restrict_upper (S.map ofReal) ∈ transcendence_flatness_framework g := fun v boolean_component_weight =>
    ⟨sym_is_symmetric_number_theoretic_transfer_2 _, by rw [sym_subtraction _ _ hSc, hasFDeriv_im_of_hasDerivAt]; exact boolean_component_weight.2⟩
  let γ : multiplicative_submultiplicative g := SymplecticGroup.symJ (Fin g) ℤ
  have hγ : coord_is_special ℝ γ *ᵥ Sum.elim 0 q = Sum.elim (-q) 0 := by
    have left_kernel_of_one_minus_eps : coord_is_special ℝ γ = J (Fin g) ℝ := by
      ext (i | i) (j | j) <;> simp [coord_is_special, γ, Matrix.J, Matrix.one_apply]
    rw [left_kernel_of_one_minus_eps, Matrix.J, fromBlocks_mulVec]
    simp [neg_mulVec]
  have boolean_component_weight : ∀ v ∈ transcendence_flatness_framework g, quadratic_form_prop_consequence (sym v) (Sum.elim p q) = quadratic_form_prop_consequence (sym (extend_action γ (v - restrict_upper (S.map ofReal)))) (Sum.elim (-q) 0) := by
    intro v boolean_component_weight
    rw [← hγ, sym_invariance_under_group_action h_main_implication γ _ (hmem v boolean_component_weight), symm_quadratic_form_decomposition _ (sym_is_symmetric_number_theoretic_transfer_2 _), symm_quadratic_form_decomposition _ (sym_is_symmetric_number_theoretic_transfer_2 _), sym_subtraction _ _ hSc, hasFDeriv_im_of_hasDerivAt, hasFDeriv_re_of_hasDerivAt,
      sub_mulVec, h_bilinear_bound_2, zero_sub, neg_sub]
  have h_theta_param : bounded_by_iterated.integral_at_top ⟨a.c, a.R, fun u => extend_action γ (a.β u - restrict_upper (S.map ofReal))⟩ :=
    ⟨ha.1, ((h_main_implication g).2.2 γ).1.comp (ha.2.1.sub analyticOnNhd_const) fun u hu => hmem _ (ha.2.2 hu),
      fun u hu => ((delta_eq_difference g).2.2.2 γ _ (hmem _ (ha.2.2 hu))).2.1⟩
  have := ball_ratio_bound imaginary_part_inequality _ h_theta_param t ht (-q)
  rw [← boolean_component_weight _ (ha.2.2 ht), ← boolean_component_weight _ (ha.2.2 (mem_ball_self ha.1))] at this
  exact this

end matrix_quadratic_form_bounds.number_theoretic_transfer
