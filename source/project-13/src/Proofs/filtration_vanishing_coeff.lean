import Proofs.witt_vector_coefficients

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : matrix_step_function_data_structure p α β κ)

private theorem eval_coeff_commute_witt_map {ι : Type} (n : ℕ) (z : ι → witt_vector_over_Zp p)
    (F : MvPolynomial ι (witt_vector_over_Zp p)) {j : ℕ}
    (hj : j < n) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z ((eval₂ (WittVector.map C)
        (teichm_ller_lift p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) F).coeff j) =
      (eval z F).coeff j := by
  set e : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ι →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z :
      witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n ι →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) with he
  have h1 : (WittVector.truncate n).comp ((WittVector.map e).comp (WittVector.map C)) =
      (WittVector.truncate n).comp (RingHom.id (witt_vector_over_Zp p)) := by
    ext w i
    simp [WittVector.coeff_truncate, WittVector.map_coeff, e]
  have h2 : (WittVector.truncate n) ∘ (WittVector.map e ∘ teichm_ller_lift p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) =
      (WittVector.truncate n) ∘ z := by
    funext l
    ext i
    simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, teichm_ller_lift,
        WittVector.coeff_mk, i.2, ↓reduceDIte, e]
    exact aeval_X _ _
  have h3 : WittVector.truncate n (WittVector.map e
      (eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) F)) =
      WittVector.truncate n (eval z F) := by
    rw [eval₂_comp_left, eval₂_comp_left, h1, h2]
    exact (eval₂_comp_left (WittVector.truncate n) (RingHom.id _) z F).symm
  have h4 := congrArg (fun w => TruncatedWittVector.coeff (⟨j, hj⟩ : Fin n) w) h3
  simpa [WittVector.coeff_truncate, WittVector.map_coeff, e] using h4

private theorem ev_vanishes_on_filtration_element (x : (α ⊕ β) ⊕ Bool → witt_vector_over_Zp p)
    (hx : ∀ i, eval x (extended_polynomial_system D.den D.num D.ρ i) = 0)
    {G : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.n ((α ⊕ β) ⊕ Bool)} (hG : G ∈ D.target_submodule_def) :
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ => D.n) x G = 0 := by
  obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hG
  have hcomp : (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
      (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option (β ⊕ κ) => D.n) D.eval_map_composite) = aeval fun _ => (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, aeval_X]
    change ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x (aeval _ (X v)) = 0
    rw [aeval_X, matrix_step_function_data_structure.eval_map_composite, eval_coeff_commute_witt_map _ _ _ v.2, hx, WittVector.zero_coeff]
  have h0 : m.coeff 0 = 0 := by
    by_contra h
    have := ((mem_restrictSupport_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).1 hm.1) (mem_support_iff.2 h)
    simp [degree_2] at this
    norm_num at this
  change ((ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
    (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option (β ⊕ κ) => D.n) D.eval_map_composite)) m = 0
  rw [hcomp, aeval_zero', constantCoeff_eq, h0, map_zero]

private theorem denominator_power_inequality (b : ℝ) (m : ℕ) : D.matrix_image b ^ m ≤ D.matrix_image (m * b) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Submodule.one_le.2 D.one_in_zero
  | succ m ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans ((D.submodule_product_inequality_witt_vector_filtration_main _ _).trans
        (D.matrix_span_monotone (by push_cast; linarith)))

private theorem ev_of_special_element_coeff_zero (x : (α ⊕ β) ⊕ Bool → witt_vector_over_Zp p) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ => D.n) x (D.algebra_map_alpha_to_triple D.coeff_zero_power) =
      (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 ^ p ^ (D.n - 1) := by
  have hinj : Function.Injective fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool) :=
    fun a b h => Sum.inl_injective (Sum.inl_injective h)
  rw [matrix_step_function_data_structure.algebra_map_alpha_to_triple, (D.main_theorem_statement_3 _ hinj).2.2.1 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x, matrix_step_function_data_structure.coeff_zero_power, map_pow, witt_vector_eval_hom,
      coe_eval₂Hom,
    MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) (eval_coeff_commute_witt_map D.n _ D.den D.n_positive)

theorem main_vanishing_coefficient_zero (𝒞 : ℕ → Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) D.Field) (h𝒞 : D.chain_condition_witt_vector_filtration_main 𝒞)
    (valuation_bound : D.submodule_weight_bounds 𝒞 D.len)
    (x : (α ⊕ β) ⊕ Bool → witt_vector_over_Zp p) (hx : ∀ i, eval x (extended_polynomial_system D.den D.num D.ρ i) = 0)
    (h_forall_b_y : p_adic_vanishing_condition p D.n (3 * D.len) D.k' x
        (extended_polynomial_system D.den D.num D.ρ) D.choose_witness D.degree_bound_polynomial_unit_cancellation D.τ D.bound) :
    (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 = 0 := by
  obtain ⟨-, -, h1⟩ := h𝒞
  have house_pow_le_pow_house := Submodule.pow_mem_pow _ h1 ((D.H + 2) ^ D.len)
  rw [one_pow, mul_pow] at house_pow_le_pow_house
  have house_one_le_one_house_function_and_theta_polynomials : (1 : D.Field) ∈ (𝒞 D.len ⊔ D.kernel_eval_map) ^ ((D.H + 2) ^ D.len) * D.matrix_image
      (D.geometric_decay_bound D.len) :=
    mul_le_mul' le_rfl ((D.denominator_power_inequality _ _).trans
        (D.matrix_span_monotone (by exact_mod_cast D.D_k_times_power_le_at_len))) house_pow_le_pow_house
  have hQ := valuation_bound 1 house_one_le_one_house_function_and_theta_polynomials (D.coeff_zero_power ^ D.scaled_exponent_bound) (by rw [map_pow, mul_one])
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ => D.n) x (D.algebra_map_alpha_to_triple (D.coeff_zero_power ^ D.scaled_exponent_bound)) = 0 := by
    refine Submodule.mul_induction_on (C := fun y => ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ => D.n) x y = 0) hQ
      (fun a ha b _ => ?_) (fun a b ha hb => ?_)
    · have ha0 : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ => D.n) x a = 0 := by
        obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 ha
        rw [map_add, h_forall_b_y s hs, D.ev_vanishes_on_filtration_element x hx hr, add_zero]
      rw [map_mul, ha0, zero_mul]
    · rw [map_add, ha, hb, add_zero]
  rw [map_pow, map_pow, D.ev_of_special_element_coeff_zero] at homogeneous_form_eval_diophantine_approximation_main_2
  exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero homogeneous_form_eval_diophantine_approximation_main_2)

end matrix_step_function_data_structure
end bounded_height_framework.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
