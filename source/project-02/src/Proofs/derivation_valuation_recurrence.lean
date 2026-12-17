import Proofs.step_operator_iteration

noncomputable section
namespace bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]

omit [NumberField K] in
private lemma derivative_of_algebra_map_is_zero (ι : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (type_c : step_function_structure_matrix_step_filtration_foundations Ω) (a : 𝓞 K) :
    type_c.d ((((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι).comp (algebraMap (𝓞 K) K)) a) = 0 := by
  simp only [RingHom.comp_apply]
  exact type_c.d.map_algebraMap _

omit [NumberField K] in
private lemma derivative_commutes_with_eval (ι : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (type_c : step_function_structure_matrix_step_filtration_foundations Ω) (p : (𝓞 K)[X]) :
    type_c.d (eval₂RingHom (((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι).comp (algebraMap (𝓞 K) K)) type_c.t p) =
      eval₂RingHom (((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι).comp (algebraMap (𝓞 K) K)) type_c.t (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, derivative_add, map_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial]
    simp only [coe_eval₂RingHom, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, type_c.d_t_eq_one,
      derivative_of_algebra_map_is_zero, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

omit [NumberField K] in
private lemma additive_height_bound_transcendence (P Q : (𝓞 K)[X][X]) : partial_derivative_wrt_second_var (P + Q) = partial_derivative_wrt_second_var P + partial_derivative_wrt_second_var Q := by
  unfold partial_derivative_wrt_second_var
  exact sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [derivative_add])

omit [NumberField K] in
private lemma monomial_height_bound_transcendence (n : ℕ) (p : (𝓞 K)[X]) : partial_derivative_wrt_second_var (monomial n p) = monomial n (derivative p) := by
  unfold partial_derivative_wrt_second_var
  exact sum_monomial_index _ _ (by simp)

omit [NumberField K] in
private lemma derivative_of_composed_evaluation (ι : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (type_c : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω) (P : (𝓞 K)[X][X]) :
    type_c.d (gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y P) = gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (partial_derivative_wrt_second_var P) +
      gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (derivative P) * type_c.d y := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [gen_element_of_index_schanuel_main_existence, eval₂_add, map_add, additive_height_bound_transcendence] at hP hQ ⊢
    rw [hP, hQ]; ring
  | monomial n p =>
    rw [monomial_height_bound_transcendence, derivative_monomial]
    simp only [gen_element_of_index_schanuel_main_existence, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, derivative_commutes_with_eval, smul_eq_mul,
      nsmul_eq_mul, map_mul, map_natCast]
    ring

private lemma derivative_of_discriminant_nonzero (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (ι : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (type_c : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω) :
    gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (.C M.Δ) ≠ 0 := by
  intro h
  have hinj : Function.Injective (ι.comp (algebraMap (𝓞 K) K)) :=
    ι.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hp : M.Δ.map (ι.comp (algebraMap (𝓞 K) K)) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 M.ne_zero
  apply hp
  apply transcendental_iff.1 type_c.transcendental
  simpa [gen_element_of_index_schanuel_main_existence, aeval_def, eval₂_map, RingHom.comp_assoc] using h
theorem valuation_recurrence_step (M : auxiliary_polynomial_system_height_bound_transcendence K δ Λ) (ι : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (type_c : step_function_structure_matrix_step_filtration_foundations Ω) (y : Ω) (hM : M.good_hypothesis ι type_c y)
    (e c k : ℕ) (A : (𝓞 K)[X][X]) :
    (e : Ω) * gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (.C M.R) *
        type_c.d (gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y A / gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (.C M.Δ) ^ (k + 1)) +
      (c : Ω) * type_c.d (gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (.C M.R)) *
        (gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y A / gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (.C M.Δ) ^ (k + 1)) =
      gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (step_operator M e c k A) /
        gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y (.C M.Δ) ^ (k + 2) := by
  classical
  set ev := gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι) type_c.t y with homogeneous_form_eval_diophantine_approximation_main_2
  have hD := derivative_of_discriminant_nonzero M ι type_c y
  rw [← homogeneous_form_eval_diophantine_approximation_main_2] at hD
  have hg : ev M.g = 0 := hM.1
  have h0 : ev (partial_derivative_wrt_second_var M.g) + ev (derivative M.g) * type_c.d y = 0 := by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, ← derivative_of_composed_evaluation, hM.1, map_zero]
  obtain ⟨Q, hQ⟩ := M.bezout_identity_polynomial
  have hB : ev M.B * ev (derivative M.g) = ev (.C M.Δ) := by
    have := congrArg ev hQ
    simp only [homogeneous_form_eval_diophantine_approximation_main_2, gen_element_of_index_schanuel_main_existence, eval₂_sub, eval₂_mul] at this hg ⊢
    rw [hg, zero_mul, sub_eq_zero] at this
    exact this
  have hdy : ev (.C M.Δ) * type_c.d y = - (ev M.B * ev (partial_derivative_wrt_second_var M.g)) := by
    linear_combination ev M.B * h0 - type_c.d y * hB
  have hC : ∀ p : (𝓞 K)[X], type_c.d (ev (.C p)) = ev (.C (derivative p)) := by
    intro p
    rw [homogeneous_form_eval_diophantine_approximation_main_2, derivative_of_composed_evaluation, derivative_C, partial_derivative_wrt_second_var]
    simp [gen_element_of_index_schanuel_main_existence, sum_C_index]
  have hE : ∀ P, ev P = eval₂RingHom (eval₂RingHom (((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp ι).comp (algebraMap (𝓞 K) K)) type_c.t) y P :=
    fun _ => rfl
  have h_renamed : type_c.d y = -(ev M.B * ev (partial_derivative_wrt_second_var M.g)) / ev (.C M.Δ) := by
    field_simp
    linear_combination hdy
  have h_val_nonneg : type_c.d (ev A) = ev (partial_derivative_wrt_second_var A) + ev (derivative A) * type_c.d y := derivative_of_composed_evaluation ι type_c y A
  rw [hE (step_operator M e c k A)]
  simp only [step_operator, map_mul, map_sub, map_add, map_natCast]
  simp only [← hE]
  rw [Derivation.leibniz_div, Derivation.leibniz_pow, hC, hC, h_val_nonneg, h_renamed]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  push_cast
  ring

end bounded_height_framework.height_bound_transcendence
