import Proofs.theta_matrix_quadratic_forms
import Proofs.theta_nonzero_density

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K ring_automorphism_lifting.K.irreducible_triple_structure MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ} {F G : V ν → ℂ}

structure periodic_eigenform_structure (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : V ν → ℂ) : Prop where
  jet_implies : smooth_decay_condition Ω k F
  period : ∀ l, transpose_2 k ((N : ℝ) • energy_vector l) F = F

omit [DecidableEq ν] in
theorem algebraic_identity_mh (h : Ω.IsSymm) (a : V ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i => 2 * L i + a.1 i) ⬝ᵥ cast_to_complex a.2 =
      cast_to_complex a.1 ⬝ᵥ affine_transform Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • affine_transform Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + cast_to_complex a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + cast_to_complex a.1 := by funext i; simp [cast_to_complex, two_mul]
  rw [e₁, e₂, affine_transform]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul, symmetric_matrix_dot_product_comm_complex_exponential_fundamentals h (cast_to_complex a.1) L]
  ring

omit [DecidableEq ν] in
theorem theta_shift_identity_matrix_quadratic_forms_2 (h : pure_shimura_bounds_composite_structure Ω) (a : V ν) (b : separating_model_data ν N) : pointwise_algebraic_independence_and_height_bound N Ω a b = transpose_2 1 (scaled_y0 b) (section_retraction_structure Ω) a := by
  simp only [pointwise_algebraic_independence_and_height_bound, param_matrix, of_apply, transpose_2, cons_vector, section_retraction_structure, scaled_length, Option.elim, one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← complex_exp_add_complex_exponential_fundamentals]
  exact tsum_congr fun l => by rw [algebraic_identity_mh h.1 (a + scaled_y0 b) fun i => l i]

theorem nonvanishing_of_nonzero_coefficients (h : pure_shimura_bounds_composite_structure Ω) (hN : Even N) (N₀ : N ≠ 0) (a : V ν) : pointwise_algebraic_independence_and_height_bound N Ω a ≠ 0 := by
  have e : pointwise_algebraic_independence_and_height_bound N Ω a = fin_enum_to_poly_ring N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [theta_shift_identity_matrix_quadratic_forms_2 h, ring_automorphism_lifting.K.fin_enum_to_poly_ring, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.even_index_theta_nonzero hN N₀ _

theorem theta_weighted_homogeneous (h : pure_shimura_bounds_composite_structure Ω) (hN : Even N) (b : separating_model_data ν N) : periodic_eigenform_structure N Ω 1 fun a => pointwise_algebraic_independence_and_height_bound N Ω a b := by
  simp only [theta_shift_identity_matrix_quadratic_forms_2 h]
  refine ⟨by simpa using h.jet_implies.transpose_2 h (scaled_y0 b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := m_smul_in_image b
  obtain ⟨j, hj⟩ := hN
  have e := theta_quasi_periodicity_complex_exponential_fundamentals h (scaled_y0 b) a ((N : ℤ) • l)
  rw [embed_int_smul, Int.cast_natCast, sym_smul_right_theta_exponential_symmetry, ← sym_smul_left_theta_exponential_symmetry (scaled_y0 b), hu, sym_of_embed_pair_formula, ← exp_int_one] at e
  rw [transpose_2, e, ← mul_assoc, ← exp_addition_formula, ← exp_addition_formula, ← exp_addition_formula, ex_periodic_mod_two (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), complex_exponential_at_zero_equals_one, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace periodic_eigenform_structure

section
omit [DecidableEq ν]

theorem const (c : ℂ) : periodic_eigenform_structure N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [complex_exponential_at_zero_equals_one]⟩, fun l => funext fun a => by simp [transpose_2, complex_exponential_at_zero_equals_one]⟩

theorem integrable_zero_2 : periodic_eigenform_structure N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [transpose_2]⟩

theorem mul (hF : periodic_eigenform_structure N Ω k F) (hG : periodic_eigenform_structure N Ω k' G) : periodic_eigenform_structure N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.jet_implies
  obtain ⟨g, g₁, g₂⟩ := hG.jet_implies
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, exp_addition_formula]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [transpose_2, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, exp_addition_formula]
    ring

theorem height_prod_le {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ} (hF : ∀ i ∈ s, periodic_eigenform_structure N Ω (d i) (F i)) :
    periodic_eigenform_structure N Ω (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (hF i (by simp)).mul (ih fun j hj => hF j (by simp [hj]))

theorem pow (hF : periodic_eigenform_structure N Ω k F) (n : ℕ) : periodic_eigenform_structure N Ω (n * k) (F ^ n) := by
  simpa using height_prod_le (Finset.range n) fun _ _ => hF

end

theorem add (hF : periodic_eigenform_structure N Ω k F) (hG : periodic_eigenform_structure N Ω k G) : periodic_eigenform_structure N Ω k (F + G) :=
  ⟨hF.jet_implies.add hG.jet_implies, fun l => funext fun a => by
    rw [Pi.add_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [transpose_2, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : V ν → σ → ℂ} (hx : ∀ v, periodic_eigenform_structure N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) : periodic_eigenform_structure N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) integrable_zero_2 fun d hd => ?_
  have := (const (Q.coeff d)).mul (height_prod_le d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem weighted_homogeneous_prod_nonvanishing (h : pure_shimura_bounds_composite_structure Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ}
    (hF : ∀ i ∈ s, periodic_eigenform_structure N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).jet_implies.mul_T_nonzero h (height_prod_le s fun j hj => hF j (by simp [hj])).jet_implies (F₀ i (by simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem nat_exp_growth_bound (h : pure_shimura_bounds_composite_structure Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type} [Fintype α] {F : α → V ν → ℂ}
    (hF : ∀ i, periodic_eigenform_structure N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.dim_bound_for_special_set (F := fun i a => F i ((N : ℝ) • a)) (by positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).jet_implies
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, omega_form_smul, Prod.smul_fst, real_to_complex_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _), one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [transpose_2, smul_add, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end periodic_eigenform_structure

theorem homogeneous_poly_theta_eval_weighted (h : pure_shimura_bounds_composite_structure Ω) (hN : Even N) {σ : Type} (f : σ → separating_model_data ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : periodic_eigenform_structure N Ω k fun a => eval (pointwise_algebraic_independence_and_height_bound N Ω a ∘ f) Q :=
  periodic_eigenform_structure.eval (w := 1) (fun v => theta_weighted_homogeneous h hN (f v)) hQ

theorem homogeneous_poly_theta_linear_dependence (h : pure_shimura_bounds_composite_structure Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {σ α : Type} [Fintype α] (f : σ → separating_model_data ν N)
    {Q : α → MvPolynomial σ ℂ} (hQ : ∀ i, (Q i).IsHomogeneous k)
    (hc : (k * N ^ 2) ^ Fintype.card ν < Fintype.card α) :
    ∃ c : α → ℂ, c ≠ 0 ∧ ∀ a, ∑ i, c i * eval (pointwise_algebraic_independence_and_height_bound N Ω a ∘ f) (Q i) = 0 := by
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun hi =>
    (periodic_eigenform_structure.nat_exp_growth_bound h hN N₀ k₀ (fun i => homogeneous_poly_theta_eval_weighted h hN f (hQ i)) hi).not_gt hc
  exact ⟨c, Function.ne_iff.2 ⟨i, hi⟩, fun a => by simpa using congrFun hc a⟩

theorem homogeneous_poly_theta_product_nonvanishing (h : pure_shimura_bounds_composite_structure Ω) (hN : Even N) {σ : Type} (f : σ → separating_model_data ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (pointwise_algebraic_independence_and_height_bound N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (pointwise_algebraic_independence_and_height_bound N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (pointwise_algebraic_independence_and_height_bound N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (homogeneous_poly_theta_eval_weighted h hN f hQ).jet_implies.mul_T_nonzero h (homogeneous_poly_theta_eval_weighted h hN f hQ').jet_implies
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end matrix_quadratic_forms
