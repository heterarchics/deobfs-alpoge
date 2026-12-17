import Proofs.theta_matrix_quadratic_forms
import Proofs.theta_nonzero_density

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ} {F G : V ν → ℂ}

structure periodic_eigenform_structure (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : V ν → ℂ) : Prop where
  gaussians_is_gaussian : structure_differentiable_at_zero Ω k F
  period : ∀ l, alg_ev_map k ((N : ℝ) • energy_vector l) F = F

omit [DecidableEq ν] in
theorem arithmetic_identity (h : Ω.IsSymm) (a : V ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i => 2 * L i + a.1 i) ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals a.2 =
      embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • affine_transform Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + embed_real_to_complex_complex_exponential_fundamentals a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + embed_real_to_complex_complex_exponential_fundamentals a.1 := by funext i; simp [embed_real_to_complex_complex_exponential_fundamentals, two_mul]
  rw [e₁, e₂, affine_transform]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul, symmetric_matrix_dot_product_comm_complex_exponential_fundamentals h (embed_real_to_complex_complex_exponential_fundamentals a.1) L]
  ring

omit [DecidableEq ν] in
theorem theta_shift_identity_matrix_quadratic_forms_2 (h : symmetric_positive_definite_imaginary Ω) (a : V ν) (b : connected_decomposition_group_action ν N) : lift_to_away_den N Ω a b = alg_ev_map 1 (scaled_base_point b) (gaussian_lattice_product Ω) a := by
  simp only [lift_to_away_den, build_frame, of_apply, alg_ev_map, truncation_submodule, gaussian_lattice_product, scaled_width_nnreal, Option.elim, one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← complex_exp_add_complex_exponential_fundamentals]
  exact tsum_congr fun l => by rw [arithmetic_identity h.1 (a + scaled_base_point b) fun i => l i]

theorem evaluation_nonzero_hensel_lift_main_2 (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (N₀ : N ≠ 0) (a : V ν) : lift_to_away_den N Ω a ≠ 0 := by
  have e : lift_to_away_den N Ω a = one_point_coords N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [theta_shift_identity_matrix_quadratic_forms_2 h, ring_automorphism_lifting.K.one_point_coords, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.even_index_theta_nonzero hN N₀ _

theorem theta_weighted_homogeneous (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (b : connected_decomposition_group_action ν N) : periodic_eigenform_structure N Ω 1 fun a => lift_to_away_den N Ω a b := by
  simp only [theta_shift_identity_matrix_quadratic_forms_2 h]
  refine ⟨by simpa using h.gaussians_is_gaussian.alg_ev_map h (scaled_base_point b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := m_smul_in_image b
  obtain ⟨j, hj⟩ := hN
  have e := theta_quasi_periodicity_complex_exponential_fundamentals h (scaled_base_point b) a ((N : ℤ) • l)
  rw [embed_int_smul, Int.cast_natCast, sym_smul_right_theta_exponential_symmetry, ← sym_smul_left_theta_exponential_symmetry (scaled_base_point b), hu, sym_of_embed_pair_formula, ← ex_two_mul_int_eq_one] at e
  rw [alg_ev_map, e, ← mul_assoc, ← ex_add_periodic_function_fourier, ← ex_add_periodic_function_fourier, ← ex_add_periodic_function_fourier, ex_periodic_mod_two (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), ex_zero, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace periodic_eigenform_structure

section
omit [DecidableEq ν]

theorem const (c : ℂ) : periodic_eigenform_structure N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [ex_zero]⟩, fun l => funext fun a => by simp [alg_ev_map, ex_zero]⟩

theorem zero_2 : periodic_eigenform_structure N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [alg_ev_map]⟩

theorem mul (hF : periodic_eigenform_structure N Ω k F) (hG : periodic_eigenform_structure N Ω k' G) : periodic_eigenform_structure N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.gaussians_is_gaussian
  obtain ⟨g, g₁, g₂⟩ := hG.gaussians_is_gaussian
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, ex_add_periodic_function_fourier]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [alg_ev_map, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, ex_add_periodic_function_fourier]
    ring

theorem finset_prod_x {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ} (hF : ∀ i ∈ s, periodic_eigenform_structure N Ω (d i) (F i)) :
    periodic_eigenform_structure N Ω (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (hF i (by simp)).mul (ih fun j hj => hF j (by simp [hj]))

theorem pow (hF : periodic_eigenform_structure N Ω k F) (n : ℕ) : periodic_eigenform_structure N Ω (n * k) (F ^ n) := by
  simpa using finset_prod_x (Finset.range n) fun _ _ => hF

end

theorem add (hF : periodic_eigenform_structure N Ω k F) (hG : periodic_eigenform_structure N Ω k G) : periodic_eigenform_structure N Ω k (F + G) :=
  ⟨hF.gaussians_is_gaussian.add hG.gaussians_is_gaussian, fun l => funext fun a => by
    rw [Pi.add_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [alg_ev_map, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : V ν → σ → ℂ} (hx : ∀ v, periodic_eigenform_structure N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) : periodic_eigenform_structure N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) zero_2 fun d hd => ?_
  have := (const (Q.coeff d)).mul (finset_prod_x d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem weighted_homogeneous_prod_nonvanishing (h : symmetric_positive_definite_imaginary Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α → V ν → ℂ}
    (hF : ∀ i ∈ s, periodic_eigenform_structure N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).gaussians_is_gaussian.mul_T_ne_zero h (finset_prod_x s fun j hj => hF j (by simp [hj])).gaussians_is_gaussian (F₀ i (by simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem plus_two_bounded_by_l (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type} [Fintype α] {F : α → V ν → ℂ}
    (hF : ∀ i, periodic_eigenform_structure N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.dim_le_s_of_adic_system (F := fun i a => F i ((N : ℝ) • a)) (by positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).gaussians_is_gaussian
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, omega_form_smul, Prod.smul_fst, real_to_complex_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _), one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [alg_ev_map, smul_add, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end periodic_eigenform_structure

theorem homogeneous_poly_theta_eval_weighted (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) {σ : Type} (f : σ → connected_decomposition_group_action ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : periodic_eigenform_structure N Ω k fun a => eval (lift_to_away_den N Ω a ∘ f) Q :=
  periodic_eigenform_structure.eval (w := 1) (fun v => theta_weighted_homogeneous h hN (f v)) hQ

theorem dep_col_in_span (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {σ α : Type} [Fintype α] (f : σ → connected_decomposition_group_action ν N)
    {Q : α → MvPolynomial σ ℂ} (hQ : ∀ i, (Q i).IsHomogeneous k)
    (hc : (k * N ^ 2) ^ Fintype.card ν < Fintype.card α) :
    ∃ c : α → ℂ, c ≠ 0 ∧ ∀ a, ∑ i, c i * eval (lift_to_away_den N Ω a ∘ f) (Q i) = 0 := by
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun hi =>
    (periodic_eigenform_structure.plus_two_bounded_by_l h hN N₀ k₀ (fun i => homogeneous_poly_theta_eval_weighted h hN f (hQ i)) hi).not_gt hc
  exact ⟨c, Function.ne_iff.2 ⟨i, hi⟩, fun a => by simpa using congrFun hc a⟩

theorem homogeneous_poly_theta_product_nonvanishing (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) {σ : Type} (f : σ → connected_decomposition_group_action ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (lift_to_away_den N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (lift_to_away_den N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (lift_to_away_den N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (homogeneous_poly_theta_eval_weighted h hN f hQ).gaussians_is_gaussian.mul_T_ne_zero h (homogeneous_poly_theta_eval_weighted h hN f hQ').gaussians_is_gaussian
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end matrix_quadratic_forms
