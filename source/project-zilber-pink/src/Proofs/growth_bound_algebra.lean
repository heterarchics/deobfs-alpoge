import Proofs.theta_series_analytic

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds
open matrix_quadratic_form_bounds Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper transcendence_flatness_framework)
variable {g : ℕ}

namespace transcendental_witness
variable {ν : Type} {φ : ν → upper_triangle_function g → ℂ} {b b' : ℕ} {f f' : upper_triangle_function g → ℂ}
theorem const (z : ℂ) : transcendental_witness φ b fun _ => z := ⟨.C z, by simp, fun _ _ => by simp⟩
theorem projection_2 (a : ν) : transcendental_witness φ 1 (φ a) := ⟨.X a, by simp, fun _ _ => by simp⟩
theorem mono (h : transcendental_witness φ b f) (hb : b ≤ b' := by norm_num) : transcendental_witness φ b' f := let ⟨P, h1, h2⟩ := h; ⟨P, h1.trans hb, h2⟩
theorem congr (h : transcendental_witness φ b f) (e : ∀ v ∈ divisibility_structure g, f' v = f v) : transcendental_witness φ b f' :=
  let ⟨P, h1, h2⟩ := h; ⟨P, h1, fun v boolean_component_weight => (e v boolean_component_weight).trans (h2 v boolean_component_weight)⟩
theorem add (h : transcendental_witness φ b f) (h' : transcendental_witness φ b f') : transcendental_witness φ b fun v => f v + f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h3), fun v boolean_component_weight => by rw [map_add, ← h2 v boolean_component_weight, ← h4 v boolean_component_weight]⟩
theorem mul (h : transcendental_witness φ b f) (h' : transcendental_witness φ b' f') : transcendental_witness φ (b + b') fun v => f v * f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P * Q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h3), fun v boolean_component_weight => by rw [map_mul, ← h2 v boolean_component_weight, ← h4 v boolean_component_weight]⟩
theorem sandwich_mul_distrib (z : ℂ) (h : transcendental_witness φ b f) : transcendental_witness φ b fun v => z * f v := ((const z : transcendental_witness φ 0 _).mul h).mono (by omega)
theorem neg_2 (h : transcendental_witness φ b f) : transcendental_witness φ b fun v => -f v := (h.sandwich_mul_distrib (-1)).congr fun _ _ => by ring
theorem sub_2 (h : transcendental_witness φ b f) (h' : transcendental_witness φ b f') : transcendental_witness φ b fun v => f v - f' v := (h.add h'.neg_2).congr fun _ _ => by ring
theorem height_sum_le_bounded_arithmetic_instances_3 {ι : Type} (s : Finset ι) {F : ι → upper_triangle_function g → ℂ} (h : ∀ i, transcendental_witness φ b (F i)) : transcendental_witness φ b fun v => ∑ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).congr fun _ _ => by simp
  | insert a s ha ih => exact ((h a).add ih).congr fun _ _ => Finset.sum_insert ha
theorem height_prod_le {ι : Type} (s : Finset ι) {F : ι → upper_triangle_function g → ℂ} (h : ∀ i, transcendental_witness φ b (F i)) :
    transcendental_witness φ (s.card * b) fun v => ∏ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 1).congr fun _ _ => by simp
  | insert a s ha ih =>
    exact (((h a).mul ih).mono (by rw [Finset.card_insert_of_notMem ha]; nlinarith)).congr fun _ _ => Finset.prod_insert ha
theorem det {n : Type} [Fintype n] [DecidableEq n] {A : upper_triangle_function g → Matrix n n ℂ} (h : ∀ i j, transcendental_witness φ b fun v => A v i j) :
    transcendental_witness φ (Fintype.card n * b) fun v => (A v).det :=
  (height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun σ : Equiv.Perm n => (height_prod_le Finset.univ fun i => h (σ i) i).sandwich_mul_distrib ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr
    fun _ _ => Matrix.det_apply' _
theorem rename {ν' : Type} {φ' : ν' → upper_triangle_function g → ℂ} (e : ν → ν') (he : ∀ a, φ' (e a) = φ a) (h : transcendental_witness φ b f) : transcendental_witness φ' b f :=
  let ⟨P, h1, h2⟩ := h
  ⟨MvPolynomial.rename e P, (MvPolynomial.totalDegree_rename_le _ _).trans h1, fun v boolean_component_weight => by
    rw [h2 v boolean_component_weight, MvPolynomial.eval_rename]; congr 2; funext a; simp [he]⟩
end transcendental_witness

namespace P
def bounded_growth_subalgebra (weighted_step_sum : analytic_framework_hypotheses) (g : ℕ) : Subalgebra ℂ (congruent_mod_n g → ℂ) where
  carrier := {F | maximal_ideal_lift_condition F}
  mul_mem' a b := ((weighted_step_sum g).2.2.1 _ _ a b).2
  add_mem' a b := ((weighted_step_sum g).2.2.1 _ _ a b).1
  algebraMap_mem' z := (weighted_step_sum g).1 z
section
variable (weighted_step_sum : analytic_framework_hypotheses)
include weighted_step_sum
theorem const_satisfies_growth (z : ℂ) : maximal_ideal_lift_condition fun _ : congruent_mod_n g => z := (weighted_step_sum g).1 z
theorem const_one_is_polynomial : maximal_ideal_lift_condition (1 : congruent_mod_n g → ℂ) := (weighted_step_sum g).1 1
theorem linear_form_is_polynomial (w : congruent_mod_n g) : maximal_ideal_lift_condition fun u => u ⬝ᵥ w := ((weighted_step_sum g).2.1 w).1
theorem character_is_polynomial (w : congruent_mod_n g) : maximal_ideal_lift_condition (int_weight_to_lie w) := ((weighted_step_sum g).2.1 w).2
theorem coordinate_projection_is_polynomial_theta_series_analytic_framework (i : Fin g) : maximal_ideal_lift_condition fun u : congruent_mod_n g => u i := by simpa using linear_form_is_polynomial weighted_step_sum (Pi.single i 1)
theorem moderate_growth_mul {F F' : congruent_mod_n g → ℂ} (h : maximal_ideal_lift_condition F) (h' : maximal_ideal_lift_condition F') : maximal_ideal_lift_condition fun u => F u * F' u := (bounded_growth_subalgebra weighted_step_sum g).mul_mem h h'
theorem moderate_growth_add {F F' : congruent_mod_n g → ℂ} (h : maximal_ideal_lift_condition F) (h' : maximal_ideal_lift_condition F') : maximal_ideal_lift_condition fun u => F u + F' u := (bounded_growth_subalgebra weighted_step_sum g).add_mem h h'
theorem poly_fun_sub_is_polynomial {F F' : congruent_mod_n g → ℂ} (h : maximal_ideal_lift_condition F) (h' : maximal_ideal_lift_condition F') : maximal_ideal_lift_condition fun u => F u - F' u := (bounded_growth_subalgebra weighted_step_sum g).sub_mem h h'
theorem moderate_growth_pow {F : congruent_mod_n g → ℂ} (h : maximal_ideal_lift_condition F) (k : ℕ) : maximal_ideal_lift_condition fun u => F u ^ k := (bounded_growth_subalgebra weighted_step_sum g).pow_mem h k
theorem poly_fun_finset_sum_is_polynomial {ι : Type} (s : Finset ι) {F : ι → congruent_mod_n g → ℂ} (h : ∀ i, maximal_ideal_lift_condition (F i)) : maximal_ideal_lift_condition fun u => ∑ i ∈ s, F i u := by
  have : maximal_ideal_lift_condition (∑ i ∈ s, F i) := (bounded_growth_subalgebra weighted_step_sum g).sum_mem fun i _ => h i
  convert this using 2; simp
theorem matrix_coefficient_is_polynomial (M : ℕ) (v : upper_triangle_function g) (i : Fin g) : maximal_ideal_lift_condition (tau_scales_unit_v M v i) := linear_form_is_polynomial weighted_step_sum fun j => (shifted_basis_orthogonal M v)⁻¹ j i
theorem member_implies_in_span {v : upper_triangle_function g} (h : v ∈ divisibility_structure g) : v ∈ transcendence_flatness_framework g := (weighted_step_sum g).2.2.2.1 h
theorem coeff_function_is_polynomial (M : ℕ) (c : separating_model_data g M) : mu_axioms (tau_condition M c) := ((weighted_step_sum g).2.2.2.2.2.2.2 M c 0).1
theorem weighted_sum_is_polynomial {M : ℕ} (hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M) (k : Fin g → ℤ) (c : fin_g_coproduct g → ℕ) : mu_axioms (section_retraction_structure M k c) :=
  (weighted_step_sum g).2.2.2.2.2.2.1 _ _ _ (by
    have : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) hM.1
    have := Nat.le_of_dvd this hM.2
    omega)
variable {μ : (congruent_mod_n g → ℂ) → upper_triangle_function g → ℂ} (hμ : mu_axioms μ) {v : upper_triangle_function g} (boolean_component_weight : v ∈ transcendence_flatness_framework g)
include hμ
omit weighted_step_sum in
theorem mu_axioms.sandwich_mul_distrib (z : ℂ) (F : congruent_mod_n g → ℂ) : μ (fun u => z * F u) v = z * μ F v := hμ.smul z F v
include boolean_component_weight
omit weighted_step_sum in
theorem mu_axioms.add' {F F' : congruent_mod_n g → ℂ} (h : maximal_ideal_lift_condition F) (h' : maximal_ideal_lift_condition F') : μ (fun u => F u + F' u) v = μ F v + μ F' v :=
  hμ.add F F' h h' v boolean_component_weight
theorem mu_axioms.sub' {F F' : congruent_mod_n g → ℂ} (h : maximal_ideal_lift_condition F) (h' : maximal_ideal_lift_condition F') : μ (fun u => F u - F' u) v = μ F v - μ F' v := by
  have := hμ.add' boolean_component_weight (poly_fun_sub_is_polynomial weighted_step_sum h h') h'
  simp only [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm
theorem mu_axioms.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} (s : Finset ι) (z : ι → ℂ) {F : ι → congruent_mod_n g → ℂ} (h : ∀ i, maximal_ideal_lift_condition (F i)) :
    μ (fun u => ∑ i ∈ s, z i * F i u) v = ∑ i ∈ s, z i * μ (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hμ.sandwich_mul_distrib (v := v) 0 fun _ => 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hμ.add' boolean_component_weight (moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) (h a)) (poly_fun_finset_sum_is_polynomial weighted_step_sum s fun i => moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) (h i)), ih, hμ.sandwich_mul_distrib]
end

theorem matrix_entry_symmetry (M : ℕ) (v : upper_triangle_function g) (i j : Fin g) : h_lift_zmod M v j i = h_lift_zmod M v i j := by
  have h : (factorial_power_bound_inductive_growth_and_conjugacy_bounds M v)ᵀ = factorial_power_bound_inductive_growth_and_conjugacy_bounds M v := by ext i j; simp [factorial_power_bound_inductive_growth_and_conjugacy_bounds, mul_comm]
  have : (h_lift_zmod M v)ᵀ = h_lift_zmod M v := by simp [h_lift_zmod, transpose_mul, h, Matrix.mul_assoc]
  exact congrFun (congrFun this i) j

def matrix_inverse_data (F : ℕ → ℂ → ℂ) (n : ℕ) : Prop := ∀ k < n, ∀ x, HasDerivAt (F k) (F (k + 1) x) x

theorem hasDerivAt_product_scaled {G G' : ℕ → ℂ → ℂ} (h : matrix_inverse_data G 3) (h' : matrix_inverse_data G' 3) (i j : ℕ) (s ε t : ℂ) (hi : i < 3 := by norm_num)
    (hj : j < 3 := by norm_num) : HasDerivAt (fun t => G i ((s + t) / 2) * G' j ((s + ε * t) / 2))
      ((G (i + 1) ((s + t) / 2) * G' j ((s + ε * t) / 2) + ε * (G i ((s + t) / 2) * G' (j + 1) ((s + ε * t) / 2))) / 2) t := by
  have a := (h i hi ((s + t) / 2)).comp t (((hasDerivAt_id t).const_add s).div_const 2)
  have b := (h' j hj ((s + ε * t) / 2)).comp t ((((hasDerivAt_id t).const_mul ε).const_add s).div_const 2)
  refine HasDerivAt.congr_deriv (a.mul b) ?_
  simp only [Function.comp, id]; ring

theorem singletons_iInf {D : Type} [Fintype D] {z : D → ℂ} {F F' : ℂ → ℂ} {P P' : D → ℂ → ℂ} (e : ∀ x, F x = ∑ d, z d * P d x)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hP : ∀ d x, HasDerivAt (P d) (P' d x) x) (x : ℂ) : F' x = ∑ d, z d * P' d x :=
  (hF x).unique (by rw [funext e]; exact HasDerivAt.fun_sum fun d _ => (hP d x).const_mul (z d))

theorem mem_open_map_mul {D : Type} [Fintype D] (z : D → ℂ) {a b : ℕ → ℂ → ℂ} {G G' : D → ℕ → ℂ → ℂ} (K : ℂ) (ha : matrix_inverse_data a 4)
    (hb : matrix_inverse_data b 4) (hG : ∀ d, matrix_inverse_data (G d) 3) (hG' : ∀ d, matrix_inverse_data (G' d) 3) (index_three : b 0 0 = 1) (k_leq_R_bound : b 2 0 = 0)
    (e : ∀ s t, a 0 s * b 0 t * K = ∑ d, z d * (G d 0 ((s + t) / 2) * G' d 0 ((s + -1 * t) / 2))) :
    a 2 0 * K = ∑ d, z d * (G d 1 0 * G' d 1 0) ∧ a 3 0 * K = ∑ d, z d * ((G d 2 0 * G' d 1 0 + G d 1 0 * G' d 2 0) / 2) ∧
      a 4 0 * K = ∑ d, z d * ((G d 3 0 * G' d 1 0 + 2 * (G d 2 0 * G' d 2 0) + G d 1 0 * G' d 3 0) / 4) := by
  have doubled_fin := fun s => singletons_iInf (singletons_iInf (e s) (fun t => ((hb 0 (by norm_num) t).const_mul _).mul_const K)
    fun d t => hasDerivAt_product_scaled (hG d) (hG' d) 0 0 s (-1) t) (fun t => ((hb 1 (by norm_num) t).const_mul _).mul_const K)
    (fun d t => ((hasDerivAt_product_scaled (hG d) (hG' d) 1 0 s (-1) t).fun_add ((hasDerivAt_product_scaled (hG d) (hG' d) 0 1 s (-1) t).const_mul _)).div_const 2) 0
  have eisenstein_lambert_series : ∀ s, a 0 s * K = ∑ d, z d * (G d 0 ((0 + s) / 2) * G' d 0 ((0 + 1 * s) / 2)) := fun s => by
    simpa [index_three] using e s 0
  have A := fun k hk s => (ha k hk s).mul_const K
  have s_unit_equation_bound := singletons_iInf (singletons_iInf eisenstein_lambert_series (A 0 (by norm_num)) fun d t => hasDerivAt_product_scaled (hG d) (hG' d) 0 0 0 1 t) (A 1 (by norm_num))
    fun d t => ((hasDerivAt_product_scaled (hG d) (hG' d) 1 0 0 1 t).fun_add ((hasDerivAt_product_scaled (hG d) (hG' d) 0 1 0 1 t).const_mul _)).div_const 2
  have O : ∀ s, a 2 s * K = ∑ d, z d * (G d 1 ((0 + s) / 2) * G' d 1 ((0 + 1 * s) / 2)) := fun s => by
    have h1 := doubled_fin s
    have h2 := s_unit_equation_bound s
    simp only [zero_add, one_add_one_eq_two, k_leq_R_bound, mul_zero, zero_mul, add_zero, one_mul] at h1 h2 ⊢
    rw [h2, ← sub_zero (∑ d, _), h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have is_special_vector_id := singletons_iInf O (A 2 (by norm_num)) fun d t => hasDerivAt_product_scaled (hG d) (hG' d) 1 1 0 1 t
  have linear_map_algebraic_identities := singletons_iInf is_special_vector_id (A 3 (by norm_num))
    (fun d t => ((hasDerivAt_product_scaled (hG d) (hG' d) 2 1 0 1 t).fun_add ((hasDerivAt_product_scaled (hG d) (hG' d) 1 2 0 1 t).const_mul _)).div_const 2) 0
  refine ⟨by simpa using O 0, by simpa using is_special_vector_id 0, linear_map_algebraic_identities.trans (Finset.sum_congr rfl fun d _ => ?_)⟩
  simp only [zero_add, mul_zero, zero_div, one_mul]; ring

def probability_x (a b : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => a 0 x * b 0 x
  | 1, x => a 1 x * b 0 x + a 0 x * b 1 x
  | 2, x => a 2 x * b 0 x + 2 * (a 1 x * b 1 x) + a 0 x * b 2 x
  | _ + 3, x => a 3 x * b 0 x + 3 * (a 2 x * b 1 x) + 3 * (a 1 x * b 2 x) + a 0 x * b 3 x
theorem matrix_inverse_data.probability_x {a b : ℕ → ℂ → ℂ} (ha : matrix_inverse_data a 4) (hb : matrix_inverse_data b 4) : matrix_inverse_data (probability_x a b) 3 := by
  intro k hk x
  have m := fun i j (hi : i < 4) (hj : j < 4) => (ha i hi x).fun_mul (hb j hj x)
  interval_cases k
  · exact m 0 0 (by norm_num) (by norm_num)
  · refine HasDerivAt.congr_deriv ((m 1 0 (by norm_num) (by norm_num)).fun_add (m 0 1 (by norm_num) (by norm_num))) ?_
    simp only [P.probability_x]; ring
  · refine HasDerivAt.congr_deriv (((m 2 0 (by norm_num) (by norm_num)).fun_add ((m 1 1 (by norm_num) (by norm_num)).const_mul 2)).fun_add
      (m 0 2 (by norm_num) (by norm_num))) ?_
    simp only [P.probability_x]; ring

def commutation_with (h T : ℂ) (f : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => exp (-h * x ^ 2 / 2) * f 0 x / T
  | 1, x => exp (-h * x ^ 2 / 2) * (f 1 x - h * x * f 0 x) / T
  | 2, x => exp (-h * x ^ 2 / 2) * (f 2 x - 2 * h * x * f 1 x + (h ^ 2 * x ^ 2 - h) * f 0 x) / T
  | 3, x => exp (-h * x ^ 2 / 2) * (f 3 x - 3 * h * x * f 2 x + 3 * (h ^ 2 * x ^ 2 - h) * f 1 x +
      (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 0 x) / T
  | _ + 4, x => exp (-h * x ^ 2 / 2) * (f 4 x - 4 * h * x * f 3 x + 6 * (h ^ 2 * x ^ 2 - h) * f 2 x +
      4 * (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 1 x + (h ^ 4 * x ^ 4 - 6 * h ^ 3 * x ^ 2 + 3 * h ^ 2) * f 0 x) / T
theorem matrix_inverse_data.commutation_with (h T : ℂ) {f : ℕ → ℂ → ℂ} (hf : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x) : matrix_inverse_data (commutation_with h T f) 4 := by
  intro k hk x
  have e := (((hasDerivAt_pow 2 x).const_mul (-h)).div_const 2).cexp
  have x1 := fun c : ℂ => (hasDerivAt_id' x).const_mul c
  have c0_prime_bound := ((hasDerivAt_pow 2 x).const_mul (h ^ 2)).sub_const h
  have n0_times_c0_cubed_bound := (x1 (3 * h ^ 2)).fun_sub ((hasDerivAt_pow 3 x).const_mul (h ^ 3))
  interval_cases k
  · refine HasDerivAt.congr_deriv ((e.fun_mul (hf 0 x)).div_const T) ?_
    simp only [P.commutation_with]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((hf 1 x).fun_sub ((x1 h).fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.commutation_with]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul (((hf 2 x).fun_sub ((x1 (2 * h)).fun_mul (hf 1 x))).fun_add (c0_prime_bound.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.commutation_with]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((((hf 3 x).fun_sub ((x1 (3 * h)).fun_mul (hf 2 x))).fun_add
      ((c0_prime_bound.const_mul 3).fun_mul (hf 1 x))).fun_add (n0_times_c0_cubed_bound.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.commutation_with]; push_cast; ring

end P
end approximation_growth_bounds
