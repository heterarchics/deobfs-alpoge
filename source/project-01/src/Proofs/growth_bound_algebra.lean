import Proofs.theta_series_analytic

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds
open matrix_quadratic_form_bounds Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym main_result_3_2 transcendence_flatness_framework)
variable {g : ℕ}

namespace place_type_measure_minkowski_constructions
variable {ν : Type} {φ : ν → upper_triangle_function g → ℂ} {b b' : ℕ} {f f' : upper_triangle_function g → ℂ}
theorem const (z : ℂ) : place_type_measure_minkowski_constructions φ b fun _ => z := ⟨.C z, by simp, fun _ _ => by simp⟩
theorem G_base_variable (a : ν) : place_type_measure_minkowski_constructions φ 1 (φ a) := ⟨.X a, by simp, fun _ _ => by simp⟩
theorem mono (h : place_type_measure_minkowski_constructions φ b f) (hb : b ≤ b' := by norm_num) : place_type_measure_minkowski_constructions φ b' f := let ⟨P, h1, h2⟩ := h; ⟨P, h1.trans hb, h2⟩
theorem congr (h : place_type_measure_minkowski_constructions φ b f) (e : ∀ v ∈ reduction_structure_residue_map_module_structure g, f' v = f v) : place_type_measure_minkowski_constructions φ b f' :=
  let ⟨P, h1, h2⟩ := h; ⟨P, h1, fun v ratio_le_sum_cross => (e v ratio_le_sum_cross).trans (h2 v ratio_le_sum_cross)⟩
theorem add (h : place_type_measure_minkowski_constructions φ b f) (h' : place_type_measure_minkowski_constructions φ b f') : place_type_measure_minkowski_constructions φ b fun v => f v + f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h3), fun v ratio_le_sum_cross => by rw [map_add, ← h2 v ratio_le_sum_cross, ← h4 v ratio_le_sum_cross]⟩
theorem mul (h : place_type_measure_minkowski_constructions φ b f) (h' : place_type_measure_minkowski_constructions φ b' f') : place_type_measure_minkowski_constructions φ (b + b') fun v => f v * f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P * Q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h3), fun v ratio_le_sum_cross => by rw [map_mul, ← h2 v ratio_le_sum_cross, ← h4 v ratio_le_sum_cross]⟩
theorem mu_smul (z : ℂ) (h : place_type_measure_minkowski_constructions φ b f) : place_type_measure_minkowski_constructions φ b fun v => z * f v := ((const z : place_type_measure_minkowski_constructions φ 0 _).mul h).mono (by omega)
theorem int_neg_primrec (h : place_type_measure_minkowski_constructions φ b f) : place_type_measure_minkowski_constructions φ b fun v => -f v := (h.mu_smul (-1)).congr fun _ _ => by ring
theorem sub_2 (h : place_type_measure_minkowski_constructions φ b f) (h' : place_type_measure_minkowski_constructions φ b f') : place_type_measure_minkowski_constructions φ b fun v => f v - f' v := (h.add h'.int_neg_primrec).congr fun _ _ => by ring
theorem G_sum {ι : Type} (s : Finset ι) {F : ι → upper_triangle_function g → ℂ} (h : ∀ i, place_type_measure_minkowski_constructions φ b (F i)) : place_type_measure_minkowski_constructions φ b fun v => ∑ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).congr fun _ _ => by simp
  | insert a s ha ih => exact ((h a).add ih).congr fun _ _ => Finset.sum_insert ha
theorem prod_2 {ι : Type} (s : Finset ι) {F : ι → upper_triangle_function g → ℂ} (h : ∀ i, place_type_measure_minkowski_constructions φ b (F i)) :
    place_type_measure_minkowski_constructions φ (s.card * b) fun v => ∏ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 1).congr fun _ _ => by simp
  | insert a s ha ih =>
    exact (((h a).mul ih).mono (by rw [Finset.card_insert_of_notMem ha]; nlinarith)).congr fun _ _ => Finset.prod_insert ha
theorem det {n : Type} [Fintype n] [DecidableEq n] {A : upper_triangle_function g → Matrix n n ℂ} (h : ∀ i j, place_type_measure_minkowski_constructions φ b fun v => A v i j) :
    place_type_measure_minkowski_constructions φ (Fintype.card n * b) fun v => (A v).det :=
  (G_sum Finset.univ fun σ : Equiv.Perm n => (prod_2 Finset.univ fun i => h (σ i) i).mu_smul ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr
    fun _ _ => Matrix.det_apply' _
theorem rename {ν' : Type} {φ' : ν' → upper_triangle_function g → ℂ} (e : ν → ν') (he : ∀ a, φ' (e a) = φ a) (h : place_type_measure_minkowski_constructions φ b f) : place_type_measure_minkowski_constructions φ' b f :=
  let ⟨P, h1, h2⟩ := h
  ⟨MvPolynomial.rename e P, (MvPolynomial.totalDegree_rename_le _ _).trans h1, fun v ratio_le_sum_cross => by
    rw [h2 v ratio_le_sum_cross, MvPolynomial.eval_rename]; congr 2; funext a; simp [he]⟩
end place_type_measure_minkowski_constructions

namespace P
def bounded_growth_subalgebra (weighted_step_sum : analytic_framework_hypotheses) (g : ℕ) : Subalgebra ℂ (analytic_group_data g → ℂ) where
  carrier := {F | test_data F}
  mul_mem' a b := ((weighted_step_sum g).2.2.1 _ _ a b).2
  add_mem' a b := ((weighted_step_sum g).2.2.1 _ _ a b).1
  algebraMap_mem' z := (weighted_step_sum g).1 z
section
variable (weighted_step_sum : analytic_framework_hypotheses)
include weighted_step_sum
theorem const_satisfies_growth (z : ℂ) : test_data fun _ : analytic_group_data g => z := (weighted_step_sum g).1 z
theorem const_one_is_polynomial : test_data (1 : analytic_group_data g → ℂ) := (weighted_step_sum g).1 1
theorem linear_form_is_polynomial (w : analytic_group_data g) : test_data fun u => u ⬝ᵥ w := ((weighted_step_sum g).2.1 w).1
theorem character_is_polynomial (w : analytic_group_data g) : test_data (int_mv_polynomial_eval w) := ((weighted_step_sum g).2.1 w).2
theorem coordinate_projection_is_polynomial_theta_series_analytic_framework (i : Fin g) : test_data fun u : analytic_group_data g => u i := by simpa using linear_form_is_polynomial weighted_step_sum (Pi.single i 1)
theorem moderate_growth_mul {F F' : analytic_group_data g → ℂ} (h : test_data F) (h' : test_data F') : test_data fun u => F u * F' u := (bounded_growth_subalgebra weighted_step_sum g).mul_mem h h'
theorem moderate_growth_add {F F' : analytic_group_data g → ℂ} (h : test_data F) (h' : test_data F') : test_data fun u => F u + F' u := (bounded_growth_subalgebra weighted_step_sum g).add_mem h h'
theorem poly_fun_sub_is_polynomial {F F' : analytic_group_data g → ℂ} (h : test_data F) (h' : test_data F') : test_data fun u => F u - F' u := (bounded_growth_subalgebra weighted_step_sum g).sub_mem h h'
theorem moderate_growth_pow {F : analytic_group_data g → ℂ} (h : test_data F) (k : ℕ) : test_data fun u => F u ^ k := (bounded_growth_subalgebra weighted_step_sum g).pow_mem h k
theorem poly_fun_finset_sum_is_polynomial {ι : Type} (s : Finset ι) {F : ι → analytic_group_data g → ℂ} (h : ∀ i, test_data (F i)) : test_data fun u => ∑ i ∈ s, F i u := by
  have : test_data (∑ i ∈ s, F i) := (bounded_growth_subalgebra weighted_step_sum g).sum_mem fun i _ => h i
  convert this using 2; simp
theorem matrix_coefficient_is_polynomial (M : ℕ) (v : upper_triangle_function g) (i : Fin g) : test_data (projected_coordinate M v i) := linear_form_is_polynomial weighted_step_sum fun j => (theta_matrix_first_moment M v)⁻¹ j i
theorem member_implies_in_span {v : upper_triangle_function g} (h : v ∈ reduction_structure_residue_map_module_structure g) : v ∈ transcendence_flatness_framework g := (weighted_step_sum g).2.2.2.1 h
theorem coeff_function_is_polynomial (M : ℕ) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : mu_axioms (theta_shifted_by_characteristic M c) := ((weighted_step_sum g).2.2.2.2.2.2.2 M c 0).1
theorem weighted_sum_is_polynomial {M : ℕ} (hM : delta_integrality_condition g M) (k : Fin g → ℤ) (c : fin_g_coproduct g → ℕ) : mu_axioms (relation_data_fast_growing_bounds_algebraic M k c) :=
  (weighted_step_sum g).2.2.2.2.2.2.1 _ _ _ (by
    have : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) hM.1
    have := Nat.le_of_dvd this hM.2
    omega)
variable {μ : (analytic_group_data g → ℂ) → upper_triangle_function g → ℂ} (hμ : mu_axioms μ) {v : upper_triangle_function g} (ratio_le_sum_cross : v ∈ transcendence_flatness_framework g)
include hμ
omit weighted_step_sum in
theorem mu_axioms.mu_smul (z : ℂ) (F : analytic_group_data g → ℂ) : μ (fun u => z * F u) v = z * μ F v := hμ.smul z F v
include ratio_le_sum_cross
omit weighted_step_sum in
theorem mu_axioms.add' {F F' : analytic_group_data g → ℂ} (h : test_data F) (h' : test_data F') : μ (fun u => F u + F' u) v = μ F v + μ F' v :=
  hμ.add F F' h h' v ratio_le_sum_cross
theorem mu_axioms.sub' {F F' : analytic_group_data g → ℂ} (h : test_data F) (h' : test_data F') : μ (fun u => F u - F' u) v = μ F v - μ F' v := by
  have := hμ.add' ratio_le_sum_cross (poly_fun_sub_is_polynomial weighted_step_sum h h') h'
  simp only [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm
theorem mu_axioms.G_sum {ι : Type} (s : Finset ι) (z : ι → ℂ) {F : ι → analytic_group_data g → ℂ} (h : ∀ i, test_data (F i)) :
    μ (fun u => ∑ i ∈ s, z i * F i u) v = ∑ i ∈ s, z i * μ (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hμ.mu_smul (v := v) 0 fun _ => 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hμ.add' ratio_le_sum_cross (moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) (h a)) (poly_fun_finset_sum_is_polynomial weighted_step_sum s fun i => moderate_growth_mul weighted_step_sum (const_satisfies_growth weighted_step_sum _) (h i)), ih, hμ.mu_smul]
end

theorem matrix_entry_symmetry (M : ℕ) (v : upper_triangle_function g) (i j : Fin g) : place_product_bound M v j i = place_product_bound M v i j := by
  have h : (mul_mem_pow_subgroup M v)ᵀ = mul_mem_pow_subgroup M v := by ext i j; simp [mul_mem_pow_subgroup, mul_comm]
  have : (place_product_bound M v)ᵀ = place_product_bound M v := by simp [place_product_bound, transpose_mul, h, Matrix.mul_assoc]
  exact congrFun (congrFun this i) j

def auxiliary_sequence_data (F : ℕ → ℂ → ℂ) (n : ℕ) : Prop := ∀ k < n, ∀ x, HasDerivAt (F k) (F (k + 1) x) x

theorem half_plane_around_point {G G' : ℕ → ℂ → ℂ} (h : auxiliary_sequence_data G 3) (h' : auxiliary_sequence_data G' 3) (i j : ℕ) (s ε t : ℂ) (hi : i < 3 := by norm_num)
    (hj : j < 3 := by norm_num) : HasDerivAt (fun t => G i ((s + t) / 2) * G' j ((s + ε * t) / 2))
      ((G (i + 1) ((s + t) / 2) * G' j ((s + ε * t) / 2) + ε * (G i ((s + t) / 2) * G' (j + 1) ((s + ε * t) / 2))) / 2) t := by
  have a := (h i hi ((s + t) / 2)).comp t (((hasDerivAt_id t).const_add s).div_const 2)
  have b := (h' j hj ((s + ε * t) / 2)).comp t ((((hasDerivAt_id t).const_mul ε).const_add s).div_const 2)
  refine HasDerivAt.congr_deriv (a.mul b) ?_
  simp only [Function.comp, id]; ring

theorem singletons_iInf {D : Type} [Fintype D] {z : D → ℂ} {F F' : ℂ → ℂ} {P P' : D → ℂ → ℂ} (e : ∀ x, F x = ∑ d, z d * P d x)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hP : ∀ d x, HasDerivAt (P d) (P' d x) x) (x : ℂ) : F' x = ∑ d, z d * P' d x :=
  (hF x).unique (by rw [funext e]; exact HasDerivAt.fun_sum fun d _ => (hP d x).const_mul (z d))

theorem F_b_relation {D : Type} [Fintype D] (z : D → ℂ) {a b : ℕ → ℂ → ℂ} {G G' : D → ℕ → ℂ → ℂ} (K : ℂ) (ha : auxiliary_sequence_data a 4)
    (hb : auxiliary_sequence_data b 4) (hG : ∀ d, auxiliary_sequence_data (G d) 3) (hG' : ∀ d, auxiliary_sequence_data (G' d) 3) (index_three : b 0 0 = 1) (box_scalar_multiple : b 2 0 = 0)
    (e : ∀ s t, a 0 s * b 0 t * K = ∑ d, z d * (G d 0 ((s + t) / 2) * G' d 0 ((s + -1 * t) / 2))) :
    a 2 0 * K = ∑ d, z d * (G d 1 0 * G' d 1 0) ∧ a 3 0 * K = ∑ d, z d * ((G d 2 0 * G' d 1 0 + G d 1 0 * G' d 2 0) / 2) ∧
      a 4 0 * K = ∑ d, z d * ((G d 3 0 * G' d 1 0 + 2 * (G d 2 0 * G' d 2 0) + G d 1 0 * G' d 3 0) / 4) := by
  have doubled_fin := fun s => singletons_iInf (singletons_iInf (e s) (fun t => ((hb 0 (by norm_num) t).const_mul _).mul_const K)
    fun d t => half_plane_around_point (hG d) (hG' d) 0 0 s (-1) t) (fun t => ((hb 1 (by norm_num) t).const_mul _).mul_const K)
    (fun d t => ((half_plane_around_point (hG d) (hG' d) 1 0 s (-1) t).fun_add ((half_plane_around_point (hG d) (hG' d) 0 1 s (-1) t).const_mul _)).div_const 2) 0
  have eisenstein_lambert_series : ∀ s, a 0 s * K = ∑ d, z d * (G d 0 ((0 + s) / 2) * G' d 0 ((0 + 1 * s) / 2)) := fun s => by
    simpa [index_three] using e s 0
  have A := fun k hk s => (ha k hk s).mul_const K
  have s_unit_equation_bound := singletons_iInf (singletons_iInf eisenstein_lambert_series (A 0 (by norm_num)) fun d t => half_plane_around_point (hG d) (hG' d) 0 0 0 1 t) (A 1 (by norm_num))
    fun d t => ((half_plane_around_point (hG d) (hG' d) 1 0 0 1 t).fun_add ((half_plane_around_point (hG d) (hG' d) 0 1 0 1 t).const_mul _)).div_const 2
  have O : ∀ s, a 2 s * K = ∑ d, z d * (G d 1 ((0 + s) / 2) * G' d 1 ((0 + 1 * s) / 2)) := fun s => by
    have h1 := doubled_fin s
    have h2 := s_unit_equation_bound s
    simp only [zero_add, one_add_one_eq_two, box_scalar_multiple, mul_zero, zero_mul, add_zero, one_mul] at h1 h2 ⊢
    rw [h2, ← sub_zero (∑ d, _), h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have ideal_witness_finite_set_property := singletons_iInf O (A 2 (by norm_num)) fun d t => half_plane_around_point (hG d) (hG' d) 1 1 0 1 t
  have linear_map_algebraic_identities := singletons_iInf ideal_witness_finite_set_property (A 3 (by norm_num))
    (fun d t => ((half_plane_around_point (hG d) (hG' d) 2 1 0 1 t).fun_add ((half_plane_around_point (hG d) (hG' d) 1 2 0 1 t).const_mul _)).div_const 2) 0
  refine ⟨by simpa using O 0, by simpa using ideal_witness_finite_set_property 0, linear_map_algebraic_identities.trans (Finset.sum_congr rfl fun d _ => ?_)⟩
  simp only [zero_add, mul_zero, zero_div, one_mul]; ring

def probability_x (a b : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => a 0 x * b 0 x
  | 1, x => a 1 x * b 0 x + a 0 x * b 1 x
  | 2, x => a 2 x * b 0 x + 2 * (a 1 x * b 1 x) + a 0 x * b 2 x
  | _ + 3, x => a 3 x * b 0 x + 3 * (a 2 x * b 1 x) + 3 * (a 1 x * b 2 x) + a 0 x * b 3 x
theorem auxiliary_sequence_data.probability_x {a b : ℕ → ℂ → ℂ} (ha : auxiliary_sequence_data a 4) (hb : auxiliary_sequence_data b 4) : auxiliary_sequence_data (probability_x a b) 3 := by
  intro k hk x
  have m := fun i j (hi : i < 4) (hj : j < 4) => (ha i hi x).fun_mul (hb j hj x)
  interval_cases k
  · exact m 0 0 (by norm_num) (by norm_num)
  · refine HasDerivAt.congr_deriv ((m 1 0 (by norm_num) (by norm_num)).fun_add (m 0 1 (by norm_num) (by norm_num))) ?_
    simp only [P.probability_x]; ring
  · refine HasDerivAt.congr_deriv (((m 2 0 (by norm_num) (by norm_num)).fun_add ((m 1 1 (by norm_num) (by norm_num)).const_mul 2)).fun_add
      (m 0 2 (by norm_num) (by norm_num))) ?_
    simp only [P.probability_x]; ring

def gauss_weighted_transform (h T : ℂ) (f : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => exp (-h * x ^ 2 / 2) * f 0 x / T
  | 1, x => exp (-h * x ^ 2 / 2) * (f 1 x - h * x * f 0 x) / T
  | 2, x => exp (-h * x ^ 2 / 2) * (f 2 x - 2 * h * x * f 1 x + (h ^ 2 * x ^ 2 - h) * f 0 x) / T
  | 3, x => exp (-h * x ^ 2 / 2) * (f 3 x - 3 * h * x * f 2 x + 3 * (h ^ 2 * x ^ 2 - h) * f 1 x +
      (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 0 x) / T
  | _ + 4, x => exp (-h * x ^ 2 / 2) * (f 4 x - 4 * h * x * f 3 x + 6 * (h ^ 2 * x ^ 2 - h) * f 2 x +
      4 * (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 1 x + (h ^ 4 * x ^ 4 - 6 * h ^ 3 * x ^ 2 + 3 * h ^ 2) * f 0 x) / T
theorem auxiliary_sequence_data.gauss_weighted_transform (h T : ℂ) {f : ℕ → ℂ → ℂ} (hf : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x) : auxiliary_sequence_data (gauss_weighted_transform h T f) 4 := by
  intro k hk x
  have e := (((hasDerivAt_pow 2 x).const_mul (-h)).div_const 2).cexp
  have x1 := fun c : ℂ => (hasDerivAt_id' x).const_mul c
  have C0prime_lower_bound := ((hasDerivAt_pow 2 x).const_mul (h ^ 2)).sub_const h
  have n0_cubed_le_n := (x1 (3 * h ^ 2)).fun_sub ((hasDerivAt_pow 3 x).const_mul (h ^ 3))
  interval_cases k
  · refine HasDerivAt.congr_deriv ((e.fun_mul (hf 0 x)).div_const T) ?_
    simp only [P.gauss_weighted_transform]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((hf 1 x).fun_sub ((x1 h).fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.gauss_weighted_transform]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul (((hf 2 x).fun_sub ((x1 (2 * h)).fun_mul (hf 1 x))).fun_add (C0prime_lower_bound.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.gauss_weighted_transform]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((((hf 3 x).fun_sub ((x1 (3 * h)).fun_mul (hf 2 x))).fun_add
      ((C0prime_lower_bound.const_mul 3).fun_mul (hf 1 x))).fun_add (n0_cubed_le_n.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.gauss_weighted_transform]; push_cast; ring

end P
end approximation_growth_bounds
