import Proofs.approximation_growth_bounds
import Proofs.analytic_derivative_tools

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace approximation_growth_bounds.analysis_matrix_tools
open Finset Matrix zero_count_main zero_count_main.A
open scoped ContDiff Real
variable {ι : Type} {L L' : List (expressible_with_equality_constraint ι)} {D D' : ℕ} {f f' : complex_valued_function ι}

theorem constant_function_is_bounded_analysis_matrix_tools (D : ℕ) (z : ℂ) : re_im_in_power_of_W L D fun _ => z := ⟨const_mem_WL_pow _, const_mem_WL_pow _⟩
theorem lattice_element_is_bounded {u : expressible_with_equality_constraint ι} (h : u ∈ W L ^ D) : re_im_in_power_of_W L D fun x => (u x : ℂ) := ⟨h, const_mem_WL_pow 0⟩
theorem degree_monotonicity_analysis_matrix_tools (h : re_im_in_power_of_W L D f) (hD : D ≤ D') : re_im_in_power_of_W L D' f := ⟨up hD h.1, up hD h.2⟩
theorem lattice_extension (hL : ∀ u ∈ L, u ∈ L') (h : re_im_in_power_of_W L D f) : re_im_in_power_of_W L' D f := ⟨sub_2 hL h.1, sub_2 hL h.2⟩
theorem sum_of_bounded_functions (h : re_im_in_power_of_W L D f) (h' : re_im_in_power_of_W L D f') : re_im_in_power_of_W L D fun x => f x + f' x := ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
theorem negation_of_bounded_function (h : re_im_in_power_of_W L D f) : re_im_in_power_of_W L D fun x => -f x := ⟨neg_mem h.1, neg_mem h.2⟩
theorem product_of_bounded_functions_analysis_matrix_tools (h : re_im_in_power_of_W L D f) (h' : re_im_in_power_of_W L D' f') : re_im_in_power_of_W L (D + D') fun x => f x * f' x :=
  ⟨Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_re _ _) (sub_mem (A.mul_mem_weierstrass_pow h.1 h'.1) (A.mul_mem_weierstrass_pow h.2 h'.2)),
    Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_im _ _) (add_mem (A.mul_mem_weierstrass_pow h.1 h'.2) (A.mul_mem_weierstrass_pow h.2 h'.1))⟩
theorem scalar_mult_of_bounded_function (z : ℂ) (h : re_im_in_power_of_W L D f) : re_im_in_power_of_W L D fun x => z * f x := degree_monotonicity_analysis_matrix_tools (product_of_bounded_functions_analysis_matrix_tools (constant_function_is_bounded_analysis_matrix_tools 0 z) h) (zero_add D).le

theorem finite_sum_of_bounded_functions {κ : Type} (s : Finset κ) {F : κ → complex_valued_function ι} (h : ∀ i, re_im_in_power_of_W L D (F i)) : re_im_in_power_of_W L D fun x => ∑ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact constant_function_is_bounded_analysis_matrix_tools D 0
  | cons a s _ ih => simp only [sum_cons]; exact sum_of_bounded_functions (h a) ih

theorem finite_product_of_bounded_functions {κ : Type} (s : Finset κ) {F : κ → complex_valued_function ι} (h : ∀ i, re_im_in_power_of_W L D (F i)) :
    re_im_in_power_of_W L (s.card * D) fun x => ∏ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact constant_function_is_bounded_analysis_matrix_tools _ 1
  | cons a s _ ih => simp only [prod_cons, card_cons]; exact degree_monotonicity_analysis_matrix_tools (product_of_bounded_functions_analysis_matrix_tools (h a) ih) (by rw [add_one_mul, add_comm])

theorem matrix_product_entry_bounded {l m n : Type} [Fintype m] {P : (ι → ℝ) → Matrix l m ℂ} {Q : (ι → ℝ) → Matrix m n ℂ}
    (h : ∀ i j, re_im_in_power_of_W L D fun x => P x i j) (h' : ∀ i j, re_im_in_power_of_W L D' fun x => Q x i j) (i : l) (j : n) :
    re_im_in_power_of_W L (D + D') fun x => (P x * Q x) i j := by
  simp only [Matrix.mul_apply]
  exact finite_sum_of_bounded_functions _ fun k => product_of_bounded_functions_analysis_matrix_tools (h i k) (h' k j)

section
variable {n : Type} [Fintype n] [DecidableEq n] {P : (ι → ℝ) → Matrix n n ℂ}

theorem determinant_bounded (h : ∀ i j, re_im_in_power_of_W L D fun x => P x i j) : re_im_in_power_of_W L (Fintype.card n * D) fun x => (P x).det := by
  simp only [det_apply']
  exact finite_sum_of_bounded_functions _ fun σ => scalar_mult_of_bounded_function _ (finite_product_of_bounded_functions _ fun i => h _ i)

theorem adjugate_entry_bounded (h : ∀ i j, re_im_in_power_of_W L D fun x => P x i j) (i j : n) : re_im_in_power_of_W L (Fintype.card n * D) fun x => (P x).adjugate i j := by
  simp only [adjugate_apply]
  refine determinant_bounded fun a b => ?_
  rcases eq_or_ne a j with rfl | e
  · simp only [updateRow_self]; exact constant_function_is_bounded_analysis_matrix_tools _ _
  · simp only [updateRow_ne e]; exact h a b
end

theorem theta_function_bounded {g : ℕ} (p : derivation_on_polynomial_ring g) : re_im_in_power_of_W (analytic_coordinate_subalgebra g) 3 fun t => sign_of_bool t p :=
  sum_of_bounded_functions (lattice_element_is_bounded (up (by norm_num) (power_bound_by_prime_power (scaled_in_ideal_level_one (.inl p)))))
    (product_of_bounded_functions_analysis_matrix_tools (lattice_element_is_bounded (sub_2 (List.subset_append_right _ (pade_approximation_main g)) (character_in_algebra_cube p.1.1 p.1.2))) (constant_function_is_bounded_analysis_matrix_tools 0 _))

theorem exponential_of_theta_bounded {g : ℕ} (p : derivation_on_polynomial_ring g) : re_im_in_power_of_W (analytic_coordinate_subalgebra g) 7 fun t => Complex.exp (2 * π * Complex.I * sign_of_bool t p) := by
  simp only [sign_of_bool, off_diag_param, cexp_cayley_transform_identity]
  have a : re_im_in_power_of_W (analytic_coordinate_subalgebra g) 1 fun t => 1 + Complex.I * (t (.inl p) : ℝ) :=
    sum_of_bounded_functions (constant_function_is_bounded_analysis_matrix_tools 1 1) (scalar_mult_of_bounded_function _ (lattice_element_is_bounded ((pow_one (W _)).ge (co_in_cone _))))
  have w : re_im_in_power_of_W (analytic_coordinate_subalgebra g) 1 fun t => (((1 + t (.inl p) * t (.inl p))⁻¹ : ℝ) : ℂ) :=
    lattice_element_is_bounded (power_bound_by_prime_power (period_matrix_col0 (List.mem_append_right _ (fintype_map_membership (fun l (t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) => (1 + t l * t l)⁻¹) (.inl p)))))
  have e : re_im_in_power_of_W (analytic_coordinate_subalgebra g) 1 fun t => ((Real.exp (-(2 * π) * point_y_coordinate p.1.1 p.1.2 t) : ℝ) : ℂ) :=
    lattice_element_is_bounded (period_matrix_col0 (fintype_map_membership (fun (p : derivation_on_polynomial_ring g) t => Real.exp (-(2 * π) * point_y_coordinate p.1.1 p.1.2 t)) p))
  have q := product_of_bounded_functions_analysis_matrix_tools (product_of_bounded_functions_analysis_matrix_tools a a) w
  exact product_of_bounded_functions_analysis_matrix_tools (product_of_bounded_functions_analysis_matrix_tools q q) e

variable [Fintype ι]

theorem bounded_implies_smooth_analysis_matrix_tools (hL : ∀ f ∈ L, ContDiff ℝ ω f) (h : re_im_in_power_of_W L D f) : ContDiff ℝ ω f := contDiff_of_re_im (member_implies_contdiff hL h.1) (member_implies_contdiff hL h.2)

variable [DecidableEq ι]

theorem monotonicity_of_relation_in_D (h : list_is_alpha_good D L) (hD : D ≤ D') : list_is_alpha_good D' L := fun f hf => ⟨(h f hf).1, fun j => up hD ((h f hf).2 j)⟩

theorem relation_decomposition_with_shift (h_degree_bound_4 : degree_bound_closure_properties_approximation_growth_bounds) (h : re_im_in_power_of_W L D f) (hL : list_is_alpha_good D' L) : smooth_complex_function f ∧ ∀ j, re_im_in_power_of_W L (D + D') (partial_derivative_complex j f) :=
  ((h_degree_bound_4 ι L D 0 f 0).2.2.1 h).2.2.2.2.2 D' hL

theorem extend_set_with_inverse_relation (adj : list_extension_degree_bound) (h_degree_bound_4 : degree_bound_closure_properties_approximation_growth_bounds) {c B : ℕ} (hB : 16 ≤ B) (hD : D ≤ B) (h : re_im_in_power_of_W L D f) (h0 : ∀ x, f x ≠ 0)
    (hL : list_is_alpha_good D L) (hK : bounded_degree_property_approximation_growth_bounds L c B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (re_im_in_power_of_W L' 1 fun x => (f x)⁻¹) ∧ list_is_alpha_good (2 + (D + D)) L' ∧ bounded_degree_property_approximation_growth_bounds L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := (h_degree_bound_4 ι L (2 + (D + D)) 0 0 0).2.2.2.2 Unit fun _ x => (f x)⁻¹
  have d := relation_decomposition_with_shift h_degree_bound_4 h hL
  have sum_is_type_fn : smooth_complex_function fun x => (f x)⁻¹ := fun k => (d.1 k).inv h0
  obtain ⟨B, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
  refine ⟨L', a2, a3 (), a_le_t_minus_invR_times_J_with_Q (monotonicity_of_relation_in_D hL (by omega)) fun _ => ⟨sum_is_type_fn, fun j => ?_⟩,
    adj ι L L' c _ Unit _ (fun _ k => k.casesOn (fun _ => -1) fun k => k.casesOn f fun _ _ => 0) hB hK
      (fun u hu => (hL u hu).1) (by simp) (fun _ => sum_is_type_fn) (fun _ k => ?_) (fun _ x => ?_) (fun _ => ?_) a1⟩
  · rw [show partial_derivative_complex j (fun x => (f x)⁻¹) = _ from funext fun x => fderiv_inverse_analysis_matrix_tools ((d.1 1).differentiable one_ne_zero x) (h0 x)]
    exact scalar_mult_of_bounded_function _ (product_of_bounded_functions_analysis_matrix_tools (product_of_bounded_functions_analysis_matrix_tools (a3 ()) (a3 ())) (lattice_extension a2 (d.2 j)))
  · rcases k with _ | _ | k
    exacts [constant_function_is_bounded_analysis_matrix_tools _ _, degree_monotonicity_analysis_matrix_tools h hD, constant_function_is_bounded_analysis_matrix_tools _ _]
  · simp [sum_range_succ', h0 x]
  · exact dense_univ.mono fun x _ => by simp [sum_range_succ', h0 x]

end approximation_growth_bounds.analysis_matrix_tools
