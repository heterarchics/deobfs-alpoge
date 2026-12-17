import Proofs.analytic_matrix_cocycle
import Proofs.good_uniformization_hypotheses

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution.boundary_growth_and_weight_bounds
open Complex Filter Topology Metric Set matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses

lemma cocycle_ray_open : IsOpen bounded_coefficient_condition_bounded_growth_radical := isOpen_lt continuous_const continuous_im
lemma imaginary_unit_in_set_boundary_growth_and_weight_bounds : I ∈ bounded_coefficient_condition_bounded_growth_radical := by simp [bounded_coefficient_condition_bounded_growth_radical]
lemma norm_sq_of_bounded_degree (u : ℂ) : ‖u + I‖ ^ 2 = u.re ^ 2 + (u.im + 1) ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]; simp; ring
lemma lam_ge_1 {u : ℂ} (h : u ∈ bounded_coefficient_condition_bounded_growth_radical) : 1 ≤ entropy_bound_function u := by
  have : 0 < u.im := h
  rw [entropy_bound_function, le_div_iff₀ this, norm_sq_of_bounded_degree]; nlinarith [sq_nonneg u.re]
lemma tau_coefficient_quadratic_bound {u : ℂ} (a : |u.re| ≤ 1) (b : 1 / 2 ≤ u.im) : entropy_bound_function u ≤ 13 * u.im := by
  rw [entropy_bound_function, div_le_iff₀ (by linarith), norm_sq_of_bounded_degree]; nlinarith [abs_le.1 a]

theorem inverse_bound_via_exponential (unit_shift_lemma : analytic_image_bound) : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F bounded_coefficient_condition_bounded_growth_radical → (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, F u ≠ 0) →
    (∃ (C : ℝ) (c : ℕ), ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖F u‖ ≤ C * entropy_bound_function u ^ c) →
      ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖⁻¹ ≤ C * Real.exp (C * u.im) := by
  rintro F hF h0 ⟨C, c, hC⟩
  have sh : ∀ w ∈ bounded_coefficient_condition_bounded_growth_radical, w + I / 2 ∈ bounded_coefficient_condition_bounded_growth_radical := fun w (h : 0 < w.im) => by
    change 0 < (w + I / 2).im
    simp; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |C| * 2 ^ c + 1 := ⟨_, rfl⟩
  have A1 : 1 ≤ A := by rw [hA]; exact le_add_of_nonneg_left (by positivity)
  have n1 : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, 1 ≤ (‖u + I‖ ^ 2) ^ c := fun u (h : 0 < u.im) =>
    one_le_pow₀ (by rw [norm_sq_of_bounded_degree]; nlinarith [sq_nonneg u.re])
  have nd : ∀ u : ℂ, ‖A * ((u + I) ^ 2) ^ c‖ = A * (‖u + I‖ ^ 2) ^ c := fun u => by
    rw [norm_mul, norm_pow, norm_pow, norm_real, Real.norm_of_nonneg (by linarith)]
  have d1 : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, 1 ≤ ‖A * ((u + I) ^ 2) ^ c‖ := fun u h => by rw [nd]; exact one_le_mul_of_one_le_of_one_le A1 (n1 u h)
  have d0 : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, A * ((u + I) ^ 2) ^ c ≠ 0 := fun u h => norm_pos_iff.1 (one_pos.trans_le (d1 u h))
  let G : ℂ → ℂ := fun w => F (w + I / 2) / (A * ((w + I / 2 + I) ^ 2) ^ c)
  have cone_membership_divisibility : DifferentiableOn ℂ G bounded_coefficient_condition_bounded_growth_radical := (hF.comp (by fun_prop) sh).div (by fun_prop) fun w h => d0 _ (sh w h)
  have h_main_conjunction : ∀ w ∈ bounded_coefficient_condition_bounded_growth_radical, ‖G w‖ < 1 := fun w h => by
    have k : entropy_bound_function (w + I / 2) ≤ 2 * ‖w + I / 2 + I‖ ^ 2 := by
      have : 0 < w.im := h
      rw [entropy_bound_function, div_le_iff₀ (sh w h), show (w + I / 2).im = w.im + 1 / 2 by simp]
      nlinarith [sq_nonneg ‖w + I / 2 + I‖]
    have p := pow_le_pow_left₀ (zero_le_one.trans (lam_ge_1 (sh w h))) k c
    rw [norm_div, div_lt_one (one_pos.trans_le (d1 _ (sh w h))), nd, hA, add_mul, mul_assoc, ← mul_pow]
    refine ((hC _ (sh w h)).trans (mul_le_mul (le_abs_self C) p (pow_nonneg (zero_le_one.trans (lam_ge_1 (sh w h))) c)
      (abs_nonneg C))).trans_lt (lt_add_of_pos_right _ ?_)
    linarith [n1 _ (sh w h)]
  haveI := (convex_halfSpace_im_gt 0).contractibleSpace ⟨I, imaginary_unit_in_set_boundary_growth_and_weight_bounds⟩
  obtain ⟨l, cl, el⟩ := exists_continuousOn_eqOn_exp_comp (U := bounded_coefficient_condition_bounded_growth_radical)
    (inferInstanceAs (SimplyConnectedSpace {c : ℂ | 0 < c.im})) cocycle_ray_open cone_membership_divisibility.continuousOn (by
      rintro ⟨w, h, e⟩
      exact div_ne_zero (h0 _ (sh w h)) (d0 _ (sh w h)) e)
  have dl : DifferentiableOn ℂ l bounded_coefficient_condition_bounded_growth_radical := fun w h => (HasDerivAt.of_comp_left (cl.continuousAt (cocycle_ray_open.mem_nhds h))
    (hasDerivAt_exp _) (cone_membership_divisibility.differentiableAt (cocycle_ray_open.mem_nhds h)).hasDerivAt (exp_ne_zero _)
      (el.eventuallyEq_of_mem (cocycle_ray_open.mem_nhds h))).differentiableAt.differentiableWithinAt
  have coordinate_cell : ∀ w ∈ bounded_coefficient_condition_bounded_growth_radical, ‖G w‖ = Real.exp (l w).re := fun w h => by rw [← el h]; exact norm_exp _
  have star_pair_index : ∀ w ∈ bounded_coefficient_condition_bounded_growth_radical, (l w).re < 0 := fun w h => Real.exp_lt_one_iff.1 (coordinate_cell w h ▸ h_main_conjunction w h)
  have im : ∀ z : ℂ, (-I * z).im = -z.re := fun z => by simp
  refine ⟨13 * -(l I).re + 1, fun u a b => ?_⟩
  have i_two_ge_one : (u - I / 2).im = u.im - 1 / 2 := by simp
  have w : u - I / 2 ∈ bounded_coefficient_condition_bounded_growth_radical := by change 0 < (u - I / 2).im; linarith
  have k := (unit_shift_lemma (fun w => -I * l w) (dl.const_mul _) (fun w h => by
    change 0 < (-I * l w).im; rw [im]; exact neg_pos.2 (star_pair_index w h)) _ w).2
  have matrix_right_inverse := (im_le_norm _).trans k
  have matrix_left_inverse := tau_coefficient_quadratic_bound (u := u - I / 2) (by simpa using a) (by linarith)
  rw [sub_im, conj_im, im, im] at matrix_right_inverse
  have p := neg_pos.2 (star_pair_index I imaginary_unit_in_set_boundary_growth_and_weight_bounds)
  have e := coordinate_cell _ w
  simp only [G, sub_add_cancel] at e
  rw [norm_div, div_eq_iff (norm_ne_zero_iff.2 (d0 u (one_pos.trans_le b)))] at e
  calc ‖F u‖⁻¹ ≤ (Real.exp (l (u - I / 2)).re)⁻¹ := inv_anti₀ (Real.exp_pos _)
        (e ▸ le_mul_of_one_le_right (Real.exp_pos _).le (d1 u (one_pos.trans_le b)))
    _ ≤ Real.exp ((13 * -(l I).re + 1) * u.im) := by
        rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by nlinarith)
    _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)

lemma finsupp_of_fin_function {F : ℂ → ℂ} (h : ∃ (C : ℝ) (c : ℕ), ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖F u‖ ≤ C * entropy_bound_function u ^ c) : has_exponential_bound F := by
  obtain ⟨C, c, h⟩ := h
  refine ⟨|C| + 13 * c, fun u a b => (h u (one_pos.trans_le b)).trans ?_⟩
  have kappa_injective := zero_le_one.trans (lam_ge_1 (u := u) (one_pos.trans_le b))
  refine mul_le_mul ((le_abs_self C).trans (le_add_of_nonneg_right (by positivity))) ?_ (pow_nonneg kappa_injective c) (by positivity)
  refine (pow_le_pow_left₀ kappa_injective ((tau_coefficient_quadratic_bound a (by linarith)).trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _))) c).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by nlinarith [abs_nonneg C])

lemma class_a_quotient_bound {F G : ℂ → ℂ} (h : has_exponential_bound F)
    (k : ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖G u‖⁻¹ ≤ C * Real.exp (C * u.im)) : has_exponential_bound fun u => F u / G u := by
  obtain ⟨A, h⟩ := h
  obtain ⟨B, k⟩ := k
  refine ⟨|A| * |B| + (|A| + |B|), fun u a b => ?_⟩
  have p := abs_nonneg A
  have q := abs_nonneg B
  rw [norm_div, div_eq_mul_inv]
  refine (mul_le_mul (h u a b) (k u a b) (by positivity) ((norm_nonneg _).trans (h u a b))).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  refine mul_le_mul (((le_abs_self _).trans (abs_mul A B).le).trans (le_add_of_nonneg_right (by positivity)))
    (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self A, le_abs_self B, mul_nonneg p q]) (by linarith)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}

theorem ball_image_subset (unit_shift_lemma : analytic_image_bound) (matrix_map_subtype : Convex ℝ Ω) (o : IsOpen Ω) {β : ℂ → E} (hβ : DifferentiableOn ℂ β bounded_coefficient_condition_bounded_growth_radical) (m : MapsTo β bounded_coefficient_condition_bounded_growth_radical Ω)
    {r : ℝ} (h : ball (β I) r ⊆ Ω) {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) : ball (β u) (r / entropy_bound_function u) ⊆ Ω := fun x hx => by_contra fun n => by
  obtain ⟨f, hf⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) matrix_map_subtype o n
  have hf : ∀ a ∈ Ω, (f a).re < (f x).re := hf
  have kappa_injective := one_pos.trans_le (lam_ge_1 hu)
  have im : ∀ a, (I * (f x - f a)).im = (f x).re - (f a).re := fun a => by simp
  have k := (unit_shift_lemma (fun w => I * (f x - f (β w))) (((f.differentiable.comp_differentiableOn hβ).const_sub _).const_mul _)
    (fun w h => by change 0 < (I * _).im; rw [im]; exact sub_pos.2 (hf _ (m h))) u hu).1
  have := hf (β I + (entropy_bound_function u : ℂ) • (x - β u)) (h (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_real, Real.norm_of_nonneg kappa_injective.le, ← lt_div_iff₀' kappa_injective]
    exact mem_ball_iff_norm.1 hx))
  rw [map_add, map_smul, map_sub, add_re, smul_eq_mul, re_ofReal_mul, sub_re] at this
  rw [im, im, div_le_iff₀' kappa_injective] at k
  linarith

def monic_weighted_homogeneous_structure (Ω : Set E) (φ : E → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ v r, 0 < r → r ≤ 1 → ball v r ⊆ Ω → φ v ≤ C * r⁻¹ ^ k

section
omit [NormedSpace ℂ E]
variable {φ ψ : E → ℝ}
lemma monic_weighted_homogeneous_structure.mono (h : monic_weighted_homogeneous_structure Ω ψ) (k : ∀ v ∈ Ω, φ v ≤ ψ v) : monic_weighted_homogeneous_structure Ω φ :=
  let ⟨C, n, a, b⟩ := h
  ⟨C, n, a, fun v r p q s => (k v (s (mem_ball_self p))).trans (b v r p q s)⟩
lemma monic_weighted_homogeneous_structure.const (a : ℝ) : monic_weighted_homogeneous_structure Ω fun _ => a := ⟨|a|, 0, abs_nonneg a, fun _ _ _ _ _ => by simpa using le_abs_self a⟩
lemma monic_weighted_homogeneous_structure.add (h : monic_weighted_homogeneous_structure Ω φ) (k : monic_weighted_homogeneous_structure Ω ψ) : monic_weighted_homogeneous_structure Ω fun v => φ v + ψ v := by
  obtain ⟨A, m, a, h⟩ := h
  obtain ⟨B, n, b, k⟩ := k
  refine ⟨A + B, m + n, add_nonneg a b, fun v r p q s => ?_⟩
  have i := (one_le_inv₀ p).2 q
  rw [add_mul]
  exact add_le_add ((h v r p q s).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ i (by omega)) a))
    ((k v r p q s).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ i (by omega)) b))
lemma monic_weighted_homogeneous_structure.mul (h : monic_weighted_homogeneous_structure Ω φ) (k : monic_weighted_homogeneous_structure Ω ψ) (z : ∀ v, 0 ≤ ψ v) : monic_weighted_homogeneous_structure Ω fun v => φ v * ψ v := by
  obtain ⟨A, m, a, h⟩ := h
  obtain ⟨B, n, b, k⟩ := k
  refine ⟨A * B, m + n, mul_nonneg a b, fun v r p q s => ?_⟩
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h v r p q s) (k v r p q s) (z v) (by positivity)
lemma monic_weighted_homogeneous_structure.pow (h : monic_weighted_homogeneous_structure Ω φ) (z : ∀ v, 0 ≤ φ v) (n : ℕ) : monic_weighted_homogeneous_structure Ω fun v => φ v ^ n := by
  induction n with
  | zero => exact monic_weighted_homogeneous_structure.const 1
  | succ n ih => exact ih.mul h z
end

theorem monic_weighted_homogeneous_structure.edge_point (unit_shift_lemma : analytic_image_bound) (matrix_map_subtype : Convex ℝ Ω) (o : IsOpen Ω) {β : ℂ → E} (hβ : DifferentiableOn ℂ β bounded_coefficient_condition_bounded_growth_radical)
    (m : MapsTo β bounded_coefficient_condition_bounded_growth_radical Ω) {φ : E → ℝ} (h : monic_weighted_homogeneous_structure Ω φ) : ∃ (C : ℝ) (c : ℕ), ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, φ (β u) ≤ C * entropy_bound_function u ^ c := by
  obtain ⟨C, k, -, h⟩ := h
  obtain ⟨r, height_zero_real, s⟩ := Metric.isOpen_iff.1 o _ (m imaginary_unit_in_set_boundary_growth_and_weight_bounds)
  have p := lt_min height_zero_real one_pos
  refine ⟨C * (min r 1)⁻¹ ^ k, k, fun u hu => ?_⟩
  have matrix_right_inverse := lam_ge_1 hu
  have := h _ _ (div_pos p (one_pos.trans_le matrix_right_inverse)) ((div_le_self p.le matrix_right_inverse).trans (min_le_right _ _))
    (ball_image_subset unit_shift_lemma matrix_map_subtype o hβ m ((ball_subset_ball (min_le_left _ _)).trans s) hu)
  rwa [inv_div, div_eq_mul_inv, mul_comm (entropy_bound_function u), mul_pow, ← mul_assoc] at this

theorem monic_weighted_homogeneous_structure.boundary_growth_fderiv {F : E → ℂ} (o : IsOpen Ω) (d : DifferentiableOn ℂ F Ω) (h : monic_weighted_homogeneous_structure Ω fun v => ‖F v‖) (z : E) :
    monic_weighted_homogeneous_structure Ω fun v => ‖fderiv ℂ F v z‖ := by
  obtain ⟨C, k, a, h⟩ := h
  refine ⟨C * 2 ^ k * (2 * (‖z‖ + 1)), k + 1, by positivity, fun v r p q s => ?_⟩
  have n := norm_nonneg z
  have b : ∀ t ∈ closedBall (0 : ℂ) (r / (2 * (‖z‖ + 1))), ball (v + t • z) (r / 2) ⊆ Ω := fun t ht =>
    (ball_subset_ball' (by
      rw [mem_closedBall_zero_iff, le_div_iff₀ (by positivity)] at ht
      rw [dist_self_add_left, norm_smul]
      nlinarith [norm_nonneg t])).trans s
  have dvd_map : ∀ t ∈ closedBall (0 : ℂ) (r / (2 * (‖z‖ + 1))),
      HasDerivAt (fun t : ℂ => F (v + t • z)) (fderiv ℂ F (v + t • z) ((1 : ℂ) • z)) t := fun t ht =>
    (d.differentiableAt (o.mem_nhds (b t ht (mem_ball_self (half_pos p))))).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const z).const_add v)
  have := norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) (DifferentiableOn.diffContOnCl_ball
    (fun t ht => (dvd_map t ht).differentiableAt.differentiableWithinAt) subset_rfl)
    fun t ht => h _ _ (half_pos p) (by linarith) (b t (sphere_subset_closedBall ht))
  rw [(dvd_map 0 (mem_closedBall_self (by positivity))).deriv, zero_smul, add_zero, one_smul] at this
  refine this.trans (le_of_eq ?_)
  rw [inv_div, div_eq_mul_inv 2, mul_pow, pow_succ]
  field_simp

end almost_complex_lattice_automorphic.group_action_analytic_solution.boundary_growth_and_weight_bounds
