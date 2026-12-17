import Proofs.lattice_gaussian_sum_bounds
import Proofs.theta_function_identities_2
import Proofs.gaussian_sum_identities

section
open multivariate_polynomial_homogeneous.analytic_divisibility_contour
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem cone_map_is_symm (u : bivariate_poly_equivalence g) : (reconstruct_matrix_from_params u).IsSymm :=
  IsSymm.ext fun i j => by simp [reconstruct_matrix_from_params, Sym2.eq_swap]

theorem cone_positive_iff {u : bivariate_poly_equivalence g} :
    valid_kahler_potential (reconstruct_matrix_from_params u) ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
    0 < x ⬝ᵥ (reconstruct_matrix_from_params u).map Complex.im *ᵥ x :=
  ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨cone_map_is_symm u,
    .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => by
      simp [reconstruct_matrix_from_params, Sym2.eq_swap]) fun x hx => by
      simpa using h x hx⟩⟩

theorem cone_matrix_entries_differentiable (i j : Fin g) :
    Differentiable ℂ fun u : bivariate_poly_equivalence g => reconstruct_matrix_from_params u i j := by
  simp only [reconstruct_matrix_from_params, of_apply]; fun_prop

theorem cone_surjective_on_symm (h : Ω.IsSymm) (c : ℂ) :
    ∃ u : bivariate_poly_equivalence g, u.1 = c ∧ reconstruct_matrix_from_params u = Ω :=
  ⟨(c, Sym2.lift ⟨fun i j => Ω i j, fun i j => (h.apply i j).symm⟩), rfl, by
    ext i j; simp [reconstruct_matrix_from_params]⟩

theorem cone_interior_open_connected_nonempty :
    IsOpen {u : bivariate_poly_equivalence g | valid_kahler_potential (reconstruct_matrix_from_params u)} ∧
    IsPreconnected {u : bivariate_poly_equivalence g | valid_kahler_potential (reconstruct_matrix_from_params u)} ∧
    {u : bivariate_poly_equivalence g | valid_kahler_potential (reconstruct_matrix_from_params u)}.Nonempty := by
  refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_, Convex.isPreconnected fun u hu v boolean_component_weight a b a0 index_three index_map_fin2_to_fin7 =>
    ?_, ?_⟩
  · obtain ⟨c, c0, hc⟩ := posdef_l1_squared_bound hu.2
    have h1 : ∀ᶠ x in nhds u, ∀ i j,
      |((reconstruct_matrix_from_params x).map Complex.im - (reconstruct_matrix_from_params u).map Complex.im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((Complex.continuous_im.comp (cone_matrix_entries_differentiable i j).continuous).tendsto u)
          (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    filter_upwards [h1] with v boolean_component_weight
    refine cone_positive_iff.2 fun x hx => ?_
    have h2 : |x ⬝ᵥ ((reconstruct_matrix_from_params v).map Complex.im - (reconstruct_matrix_from_params u).map Complex.im) *ᵥ x| ≤ c /
      2 * (∑ i, |x i|) * ∑ i, |x i| := by
      refine dot_product_bound_by_linf _ _ fun i => ?_
      change |((reconstruct_matrix_from_params v).map Complex.im - (reconstruct_matrix_from_params u).map Complex.im) i ⬝ᵥ x| ≤ _
      rw [dotProduct_comm]
      exact dot_product_bound_by_linf _ _ fun j => boolean_component_weight i j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have s : 0 < ∑ i, |x i| := (abs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sub_mulVec, dotProduct_sub] at h2
    have := hc x
    have := mul_pos c0 (mul_pos s s)
    nlinarith [neg_abs_le (x ⬝ᵥ (reconstruct_matrix_from_params v).map Complex.im *ᵥ x - x ⬝ᵥ
      (reconstruct_matrix_from_params u).map Complex.im *ᵥ x)]
  · refine cone_positive_iff.2 fun x hx => ?_
    have e : (reconstruct_matrix_from_params (a • u + b • v)).map Complex.im = a • (reconstruct_matrix_from_params u).map Complex.im +
      b • (reconstruct_matrix_from_params v).map Complex.im := by
      ext i j; simp [reconstruct_matrix_from_params]
    have h1 := cone_positive_iff.1 hu x hx
    have h2 := cone_positive_iff.1 boolean_component_weight x hx
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul,
      smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · positivity
  · obtain ⟨u, -, hu⟩ :=
      cone_surjective_on_symm (Ω := diagonal fun _ : Fin g => Complex.I) (isSymm_diagonal _) 0
    refine ⟨u, cone_map_is_symm u, ?_⟩
    rw [hu, diagonal_map (by simp)]
    simpa using PosDef.one

theorem cone_image_equals :
    cone_twist_function r '' {u : bivariate_poly_equivalence g | valid_kahler_potential (reconstruct_matrix_from_params u)} = special_point_set g r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, _, hu, Complex.exp_ne_zero _, rfl⟩
  · rintro ⟨W, c, h, c0, rfl⟩
    obtain ⟨u, h1, rfl⟩ := cone_surjective_on_symm h.1 (Complex.log c)
    exact ⟨u, h, by rw [cone_twist_function, h1, Complex.exp_log c0]⟩

theorem analytic_on_cone_domain :
    AnalyticOnNhd ℂ (cone_twist_function r) {u : bivariate_poly_equivalence g | valid_kahler_potential (reconstruct_matrix_from_params u)} := by
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, Differentiable ℂ fun u : bivariate_poly_equivalence g =>
    shifted_momentum (reconstruct_matrix_from_params u) (cast_rat_to_real_pair (scale_lattice_point_rat b)) i := by
    intro i
    simp only [shifted_momentum, dotProduct, mulVec, Pi.add_apply]
    exact (Differentiable.fun_sum fun j _ =>
      (cone_matrix_entries_differentiable i j).mul_const _).add_const _
  simp only [cone_twist_function, cone_gaussian_eval, gauss_sum_shifted, Pi.smul_apply, smul_eq_mul]
  refine AnalyticOnNhd.mul
    (differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour cone_interior_open_connected_nonempty.1 (by fun_prop))
    (AnalyticOnNhd.mul
      (differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour cone_interior_open_connected_nonempty.1 ?_)
      (analytic_on_hermitian_positive_definite cone_interior_open_connected_nonempty.1
      (fun i j => (cone_matrix_entries_differentiable i j).differentiableOn)
        (differentiable_pi.2 hp).differentiableOn fun _ h => h))
  refine complex_exp_differentiable_gaussian_sum_identities.comp_differentiableOn ?_
  simp only [dotProduct]
  exact (Differentiable.fun_sum fun i _ => (hp i).const_mul _).differentiableOn

theorem scalar_multiple_of_pair_in_integer_lattice {m : ℕ} (b : pair_of_fin_functions (Fin g) m) :
    m • scale_lattice_point_rat b ∈ integer_lattice_subgroup (Fin g) := by
  refine mem_iff_pair_decomposition.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [scale_lattice_point_rat, integer_pair_to_rational_pair]; field_simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [scale_lattice_point_rat, integer_pair_to_rational_pair]; field_simp

theorem deriv_product_vanishes_at_zero {θ : ℂ → rational_pair_type (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0,
    theta_function_product_identity (fun t : ℚ => complex_exponential_factor t) (θ s)) {j : ℕ}
    (h : ∀ a, 2 ^ (j + 2) • a ∈ integer_lattice_subgroup _ →
      HasDerivAt (θ · a) 0 0) {x e : rational_pair_type (Fin g)} (hx : 2 ^ (j + 3) • x ∈ integer_lattice_subgroup _)
    (he : 2 • e ∈ integer_lattice_subgroup _) : HasDerivAt (fun s => θ s x * θ s (x + e) ^ 3) 0 0 := by
  let a : Fin 4 → rational_pair_type (Fin g) :=
    ![(2 : ℚ) • x + (3 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e]
  have m : ∀ i (b : pair_of_fin_functions (Fin g) 2),
    2 ^ (j + 2) • (a i + scale_lattice_point_rat b) ∈ integer_lattice_subgroup _ := fun i b => by
    have ceiling_quotient_formula : 2 ^ (j + 2) • scale_lattice_point_rat b ∈ integer_lattice_subgroup _ := by
      rw [pow_succ, mul_smul]; exact nsmul_mem (scalar_multiple_of_pair_in_integer_lattice b) _
    have degree_formula_local_embedding_approximation : 2 ^ (j + 2) • (1 / 2 : ℚ) • e ∈ integer_lattice_subgroup _ := by
      convert nsmul_mem he (2 ^ j) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; module
    rw [smul_add]
    refine add_mem ?_ ceiling_quotient_formula
    fin_cases i
    · convert add_mem hx (nsmul_mem degree_formula_local_embedding_approximation 3) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ, a]; simp; module
    all_goals exact degree_formula_local_embedding_approximation
  have d : HasDerivAt (fun s => ((2 : ℂ) ^ g)⁻¹ * ∑ b : pair_of_fin_functions (Fin g) 2,
    complex_exponential_factor (rational_symplectic_form (scale_lattice_point_rat b) (∑ j, a j) : ℚ) *
      ∏ i, θ s (a i + scale_lattice_point_rat b)) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (b : pair_of_fin_functions (Fin g) 2) _ =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h _ (m i b)).const_mul
        (complex_exponential_factor (rational_symplectic_form (scale_lattice_point_rat b) (∑ j, a j) : ℚ))).const_mul ((2 : ℂ) ^ g)⁻¹
    simpa using this
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [t] with s hs
  have e0 : a 0 - (2 : ℚ)⁻¹ • ∑ j, a j = x := by simp [a, Fin.sum_univ_four]; module
  have e1 : (1 / 2 : ℚ) • e - (2 : ℚ)⁻¹ • ∑ j, a j = -(x + e) := by
    simp [a, Fin.sum_univ_four]; module
  rw [← hs.exists_beta_product_norm_inequality a, Fin.prod_univ_four, e0]
  change _ = _ * (_ * (_ * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _) * θ s
    ((1 / 2 : ℚ) • e - _)))
  rw [e1, hs.left_mult_conjugation.even, Fintype.card_fin]
  field_simp

theorem deriv_vanishes_on_cone {θ : ℂ → rational_pair_type (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0,
    theta_function_product_identity (fun t : ℚ => complex_exponential_factor t) (θ s))
    (p : theta_nonvanishing_gaussian_sum_identities 2 (θ 0)) (a : ∀ a, DifferentiableAt ℂ (θ · a) 0)
    (h : ∀ a, 4 • a ∈ integer_lattice_subgroup _ → deriv (θ · a) 0 = 0) :
      ∀ a, dyadic_torsion_element a → deriv (θ · a) 0 = 0 := by
  have key : ∀ (j : ℕ) x, 2 ^ (j + 2) • x ∈ integer_lattice_subgroup _ → HasDerivAt (θ · x) 0 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => (a x).hasDerivAt.congr_deriv (h x hx)
    | succ j ih =>
      intro x hx
      obtain ⟨e, he, ne⟩ := p x
      have hy : 2 ^ (j + 3) • (x + e) ∈ integer_lattice_subgroup _ := by
        rw [smul_add, pow_succ 2 (j + 2), mul_smul _ _ e]
        exact add_mem hx (nsmul_mem he _)
      have d1 := deriv_product_vanishes_at_zero t ih hy (e := 0) (by simp)
      have d2 := deriv_product_vanishes_at_zero t ih hx he
      simp only [add_zero] at d1
      have u1 := (((a (x + e)).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d1
      have derivation_pair_in_closure : deriv (θ · (x + e)) 0 = 0 := by
        have : 4 * θ 0 (x + e) ^ 3 * deriv (θ · (x + e)) 0 = 0 := by
          refine Eq.trans ?_ u1; push_cast; ring
        simpa [ne] using this
      have primrec_snd_unpair := (((a x).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d2
      have total_scale : deriv (θ · x) 0 = 0 := by simpa [derivation_pair_in_closure, ne] using primrec_snd_unpair
      exact (a x).hasDerivAt.congr_deriv total_scale
  rintro x ⟨j, hj⟩
  refine (key j x ?_).deriv
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem hj _

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

end

end

section
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem cone_closed_under_multiples {m k : ℕ} (d : m ∣ k) {a : rational_pair_type (Fin g)}
    (h : m • a ∈ integer_lattice_subgroup _) : k • a ∈ integer_lattice_subgroup _ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem norm_invariant_under_translation_cone_integer_matrix (s : valid_kahler_potential Ω) (x : phase_space_pair (Fin g)) (l) :
    ‖gauss_sum_shifted Ω (x + cast_integer_to_real_pair l)‖ = ‖gauss_sum_shifted Ω x‖ := by
  rw [gaussian_shift_formula_gaussian_sum_identities s, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
    unit_character_norm_one_gaussian_sum_identities, one_mul]

theorem nonvanishing_on_dense_set_cone_integer_matrix (d : 2 ∣ r) (z : r ≠ 0) (s : valid_kahler_potential Ω) :
    quadradic_density_property (cone_gaussian_eval r Ω · ≠ 0) := by
  intro b
  obtain ⟨c, hc⟩ :=
    Function.ne_iff.1 (s.even_degree_nonvanishing even_two two_ne_zero ((2 : ℝ)⁻¹ • cast_rat_to_real_pair
    (scale_lattice_point_rat b)))
  have h1 : gauss_sum_shifted Ω (cast_rat_to_real_pair (scale_lattice_point_rat b + scale_lattice_point_rat c)) ≠ 0 := by
    simp only [gauss_sum_eval_scaled, gauss_kernel_twist, Pi.zero_apply, Nat.cast_ofNat] at hc
    rw [smul_inv_smul₀ two_ne_zero] at hc
    rw [embedding_additive_gaussian_sum_identities, map_basis_element c]
    exact right_ne_zero_of_mul hc
  obtain ⟨i, l, e⟩ :=
    decomposition_of_torsion_free z (b := scale_lattice_point_rat b + scale_lattice_point_rat c) (by
    rw [smul_add]; exact add_mem (scalar_multiple_of_pair_in_integer_lattice b) (cone_closed_under_multiples d
      (scalar_multiple_of_pair_in_integer_lattice c)))
  refine ⟨i, ?_, ?_⟩
  · rw [show scale_lattice_point_rat i - scale_lattice_point_rat b = scale_lattice_point_rat c - integer_pair_to_rational_pair l by
      rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm], smul_sub]
    exact sub_mem (cone_closed_under_multiples (by
      norm_num) (scalar_multiple_of_pair_in_integer_lattice c))
        (nsmul_mem (mem_iff_pair_decomposition.2 ⟨l, rfl⟩) _)
  · rw [e, embedding_additive_gaussian_sum_identities, map_lattice_element, ← norm_ne_zero_iff,
      norm_invariant_under_translation_cone_integer_matrix s, norm_ne_zero_iff] at h1
    exact h1

theorem norm_bound_by_scalar (z : r ≠ 0) (s : valid_kahler_potential Ω) {a : rational_pair_type (Fin g)}
    (h : r • a ∈ integer_lattice_subgroup _) : ‖gauss_sum_shifted Ω (cast_rat_to_real_pair a)‖ ≤ ‖cone_gaussian_eval r Ω‖ := by
  obtain ⟨i, l, rfl⟩ := decomposition_of_torsion_free z h
  rw [embedding_additive_gaussian_sum_identities, map_lattice_element, norm_invariant_under_translation_cone_integer_matrix s]
  exact norm_le_pi_norm (cone_gaussian_eval r Ω) i

theorem exists_maximal_norm_element_cone_integer_matrix (s : valid_kahler_potential Ω) :
    ∃ x, 1 ≤ ‖gauss_sum_shifted Ω x‖ ∧ ∀ y, ‖gauss_sum_shifted Ω y‖ ≤ ‖gauss_sum_shifted Ω x‖ := by
  obtain ⟨K, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := compact_fundamental_domain_gaussian_sum_identities (n := Fin g)
  obtain ⟨x, -, hx⟩ := ceiling_quotient_formula.exists_isMaxOn ((degree_formula_local_embedding_approximation 0).imp fun _ h => h.1)
    s.theta_analytic_one.gaussian_integral_continuous.norm.continuousOn
  have all : ∀ y, ‖gauss_sum_shifted Ω y‖ ≤ ‖gauss_sum_shifted Ω x‖ := fun y => by
    obtain ⟨u, hu, l, rfl⟩ := degree_formula_local_embedding_approximation y
    rw [norm_invariant_under_translation_cone_integer_matrix s]
    exact hx hu
  refine ⟨x, ?_, all⟩
  have h := theta_one_shift_formula s 0
  have z : int_to_complex_embedding_gaussian_sum_identities (0 : Fin g → ℤ) = 0 := funext fun i => by simp [int_to_complex_embedding_gaussian_sum_identities]
  simp only [oscillatory_integral, torus_map_zero, z, zero_dotProduct, mul_zero, add_zero,
    neg_zero, complex_exp_zero,
    one_mul] at h
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := unit_half_open_box (0 : Fin g → ℝ)) (f := fun y => gauss_sum_shifted Ω (0, y)) (C := ‖gauss_sum_shifted Ω x‖)
    (by rw [fundamental_domain_volume_one_gaussian_sum_identities]; simp) fun y _ => all _
  rw [h] at this
  simpa [MeasureTheory.measureReal_def, fundamental_domain_volume_one_gaussian_sum_identities] using this

theorem norm_lower_bound_cone_integer_matrix (d : 2 ∣ r) (z : r ≠ 0) (s : valid_kahler_potential Ω) :
    1 ≤ 2 ^ g * ‖cone_gaussian_eval r Ω‖ := by
  obtain ⟨x, x1, hx⟩ := exists_maximal_norm_element_cone_integer_matrix s
  obtain ⟨c, hc⟩ := (theta_function_satisfies_condition s two_ne_zero).exists_beta_product_norm_inequality
  have valuation_bound_submodule := norm_nonneg (cone_gaussian_eval r Ω)
  set N := ‖cone_gaussian_eval r Ω‖ with hN
  set S := ‖gauss_sum_shifted Ω x‖
  have key : ∀ a : rational_pair_type (Fin g), 2 ^ g * ‖gauss_sum_shifted Ω (cast_rat_to_real_pair a)‖ ^ 4 ≤ 2 ^ g *
    (2 ^ g * (N ^ 3 * S)) := fun a => by
    have h := congrArg norm (hc ![0, (2 : ℚ) • a, 0, 0])
    have e : ((2 : ℕ) : ℚ)⁻¹ • ∑ j : Fin (2 * 2), ![0, (2 : ℚ) • a, 0, 0] j = a := by
      simp [Fin.sum_univ_four, smul_smul]
    have ev := (theta_function_satisfies_condition s two_ne_zero).even a
    rw [e, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val, zero_sub, two_smul, add_sub_cancel_right, ev, norm_mul, norm_pow,
      Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat] at h
    refine (le_of_eq (by rw [← h]; ring)).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (N ^ 3 * S) fun b _ => ?_).trans (le_of_eq ?_)))
    · have t := norm_bound_by_scalar z s (cone_closed_under_multiples d
        (scalar_multiple_of_pair_in_integer_lattice b))
      rw [norm_mul, ← Complex.ofReal_ratCast, unit_character_norm_one_gaussian_sum_identities, one_mul, Fin.prod_univ_four]
      simp only [Matrix.cons_val, zero_add, norm_mul]
      have := hx (cast_rat_to_real_pair (a + a + scale_lattice_point_rat b))
      calc _ ≤ N * S * N * N := by gcongr
        _ = _ := by ring
    · simp [mul_assoc]
  have cl : IsClosed {y : phase_space_pair (Fin g) | 2 ^ g * ‖gauss_sum_shifted Ω y‖ ^ 4 ≤ 2 ^ g *
    (2 ^ g * (N ^ 3 * S))} :=
    isClosed_le (continuous_const.mul (s.theta_analytic_one.gaussian_integral_continuous.norm.pow 4))
      continuous_const
  have h1 : 2 ^ g * S ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) :=
    (cl.closure_subset_iff.2 (by rintro _ ⟨a, -, rfl⟩; exact key a)) (dense_rational_points le_rfl x)
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← mul_assoc, pow_succ] at h2
  have h3 := (one_le_pow₀ x1).trans (le_of_mul_le_mul_right h2 (by positivity))
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  by_contra! H
  have : N ≤ 1 := by nlinarith
  have : N ^ 3 ≤ N := pow_le_of_le_one valuation_bound_submodule this (by norm_num)
  nlinarith

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

end

end

section
open multivariate_polynomial_homogeneous.analytic_divisibility_contour
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem rational_approximation_of_scaled_norm (s : valid_kahler_potential Ω) (c : ℂ) :
    theta_function_product_identity (fun t : ℚ => complex_exponential_factor t) fun a => c * gauss_sum_shifted Ω (cast_rat_to_real_pair a) := by
  have t := theta_function_satisfies_condition s (r := 2) two_ne_zero
  have k : ∀ a : Fin 4 → rational_pair_type (Fin g),
      2 ^ Fintype.card (Fin g) * ∏ i, c * gauss_sum_shifted Ω (cast_rat_to_real_pair (a i - (2 : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : pair_of_fin_functions (Fin g) 2, complex_exponential_factor (rational_symplectic_form (scale_lattice_point_rat b) (∑ j, a j) : ℚ) * ∏ i,
        c * gauss_sum_shifted Ω (cast_rat_to_real_pair (a i + scale_lattice_point_rat b)) := fun a => by
    have e : 2 • (2 : ℚ)⁻¹ • ∑ j, a j = ∑ j, a j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
    have := main_product_sum_identity_gaussian_sum_identities s (r := 2) (m := 4) two_ne_zero (fun _ => 1)
      (by simp) (fun _ => by simp) a ((2 : ℚ)⁻¹ • ∑ j, a j)
      (by simp only [identity_matrix_action_trivial, e])
    simp only [identity_matrix_action_trivial, e, Nat.cast_ofNat] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, this]
  refine ⟨⟨t.add, t.one, fun a => congrArg _ (t.even a), fun a l h => ?_, 0, fun a => ?_⟩, k⟩
  · exact (congrArg _ (t.almost_everywhere_main_result a l h)).trans (mul_left_comm _ _ _)
  · simpa only [Pi.zero_apply, zero_add, Nat.cast_ofNat] using k a

theorem nonzero_scaled_norm_has_property (s : valid_kahler_potential Ω) {c : ℂ} (h : c ≠ 0) :
    theta_nonvanishing_gaussian_sum_identities 2 fun a => c * gauss_sum_shifted Ω (cast_rat_to_real_pair a) := fun a => by
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (s.even_degree_nonvanishing even_two two_ne_zero ((2 : ℝ)⁻¹ • cast_rat_to_real_pair a))
  refine ⟨scale_lattice_point_rat b, mem_iff_pair_decomposition.2 ⟨(fun i => (b.1 i : ℕ),
    fun i => (b.2 i : ℕ)), ?_⟩, mul_ne_zero h ?_⟩
  · ext i <;> simp [scale_lattice_point_rat, integer_pair_to_rational_pair] <;> ring
  · rw [gauss_sum_eval_scaled, gauss_kernel_twist, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    rw [embedding_additive_gaussian_sum_identities, map_basis_element]
    exact right_ne_zero_of_mul hb

theorem continuous_derivative_of_matrix_norm {U : Set ℂ} (hU : IsOpen U) {W : ℂ →
    Matrix (Fin g) (Fin g) ℂ}
    (hW : ∀ i j, Differentiable ℂ fun u => W u i j) (h : ∀ u ∈ U, valid_kahler_potential (W u)) {τ : ℂ}
      (hτ : τ ∈ U) :
    ∃ D : phase_space_pair (Fin g) → ℂ, Continuous D ∧ ∀ a, HasDerivAt (fun u =>
      gauss_sum_shifted (W u) a) (D a) τ := by
  let Φ : ℂ × (Fin g → ℂ) × (Fin g → ℂ) → ℂ := fun z =>
    complex_exponential_factor (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * gauss_sum_theta (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((Fin g → ℂ) × (Fin g → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 i j)
      (U ×ˢ Set.univ) := ((hW i j).comp differentiable_fst).differentiableOn
  have derivation_pair_in_closure : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have and_of_pred : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour o (complex_exp_differentiable_gaussian_sum_identities.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 derivation_pair_in_closure j)))).mul (analytic_on_hermitian_positive_definite o w derivation_pair_in_closure fun z hz => h _ hz.1)
  exact ⟨fun a => fderiv ℂ Φ (τ, embed_real_to_complex_gaussian_sum_identities a.1, embed_real_to_complex_gaussian_sum_identities a.2) (1, 0),
    (continuous_partial_derivative_analytic and_of_pred).comp_continuous
    (f := fun a : phase_space_pair (Fin g) => (τ, embed_real_to_complex_gaussian_sum_identities a.1, embed_real_to_complex_gaussian_sum_identities a.2)) (by
      fun_prop) fun _ => ⟨hτ, trivial⟩,
    fun a => has_deriv_at_analytic_slice and_of_pred hτ (embed_real_to_complex_gaussian_sum_identities a.1, embed_real_to_complex_gaussian_sum_identities a.2)⟩

theorem fderiv_injective_on_cone (d : 4 ∣ r) (z : r ≠ 0) {u : bivariate_poly_equivalence g}
    (s : valid_kahler_potential (reconstruct_matrix_from_params u)) :
    Function.Injective (fderiv ℂ (cone_twist_function r) u) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let W : ℂ → Matrix (Fin g) (Fin g) ℂ := fun x => reconstruct_matrix_from_params (u + x • t)
  have eisenstein_series_bounds_2 : W 0 = reconstruct_matrix_from_params u := by simp [W]
  have simple_weierstrass_curve (i j) (x : ℂ) : HasDerivAt (fun x => W x i j) (t.2 s(i, j)) x := by
    simpa [W, reconstruct_matrix_from_params] using ((hasDerivAt_id x).mul_const (t.2 s(i, j))).const_add (u.2 s(i, j))
  have hW (i j) : Differentiable ℂ fun x => W x i j := fun x => (simple_weierstrass_curve i j x).differentiableAt
  have o : IsOpen {x : ℂ | valid_kahler_potential (W x)} :=
    cone_interior_open_connected_nonempty.1.preimage (f := fun x : ℂ => u + x • t) (by fun_prop)
  have m : (0 : ℂ) ∈ {x : ℂ | valid_kahler_potential (W x)} := show valid_kahler_potential (W 0) from eisenstein_series_bounds_2 ▸ s
  obtain ⟨D, c, hD⟩ := continuous_derivative_of_matrix_norm o hW (fun _ => id) m
  have h_total_degree_4 (a) : HasDerivAt (fun x : ℂ => Complex.exp (u.1 + x * t.1) * gauss_sum_shifted (W x) a)
      (Complex.exp u.1 * (t.1 * gauss_sum_shifted (reconstruct_matrix_from_params u) a + D a)) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).mul_const t.1).const_add u.1).cexp.fun_mul (hD a)).congr_deriv
      ?_
    simp only [id, zero_mul, add_zero, eisenstein_series_bounds_2]
    ring
  have l : HasDerivAt (fun x : ℂ => cone_twist_function r (u + x • t)) 0 0 :=
    ht ▸ (analytic_on_cone_domain u s).differentiableAt.hasFDerivAt.hasLineDerivAt t
  have k := deriv_vanishes_on_cone (θ := fun x a =>
    Complex.exp (u.1 + x * t.1) * gauss_sum_shifted (W x) (cast_rat_to_real_pair a))
    (Filter.mem_of_superset (o.mem_nhds m) fun x hx => rational_approximation_of_scaled_norm hx _)
    (nonzero_scaled_norm_has_property m (Complex.exp_ne_zero _)) (fun a =>
      (h_total_degree_4 _).differentiableAt) fun a ha => by
      obtain ⟨q, rfl⟩ := d
      obtain ⟨b, y, rfl⟩ := decomposition_of_torsion_free z (b := a) (by
        rw [mul_comm, mul_smul]; exact nsmul_mem ha _)
      have := (hasDerivAt_pi.1 l b).const_mul (complex_exponential_factor ((y.1 ⬝ᵥ y.2 : ℤ) - symplectic_form_gaussian_sum_identities
        (cast_integer_to_real_pair y) (cast_rat_to_real_pair (scale_lattice_point_rat b))))
      rw [Pi.zero_apply, mul_zero] at this
      refine (this.congr_of_eventuallyEq (Filter.mem_of_superset (o.mem_nhds m) fun x hx =>
        ?_)).deriv
      simp only [Set.mem_ofPred_eq]
      rw [embedding_additive_gaussian_sum_identities, map_lattice_element, gaussian_shift_formula_gaussian_sum_identities hx, mul_left_comm]
      rfl
  have e : (fun a => t.1 * gauss_sum_shifted (reconstruct_matrix_from_params u) a + D a) = fun _ => 0 :=
    Continuous.ext_on (dense_rational_points le_rfl)
      ((s.theta_analytic_one.gaussian_integral_continuous.const_mul _).add c) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      exact (mul_eq_zero.1 ((h_total_degree_4 _).deriv.symm.trans (k a ha))).resolve_left (Complex.exp_ne_zero _))
  have t2 : t.2 = 0 := funext fun i => Sym2.inductionOn i fun i j => (simple_weierstrass_curve i j 0).deriv.symm.trans
    (matrix_entry_deriv_vanishes (c := -t.1) o (fun i j => (hW i j).differentiableOn) (fun _ =>
      id) m
      (fun a _ => by rw [(hD a).deriv, eisenstein_series_bounds_2]; linear_combination congrFun e a) i j)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 s.theta_nonzero_gaussian_sum_identities
  have W_x_T_l : W = fun _ => reconstruct_matrix_from_params u := by
    funext x
    ext i j
    simp [W, reconstruct_matrix_from_params, t2]
  have norm_quotient_bound : D a = 0 := by
    have := hD a
    rw [W_x_T_l] at this
    exact this.unique (hasDerivAt_const _ _)
  have := congrFun e a
  rw [norm_quotient_bound, add_zero] at this
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right ha) t2

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

end

end
