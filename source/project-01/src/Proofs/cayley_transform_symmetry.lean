import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.lattice_norm_geometry
import Proofs.eigenvalue_quotient_action
import Proofs.theta_lattice_bounds

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem cayley_transform_is_symmetric (u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g) : (sum_is_type_fn u).IsSymm := IsSymm.ext fun i j => by simp [sum_is_type_fn, Sym2.eq_swap]

theorem positive_def_iff_cayley_image {u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g} : symmetric_positive_definite_imaginary (sum_is_type_fn u) ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (sum_is_type_fn u).map Complex.im *ᵥ x :=
  ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨cayley_transform_is_symmetric u,
    .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => by simp [sum_is_type_fn, Sym2.eq_swap]) fun x hx => by
      simpa using h x hx⟩⟩

theorem cayley_transform_differentiable (i j : Fin g) : Differentiable ℂ fun u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g => sum_is_type_fn u i j := by
  simp only [sum_is_type_fn, of_apply]; fun_prop

theorem symmetric_matrix_preimage_under_cayley (h : Ω.IsSymm) (c : ℂ) : ∃ u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g, u.1 = c ∧ sum_is_type_fn u = Ω :=
  ⟨(c, Sym2.lift ⟨fun i j => Ω i j, fun i j => (h.apply i j).symm⟩), rfl, by ext i j; simp [sum_is_type_fn]⟩

theorem positive_def_set_open_connected_nonempty : IsOpen {u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g | symmetric_positive_definite_imaginary (sum_is_type_fn u)} ∧ IsPreconnected {u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g | symmetric_positive_definite_imaginary (sum_is_type_fn u)} ∧
    {u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g | symmetric_positive_definite_imaginary (sum_is_type_fn u)}.Nonempty := by
  refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_, Convex.isPreconnected fun u hu v ratio_le_sum_cross a b a0 index_three a_anticommutes_with_b => ?_, ?_⟩
  · obtain ⟨c, c0, hc⟩ := posdef_lower_bound_complex_exponential_fundamentals hu.2
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |((sum_is_type_fn x).map Complex.im - (sum_is_type_fn u).map Complex.im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((Complex.continuous_im.comp (cayley_transform_differentiable i j).continuous).tendsto u) (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    filter_upwards [h1] with v ratio_le_sum_cross
    refine positive_def_iff_cayley_image.2 fun x hx => ?_
    have h2 : |x ⬝ᵥ ((sum_is_type_fn v).map Complex.im - (sum_is_type_fn u).map Complex.im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
      refine dot_product_bound_by_sup_norm _ _ fun i => ?_
      change |((sum_is_type_fn v).map Complex.im - (sum_is_type_fn u).map Complex.im) i ⬝ᵥ x| ≤ _
      rw [dotProduct_comm]
      exact dot_product_bound_by_sup_norm _ _ fun j => ratio_le_sum_cross i j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have s : 0 < ∑ i, |x i| := (abs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sub_mulVec, dotProduct_sub] at h2
    have := hc x
    have := mul_pos c0 (mul_pos s s)
    nlinarith [neg_abs_le (x ⬝ᵥ (sum_is_type_fn v).map Complex.im *ᵥ x - x ⬝ᵥ (sum_is_type_fn u).map Complex.im *ᵥ x)]
  · refine positive_def_iff_cayley_image.2 fun x hx => ?_
    have e : (sum_is_type_fn (a • u + b • v)).map Complex.im = a • (sum_is_type_fn u).map Complex.im + b • (sum_is_type_fn v).map Complex.im := by
      ext i j; simp [sum_is_type_fn]
    have h1 := positive_def_iff_cayley_image.1 hu x hx
    have h2 := positive_def_iff_cayley_image.1 ratio_le_sum_cross x hx
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · positivity
  · obtain ⟨u, -, hu⟩ := symmetric_matrix_preimage_under_cayley (Ω := diagonal fun _ : Fin g => Complex.I) (isSymm_diagonal _) 0
    refine ⟨u, cayley_transform_is_symmetric u, ?_⟩
    rw [hu, diagonal_map (by simp)]
    simpa using PosDef.one

theorem cayley_image_equals_target_set : count_ones r '' {u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g | symmetric_positive_definite_imaginary (sum_is_type_fn u)} = theta_lattice_set g r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, _, hu, Complex.exp_ne_zero _, rfl⟩
  · rintro ⟨W, c, h, c0, rfl⟩
    obtain ⟨u, h1, rfl⟩ := symmetric_matrix_preimage_under_cayley h.1 (Complex.log c)
    exact ⟨u, h, by rw [count_ones, h1, Complex.exp_log c0]⟩

theorem cayley_map_analytic_on_positive_def : AnalyticOnNhd ℂ (count_ones r) {u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g | symmetric_positive_definite_imaginary (sum_is_type_fn u)} := by
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, Differentiable ℂ fun u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g => affine_transform (sum_is_type_fn u) (replace_form (project_to_tail b)) i := by
    intro i
    simp only [affine_transform, dotProduct, mulVec, Pi.add_apply]
    exact (Differentiable.fun_sum fun j _ => (cayley_transform_differentiable i j).mul_const _).add_const _
  simp only [count_ones, fin_function_fin_equiv_combinatorics, relation_data_fast_growing_bounds_algebraic, Pi.smul_apply, smul_eq_mul]
  refine AnalyticOnNhd.mul (analytic_on_nhd_of_differentiable positive_def_set_open_connected_nonempty.1 (by fun_prop))
    (AnalyticOnNhd.mul (analytic_on_nhd_of_differentiable positive_def_set_open_connected_nonempty.1 ?_) (analytic_on_holomorphic_function_solution positive_def_set_open_connected_nonempty.1
      (fun i j => (cayley_transform_differentiable i j).differentiableOn) (differentiable_pi.2 hp).differentiableOn fun _ h => h))
  refine complex_exp_differentiable_complex_exponential_fundamentals.comp_differentiableOn ?_
  simp only [dotProduct]
  exact (Differentiable.fun_sum fun i _ => (hp i).const_mul _).differentiableOn

theorem scalar_mult_lattice_membership {m : ℕ} (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) m) : m • project_to_tail b ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := by
  refine mem_lattice_iff_pair.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [project_to_tail, pair_to_lattice_element]; field_simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [project_to_tail, pair_to_lattice_element]; field_simp

theorem deriv_vanishes_on_lattice_point {θ : ℂ → pair_of_rational_vectors (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0, quadratic_fourier_condition (fun t : ℚ => ex t) (θ s)) {j : ℕ}
    (h : ∀ a, 2 ^ (j + 2) • a ∈ growth_condition_transcendence_degree_bounds_6 _ → HasDerivAt (θ · a) 0 0) {x e : pair_of_rational_vectors (Fin g)} (hx : 2 ^ (j + 3) • x ∈ growth_condition_transcendence_degree_bounds_6 _)
    (he : 2 • e ∈ growth_condition_transcendence_degree_bounds_6 _) : HasDerivAt (fun s => θ s x * θ s (x + e) ^ 3) 0 0 := by
  let a : Fin 4 → pair_of_rational_vectors (Fin g) := ![(2 : ℚ) • x + (3 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e]
  have m : ∀ i (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2), 2 ^ (j + 2) • (a i + project_to_tail b) ∈ growth_condition_transcendence_degree_bounds_6 _ := fun i b => by
    have nat_index_eq : 2 ^ (j + 2) • project_to_tail b ∈ growth_condition_transcendence_degree_bounds_6 _ := by
      rw [pow_succ, mul_smul]; exact nsmul_mem (scalar_mult_lattice_membership b) _
    have pair_two_eq_add : 2 ^ (j + 2) • (1 / 2 : ℚ) • e ∈ growth_condition_transcendence_degree_bounds_6 _ := by
      convert nsmul_mem he (2 ^ j) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; module
    rw [smul_add]
    refine add_mem ?_ nat_index_eq
    fin_cases i
    · convert add_mem hx (nsmul_mem pair_two_eq_add 3) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ, a]; simp; module
    all_goals exact pair_two_eq_add
  have d : HasDerivAt (fun s => ((2 : ℂ) ^ g)⁻¹ * ∑ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2, ex (cross_term_matrix (project_to_tail b) (∑ j, a j) : ℚ) *
      ∏ i, θ s (a i + project_to_tail b)) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) _ =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h _ (m i b)).const_mul
        (ex (cross_term_matrix (project_to_tail b) (∑ j, a j) : ℚ))).const_mul ((2 : ℂ) ^ g)⁻¹
    simpa using this
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [t] with s hs
  have e0 : a 0 - (2 : ℚ)⁻¹ • ∑ j, a j = x := by simp [a, Fin.sum_univ_four]; module
  have e1 : (1 / 2 : ℚ) • e - (2 : ℚ)⁻¹ • ∑ j, a j = -(x + e) := by simp [a, Fin.sum_univ_four]; module
  rw [← hs.differentiable_division_holds a, Fin.prod_univ_four, e0]
  change _ = _ * (_ * (_ * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _)))
  rw [e1, hs.left_mult_conjugation.even, Fintype.card_fin]
  field_simp

theorem deriv_vanishes_on_doubled_lattice {θ : ℂ → pair_of_rational_vectors (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0, quadratic_fourier_condition (fun t : ℚ => ex t) (θ s))
    (p : theta_non_degenerate 2 (θ 0)) (a : ∀ a, DifferentiableAt ℂ (θ · a) 0)
    (h : ∀ a, 4 • a ∈ growth_condition_transcendence_degree_bounds_6 _ → deriv (θ · a) 0 = 0) : ∀ a, dyadic_divisibility a → deriv (θ · a) 0 = 0 := by
  have key : ∀ (j : ℕ) x, 2 ^ (j + 2) • x ∈ growth_condition_transcendence_degree_bounds_6 _ → HasDerivAt (θ · x) 0 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => (a x).hasDerivAt.congr_deriv (h x hx)
    | succ j ih =>
      intro x hx
      obtain ⟨e, he, ne⟩ := p x
      have hy : 2 ^ (j + 3) • (x + e) ∈ growth_condition_transcendence_degree_bounds_6 _ := by
        rw [smul_add, pow_succ 2 (j + 2), mul_smul _ _ e]
        exact add_mem hx (nsmul_mem he _)
      have d1 := deriv_vanishes_on_lattice_point t ih hy (e := 0) (by simp)
      have d2 := deriv_vanishes_on_lattice_point t ih hx he
      simp only [add_zero] at d1
      have u1 := (((a (x + e)).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d1
      have term_one_x : deriv (θ · (x + e)) 0 = 0 := by
        have : 4 * θ 0 (x + e) ^ 3 * deriv (θ · (x + e)) 0 = 0 := by refine Eq.trans ?_ u1; push_cast; ring
        simpa [ne] using this
      have primrec_snd_unpair := (((a x).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d2
      have total_scale : deriv (θ · x) 0 = 0 := by simpa [term_one_x, ne] using primrec_snd_unpair
      exact (a x).hasDerivAt.congr_deriv total_scale
  rintro x ⟨j, hj⟩
  refine (key j x ?_).deriv
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem hj _

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
