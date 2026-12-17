import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.vec_complex_embedding
import Proofs.cayley_transform_symmetry

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem scalar_times_exponential_is_retraction_property (s : symmetric_positive_definite_imaginary Ω) (c : ℂ) : quadratic_fourier_condition (fun t : ℚ => ex t) fun a => c * relation_data_fast_growing_bounds_algebraic Ω (replace_form a) := by
  have t := linear_form_preservation s (r := 2) two_ne_zero
  have k : ∀ a : Fin 4 → pair_of_rational_vectors (Fin g),
      2 ^ Fintype.card (Fin g) * ∏ i, c * relation_data_fast_growing_bounds_algebraic Ω (replace_form (a i - (2 : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2, ex (cross_term_matrix (project_to_tail b) (∑ j, a j) : ℚ) * ∏ i, c * relation_data_fast_growing_bounds_algebraic Ω (replace_form (a i + project_to_tail b)) := fun a => by
    have e : 2 • (2 : ℚ)⁻¹ • ∑ j, a j = ∑ j, a j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
    have := group_action_lifting.T.theta_series_product_identity s (r := 2) (m := 4) two_ne_zero (fun _ => 1)
      (by simp) (fun _ => by simp) a ((2 : ℚ)⁻¹ • ∑ j, a j)
      (by simp only [group_action_lifting.T.identity_matrix_action_theta_function_analytic_lattice, e])
    simp only [group_action_lifting.T.identity_matrix_action_theta_function_analytic_lattice, e, Nat.cast_ofNat] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, this]
  refine ⟨⟨t.add, t.one, fun a => congrArg _ (t.even a), fun a l h => ?_, 0, fun a => ?_⟩, k⟩
  · exact (congrArg _ (t.affine_transform a l h)).trans (mul_left_comm _ _ _)
  · simpa only [Pi.zero_apply, zero_add, Nat.cast_ofNat] using k a

theorem nonzero_scalar_times_exponential_is_transcendental (s : symmetric_positive_definite_imaginary Ω) {c : ℂ} (h : c ≠ 0) : theta_non_degenerate 2 fun a => c * relation_data_fast_growing_bounds_algebraic Ω (replace_form a) := fun a => by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (s.vector_x_one_ne_zero even_two two_ne_zero ((2 : ℝ)⁻¹ • replace_form a))
  refine ⟨project_to_tail b, mem_lattice_iff_pair.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, mul_ne_zero h ?_⟩
  · ext i <;> simp [project_to_tail, pair_to_lattice_element] <;> ring
  · rw [ring_automorphism_lifting.K.to_int_finsupp, sqrt_eight_lambda_eta, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    rw [norm_additive_on_lattice, map_preserves_torsion_element]
    exact right_ne_zero_of_mul hb

theorem has_deriv_at_matrix_det {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hW : ∀ i j, Differentiable ℂ fun u => W u i j) (h : ∀ u ∈ U, symmetric_positive_definite_imaginary (W u)) {τ : ℂ} (hτ : τ ∈ U) :
    ∃ D : V (Fin g) → ℂ, Continuous D ∧ ∀ a, HasDerivAt (fun u => relation_data_fast_growing_bounds_algebraic (W u) a) (D a) τ := by
  let Φ : ℂ × (Fin g → ℂ) × (Fin g → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * root_element (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((Fin g → ℂ) × (Fin g → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 i j)
      (U ×ˢ Set.univ) := ((hW i j).comp differentiable_fst).differentiableOn
  have term_one_x : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have and_of_pred : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analytic_on_nhd_of_differentiable o (complex_exp_differentiable_complex_exponential_fundamentals.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 term_one_x j)))).mul (analytic_on_holomorphic_function_solution o w term_one_x fun z hz => h _ hz.1)
  exact ⟨fun a => fderiv ℂ Φ (τ, cast_to_complex a.1, cast_to_complex a.2) (1, 0), (periodic_function_fourier.continuous_partial_derivative and_of_pred).comp_continuous
    (f := fun a : V (Fin g) => (τ, cast_to_complex a.1, cast_to_complex a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩,
    fun a => periodic_function_fourier.has_deriv_at_analytic_partial and_of_pred hτ (cast_to_complex a.1, cast_to_complex a.2)⟩

theorem frechet_derivative_injective_when_four_divides (d : 4 ∣ r) (z : r ≠ 0) {u : monomial_product_eval_multilinear_expansion_and_weighted_bounds g} (s : symmetric_positive_definite_imaginary (sum_is_type_fn u)) :
    Function.Injective (fderiv ℂ (count_ones r) u) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let W : ℂ → Matrix (Fin g) (Fin g) ℂ := fun x => sum_is_type_fn (u + x • t)
  have trivial_type_class : W 0 = sum_is_type_fn u := by simp [W]
  have simple_weierstrass_curve (i j) (x : ℂ) : HasDerivAt (fun x => W x i j) (t.2 s(i, j)) x := by
    simpa [W, sum_is_type_fn] using ((hasDerivAt_id x).mul_const (t.2 s(i, j))).const_add (u.2 s(i, j))
  have hW (i j) : Differentiable ℂ fun x => W x i j := fun x => (simple_weierstrass_curve i j x).differentiableAt
  have o : IsOpen {x : ℂ | symmetric_positive_definite_imaginary (W x)} :=
    positive_def_set_open_connected_nonempty.1.preimage (f := fun x : ℂ => u + x • t) (by fun_prop)
  have m : (0 : ℂ) ∈ {x : ℂ | symmetric_positive_definite_imaginary (W x)} := show symmetric_positive_definite_imaginary (W 0) from trivial_type_class ▸ s
  obtain ⟨D, c, hD⟩ := has_deriv_at_matrix_det o hW (fun _ => id) m
  have h_total_degree_5 (a) : HasDerivAt (fun x : ℂ => Complex.exp (u.1 + x * t.1) * relation_data_fast_growing_bounds_algebraic (W x) a)
      (Complex.exp u.1 * (t.1 * relation_data_fast_growing_bounds_algebraic (sum_is_type_fn u) a + D a)) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).mul_const t.1).const_add u.1).cexp.fun_mul (hD a)).congr_deriv ?_
    simp only [id, zero_mul, add_zero, trivial_type_class]
    ring
  have l : HasDerivAt (fun x : ℂ => count_ones r (u + x • t)) 0 0 :=
    ht ▸ (cayley_map_analytic_on_positive_def u s).differentiableAt.hasFDerivAt.hasLineDerivAt t
  have k := deriv_vanishes_on_doubled_lattice (θ := fun x a => Complex.exp (u.1 + x * t.1) * relation_data_fast_growing_bounds_algebraic (W x) (replace_form a))
    (Filter.mem_of_superset (o.mem_nhds m) fun x hx => scalar_times_exponential_is_retraction_property hx _)
    (nonzero_scalar_times_exponential_is_transcendental m (Complex.exp_ne_zero _)) (fun a => (h_total_degree_5 _).differentiableAt) fun a ha => by
      obtain ⟨q, rfl⟩ := d
      obtain ⟨b, y, rfl⟩ := decomposition_of_scalar_multiple z (b := a) (by rw [mul_comm, mul_smul]; exact nsmul_mem ha _)
      have := (hasDerivAt_pi.1 l b).const_mul (ex ((y.1 ⬝ᵥ y.2 : ℤ) - sym (lattice_span y) (replace_form (project_to_tail b))))
      rw [Pi.zero_apply, mul_zero] at this
      refine (this.congr_of_eventuallyEq (Filter.mem_of_superset (o.mem_nhds m) fun x hx => ?_)).deriv
      simp only [Set.mem_ofPred_eq]
      rw [norm_additive_on_lattice, map_pair_preserves_structure, gaussian_shift_formula_vanishing_ideal_cone_geometry hx, mul_left_comm]
      rfl
  have e : (fun a => t.1 * relation_data_fast_growing_bounds_algebraic (sum_is_type_fn u) a + D a) = fun _ => 0 :=
    Continuous.ext_on (dense_torsion_image le_rfl) ((s.c_prime_is_valid.continuous_2.const_mul _).add c) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      exact (mul_eq_zero.1 ((h_total_degree_5 _).deriv.symm.trans (k a ha))).resolve_left (Complex.exp_ne_zero _))
  have t2 : t.2 = 0 := funext fun i => Sym2.inductionOn i fun i j => (simple_weierstrass_curve i j 0).deriv.symm.trans
    (deriv_vanishes_under_constant_ratio (c := -t.1) o (fun i j => (hW i j).differentiableOn) (fun _ => id) m
      (fun a _ => by rw [(hD a).deriv, trivial_type_class]; linear_combination congrFun e a) i j)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 s.nonzero_complex_exponential_fundamentals
  have W_x_T_l : W = fun _ => sum_is_type_fn u := by
    funext x
    ext i j
    simp [W, sum_is_type_fn, t2]
  have norm_quotient_bound : D a = 0 := by
    have := hD a
    rw [W_x_T_l] at this
    exact this.unique (hasDerivAt_const _ _)
  have := congrFun e a
  rw [norm_quotient_bound, add_zero] at this
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right ha) t2

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
