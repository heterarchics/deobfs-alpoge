import Proofs.monotone_in_bound
import Proofs.taylor_fourier_coordinate
import Proofs.inverse_branch_analyticity
import Proofs.bounded_function_subalgebra
import Proofs.galois_span_factorization

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.linear_dependence_coefficient_bound
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix Complex Metric K Function
open matrix_entrywise_analytic_complex_structure_analytic_matrices.Y (e2_is_unit hom_composition_action)
open matrix_quadratic_form_bounds (ex)
variable {D : data_bundle_almost_complex_lattice_automorphic} {R b c j k m : ℕ} {F : ℕ → ℕ} {t : Fin m → ℝ}

instance iterate_bound_instance_coefficient_exponential_growth_bounds {g : fast_growing_structure F} {B : growth_param_conditions R} : sc_reaches_class (sc_from_growth g B) (F^[j] R) j := ⟨le_rfl⟩
theorem q_nonneg (g : fast_growing_structure F) (s : bounded_integral_element_bounded_integrality D R) {t : ℕ} (k : ℕ) {j : ℕ} [h : sc_reaches_class (sc_from_growth g s.1) t j] (l : j ≤ k := by decide) : t ≤ F^[k] R :=
  count_in_set (sc_from_growth g s.1) t k l
section
variable {E : Type} [SeminormedAddGroup E] {y : E}
theorem exp_bound_coefficient_exponential_growth_bounds : filter_add_step b y ≤ Real.exp (b * b * (1 + ‖y‖)) := by
  rw [mul_assoc, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (b * (1 + ‖y‖))]) b
theorem sharper_bound (h : 1 ≤ b) : filter_add_step b y ≤ ((2 * b * b) ^ b : ℕ) * Real.exp ((1 + ‖y‖) / 2) := by
  have : (0 : ℝ) < b := Nat.cast_pos.2 h
  rw [show (1 + ‖y‖) / 2 = b * ((1 + ‖y‖) / (2 * b)) by field_simp, Real.exp_nat_mul, Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity))) b
  push_cast
  field_simp
end
theorem rational_approximation_bound_coefficient_exponential_growth_bounds {p q : ℕ} (h : 0 < q) (a : p ≤ R) (a' : q ≤ R) : vanishing_ideal_cone_geometry R ((p : ℚ) / q) := by
  refine ⟨Polynomial.C (q : ℤ) * Polynomial.X + Polynomial.C (-p : ℤ), fun e => ?_, Polynomial.natDegree_linear_le.trans (by omega), fun i => ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) e
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
    simp at this
    omega
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, abs_le]
    split_ifs <;> omega
  · have : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
    simp [mul_div_cancel₀, this]

def zeta_first_n_coords (z : Fin m → ℂ) (j : Fin m) : ℂ := ex (z j / 6)
theorem norm_of_scaled_exponential (z : Fin m → ℂ) (j : Fin m) : ‖zeta_first_n_coords z j‖ = Real.exp (-(Real.pi / 3 * (z j).im)) := by
  rw [zeta_first_n_coords, ex, norm_exp]
  simp
  ring
theorem scaled_exponential_in_closed_ball {z : Fin m → ℂ} (h : ∀ j, 0 ≤ (z j).im) : zeta_first_n_coords z ∈ closedBall (0 : Fin m → ℂ) (1 + 1 / b) :=
  mem_closedBall_zero_iff.2 (((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (norm_of_scaled_exponential z j).trans_le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := h j; positivity)))).trans (le_add_of_nonneg_right (by positivity)))
theorem norm_I_mul_real_le_norm (t : Fin m → ℝ) : ‖fun j => I * t j‖ ≤ ‖t‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => by simpa using norm_le_pi_norm t j
theorem exponential_lower_bound_via_sup {A W : ℝ} (t0 : ∀ j, 0 ≤ t j) (h0 : A ≤ W) (h : ∀ j, A ≤ W * Real.exp (-t j)) : A ≤ W * Real.exp (-‖t‖) := by
  cases isEmpty_or_nonempty (Fin m)
  · simpa [Subsingleton.elim t 0] using h0
  · obtain ⟨j, u⟩ := Finite.exists_max t
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i => (Real.norm_of_nonneg (t0 i)).trans_le (u i))
      ((le_abs_self _).trans (norm_le_pi_norm t j)) ▸ h j
theorem eval2_hom_from_subring {a : D.cone_data_approximation_admissibility} (n : differential_matrix_data R b a) {x} (hx : x ∈ a.K) {z : Fin a.m → ℂ} (h : ∀ j, 0 ≤ (z j).im) :
    ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ ≤ filter_add_step b z ∧ 1 ≤ filter_add_step b z * ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ :=
  let ⟨_, _, _, u⟩ := n.tr x hx z fun j => (neg_nonpos.2 (by positivity)).trans (h j); u
theorem infl_bound_via {A u v : ℝ} (h : 1 ≤ u * v) (a : 0 ≤ A) : A ≤ A * v ^ k * u ^ k :=
  (le_mul_of_one_le_right a (one_le_pow₀ h (n := k))).trans_eq (by ring)

theorem single_element_monomial (property_N : N.structural_axioms) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (block_embed : matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family) {a : D.cone_data_approximation_admissibility} (n : differential_matrix_data R b a) (bound_iterated : 1 ≤ b) (l : (b * (1 + 4)) ^ b ≤ c) {x} (hx : x ∈ a.K)
    {f} (h : D.symplectic_change_of_basis 3 k f) {s : ℝ} (u : ∀ y ∈ closed_ball_in_X D c, ‖f y‖ ≤ s) : ∃ Θ : (Fin a.m → ℂ) → ℂ, DifferentiableOn ℂ Θ (closedBall 0 (1 + 1 / b)) ∧
      (∀ q ∈ closedBall 0 (1 + 1 / b : ℝ), ‖Θ q‖ ≤ s * c ^ k ∧ (matrix_entrywise_analytic_complex_structure_analytic_matrices.auxiliary_structure_parametric_polynomial_construction_3 D k f → (∃ j, q j = 0) → Θ q = 0)) ∧
      ∀ z y, (∀ j, 0 ≤ (z j).im) → D.structure_morphism_data (a.cone_vector z) x y → ‖f y‖ = ‖Θ (zeta_first_n_coords z)‖ * ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ ^ k := by
  have tr := n.tr x hx
  have h_eta_ne_one : (1 / b : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 bound_iterated) b.cast_nonneg
  have eta_pos : (0 : ℝ) ≤ 1 / b := by positivity
  generalize (1 / b : ℝ) = η at *
  obtain ⟨x', t', -⟩ := tr (fun _ => -(I * η)) fun j => by simp
  have X := a.annihilator_is_zero.2 hx
  obtain ⟨η', e0, O, -, o, -, H⟩ := block_embed D 3 a {x'} three_pos isCompact_singleton (Set.singleton_subset_iff.2 t'.1)
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  replace o : D.co D.y₀ x' ∈ O := o ⟨x', rfl, rfl⟩
  obtain ⟨ring_int_embedding, cayley_transform_cayley_transform_exponential, -⟩ := (cn D).1 _ (e2_is_unit property_N a _) x X x' t'
  obtain ⟨ρ, e⟩ : ∃ ρ, ρ = Real.exp (Real.pi / 3 * η) := ⟨_, rfl⟩
  have r : 1 + η ≤ ρ := by nlinarith [Real.add_one_le_exp (Real.pi / 3 * η), Real.pi_gt_three]
  have height_zero_real : 0 < ρ := by linarith
  have mp : ∀ q ∈ closedBall (0 : Fin a.m → ℂ) ρ, ((ρ : ℂ)⁻¹ • q, D.co D.y₀ x') ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η' / (3 : ℕ))) ×ˢ O :=
    fun q m => ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt (by
      rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg height_zero_real.le]
      exact inv_mul_le_one_of_le₀ (mem_closedBall_zero_iff.1 m) height_zero_real.le) (Real.one_lt_exp_iff.2 (by positivity))), o⟩
  obtain ⟨T, eT⟩ : ∃ T : (Fin a.m → ℂ) → ℂ, T = fun q => Θ ((ρ : ℂ)⁻¹ • q, D.co D.y₀ x') / D.twisted_determinant (D.e2 (a.cone_vector fun _ => -(I * η))) x ^ k := ⟨_, rfl⟩
  have d : DifferentiableOn ℂ T (closedBall 0 ρ) := eT ▸ direct_sum_decomposition.differentiable_division_by_constant (a1.differentiableOn.comp (by fun_prop) mp) _
  have key : ∀ z y, (∀ j, -η ≤ (z j).im) → D.structure_morphism_data (a.cone_vector z) x y → ‖f y‖ = ‖T (zeta_first_n_coords z)‖ * ‖D.twisted_determinant (D.e2 (a.cone_vector z)) x‖ ^ k := fun z y hz t => by
    obtain ⟨z, rfl⟩ : ∃ z', z = z' + fun _ => -(I * η) := ⟨_, (sub_add_cancel _ _).symm⟩
    have e1 := (property_N D).2.1 a z fun _ => -(I * η)
    have e2 : (ρ : ℂ)⁻¹ • zeta_first_n_coords (z + fun _ => -(I * η)) = fun j => ex (z j / (2 * (3 : ℕ))) := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, e, ofReal_exp, ← exp_neg, zeta_first_n_coords, ex, ex, ← exp_add, Pi.add_apply]
      congr 1
      push_cast
      linear_combination (-(Real.pi / 3) * η) * I_sq
    rw [← a2 x' t'.1 o z y (fun j => by have := hz j; simp at this; linarith)
      ((hom_composition_action property_N X (e2_is_unit property_N a _) t' (e2_is_unit property_N a z)).2 (e1 ▸ t)), ← norm_pow, ← norm_mul, e1, cayley_transform_cayley_transform_exponential, eT]
    simp only [e2]
    congr 1
    rw [mul_pow]
    field_simp
  have extract_witness_from_existential_bounded_field_degree_framework := direct_sum_decomposition.imaginary_axis_bound height_zero_real d (S := s * c ^ k) fun w hw => by
    obtain ⟨z, int_weight_to_lie⟩ : ∃ z : Fin a.m → ℂ, z = fun j => (3 / Real.pi * arg (w j) : ℝ) - I * η := ⟨_, rfl⟩
    have im : ∀ j, -η ≤ (z j).im := fun j => by rw [int_weight_to_lie]; simp only [sub_im, ofReal_im, I_mul_im, ofReal_re, zero_sub, le_refl]
    have nz : ‖z‖ ≤ (4 : ℕ) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      rw [int_weight_to_lie]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_of_nonneg eta_pos, norm_mul, Real.norm_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (abs_arg_le_pi (w j)) (by positivity : 0 ≤ 3 / Real.pi)
      rw [div_mul_cancel₀ _ Real.pi_ne_zero] at this
      rw [Real.norm_eq_abs, Nat.cast_ofNat]
      linarith
    have embed_torsion : zeta_first_n_coords z = w := funext fun j => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [← norm_mul_exp_arg_mul_I (w j), hw, e, ofReal_exp, ← exp_add, zeta_first_n_coords, ex, int_weight_to_lie]
      congr 1
      push_cast
      have i : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ this
      linear_combination (-(Real.pi / 3) * η) * I_sq + (arg (w j) * I) * i
    obtain ⟨y, t, one_le_y_x, -, h_zero_set_cover⟩ := tr z im
    have p := tower_bounded_by_base_diophantine_approximation_and_covering nz l
    refine (infl_bound_via (k := k) (h_zero_set_cover.trans (mul_le_mul_of_nonneg_right p (norm_nonneg _))) (norm_nonneg _)).trans ?_
    rw [← embed_torsion, ← key z y im t]
    exact mul_le_mul_of_nonneg_right (u y ⟨t.1, one_le_y_x.trans p⟩) (by positivity)
  have block_extract_lower_right := closedBall_subset_closedBall (x := (0 : Fin a.m → ℂ)) r
  exact ⟨T, d.mono block_extract_lower_right, fun q m => ⟨extract_witness_from_existential_bounded_field_degree_framework q (block_extract_lower_right m), fun v ⟨j, w⟩ => by rw [eT]; simp only [a3 v _ (mp q (block_extract_lower_right m)) ⟨j, by simp [w]⟩, zero_div]⟩,
    fun z y v => key z y fun j => (neg_nonpos.2 eta_pos).trans (v j)⟩

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.linear_dependence_coefficient_bound
