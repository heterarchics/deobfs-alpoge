import Proofs.matrix_factorization_diophantine

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (special_theta_set)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y : vec_2 D.n ℝ} {B₀ : period_domain_seminorm_axiom_bundle D.L D.y₀}

theorem bound_monotone_in_parameter_diophantine_bounded_representation (h : transfer_structure_embedding_tower_proportionality D l r τ B q) {B' : ℕ} (k : B ≤ B') : transfer_structure_embedding_tower_proportionality D l r τ B' q := by
  obtain ⟨⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩, b, ⟨ζ, Z, c1, c2, abs_le_one_cases⟩, d⟩ := h
  exact ⟨⟨a1, a2, a3.imp fun _ e => ⟨e.1, e.2.1.trans k, e.2.2⟩, fun i => (a_le_t_minus_invR_times_J_with_Q i).imp fun _ e => ⟨e.1, e.2.1.trans k, e.2.2⟩, ackermann_bound_by_A⟩, b,
    ⟨ζ, Z, c1, fun A a => ⟨(c2 A a).1.trans (Nat.cast_le.2 k), (c2 A a).2⟩, abs_le_one_cases⟩, fun y hy v f => ⟨(d y hy v f).1, fun e =>
      ((d y hy v f).2 e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 k) (bounded_pairwise_distance hy.1 v))⟩⟩
theorem j_invariant_under_embedding : complex_exponential_at_rational (J (Fin g) ℤ) = J (Fin g) ℂ := Matrix.map_J _ (Int.castRingHom ℂ)
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
theorem embedding_preserves_conjugate_transpose (A : Matrix ι ι ℤ) : (complex_exponential_at_rational A)ᴴ = (complex_exponential_at_rational A)ᵀ := Matrix.ext fun i j => map_intCast (starRingEnd ℂ) (A j i)
theorem inverse_det_in_subring {K M : Matrix ι ι ℂ} (e : Mᴴ * K * M = K) {F F' G G' : Matrix ι d ℂ} {u u' : Matrix d d ℂ} (a : M * F = F' * u)
    (b : M * G = G' * u') : (G'ᴴ * K * F').det * u.det * star u'.det = (Gᴴ * K * F).det := by
  rw [← det_conjTranspose, ← det_mul, mul_comm, ← det_mul, Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, ← Matrix.mul_assoc u'ᴴ,
    ← conjTranspose_mul, ← b, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Gᴴ, Matrix.mul_assoc Gᴴ, e]
theorem conjugate_preserves_subring_membership {H : Matrix ι ι ℂ} (h : holomorphic_function monotone_sub.toSubring H) : holomorphic_function monotone_sub.toSubring (p_minus H) :=
  fun i j => mul_mem (monotone_sub.inv_mem (ofNat_mem monotone_sub 2)) (sub_mem (h.mul h i j) (h i j))
theorem det_conjugate_integer_product_in_subring {H : Matrix ι ι ℂ} (h : holomorphic_function monotone_sub.toSubring H) (M : Matrix ι ι ℤ) : (p_minus H * complex_exponential_at_rational M * p_minus H + (1 - p_minus H)).det ∈ monotone_sub :=
  holomorphic_function.det (S := monotone_sub.toSubring) fun i j => add_mem (((conjugate_preserves_subring_membership h).mul (integer_matrix_subring_membership _ M)).mul (conjugate_preserves_subring_membership h) i j)
    (sub_mem (map_one (complex_exponential_at_rational (ι := ι)) ▸ integer_matrix_subring_membership _ 1 i j) (conjugate_preserves_subring_membership h i j))
end

section
variable (h : transfer_structure_embedding_tower_proportionality D l r τ B q) (hB : matrix_factorization_of_submodule D.L D.y₀ D.y₀ B₀) {𝒥 : vec_2 D.n ℝ → ℂ} {p b : ℕ} {C : ℂ} (P : hermitian_complex_structure l τ B₀ p b 𝒥 C)
  (hy : y ∈ symplectic_structure D (over_morphism_component_properties l))
include hB
theorem existence_of_transition_matrix {γ : gl_int D.n} (a : γ ∈ D.tag_of 3) (hx : x ∈ D.X) : ∃ u : Matrix (Fin (W.derivation_as_end D)) (Fin (W.derivation_as_end D)) ℂ,
    complex_exponential_at_rational γ.1 * special_theta_set D B₀ x = special_theta_set D B₀ (multiplicative_action_instance γ x) * u ∧ u.det = D.twisted_determinant (integer_cast_bound_at_level D γ) x :=
  matrix_factorization_existence_diophantine_bounded_representation hB hx (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gamma_decomposition_galois_analytic_approximation (gamma_in_level3_implies_L_property a)).1 ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gamma_decomposition_galois_analytic_approximation (gamma_in_level3_implies_L_property a)).2.2 x hx)
theorem determinant_ratio_identity_diophantine_bounded_representation {γ : gl_int D.n} (a : γ ∈ D.tag_of 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : ((special_theta_set D B₀ (multiplicative_action_instance γ y))ᴴ * transpose_relation D.L ℂ * special_theta_set D B₀ (multiplicative_action_instance γ x)).det *
    D.twisted_determinant (integer_cast_bound_at_level D γ) x * star (D.twisted_determinant (integer_cast_bound_at_level D γ) y) = ((special_theta_set D B₀ y)ᴴ * transpose_relation D.L ℂ * special_theta_set D B₀ x).det := by
  obtain ⟨u, u1, double_submodule_via_product⟩ := existence_of_transition_matrix hB a hx
  obtain ⟨u', cone_u_mem, h_snd_unpair⟩ := existence_of_transition_matrix hB a hy
  rw [← double_submodule_via_product, ← h_snd_unpair]
  exact inverse_det_in_subring (by rw [embedding_preserves_conjugate_transpose]; exact M_invariant_under_int_symplectic (gamma_in_level3_implies_L_property a)) u1 cone_u_mem
theorem weight_function_nonzero_diophantine_bounded_representation {γ : gl_int D.n} (a : γ ∈ D.tag_of 3) (hx : x ∈ D.X) : D.twisted_determinant (integer_cast_bound_at_level D γ) x ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul ((determinant_ratio_identity_diophantine_bounded_representation hB a hx hx).trans_ne (pseudo_inverse_decomposition hB hx).1))
omit hB in
theorem denominator_scaling_identity (a : e7_structure h 3) (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) : complex_exponential_at_rational a.1.2.1 * extract_row_from_torus (τ x) = extract_row_from_torus (τ (multiplicative_action_instance a.1.1 x)) * matrix_quadratic_form_bounds.den a.1.2.1 (τ x) := by
  rw [a.2.2.2.2 x hx, num_den_product_identity _ (reindexed_product_function h hx)]
include P hy
theorem Z_F_family : ∃ φ : e7_structure h 3 →* ℂ, ∀ a, φ a * star (φ a) = 1 ∧ ∀ x ∈ symplectic_structure D (over_morphism_component_properties l),
    𝒥 (multiplicative_action_instance a.1.1 x) * (matrix_quadratic_form_bounds.den a.1.2.1 (τ x)).det ^ b = φ a * (D.twisted_determinant (integer_cast_bound_at_level D a.1.1) x ^ p * 𝒥 x) := by
  have fx : ∀ a : e7_structure h 3, ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), multiplicative_action_instance a.1.1 x ∈ symplectic_structure D (over_morphism_component_properties l) := fun a x => action_preserves_lattice_coset_diophantine_bounded_representation a.2.1 a.2.2.2.1
  have ring_int_embedding : ∀ a : e7_structure h 3, ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), D.twisted_determinant (integer_cast_bound_at_level D a.1.1) x ^ p * 𝒥 x ≠ 0 := fun a x hx =>
    mul_ne_zero (pow_ne_zero _ (weight_function_nonzero_diophantine_bounded_representation hB a.2.1 hx.1)) (P.2 x hx).1
  obtain ⟨χ, c0⟩ : ∃ χ : e7_structure h 3 → vec_2 D.n ℝ → ℂ, ∀ a, ∀ x ∈ symplectic_structure D (over_morphism_component_properties l),
      𝒥 (multiplicative_action_instance a.1.1 x) * (matrix_quadratic_form_bounds.den a.1.2.1 (τ x)).det ^ b = χ a x * (D.twisted_determinant (integer_cast_bound_at_level D a.1.1) x ^ p * 𝒥 x) :=
    ⟨fun a x => 𝒥 (multiplicative_action_instance a.1.1 x) * (matrix_quadratic_form_bounds.den a.1.2.1 (τ x)).det ^ b / (D.twisted_determinant (integer_cast_bound_at_level D a.1.1) x ^ p * 𝒥 x),
      fun a x hx => (div_mul_cancel₀ _ (ring_int_embedding a x hx)).symm⟩
  have c1 : ∀ a, ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), χ a x * star (χ a y) = 1 := fun a x hx => by
    have matrix_left_inverse := inverse_det_in_subring (K := J (Fin g) ℂ) (by
      rw [embedding_preserves_conjugate_transpose, ← matrix_quadratic_form_bounds.torus_fourier_theta_series.int_to_complex_matrix_transpose, ← j_invariant_under_embedding, ← map_mul, ← map_mul, SymplecticGroup.mem_iff'.1 a.1.2.2]) (denominator_scaling_identity h a hx) (denominator_scaling_identity h a hy)
    have e1 := (P.2 _ (fx a x hx)).2 _ (fx a y hy)
    have e2 := (P.2 x hx).2 y hy
    have g_inverse_lipschitz := congrArg star (c0 a y hy)
    have eventually_property_c_at_top := tau_difference_nonsingular h hx hy
    rw [(symm_tau_J_relations (reindexed_product_function h hy).1).1, (symm_tau_J_relations (reindexed_product_function h (fx a y hy)).1).1] at matrix_left_inverse
    rw [← dual_map_difference] at eventually_property_c_at_top
    simp only [star_mul', star_pow] at g_inverse_lipschitz
    refine mul_right_cancel₀ (mul_ne_zero P.1 (pow_ne_zero b eventually_property_c_at_top)) ?_
    nth_rw 1 [← e2]
    rw [← matrix_left_inverse, ← determinant_ratio_identity_diophantine_bounded_representation hB a.2.1 hx.1 hy.1]
    linear_combination (matrix_quadratic_form_bounds.den a.1.2.1 (τ x)).det ^ b * star (matrix_quadratic_form_bounds.den a.1.2.1 (τ y)).det ^ b * e1 -
      ((special_theta_set D B₀ (multiplicative_action_instance a.1.1 y))ᴴ * transpose_relation D.L ℂ * special_theta_set D B₀ (multiplicative_action_instance a.1.1 x)).det ^ p * (star (𝒥 (multiplicative_action_instance a.1.1 y)) *
        star (matrix_quadratic_form_bounds.den a.1.2.1 (τ y)).det ^ b * c0 a x hx + χ a x * (D.twisted_determinant (integer_cast_bound_at_level D a.1.1) x ^ p * 𝒥 x) * g_inverse_lipschitz)
  have c2 : ∀ a, ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), χ a x = χ a y := fun a x hx =>
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (c1 a y hy)) ((c1 a x hx).trans (c1 a y hy).symm)
  have abs_le_one_cases : ∀ a a', χ (a * a') y = χ a y * χ a' y := fun a a' => mul_right_cancel₀ (ring_int_embedding (a * a') y hy) (by
    rw [← c0 _ y hy, Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, big_o_mul_of_big_o, (((helper_lemma g).2.1 a'.1.2).2 _ (reindexed_product_function h hy)).2,
      ← a'.2.2.2.2 y hy, show integer_cast_bound_at_level D (a.1.1 * a'.1.1) = integer_cast_bound_at_level D a.1.1 * integer_cast_bound_at_level D a'.1.1 from gl_int_to_matrix_R_mul _ _, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.cocycle_multiplicativity arc_relation_property_instance eventual_algebraicity_holds hy.1
        (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gamma_decomposition_galois_analytic_approximation (gamma_in_level3_implies_L_property a'.2.1)).1 ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gamma_decomposition_galois_analytic_approximation (gamma_in_level3_implies_L_property a'.2.1)).2.2 y hy.1), det_mul, ← c2 a _ (fx a' y hy)]
    linear_combination (matrix_quadratic_form_bounds.den a'.1.2.1 (τ y)).det ^ b * c0 a _ (fx a' y hy) +
      χ a (multiplicative_action_instance a'.1.1 y) * D.twisted_determinant (integer_cast_bound_at_level D a.1.1) (multiplicative_action_instance a'.1.1 y) ^ p * c0 a' y hy)
  exact ⟨⟨⟨fun a => χ a y, mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (c1 1 y hy)) (by rw [← abs_le_one_cases, one_mul, one_mul])⟩, abs_le_one_cases⟩,
    fun a => ⟨c1 a y hy, fun x hx => (c0 a x hx).trans (congrArg (· * _) (c2 a x hx))⟩⟩
theorem box_eqv (s1 : holomorphic_function monotone_sub.toSubring (adjoin_matrix D.L (unit_conjugate y))) (s2 : holomorphic_function monotone_sub.toSubring (I • real_cast_bound_at_level (cast_to_complex (τ y)))) (a : e7_structure h 3)
    (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) : 𝒥 (multiplicative_action_instance a.1.1 x) * (matrix_quadratic_form_bounds.den a.1.2.1 (τ x)).det ^ b = D.twisted_determinant (integer_cast_bound_at_level D a.1.1) x ^ p * 𝒥 x := by
  obtain ⟨φ, c⟩ := Z_F_family h hB P hy
  have g2 := det_tau_minus_conjugate_nonzero (reindexed_product_function h hy)
  rw [← dual_map_difference] at g2
  have p1 := (via_exponential D y).symm.trans (pseudo_inverse_decomposition hB hy.1).2
  have p2 := scaled_vector_norm_identity (reindexed_product_function h hy)
  generalize adjoin_matrix D.L (unit_conjugate y) = H, I • real_cast_bound_at_level (cast_to_complex (τ y)) = H' at s1 s2 p1 p2
  have main_result_step_three : ∀ a : e7_structure h 3, φ a * (p_minus H * complex_exponential_at_rational a.1.1.1 * p_minus H + (1 - p_minus H)).det ^ p = (p_minus H' * complex_exponential_at_rational a.1.2.1 * p_minus H' + (1 - p_minus H')).det ^ b ∧
      (p_minus H' * complex_exponential_at_rational a.1.2.1 * p_minus H' + (1 - p_minus H')).det ^ b ≠ 0 := fun a => by
    obtain ⟨u, u1, double_submodule_via_product⟩ := existence_of_transition_matrix hB a.2.1 hy.1
    have f := action_preserves_lattice_coset_diophantine_bounded_representation a.2.1 a.2.2.2.1 hy
    have e1 := projection_determinant_identity (pseudo_inverse_decomposition hB hy.1).1 p1 (complex_exponential_at_rational a.1.1.1)
    have e2 := projection_determinant_identity g2 p2 (complex_exponential_at_rational a.1.2.1)
    have g_inverse_lipschitz := tau_difference_nonsingular h f hy
    rw [← dual_map_difference] at g_inverse_lipschitz
    rw [u1, ← Matrix.mul_assoc _ _ u, det_mul _ u, double_submodule_via_product] at e1
    rw [denominator_scaling_identity h a hy, ← Matrix.mul_assoc (tau_matrix _), det_mul] at e2
    refine ⟨mul_right_cancel₀ (mul_ne_zero P.1 (pow_ne_zero b g2)) ?_, pow_ne_zero _ (left_ne_zero_of_mul (e2.trans_ne
      (mul_ne_zero g_inverse_lipschitz (((helper_lemma g).2.1 _).2 _ (reindexed_product_function h hy)).1)))⟩
    nth_rw 1 [← (P.2 y hy).2 y hy]
    rw [mul_left_comm _ C, ← mul_pow, e2, mul_mul_mul_comm, ← mul_pow, e1]
    linear_combination (matrix_quadratic_form_bounds.den a.1.2.1 (τ y)).det ^ b * (P.2 _ f).2 y hy -
      star (𝒥 y) * ((special_theta_set D B₀ y)ᴴ * transpose_relation D.L ℂ * special_theta_set D B₀ (multiplicative_action_instance a.1.1 y)).det ^ p * (c a).2 y hy
  have u0 := fun a => right_ne_zero_of_mul ((main_result_step_three a).1.trans_ne (main_result_step_three a).2)
  have g1 := pow_mem (det_of_matrix_polynomial_in_subalgebra (A := fun m : ℤ => complex_exponential_at_rational (a ^ m).1.1.1) (matrix_entry_in_mod3_subalgebra ((Units.coeHom _).comp ((MonoidHom.fst _ _).comp
    (e7_structure h 3).subtype)) (γ := a) (((field_property_instance D 3).1 _).1 a.2.1).2) (p_minus H) (p_minus H) (1 - p_minus H)) p
  have eta2_over_eta3_cubed := pow_mem (det_of_matrix_polynomial_in_subalgebra (A := fun m : ℤ => complex_exponential_at_rational (a ^ m).1.2.1) (matrix_entry_in_mod3_subalgebra ((Submonoid.subtype _).comp ((MonoidHom.snd _ _).comp
    (e7_structure h 3).subtype)) (γ := a) a.2.2.1) (p_minus H') (p_minus H') (1 - p_minus H')) b
  have i := torsion_subgroup_trivial (left_ne_zero_of_mul_eq_one (c a).1) (Function.ne_iff.2 ⟨0, u0 (a ^ (0 : ℤ))⟩) g1 (Set.mem_of_eq_of_mem
    (funext fun m => (congrArg (· * _) (map_zpow φ a m).symm).trans (main_result_step_three (a ^ m)).1) eta2_over_eta3_cubed)
  have z : φ a ∈ monotone_sub := Set.mem_of_eq_of_mem (eq_div_of_mul_eq (u0 a) (main_result_step_three a).1)
    (monotone_sub.div_mem (pow_mem (det_conjugate_integer_product_in_subring s2 _) b) (pow_mem (det_conjugate_integer_product_in_subring s1 _) p))
  have := small i fun σ => by
    have := star_commute_norm_identity z σ
    rw [(c a).1, map_one, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
    rw [map_div₀, map_sub, map_one, map_ofNat, norm_div, Complex.norm_ofNat, div_lt_one three_pos]
    linarith [norm_sub_le (σ (φ a)) 1, norm_one (α := ℂ)]
  rw [(c a).2 x hx, sub_eq_zero.1 ((div_eq_zero_iff.1 this).resolve_right three_ne_zero), one_mul]
end

theorem main_result_86 (k : domain_regular_axiom) (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (nu : ackermann_growth_bounds_3) (combine_tori : spectral_and_orbit_bound) (scalar_mul_preserves_valuation : bounded_rational_solution_existence_bounded_complex_field_properties) (sp : bounded_skew_adjoint_approximation) (coefficient_true_branch : h_evaluation_property) (trace_norm_lt_one_implies_x_small : fixed_point_approximation_matrix_determinant_diophantine_approximation) : descent_approximation_framework.jacobian_power_bound := fun n g =>
  ⟨1, one_pos, fun D l r τ B q p b 𝒥 C n1 s1 h a _ C0 e => by
    rw [one_mul, one_mul, pow_one]
    refine ⟨⟨a, jet_implies h k⟩, ⟨C, C0, e⟩, fun γ m δ c1 c2 abs_le_one_cases x hx => ?_⟩
    replace h := bound_monotone_in_parameter_diophantine_bounded_representation h (Nat.le_add_right B (transpose_relation D.L ℤ).det.natAbs)
    have matrix_right_inverse : |(transpose_relation D.L ℤ).det| ≤ (B + (transpose_relation D.L ℤ).det.natAbs : ℕ) := by push_cast; omega
    obtain ⟨B₀, hB⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.param_matrix (D := D)
    obtain ⟨C', P⟩ := bounded_ratio_witness h hB k a C0 e
    obtain ⟨y, hy, Z, -, s⟩ := (bounded_search_existence coefficient_true_branch trace_norm_lt_one_implies_x_small n g q).choose_spec D l r τ _ n1 s1 matrix_right_inverse h x hx
    obtain ⟨_, _, _, -, t⟩ := (main_existence_with_rank gamma_existence_2 nu combine_tori scalar_mul_preserves_valuation sp n g q).choose_spec D l r τ _ n1 s1 matrix_right_inverse h
    obtain ⟨_, _, -, t1, t2⟩ := (t Z _ le_rfl).2 y hy s
    exact box_eqv h hB P hy t1.1 t2.1 ⟨(γ, δ), m, c1, c2, abs_le_one_cases⟩ hx⟩

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
