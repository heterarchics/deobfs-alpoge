import Proofs.bounded_approximation_2
import Proofs.analytic_poly_growth_bounds
import Proofs.polynomial_growth_subring
import Proofs.symplectic_growth_bounds

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.trivial_iteration_bounds
open almost_complex_lattice_automorphic MvPolynomial
open matrix_determinant_diophantine_approximation (poly_degree_bound_structure filtration_pair)
open matrix_determinant_diophantine_approximation.J (equivariant_function_characterization_filtered_ring_approximation)
variable {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} [Fintype κ] {k : ℕ} {a b : vec_2 D.n ℝ → κ → ℂ}

theorem affine_set {r w : ℕ} {θ : vec_2 D.n ℝ → Fin r → ℂ} (W : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 θ w) (d : data_structure_height_bounds_and_theta_series_approximation D k b) :
    ∃ C : ℝ, ∀ y ∈ D.X, ∀ i, ‖θ y i‖ ^ k ≤ C * ‖b y‖ ^ w := by
  choose C hC using fun i => d.2 w (fun y => θ y i ^ k) (mul_comm w k ▸ (W.2 k _).2 ⟨X i ^ k, isHomogeneous_X_pow i k, by simp⟩)
  obtain ⟨C', h⟩ := Finite.exists_le C
  exact ⟨C', fun y m i => (norm_pow _ _).ge.trans ((hC i y m).trans (mul_le_mul_of_nonneg_right (h i) (by positivity)))⟩
theorem data_structure_height_bounds_and_theta_series_approximation.spectrum_ncard (mul_e2_eq_self : divisibility_base_property) (d : data_structure_height_bounds_and_theta_series_approximation D k b) {y} (m : y ∈ D.X) : b y ≠ 0 := fun z => by
  obtain ⟨r, θ, 𝒯, B⟩ := mul_e2_eq_self D 3 (by decide) dvd_rfl
  obtain ⟨w, W⟩ := B.full
  obtain ⟨C, h⟩ := affine_set W d
  refine B.model.ne y m (funext fun i => norm_eq_zero.1 (pow_eq_zero_iff d.1.ne' |>.1 (le_antisymm ?_ (by positivity))))
  simpa [z, W.1.ne'] using h y m i
theorem proportional_vectors_growth_bound_nonvanishing (lv : F.theta_abelian_variety_heights) (mul_e2_eq_self : divisibility_base_property) (it : good_tuple_structure_polynomial_representation_and_determinant_solvers.zilber_pink_proof) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) {Γ Y} (L : filtration_pair D Γ Y)
    (h : ∀ i, poly_degree_bound_structure D Γ 1 k (a · i) ∧ poly_degree_bound_structure D Γ 1 k (b · i)) (d : data_structure_height_bounds_and_theta_series_approximation D k b) (e : ∀ y ∈ D.X, ∀ i j, a y i * b y j = a y j * b y i) :
    ∃ t : ℂ, ∀ y ∈ D.X, a y = t • b y := by
  simp only [equivariant_function_characterization_filtered_ring_approximation] at h
  obtain ⟨r, θ, 𝒯, B⟩ := mul_e2_eq_self D 3 (by decide) dvd_rfl
  obtain ⟨w, W⟩ := B.full
  have I := fun j u m => it D 3 _ θ 𝒯 (by decide) dvd_rfl B w j Γ u m W ⟨L.1, ⟨L.2.1.ne'⟩⟩
  have n := fun y => data_structure_height_bounds_and_theta_series_approximation.spectrum_ncard mul_e2_eq_self d (y := y)
  obtain ⟨C, hC⟩ := affine_set W d
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ i, ∃ c : ℝ, ∀ y ∈ D.X, ‖a y i‖ ≤ max 1 c * ‖b y‖ := fun i => by
    obtain ⟨P, m, p⟩ := I k (fun y => a y i ^ w) ((good_tuple_structure_polynomial_representation_and_determinant_solvers.product_height D).pow_mem (h i).1.1 w) fun γ g y u =>
      (congrArg (· ^ w) ((h i).1.2 γ g y u)).trans (by ring)
    refine (bool_flag_fin4 m (max 1 C)).imp fun c hc y u => ?_
    have ρ := norm_pos_iff.2 (n y u)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((‖b y‖ : ℂ) ^ w)⁻¹ d.1
    have q : ‖s‖ ^ k = (‖b y‖ ^ w)⁻¹ := by rw [← norm_pow, hs, norm_inv, norm_pow, Complex.norm_real, norm_norm]
    have := hc _ ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => scaling_factor_existence d.1 (by
      rw [Pi.smul_apply, norm_smul, mul_pow, q, inv_mul_le_iff₀' (by positivity)]; exact hC y u j)) _ (p s y u)
    rw [norm_mul, norm_pow, norm_pow, q, ← div_eq_inv_mul, ← div_pow] at this
    exact (div_le_iff₀ ρ).1 (scaling_factor_existence W.1 this)
  choose c hc using extract_witness_from_existential_bounded_field_degree_framework
  obtain ⟨c', l⟩ := Finite.exists_le c
  choose α dα eα using fun i => (h i).1.1.1
  choose β n_diagonal_twist eβ using fun i => (h i).2.1.1
  obtain ⟨φ, h_diff_2, h_phi_compat⟩ := coeff_is_integral dα n_diagonal_twist (Set.forall_mem_image.2 fun y u => (Function.ne_iff.1 (n y u)).imp fun i v => (eβ i y u).symm.trans_ne v)
    (Set.forall_mem_image.2 fun y u i j => by rw [← eα i y u, ← eα j y u, ← eβ i y u, ← eβ j y u]; exact e y u i j)
  have f : ∀ y ∈ D.X, a y = φ (D.co D.y₀ y) • b y := fun y u => funext fun i =>
    (eα i y u).trans ((h_phi_compat _ ⟨y, u, rfl⟩ i).trans (congrArg _ (eβ i y u).symm))
  have H : D.smooth_decay_condition fun y => φ (D.co D.y₀ y) := ⟨φ, h_diff_2, fun _ _ => rfl⟩
  obtain ⟨P, m, p⟩ := I 0 _ ⟨H, max 1 c', 0, fun y u => by
      rw [pow_zero, mul_one, ← mul_le_mul_iff_left₀ (norm_pos_iff.2 (n y u)), ← norm_smul, ← f y u]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (hc i y u).trans (by gcongr; exact l i)⟩ fun γ g y u => by
    have v := good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset lv (L.1 g) u
    obtain ⟨i, z⟩ := Function.ne_iff.1 (n _ v)
    refine mul_right_cancel₀ z ((congrFun (f _ v) i).symm.trans (((h i).1.2 γ g y u).trans ?_))
    show _ * a y i = _
    rw [show b (multiplicative_action_instance γ y) i = _ * b y i from (h i).2.2 γ g y u, show a y i = _ * b y i from congrFun (f y u) i]
    ring
  refine ⟨φ (D.co D.y₀ D.y₀), fun y u => (f y u).trans (congrArg (· • _) (isPreconnected_connectedComponentIn.constant_of_mapsTo
    (Polynomial.finite_setOfPred_isRoot (m.map (eval 0)).ne_zero).isDiscrete ((ho D).2.1 _ H).1 (fun x v => ?_) u
      (mem_connectedComponentIn D.mem)))⟩
  simpa using p 0 x v
theorem eval2_U_j_scaling (lv : F.theta_abelian_variety_heights) (mul_e2_eq_self : divisibility_base_property) (it : good_tuple_structure_polynomial_representation_and_determinant_solvers.zilber_pink_proof) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) : proportional_tuple_existence := fun _ _ _ _ _ _ _ => proportional_vectors_growth_bound_nonvanishing lv mul_e2_eq_self it ho

end fast_growing_bounds_algebraic.irreducible_triple_structure.trivial_iteration_bounds
