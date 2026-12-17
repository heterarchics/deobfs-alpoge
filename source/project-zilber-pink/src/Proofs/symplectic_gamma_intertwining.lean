import Proofs.shimura_period_map
import Proofs.lie_algebra_complexification

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_matrix_symplectic.structure_morphism_data
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (matrix_over triplet_structure anti_commutes_with_J cast_to_complex symm_implies inverse_sq_list)
open theta_series_lie_algebra (submodule_of_sub make_tuple six_zero_instance fromBlocks_2 g_inverse_lipschitz real_cast_bound_at_level low extended_siegel_domain at_5 delta_i abs_ev scaled_y0 seminorm_axioms symplectic_embedding_axioms orbit_decomposition_axioms complex_conjugation_axioms is_product_function neighborhood_structure)
variable {n g r : ℕ}

section
variable {γ X : matrix_over g ℝ} (h : γ ∈ symplecticGroup (Fin g) ℝ)
include h
theorem i_two_ge_one : γ * γ⁻¹ = 1 := mul_nonsing_inv _ (SymplecticGroup.symplectic_det h)
theorem inv_gamma_mul_eq_one : γ⁻¹ * γ = 1 := nonsing_inv_mul _ (SymplecticGroup.symplectic_det h)
theorem lift_factorization_existence {A B : matrix_over g ℝ} (e : A * γ = B * γ) : A = B := by rw [← mul_one A, ← i_two_ge_one h, ← mul_assoc, e, mul_assoc, i_two_ge_one h, mul_one]
theorem real_part_of_2i_mu : γᵀ * J (Fin g) ℝ = J (Fin g) ℝ * γ⁻¹ := lift_factorization_existence h (by rw [SymplecticGroup.mem_iff'.1 h, mul_assoc, inv_gamma_mul_eq_one h, mul_one])
theorem j_invariant_like : J (Fin g) ℝ * γ = γ⁻¹ᵀ * J (Fin g) ℝ := by
  conv_rhs => rw [← SymplecticGroup.mem_iff'.1 h, ← mul_assoc, ← mul_assoc, ← transpose_mul, i_two_ge_one h, transpose_one, one_mul]
theorem inv_gamma_in_symplectic_group : γ⁻¹ ∈ symplecticGroup (Fin g) ℝ := SymplecticGroup.mem_iff'.2 (by rw [← j_invariant_like h, mul_assoc, i_two_ge_one h, mul_one])
theorem conjugation_preserves_property_symplectic_gamma_intertwining (x : anti_commutes_with_J X) : anti_commutes_with_J (γ * X * γ⁻¹) := by
  rw [anti_commutes_with_J] at x ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) γ⁻¹ᵀ * x * γ⁻¹ + γ⁻¹ᵀ * Xᵀ * real_part_of_2i_mu h + j_invariant_like h * X * γ⁻¹
theorem antisymmetry_scalar (p q : is_product_function g r ℝ) : make_tuple (γ * p) (γ * q) = make_tuple p q := by
  have e : ∀ p q : is_product_function g r ℝ, (γ * p)ᵀ * J (Fin g) ℝ * (γ * q) = pᵀ * J (Fin g) ℝ * q := fun p q => by
    rw [transpose_mul, Matrix.mul_assoc pᵀ, real_part_of_2i_mu h, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹, inv_gamma_mul_eq_one h, Matrix.one_mul,
      Matrix.mul_assoc]
  rw [make_tuple, make_tuple, e, e]
end
theorem pairing_matrix_expansion {X : matrix_over g ℝ} (x : anti_commutes_with_J X) (p q : is_product_function g r ℝ) : make_tuple p (X * q) = -(qᵀ * (J (Fin g) ℝ * X) * p) - pᵀ * (J (Fin g) ℝ * X) * q := by
  rw [make_tuple, transpose_mul, Matrix.mul_assoc qᵀ, eq_neg_of_add_eq_zero_left x]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
theorem pairing_neg_right (p q : is_product_function g r ℝ) : make_tuple p (-q) = -make_tuple p q := by
  simp only [make_tuple, transpose_neg, Matrix.mul_neg, Matrix.neg_mul]; abel
theorem constant_direction_field {τ : triplet_structure g} (h : τ ∈ symm_implies g) : ∃ γ ∈ symplecticGroup (Fin g) ℝ, cast_to_complex τ * γ = γ * J (Fin g) ℝ := by
  obtain ⟨P', P, -, i', e, -⟩ := q_selfadjoint_factorization h.2 (T := 1) (by simp)
  have i := mul_eq_one_comm.1 i'
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have t' := mul_eq_one_comm.1 t
  have x : (τ.map re)ᵀ = τ.map re := h.1.map re
  have y : (τ.map im)⁻¹ = P' * P'ᵀ := inv_eq_left_inv (by rw [e, mul_assoc, ← mul_assoc P'ᵀ, t', one_mul, i'])
  refine ⟨fromBlocks Pᵀ (τ.map re * P') 0 P', SymplecticGroup.mem_iff.2 ?_, ?_⟩
  · simp [J, fromBlocks_transpose, fromBlocks_multiply, mul_assoc, ← mul_assoc Pᵀ, i', t, x]
  · rw [cast_to_complex, y, e]
    simp [J, fromBlocks_multiply, mul_assoc, add_mul, t', i]

theorem complexification_commutes_with_construction (c : ℝ) (a : matrix_over g ℝ) (v : is_product_function g r ℝ) (S : neighborhood_structure r ℝ) : real_cast_bound_at_level (submodule_of_sub c a v S) = submodule_of_sub (c : ℂ) (real_cast_bound_at_level a) (real_cast_bound_at_level v) (real_cast_bound_at_level S) := by
  have e : ∀ i j, ((J (Fin g) ℝ i j : ℝ) : ℂ) = J (Fin g) ℂ i j := by rintro (i | i) (j | j) <;> simp [J, one_apply, apply_ite ofReal]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (g_inverse_lipschitz g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (g_inverse_lipschitz g r).surjective j <;>
    simp [real_cast_bound_at_level, submodule_of_sub, fromBlocks_2, mul_apply, e, one_apply, apply_ite ofReal]
def block_matrix_construction_one (X : matrix_over g ℝ) (v : is_product_function g r ℝ) (B : neighborhood_structure r ℝ) : matrix_over (g + r) ℝ := submodule_of_sub 0 X (-(X * v)) (-((2 : ℝ) • B) - (2 : ℝ)⁻¹ • make_tuple v (X * v))
def matrix_subring_image (v : is_product_function g r ℝ) (A : neighborhood_structure r ℝ) : matrix_over (g + r) ℝ := submodule_of_sub 1 0 v ((2 : ℝ) • A)
def neg_twice_imag_part (μ : vec_2 n ℂ) : vec_2 n ℝ := fun i => -2 * (μ i).im
def evaluated_family_in_kernel (μ : vec_2 n ℂ) : vec_2 n ℝ := fun i => 2 * (μ i).re
theorem real_matrix_mul_commutes_with_re (a : sq_matrix n ℝ) (μ : vec_2 n ℂ) : neg_twice_imag_part (a.map ofReal *ᵥ μ) = a *ᵥ neg_twice_imag_part μ := by
  ext i; simp [neg_twice_imag_part, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem real_matrix_mul_commutes_with_double_re (a : sq_matrix n ℝ) (μ : vec_2 n ℂ) : evaluated_family_in_kernel (a.map ofReal *ᵥ μ) = a *ᵥ evaluated_family_in_kernel μ := by
  ext i; simp [evaluated_family_in_kernel, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem zero_is_symplectic : anti_commutes_with_J (0 : matrix_over g ℝ) := by simp [anti_commutes_with_J]

variable {ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ} {T : triplet_structure (g + r)} {μ : vec_2 n ℂ} {p : matrix_over (g + r) ℝ} {a : sq_matrix n ℝ}
theorem membership_characterization_symplectic_gamma_intertwining (good_point_struct : seminorm_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) : shift_le_x ρ T μ ↔ T ∈ extended_siegel_domain g r ∧ rank_in_subset ρ ℝ (neg_twice_imag_part μ) = block_matrix_construction_one (cast_to_complex (delta_i T)) (abs_ev T) ((at_5 T).map im) ∧
    rank_in_subset ρ ℝ (evaluated_family_in_kernel μ) = matrix_subring_image (abs_ev T) ((at_5 T).map re) := and_congr_right fun h => by
  have k : ∀ x : vec_2 n ℝ, rank_in_subset ρ ℂ (unit_conjugate x) = real_cast_bound_at_level (rank_in_subset ρ ℝ x) := fun x => by
    ext; simp [rank_in_subset, real_cast_bound_at_level, unit_conjugate, Fintype.linearCombination_apply, Matrix.sum_apply]
  have e : (2 * I) • μ = unit_conjugate (neg_twice_imag_part μ) + I • unit_conjugate (evaluated_family_in_kernel μ) := funext fun i => Complex.ext (by simp [unit_conjugate, neg_twice_imag_part, evaluated_family_in_kernel]) (by simp [unit_conjugate, neg_twice_imag_part, evaluated_family_in_kernel])
  have f : theta_series_lie_algebra.to_onnf_abbrev T = real_cast_bound_at_level (block_matrix_construction_one (cast_to_complex (delta_i T)) (abs_ev T) ((at_5 T).map im)) + I • real_cast_bound_at_level (matrix_subring_image (abs_ev T) ((at_5 T).map re)) := by
    rw [(valuation_integral_closure_convergence g r T h).2.2.1, block_matrix_construction_one, matrix_subring_image, complexification_commutes_with_construction, complexification_commutes_with_construction, ((good_point_struct g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
    generalize make_tuple (abs_ev T) (cast_to_complex (delta_i T) * abs_ev T) = K
    generalize cast_to_complex (delta_i T) * abs_ev T = W
    congr 1
    · simp
    all_goals ext i j; refine Complex.ext ?_ ?_ <;> simp [real_cast_bound_at_level]
  rw [f, ← map_smul, e, map_add, map_smul, k, k, eq_comm]
  simp [← Matrix.ext_iff, real_cast_bound_at_level, Complex.ext_iff, forall_and]

theorem map_submodule_by_linear (l : inverse_sq_list) (good_point_struct : seminorm_axioms) (M2 : symplectic_embedding_axioms) (block_matrix_type : orbit_decomposition_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) {γ : matrix_over g ℝ} (s : γ ∈ symplecticGroup (Fin g) ℝ) {b : is_product_function g r ℝ}
    {c : neighborhood_structure r ℝ} (cs : c.IsSymm) (A : local_data_structure_p_adic_valuation_galois_2 ρ ℝ (six_zero_instance γ b c) a) (h : shift_le_x ρ T μ) {τ : triplet_structure g} (t : τ ∈ symm_implies g) (e : cast_to_complex τ = γ * cast_to_complex (delta_i T) * γ⁻¹) :
    shift_le_x ρ (scaled_y0 τ (γ * abs_ev T + b) (at_5 T + real_cast_bound_at_level (c + (2 : ℝ)⁻¹ • make_tuple b (γ * abs_ev T)))) (a.map ofReal *ᵥ μ) := by
  obtain ⟨m, x, y⟩ := (membership_characterization_symplectic_gamma_intertwining good_point_struct valuation_integral_closure_convergence).1 h
  obtain ⟨m', p1, p2, two_pow_le_ack_three, -⟩ := (block_matrix_type g r).2.1 τ t (γ * abs_ev T + b) _ (((block_matrix_type g r).1 T m).2.1.add
    ((cs.add (((good_point_struct g r).1 ℝ 0 0 0 0 0 b (γ * abs_ev T) 0 0).2.2.2.1.smul (2 : ℝ)⁻¹)).map ofReal))
  have k := (((M2 g r).1 ℝ).2.2 γ s b c).2.2
  have w : γ * (cast_to_complex (delta_i T) * abs_ev T) = cast_to_complex τ * (γ * abs_ev T) := by
    rw [e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹, inv_gamma_mul_eq_one s, Matrix.one_mul]
  refine (membership_characterization_symplectic_gamma_intertwining good_point_struct valuation_integral_closure_convergence).2 ⟨m', lift_factorization_existence A.1 ?_, lift_factorization_existence A.1 ?_⟩
  · erw [p1, p2, two_pow_le_ack_three]
    rw [real_matrix_mul_commutes_with_re, A.2.2, x, block_matrix_construction_one, k _ _ _ _ ((l g).1 (delta_i T) m.2).2.1, block_matrix_construction_one, ← e, ← antisymmetry_scalar s (abs_ev T), Matrix.mul_neg, w, pairing_neg_right]
    congr 2
    · rw [Matrix.mul_add]; module
    · rw [show (at_5 T + (c + (2 : ℝ)⁻¹ • make_tuple b (γ * abs_ev T)).map ofReal).map im = (at_5 T).map im from by ext; simp [-ofReal_add]]
      simp only [pairing_matrix_expansion ((l g).1 _ t).2.1]
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]
      module
  · erw [p2, two_pow_le_ack_three]
    rw [real_matrix_mul_commutes_with_double_re, A.2.2, y, matrix_subring_image, k _ _ _ _ zero_is_symplectic, matrix_subring_image]
    congr 2
    · simp
    · simp
    · rw [show (at_5 T + (c + (2 : ℝ)⁻¹ • make_tuple b (γ * abs_ev T)).map ofReal).map re = (at_5 T).map re + (c + (2 : ℝ)⁻¹ • make_tuple b (γ * abs_ev T)) from by
        ext; simp [-ofReal_add], show make_tuple b (γ * 0 * γ⁻¹ * b) = 0 by simp [make_tuple]]
      module

theorem surjectivity_implies_main_result (l : inverse_sq_list) (good_point_struct : seminorm_axioms) (M2 : symplectic_embedding_axioms) (block_matrix_type : orbit_decomposition_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms)
    (ce : ∀ g (X : matrix_over g ℝ), X * X = -1 → (-(J (Fin g) ℝ * X)).PosDef → ∃ τ ∈ symm_implies g, cast_to_complex τ = X) (quarter_min : theta_functoriality) (special_mu_set : hodge_locus_property) : real_periodicity_property := by
  intro n g r 𝔲 D ρ T₀ μ₀ P h₀
  obtain ⟨inj, height_range_card, commutator_x, -, -, g2⟩ := quarter_min n g r 𝔲 D ρ P ℝ
  have good_dim := (special_mu_set n g r 𝔲 D ρ T₀ μ₀ P h₀).2
  have keep : ∀ p a, local_data_structure_p_adic_valuation_galois_2 ρ ℝ p a → ∀ μ ∈ affine_set D μ₀, a.map ofReal *ᵥ μ ∈ affine_set D μ₀ := fun p a A μ m => by
    obtain ⟨γ, s, b, c, cs, rfl⟩ := (((M2 g r).1 ℝ).1 p).1 ⟨A.1, A.2.1⟩
    obtain ⟨T, h⟩ := (good_dim μ).1 m
    obtain ⟨q_bracket_bound, -, pm_identity, -⟩ := (l g).1 (delta_i T) h.1.2
    obtain ⟨τ, t, e⟩ := ce g (γ * cast_to_complex (delta_i T) * γ⁻¹) (by
      linear_combination (norm := noncomm_ring) γ * cast_to_complex (delta_i T) * inv_gamma_mul_eq_one s * cast_to_complex (delta_i T) * γ⁻¹ + γ * q_bracket_bound * γ⁻¹ - i_two_ge_one s) (by
      have := pm_identity.conjTranspose_mul_mul_same (B := γ⁻¹) (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ (inv_gamma_mul_eq_one s)))
      rwa [conjTranspose_eq_transpose_of_trivial, matrix_quadratic_form_bounds.neg_j_times_tau, mul_neg, neg_mul, ← mul_assoc, ← j_invariant_like s, mul_assoc (J _ _), mul_assoc (J _ _)] at this)
    exact (good_dim _).2 ⟨_, map_submodule_by_linear l good_point_struct M2 block_matrix_type valuation_integral_closure_convergence s cs A h t e⟩
  have tag_of : ∀ T μ, shift_le_x ρ T μ → rank_in_subset ρ ℝ (ad D.L ℝ (evaluated_family_in_kernel μ) *ᵥ neg_twice_imag_part μ) = submodule_of_sub 0 0 0 ((4 : ℝ) • (at_5 T).map im) := fun T μ h => by
    obtain ⟨m, x, y⟩ := (membership_characterization_symplectic_gamma_intertwining good_point_struct valuation_integral_closure_convergence).1 h
    rw [commutator_x, x, y, block_matrix_construction_one, matrix_subring_image, ((good_point_struct g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.2.2.2 zero_is_symplectic ((l g).1 (delta_i T) m.2).2.1, pairing_neg_right]
    congr 1
    · simp
    · simp
    · module
  refine ⟨fun p a A => ?_, fun T μ h e => ?_, fun a A T μ T' h h' => ?_⟩
  · have u : IsUnit a := mulVec_injective_iff_isUnit.1 fun x y e => inj (by
      rw [← one_mul (rank_in_subset ρ ℝ x), ← inv_gamma_mul_eq_one A.1, mul_assoc, ← A.2.2, show a *ᵥ x = a *ᵥ y from e, A.2.2, ← mul_assoc, inv_gamma_mul_eq_one A.1, one_mul])
    have d := (isUnit_iff_isUnit_det a).1 u
    refine ⟨d.ne_zero, fun x => mulVec_injective (funext fun y => inj (lift_factorization_existence A.1 ?_)), fun x m => inj (lift_factorization_existence A.1 ?_),
      (Set.image_subset_iff.2 (keep p a A)).antisymm fun μ m => ⟨_, keep p⁻¹ a⁻¹ ⟨inv_gamma_in_symplectic_group A.1, fun j => ?_, fun x => lift_factorization_existence A.1 ?_⟩ μ m, ?_⟩⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, A.2.2, commutator_x, commutator_x]
      linear_combination (norm := noncomm_ring) rank_in_subset ρ ℝ (a *ᵥ y) * A.2.2 x + A.2.2 y * rank_in_subset ρ ℝ x - rank_in_subset ρ ℝ (a *ᵥ x) * A.2.2 y - A.2.2 x * rank_in_subset ρ ℝ y
    · obtain ⟨S, e⟩ := (g2 x).1 m
      obtain ⟨γ, s, b, c, -, rfl⟩ := (((M2 g r).1 ℝ).1 p).1 ⟨A.1, A.2.1⟩
      rw [A.2.2, e, (((M2 g r).1 ℝ).2.2 γ s b c).2.2 _ _ _ _ zero_is_symplectic]
      simp [make_tuple]
    · conv_lhs => rw [← A.2.1 j, mulVec_mulVec, inv_gamma_mul_eq_one A.1, one_mulVec]
    · have := A.2.2 (a⁻¹ *ᵥ x)
      rw [mulVec_mulVec, mul_nonsing_inv a d, one_mulVec] at this
      rw [mul_assoc, inv_gamma_mul_eq_one A.1, mul_one, mul_assoc, this, ← mul_assoc, inv_gamma_mul_eq_one A.1, one_mul]
    · show ofRealHom.mapMatrix a *ᵥ ofRealHom.mapMatrix a⁻¹ *ᵥ μ = μ
      rw [mulVec_mulVec, ← map_mul, mul_nonsing_inv a d, map_one, one_mulVec]
  · obtain ⟨α, s, f⟩ := constant_direction_field (τ := delta_i T) h.1.2
    obtain ⟨β, s', f'⟩ := constant_direction_field (τ := delta_i T₀) h₀.1.2
    obtain ⟨γ, s, f⟩ : ∃ γ ∈ symplecticGroup (Fin g) ℝ, cast_to_complex (delta_i T₀) = γ * cast_to_complex (delta_i T) * γ⁻¹ :=
      have k := mul_mem s' (inv_gamma_in_symplectic_group s)
      ⟨_, k, lift_factorization_existence k (by
        rw [mul_assoc _ _ (β * α⁻¹), inv_gamma_mul_eq_one k, mul_one, ← mul_assoc, f']
        exact lift_factorization_existence s (by rw [mul_assoc, inv_gamma_mul_eq_one s, mul_one, mul_assoc, f, mul_assoc, ← mul_assoc α⁻¹, inv_gamma_mul_eq_one s, one_mul]))⟩
    have bs := fun p q : is_product_function g r ℝ => ((good_point_struct g r).1 ℝ 0 0 0 0 0 p q 0 0).2.2.2.1
    obtain ⟨b, prime_bound⟩ : ∃ b, γ * abs_ev T + b = abs_ev T₀ := ⟨_, add_sub_cancel _ _⟩
    obtain ⟨c, cs, e_map_i_idempotent⟩ : ∃ c : neighborhood_structure r ℝ, c.IsSymm ∧ at_5 T + real_cast_bound_at_level (c + (2 : ℝ)⁻¹ • make_tuple b (γ * abs_ev T)) = at_5 T₀ :=
      ⟨(at_5 T₀ - at_5 T).map re - _, ((((block_matrix_type g r).1 _ h₀.1).2.1.sub ((block_matrix_type g r).1 _ h.1).2.1).map re).sub ((bs _ _).smul _), by
        rw [sub_add_cancel]
        exact Matrix.ext fun i j => Complex.ext (by simp [real_cast_bound_at_level]) (by simpa [real_cast_bound_at_level] using congrFun₂ e i j)⟩
    have k : ∀ x, ∃ y, rank_in_subset ρ ℝ y * six_zero_instance γ b c = six_zero_instance γ b c * rank_in_subset ρ ℝ x := fun x => by
      obtain ⟨t, X, v, S, a, a', q⟩ := (height_range_card _).1 ⟨x, rfl⟩
      rw [q, (((M2 g r).1 ℝ).2.2 γ s b c).2.2 _ _ _ _ a]
      exact ((height_range_card _).2 ⟨_, _, _, _, conjugation_preserves_property_symplectic_gamma_intertwining s a, ((a'.add (bs _ _)).sub ((bs _ _).smul _)).add (cs.smul _), rfl⟩).imp fun _ z => by rw [z]
    choose y hy using fun i => k (Pi.single i 1)
    have q := (((M2 g r).1 ℝ).1 _).2 ⟨γ, s, b, c, cs, rfl⟩
    have A : local_data_structure_p_adic_valuation_galois_2 ρ ℝ (six_zero_instance γ b c) (of y)ᵀ := ⟨q.1, q.2, fun x => by
      conv_rhs => rw [pi_eq_sum_univ' x]
      rw [show (of y)ᵀ *ᵥ x = ∑ i, x i • y i from by ext; simp [mulVec, dotProduct, mul_comm]]
      simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hy]⟩
    have := map_submodule_by_linear l good_point_struct M2 block_matrix_type valuation_integral_closure_convergence s cs A h h₀.1.2 f
    erw [prime_bound, e_map_i_idempotent, ((block_matrix_type g r).1 _ h₀.1).1] at this
    exact ⟨_, _, A, (quarter_min n g r 𝔲 D ρ P ℂ).1 (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (this.2.symm.trans h₀.2))⟩
  · have e := tag_of _ _ h'
    rw [real_matrix_mul_commutes_with_re, real_matrix_mul_commutes_with_double_re, mulVec_mulVec, ← A.2.1, ← mulVec_mulVec, A.2.2.1 _ ((g2 _).2 ⟨_, tag_of _ _ h⟩), tag_of _ _ h] at e
    exact smul_right_injective _ four_ne_zero (((good_point_struct g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.1.1 e).2.2.2.symm

end automorphic_transfer_framework.analytic_matrix_symplectic.structure_morphism_data
