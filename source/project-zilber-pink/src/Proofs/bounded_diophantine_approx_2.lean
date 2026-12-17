import Proofs.determinant_embedding_identities

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (special_theta_set)
open W (multiplicative_submultiplicative)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds inverse_representative_determinant_product)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y : vec_2 D.n ℝ} {B₀ : period_domain_seminorm_axiom_bundle D.L D.y₀}
  {T : ℝ} {σ : triplet_structure g}

abbrev bounded_integrality_implies_subring : Subring ℂ := (integralClosure ℤ ℂ).toSubring
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
theorem posdef_entry_bound {Q : Matrix ι ι ℝ} (h : Q.PosSemidef) (u v : ι → ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ u ⬝ᵥ Q *ᵥ u * v ⬝ᵥ Q *ᵥ v := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * u ⬝ᵥ Q *ᵥ v) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      s] at this
    linarith
  rw [discrim] at this
  linarith
theorem det_conjugation_identity_diophantine_bounded_representation (F F' : Matrix ι d ℂ) (K M : Matrix ι ι ℂ) (U U' : Matrix d d ℂ) :
    ((F * U)ᴴ * K * (M * (F' * U'))).det = star U.det * (Fᴴ * K * (M * F')).det * U'.det := by
  rw [← det_conjTranspose, ← det_mul, ← det_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
theorem inverse_left_action (e : P * P' = 1) {M : Matrix ι d ℂ} : complex_exponential_at_rational P * (complex_exponential_at_rational P' * M) = M := by
  rw [← Matrix.mul_assoc, ← map_mul, e, map_one, Matrix.one_mul]
theorem existence_of_commuting_projection (s : theta_function_properties_trace_identities_and_valuation_bounds T P P' H) (e : P * P' = 1) : ∃ d : ℕ, 0 < d ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
    matrix_entry_bound_diophantine_approximation_bounds_7 T' 4 ((2 * d ^ 2 : ℂ) • (complex_exponential_at_rational P' * p_minus H * complex_exponential_at_rational P)) ∧ matrix_entry_bound_diophantine_approximation_bounds_7 T' 4 ((2 * d ^ 2 : ℂ) • (complex_exponential_at_rational P' * p_plus H * complex_exponential_at_rational P)) := by
  obtain ⟨-, d, d0, d1, d2⟩ := s
  refine ⟨d, d0, fun T' k t c => ?_⟩
  replace d2 : matrix_entry_bound_diophantine_approximation_bounds_7 T' 1 _ := fun i j => W.matrix_determinant_and_nullspace.mono (d2 i j) (by rwa [pow_one, pow_one])
  have e' : complex_exponential_at_rational P * complex_exponential_at_rational P' = 1 := by rw [← map_mul, e, map_one]
  have a : ∀ n : ℤ, |(n : ℝ)| ≤ T' ^ 1 → matrix_entry_bound_diophantine_approximation_bounds_7 T' 4 (_ * _ + (n : ℂ) • _) := fun n h i j =>
    bound_add_diophantine_approximation_bounds_7 t (d2.mul t c d2 i j) (bound_monotone_exponent t (bound_mul_diophantine_approximation_bounds_7 t (hint n h) (d2 i j)))
  rw [← conjugation_equivariance_simultaneous_diagonalization_lie_3 e', ← conjugation_equivariance_simultaneous_diagonalization_lie_2 e']
  generalize complex_exponential_at_rational P' * H * complex_exponential_at_rational P = X at a
  constructor
  · convert a (-d) (by simpa using d1.trans k) using 1
    rw [p_minus]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
  · convert a d (by simpa using d1.trans k) using 1
    rw [p_plus]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
theorem lifted_char_poly_eval {F : Matrix ι d ℂ} {L : Matrix d ι ℂ} (h : (L * F).det ≠ 0) (p : p_minus H = F * ((L * F)⁻¹ * L)) (s : theta_function_properties_trace_identities_and_valuation_bounds T P P' H) (e : P * P' = 1) :
    ∃ U : Matrix d d ℂ, U.det ≠ 0 ∧ holomorphic_function monotone_sub.toSubring (F * U) ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
      matrix_entry_bound_diophantine_approximation_bounds_7 T' 4 (complex_exponential_at_rational P' * (F * U)) := by
  obtain ⟨d, d0, k⟩ := existence_of_commuting_projection s e
  obtain ⟨I, hI⟩ := growth_from_cols (L := L * complex_exponential_at_rational P) (F := complex_exponential_at_rational P' * F) (by rwa [Matrix.mul_assoc, inverse_left_action e])
  have a : F * ((2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * complex_exponential_at_rational P).submatrix id I)) = (2 * d ^ 2 : ℂ) • (p_minus H * complex_exponential_at_rational P).submatrix id I := by
    rw [Matrix.mul_smul, p, Matrix.mul_assoc, Matrix.mul_assoc]; rfl
  refine ⟨(2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * complex_exponential_at_rational P).submatrix id I), by simp [hI, h, d0.ne'], ?_, fun T' matrix_right_inverse matrix_left_inverse unit_shift_lemma i j => ?_⟩ <;> rw [a]
  · exact fun i j => mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem (natCast_mem _ d) 2)) ((conjugate_preserves_subring_membership s.1).mul (integer_matrix_subring_membership _ P) _ _)
  rw [Matrix.mul_smul]
  exact (Matrix.mul_assoc (complex_exponential_at_rational P') (p_minus H) (complex_exponential_at_rational P) ▸ (k T' matrix_right_inverse matrix_left_inverse unit_shift_lemma).1 :) i (I j)
theorem matrix_entry_bound_diophantine_approximation_bounds_7.bounded_integrality_implies_subring {k : ℕ} {G : Matrix ι d ℂ} (h : matrix_entry_bound_diophantine_approximation_bounds_7 T k (complex_exponential_at_rational P' * G)) (e : P * P' = 1) : holomorphic_function bounded_integrality_implies_subring G :=
  inverse_left_action (M := G) e ▸ (integer_matrix_subring_membership _ P).mul fun i j => (h i j).1
theorem pair_height_add {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : matrix_entry_bound_diophantine_approximation_bounds_7 T 4 (complex_exponential_at_rational P' * G)) {M : Matrix (Fin e) ι ℂ} (m : matrix_entry_bound_diophantine_approximation_bounds_7 T 6 (M * complex_exponential_at_rational P)) : bounded_integral_element_conjecture_hypothesis_coercions (T ^ 10) (M * G).det := by
  rw [← inverse_left_action (M := G) p, ← Matrix.mul_assoc]
  exact (m.mul t c (h.up t)).det t c'
theorem hermitian_det_algebraic_integer {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : matrix_entry_bound_diophantine_approximation_bounds_7 T 4 (complex_exponential_at_rational P' * G)) {K : Matrix ι ι ℤ} (k : ∀ i j, |((Pᵀ * (K * P)) i j : ℝ)| ≤ T ^ 1) : bounded_integral_element_conjecture_hypothesis_coercions (T ^ 19) (Gᴴ * complex_exponential_at_rational K * G).det :=
  bound_monotone_exponent t (pair_height_add t c c' p h (by
    convert h.matrix_entry_bound_conjTranspose.mul t c (matrix_entry_bound_diophantine_approximation_bounds_7.up t (M := complex_exponential_at_rational (Pᵀ * (K * P))) fun i j => hint _ (k i j)) using 1
    rw [map_mul, map_mul, ← Matrix.mul_assoc, matrix_quadratic_form_bounds.torus_fourier_theta_series.int_to_complex_matrix_transpose, ← embedding_preserves_conjugate_transpose, ← conjTranspose_mul, inverse_left_action p, Matrix.mul_assoc]))
end
theorem lattice_extension_to_complex : complex_exponential_at_rational (transpose_relation D.L ℤ) = transpose_relation D.L ℂ := rfl
theorem tor_extended_result (h : σ ∈ symm_implies g) (δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) (b : ∀ i j, |cast_to_complex (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ) i j| ≤ T) (i : fin_g_coproduct g) :
    |(int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1)ᵀ i ⬝ᵥ (J (Fin g) ℝ * cast_to_complex σ) *ᵥ (int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1)ᵀ i| ≤ T ∧ ∀ s, |s ⬝ᵥ (J (Fin g) ℝ * cast_to_complex σ) *ᵥ s| ≤ T →
      |s ⬝ᵥ J (Fin g) ℝ *ᵥ (int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1)ᵀ i| ≤ T := by
  obtain ⟨delta_x_expansion_sum, delta_eq_difference, h_main_implication, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 σ h
  replace delta_eq_difference : _ = _ := delta_eq_difference
  have e := congrArg int_matrix_to_real_matrix_quadratic_form_bounds (SymplecticGroup.mem_iff'.1 δ⁻¹.2)
  rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, show int_matrix_to_real_matrix_quadratic_form_bounds (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ)] at e
  have a : |(int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1)ᵀ i ⬝ᵥ (J (Fin g) ℝ * cast_to_complex σ) *ᵥ (int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1)ᵀ i| ≤ T := by
    change |(int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1ᵀ * (J (Fin g) ℝ * cast_to_complex σ * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1)) i i| ≤ T
    rw [show int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1ᵀ * (J (Fin g) ℝ * cast_to_complex σ * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) = J (Fin g) ℝ * cast_to_complex (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ) by
      rw [matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.equivariance_of_embedding helper_lemma δ h]
      linear_combination (norm := noncomm_ring) (e * int_matrix_to_real_matrix_quadratic_form_bounds δ.1 - int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1ᵀ * J (Fin g) ℝ * inverse_representative_determinant_product δ) * cast_to_complex σ * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1]
    rcases i with i | i <;> simpa [J, mul_apply, one_apply] using b _ _
  refine ⟨a, fun s k => abs_le_of_sq_le_sq ?_ ((abs_nonneg _).trans a)⟩
  have := posdef_entry_bound h_main_implication.posSemidef s (cast_to_complex σ *ᵥ (int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1)ᵀ i)
  rw [mulVec_mulVec, ← vecMul_transpose (cast_to_complex σ), ← dotProduct_mulVec, mulVec_mulVec, matrix_quadratic_form_bounds.neg_j_times_tau, neg_mul, mul_assoc, delta_x_expansion_sum, mul_neg_one, neg_neg,
    eq_neg_of_add_eq_zero_left delta_eq_difference, neg_mulVec, neg_mulVec, dotProduct_neg, dotProduct_neg, neg_mul_neg] at this
  exact this.trans ((le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul k a (abs_nonneg _) ((abs_nonneg _).trans a)).trans_eq
    (sq T).symm)))
theorem nonvanishing_submatrix (σ : triplet_structure g) (δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) : ∃ I, embed_to_r_vector σ (δ⁻¹.1.submatrix id I) ≠ 0 :=
  growth_from_cols (L := tau_matrix σ * complex_exponential_at_rational δ⁻¹.1) (F := complex_exponential_at_rational δ.1 * fromRows (1 : triplet_structure g) (0 : triplet_structure g)) (by
    rw [Matrix.mul_assoc, inverse_left_action (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ), tau_matrix, fromCols_mul_fromRows]; simp)
theorem lattice_eigenvalue_bound (h : transfer_structure_embedding_tower_proportionality D l r τ B q) {m V R} (z : bounded_representation_data l r m V R) (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) {P δ} (k : bounded_commutator_data D τ x T P δ)
    (s : theta_function_properties_trace_identities_and_valuation_bounds T P.1 P⁻¹.1 (adjoin_matrix D.L (unit_conjugate x))) (t : 2 ≤ T) (t1 : D.n ≤ T) (t2 : m ≤ T) (sum_bounded_by_next_growth : B + q ≤ T) : ∃ Ξ : sq_matrix D.n ℂ,
      (∀ ξ, (cluster_set_def l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ) ↔ ∃ a, Ξ *ᵥ a = ξ) ∧ (∀ a : vec_2 D.n ℕ, holomorphic_function bounded_integrality_implies_subring (D.e2 (Ξ *ᵥ fun i => a i))) ∧
      ∀ i, matrix_entry_bound_diophantine_approximation_bounds_7 T 8 (complex_exponential_at_rational δ.1 * int_to_real_add_hom r (Ξᵀ i) * complex_exponential_at_rational δ⁻¹.1) := by
  obtain ⟨d, d0, a⟩ := existence_of_commuting_projection s P.mul_inv
  replace a := (a T le_rfl t (by simpa using t1)).2
  have e : complex_exponential_at_rational V * (complex_exponential_at_rational P.1 * ((2 * d ^ 2 : ℂ) • (complex_exponential_at_rational P⁻¹.1 * p_plus (adjoin_matrix D.L (unit_conjugate x)) * complex_exponential_at_rational P.1))) =
      (2 * d ^ 2 * m : ℂ) • ((1 + cluster_set_def l) * D.pm x * complex_exponential_at_rational P.1) := by
    rw [mul_smul_comm, mul_assoc, inverse_left_action P.mul_inv, ← pm_via_exponential, ← matrix_quadratic_form_bounds.torus_fourier_theta_series.ofReal_conj_compatibility V, show matrix_quadratic_form_bounds.torus_fourier_theta_series.over_morphism_component_properties V = _ from z.hV, Nat.cast_smul_eq_nsmul,
      map_nsmul, map_add, map_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm, mul_comm (m : ℂ), mul_assoc (1 + cluster_set_def l)]
    rfl
  generalize (2 * d ^ 2 : ℂ) • (complex_exponential_at_rational P⁻¹.1 * p_plus (adjoin_matrix D.L (unit_conjugate x)) * complex_exponential_at_rational P.1) = Y at a e
  have c := (is_fixed_by_l h).pm (m := D.mem) (m' := D.mem) x
  have choice_q_H_pi_bound := (is_fixed_by_l h).e_map_i_idempotent
  have inv_gamma_mul_eq_one := pm_idempotent (X_mem_domain_of_L hx.1)
  rw [hx.2, A.Is.conjugation_map_apply] at c
  refine ⟨(2 * m : ℂ) • (complex_exponential_at_rational V * (complex_exponential_at_rational P.1 * Y)), fun ξ => ⟨fun ⟨f1, f2⟩ => ⟨(2 * m * (2 * d ^ 2 * m) * 2 : ℂ)⁻¹ • complex_exponential_at_rational P⁻¹.1 *ᵥ ξ, ?_⟩, ?_⟩,
    fun a' => ?_, fun i => ?_⟩
  · rw [e, smul_smul, smul_mulVec, mulVec_smul, mulVec_mulVec, mul_assoc _ (complex_exponential_at_rational P.1), ← map_mul, P.mul_inv, map_one, mul_one,
      ← mulVec_mulVec, f2, add_mulVec, one_mulVec, f1, ← two_smul ℂ, smul_comm, smul_smul _ (2 : ℂ), inv_smul_smul₀]
    simp [d0.ne', z.m0.ne']
  · rintro ⟨a, rfl⟩
    rw [e, smul_smul, mulVec_mulVec, mulVec_mulVec, mul_smul_comm, mul_smul_comm]
    constructor <;> congr 2
    · linear_combination (norm := noncomm_ring) choice_q_H_pi_bound * D.pm x * complex_exponential_at_rational P.1
    · linear_combination (norm := noncomm_ring) (inv_gamma_mul_eq_one + c * cluster_set_def l * D.pm x + cluster_set_def l * D.pm x * choice_q_H_pi_bound * D.pm x + cluster_set_def l * inv_gamma_mul_eq_one) * complex_exponential_at_rational P.1
  · have one_le_y_x : holomorphic_function bounded_integrality_implies_subring (ad D.L ℂ (((m : ℂ) • (complex_exponential_at_rational V * (complex_exponential_at_rational P.1 * Y))) *ᵥ fun i => a' i)) := fun i j => by
      rw [ad, Matrix.sum_apply]
      refine sum_mem fun k _ => mul_mem ?_ (intCast_mem _ _)
      rw [mulVec, dotProduct]
      exact sum_mem fun s _ => mul_mem (mul_mem (natCast_mem _ m) ((integer_matrix_subring_membership bounded_integrality_implies_subring V).mul ((integer_matrix_subring_membership _ P.1).mul
        fun i j => (a i j).1) k s)) (natCast_mem _ _)
    rw [mul_smul, smul_mulVec, data_bundle_almost_complex_lattice_automorphic.e2, ad_smul_linear_bilinear_symplectic_bounds]
    generalize ad D.L ℂ _ = X at one_le_y_x
    rw [show 1 + (2 : ℂ) • X + (2 : ℂ)⁻¹ • ((2 : ℂ) • X) ^ 2 = complex_exponential_at_rational 1 + (X + X) + (X * X + X * X) by rw [map_one]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)]
    exact fun i j => add_mem (add_mem (integer_matrix_subring_membership _ 1 i j) (add_mem (one_le_y_x i j) (one_le_y_x i j))) (add_mem (one_le_y_x.mul one_le_y_x i j) (one_le_y_x.mul one_le_y_x i j))
  · have y2 : complex_exponential_at_rational δ.1 * int_to_real_add_hom r (((2 * m : ℂ) • (complex_exponential_at_rational V * (complex_exponential_at_rational P.1 * Y)))ᵀ i) * complex_exponential_at_rational δ⁻¹.1 =
        ∑ j, (2 * Y j i) • complex_exponential_at_rational (δ.1 * matrix_int_to_zmod R (V *ᵥ P.1ᵀ j) * δ⁻¹.1) := by
      rw [show ((2 * m : ℂ) • (complex_exponential_at_rational V * (complex_exponential_at_rational P.1 * Y)))ᵀ i = ∑ j, (2 * Y j i) • unit_conjugate ((m : ℝ) • int_to_real_matrix_map (V *ᵥ P.1ᵀ j)) from funext fun s => by
        rw [← mul_assoc, ← map_mul, transpose_apply, Matrix.smul_apply, mul_apply, Finset.smul_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [matrix_quadratic_form_bounds.torus_fourier_theta_series.int_matrix_to_complex_entry, show (V * P.1) s j = (V *ᵥ P.1ᵀ j) s from rfl]
          simp only [unit_conjugate, int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring,
        map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, ← real_to_complex_commutes_with_combination, map_smul, ← z.hR, map_mul, map_mul, mul_smul_comm, smul_mul_assoc, ← matrix_quadratic_form_bounds.torus_fourier_theta_series.ofReal_conj_compatibility (matrix_int_to_zmod _ _)]; rfl
    intro u v
    rw [y2, Matrix.sum_apply]
    refine bound_monotone_exponent t (bound_sum_fintype t (by simpa using t1) fun j =>
      bound_mul_diophantine_approximation_bounds_7 t (bound_mul_diophantine_approximation_bounds_7 t (bound_monotone_exponent t (hint (k := 1) 2 (by simpa using t))) (a j i)) (hint _ (abs_bound_from_square t ?_)))
    obtain ⟨f1, f2⟩ := z.span_implies h hx (P.1ᵀ j)
    obtain ⟨l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := z.trace_JAJA h hx f1
    have := k.hA _ l_fixes_vector_c u v
    have n0 := bounded_pairwise_distance hx.1 (int_to_real_matrix_map (P.1ᵀ j))
    have n1 := bounded_pairwise_distance hx.1 (int_to_real_matrix_map (V *ᵥ P.1ᵀ j))
    rw [← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds] at this
    refine this.trans (le_trans ?_ (computable_pred_nat_le_computable_function_closure_5 t (k := 9) (by omega)))
    calc _ ≤ T * (T * (T ^ 2 * (T ^ 2 * (T ^ 2 * T)))) := by
          gcongr
          refine bracket_mul_vec_commute_phi.trans ?_
          gcongr
          refine f2.trans ?_
          gcongr
          exacts [by nlinarith, k.hP j]
      _ = _ := by ring

theorem domain_regular_implies_nonvanishing_scalar (k : domain_regular_axiom) (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) : implication_chain_to_final_result := fun nu combine_tori scalar_mul_preserves_valuation coefficient_true_branch trace_norm_lt_one_implies_x_small sp _ p b n g q => by
  obtain ⟨c₁, sc⟩ := main_existence_with_rank gamma_existence_2 nu combine_tori scalar_mul_preserves_valuation sp n g q
  obtain ⟨c₂, st⟩ := bounded_search_existence coefficient_true_branch trace_norm_lt_one_implies_x_small n g q
  obtain ⟨_, -, nu⟩ := nu n
  obtain ⟨c, e1, e2, g_inverse_lipschitz⟩ : ∃ c, (c₂ + 1 + 1) * c₁ ≤ c ∧ c₁ ≤ c ∧ n + (g + g) + p + b + (g + g) ^ g + 23 ≤ c :=
    ⟨_, Nat.le_add_right _ (c₁ + (n + (g + g) + p + b + (g + g) ^ g + 23)), by omega, by omega⟩
  refine ⟨c, fun D l r τ B n1 s1 matrix_right_inverse h 𝒥 B₀ hB ⟨⟨a, _⟩, ⟨C, C0, e⟩, _⟩ => ?_⟩
  obtain e | ⟨x, hx⟩ := (symplectic_structure D (over_morphism_component_properties l)).eq_empty_or_nonempty
  · exact ⟨1, one_ne_zero, fun T y f s => (e.le ⟨s.1.1, f⟩).elim⟩
  obtain ⟨C, P⟩ := bounded_ratio_witness h hB k a C0 e
  obtain ⟨x, hx, Z, bounded_height_and_index, sum_x_coords⟩ := st D l r τ B n1 s1 matrix_right_inverse h x hx
  obtain ⟨m, V, R, z, sc⟩ := sc D l r τ B n1 s1 matrix_right_inverse h
  have g2 := fun y hy => dual_map_difference (conjugate_tau (τ y)) (τ y) ▸ det_tau_minus_conjugate_nonzero (reindexed_product_function h hy)
  obtain ⟨P', δ', k', s1', s2'⟩ := (sc Z _ le_rfl).2 x hx sum_x_coords
  obtain ⟨U', h_in_span_2, cone_u_mem, h_snd_unpair⟩ := lifted_char_poly_eval (pseudo_inverse_decomposition hB hx.1).1 ((via_exponential D x).symm.trans (pseudo_inverse_decomposition hB hx.1).2) s1' P'.mul_inv
  obtain ⟨W', period_matrix_prop, h_col0_eq_one, w_le_basic_open⟩ := lifted_char_poly_eval (g2 x hx) (scaled_vector_norm_identity (reindexed_product_function h hx)) s2' (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ')
  have c0 : ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ∀ {u w : ℂ}, u ≠ 0 → w ≠ 0 → 𝒥 y * w ^ b / u ^ p ≠ 0 := fun y hy u w u0 w_is_grade_zero => by
    simp [(P.2 y hy).1, u0, w_is_grade_zero]
  refine ⟨(𝒥 x * W'.det ^ b / U'.det ^ p)⁻¹, inv_ne_zero (c0 x hx h_in_span_2 period_matrix_prop), fun T₀ y f s T₁ l1 => ?_⟩
  have hy : y ∈ symplectic_structure D (over_morphism_component_properties l) := ⟨s.1.1, f⟩
  have choice_q_H_pi_bound : ((B : ℝ) + Z + 2) ^ c₁ ≤ T₁ := by
    have := Nat.le_self_pow (Nat.add_one_ne_zero c₂) (B + 2)
    have := Nat.pow_le_pow_left (show B + Z + 2 ≤ (B + 2) ^ (c₂ + 1 + 1) by
      have := bounded_height_and_index.trans (Nat.pow_le_pow_right (by omega) (c₂.le_add_right 1)); rw [pow_succ, mul_add]; omega) c₁
    exact_mod_cast this.trans ((pow_mul _ _ _).ge.trans ((Nat.pow_le_pow_left (by omega) _).trans
      ((Nat.pow_le_pow_right (by omega) e1).trans l1)))
  have m_divisible_by_three : ∀ k : ℕ, k ≤ c → (k : ℝ) ≤ T₁ := fun k l => Nat.cast_le.2 (l.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by omega) c).trans l1)))
  obtain ⟨⟨t, t2, sum_bounded_by_next_growth⟩, sc⟩ := sc T₀ T₁ (by exact_mod_cast (Nat.pow_le_pow_right (by omega) e2).trans l1)
  obtain ⟨P₁, δ, k₁, s1, s2⟩ := sc y hy s
  obtain ⟨U, u0, u1, double_submodule_via_product⟩ := lifted_char_poly_eval (pseudo_inverse_decomposition hB hy.1).1 ((via_exponential D y).symm.trans (pseudo_inverse_decomposition hB hy.1).2) s1 P₁.mul_inv
  obtain ⟨W, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := lifted_char_poly_eval (g2 y hy) (scaled_vector_norm_identity (reindexed_product_function h hy)) s2 (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ)
  have d1 := m_divisible_by_three (Fintype.card (Fin D.n)) (by simp; omega)
  have d2 := m_divisible_by_three (Fintype.card (fin_g_coproduct g)) (by simp; omega)
  have d3 := m_divisible_by_three (good_dim D.L D.y₀) ((Nat.div_le_self _ _).trans ((rank_le_width _).trans (by omega)))
  have D4_vec_mul_injective := m_divisible_by_three g (by omega)
  replace double_submodule_via_product := double_submodule_via_product _ le_rfl t d1
  replace h_snd_unpair := h_snd_unpair _ choice_q_H_pi_bound t d1
  replace w_of_WEx_identity := w_of_WEx_identity _ le_rfl t d2
  replace w_le_basic_open := w_le_basic_open _ choice_q_H_pi_bound t d2
  replace k' := k'.mono (by positivity) choice_q_H_pi_bound
  obtain ⟨Ξ, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := lattice_eigenvalue_bound h z hx k' ⟨s1'.1, s1'.2.imp fun d ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ => ⟨bound_iterated, k_leq_R_bound.trans choice_q_H_pi_bound, fun i j =>
    almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mono (card_le_two_pow_T i j) (by rwa [pow_one, pow_one])⟩⟩ t (m_divisible_by_three _ (by omega)) t2 sum_bounded_by_next_growth
  have growth_subalgebra : ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ∀ ξ, cluster_set_def l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ → ∀ (U : sq_matrix (good_dim D.L D.y₀) ℂ) (W : triplet_structure g)
      (U' : sq_matrix (good_dim D.L D.y₀) ℂ) (W' : triplet_structure g), U.det ≠ 0 → U'.det ≠ 0 → 𝒥 x * W'.det ^ b / U'.det ^ p * star (𝒥 y * W.det ^ b / U.det ^ p) *
        ((special_theta_set D B₀ y * U)ᴴ * complex_exponential_at_rational (transpose_relation D.L ℤ) * (D.e2 ξ * (special_theta_set D B₀ x * U'))).det ^ p =
      C * ((extract_row_from_torus (τ y) * W)ᴴ * complex_exponential_at_rational (J (Fin g) ℤ) * ((1 + int_to_real_add_hom r ξ) * (extract_row_from_torus (τ x) * W'))).det ^ b := fun x hx y hy ξ f U W U' W' u u' => by
    have := star_ne_zero.2 u
    rw [det_conjugation_identity_diophantine_bounded_representation, det_conjugation_identity_diophantine_bounded_representation, j_invariant_under_embedding, lattice_extension_to_complex, (symm_tau_J_relations (reindexed_product_function h hy).1).1, star_div₀, star_mul', star_pow, star_pow, mul_pow, mul_pow]
    field_simp
    linear_combination W'.det ^ b * star W.det ^ b * P.ext h hB hx hy f.1 f.2
  have e0 : D.e2 0 = 1 := by simp [data_bundle_almost_complex_lattice_automorphic.e2, ad_zero_simultaneous_diagonalization_lie]
  have p0 := fun y hy => growth_subalgebra y hy y hy 0 ⟨mulVec_zero _, mulVec_zero _⟩
  simp only [e0, map_zero, add_zero, Matrix.one_mul] at p0
  have degree_bound_preservation_vanishing_ideal_approximation_3 : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {G G' : Matrix ι d ℂ} (K : Matrix ι ι ℤ), holomorphic_function monotone_sub.toSubring G →
    holomorphic_function monotone_sub.toSubring G' → (Gᴴ * complex_exponential_at_rational K * G').det ∈ monotone_sub := fun K a b => holomorphic_function.det ((holomorphic_function.mul (fun i j => star_commute_subfield_closed_under_star (a j i)) (integer_matrix_subring_membership _ K)).mul b)
  have fin_castAdd_ne_natAdd : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {F F' : Matrix ι d ℂ} {K : Matrix ι ι ℂ} {U U' : Matrix d d ℂ},
      (Fᴴ * K * F').det ≠ 0 → U.det ≠ 0 → U'.det ≠ 0 → ((F * U)ᴴ * K * (F' * U')).det ≠ 0 := fun {_ _ _ _ _ _ F F' K U U'} a b c => by
    have := det_conjugation_identity_diophantine_bounded_representation F F' K 1 U U'
    rw [Matrix.one_mul, Matrix.one_mul] at this
    exact this ▸ mul_ne_zero (mul_ne_zero (star_ne_zero.2 b) a) c
  have trace_norm_lt_one_implies_x_small : ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ((extract_row_from_torus (τ y))ᴴ * complex_exponential_at_rational (J (Fin g) ℤ) * extract_row_from_torus (τ x)).det ≠ 0 := fun x hx y hy => by
    rw [j_invariant_under_embedding, (symm_tau_J_relations (reindexed_product_function h hy).1).1, dual_map_difference]; exact tau_difference_nonsingular h hx hy
  have bound_composed : ∀ y ∈ D.X, ∀ u v, evaluation_norm_bound D y (int_to_real_matrix_map u) ≤ T₁ → evaluation_norm_bound D y (int_to_real_matrix_map v) ≤ T₁ → |((u ⬝ᵥ transpose_relation D.L ℤ *ᵥ v : ℤ) : ℝ)| ≤ T₁ ^ 1 := fun y hy u v a b =>
    abs_bound_from_square t ((dot_product_cast_compat u v ▸ ((nu D n1 y hy y hy).2.2.2.2.2.2.2 _ _).2 :).trans (product_bound_by_power_diophantine_bounded_representation t (a.trans_eq (pow_one _).symm)
      (b.trans_eq (pow_one _).symm) (bounded_pairwise_distance hy _)))
  have symplectic_block_from_XZ : ∀ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, ∀ i j, |((δ.1ᵀ * (J (Fin g) ℤ * δ.1)) i j : ℝ)| ≤ T₁ ^ 1 := fun δ i j => by
    rw [← mul_assoc, SymplecticGroup.mem_iff'.1 δ.2, pow_one]
    refine le_trans ?_ (one_le_two.trans t)
    rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
  have idempotent_commutes_with_a : ∀ a, complex_exponential_at_rational δ'.1 * (extract_row_from_torus (τ x) * W') + ∑ k, a k • (complex_exponential_at_rational δ'.1 * int_to_real_add_hom r (Ξᵀ k) * complex_exponential_at_rational δ'⁻¹.1 * (complex_exponential_at_rational δ'.1 * (extract_row_from_torus (τ x) * W'))) =
      complex_exponential_at_rational δ'.1 * ((1 + int_to_real_add_hom r (Ξ *ᵥ a)) * (extract_row_from_torus (τ x) * W')) := fun a => by
    rw [show Ξ *ᵥ a = ∑ k, a k • Ξᵀ k from funext fun i => by simp [mulVec, dotProduct, mul_comm], map_sum, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.mul_assoc, inverse_left_action (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ'), map_smul, Matrix.smul_mul, Matrix.mul_smul]
  obtain ⟨d, d0, complex_sum_bounded_by, derivation_six_is_zero⟩ := denominator_clearing_span_integral t (m_divisible_by_three _ (by simp; omega)) (k := 15) (x := maximal_minor_det (complex_exponential_at_rational δ'.1 * (extract_row_from_torus (τ y) * W)))
    (v := fun a : Fin D.n → Fin (Fintype.card (Fin g) + 1) => maximal_minor_det (complex_exponential_at_rational δ'.1 * ((1 + int_to_real_add_hom r (Ξ *ᵥ fun i => (a i : ℕ))) * (extract_row_from_torus (τ x) * W'))))
    (fun a I => matrix_entry_bound_diophantine_approximation_bounds_7.det t D4_vec_mul_injective fun i j => by
      rw [← idempotent_commutes_with_a, submatrix_apply, Matrix.add_apply, Matrix.sum_apply]
      exact bound_add_diophantine_approximation_bounds_7 t (bound_monotone_exponent t (w_le_basic_open _ _)) (bound_sum_fintype t d1 fun k => bound_mul_diophantine_approximation_bounds_7 t (bound_monotone_exponent t (hint (k := 1) (a k : ℕ) (by
        simpa using m_divisible_by_three (a k) (by have := (a k).2; simp at this; omega)))) ((n0_times_c0_cubed_bound k).mul t d2 (w_le_basic_open.up t) _ _))) (by
      obtain ⟨a, ha⟩ := (x1 _).1 (co_y_x_fixed_by_l_and_pm h hy hx)
      obtain ⟨Y, one_le_y_x, y2⟩ := co_exp_ad_eq_xi h hy hx
      have y0_in_domain_X : (Y * W').det ≠ 0 := det_mul Y W' ▸ mul_ne_zero (right_ne_zero_of_mul (by rw [← det_mul, y2]; exact det_tau_minus_conjugate_nonzero (reindexed_product_function h hx))) period_matrix_prop
      rw [← mul_nonsing_inv_cancel_left _ W y0_in_domain_X.isUnit, ← Matrix.mul_assoc (extract_row_from_torus _), ← Matrix.mul_assoc (extract_row_from_torus _), ← one_le_y_x, ← ha,
        Matrix.mul_assoc (1 + _), ← Matrix.mul_assoc (complex_exponential_at_rational _), maximal_minor_right_multiply]
      simp only [← idempotent_commutes_with_a]
      exact Submodule.smul_mem _ _ (scaled_product_sum _ _ _))
    fun I => holomorphic_function.det (S := bounded_integrality_implies_subring) fun i j => (integer_matrix_subring_membership _ _).mul (w_of_WEx_identity.bounded_integrality_implies_subring (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ)) _ _
  obtain ⟨E, mu_prime_at_base, A_succ2_E1, E2⟩ := growth_factor_growth_sequence_moments t (m_divisible_by_three p (by omega)) (m_divisible_by_three b (by omega)) (0 : Fin D.n → Fin (Fintype.card (Fin g) + 1))
    (c0 y hy u0 w_is_grade_zero) (c0 x hx h_in_span_2 period_matrix_prop)
    ⟨hermitian_det_algebraic_integer t d1 d3 P₁.mul_inv double_submodule_via_product fun i j => bound_composed y hy.1 _ _ (k₁.hP i) (k₁.hP j), fin_castAdd_ne_natAdd (pseudo_inverse_decomposition hB hy.1).1 u0 u0, degree_bound_preservation_vanishing_ideal_approximation_3 _ u1 u1⟩
    ⟨hermitian_det_algebraic_integer t d2 D4_vec_mul_injective (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ) w_of_WEx_identity (symplectic_block_from_XZ _), degree_bound_preservation_vanishing_ideal_approximation_3 _ w_of_EE_identity w_of_EE_identity⟩
    (hermitian_det_algebraic_integer t d1 d3 P'.mul_inv h_snd_unpair fun i j => bound_composed x hx.1 _ _ (k'.hP i) (k'.hP j))
    ⟨hermitian_det_algebraic_integer t d2 D4_vec_mul_injective (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ') w_le_basic_open (symplectic_block_from_XZ _), fin_castAdd_ne_natAdd (trace_norm_lt_one_implies_x_small x hx x hx) period_matrix_prop period_matrix_prop⟩ ⟨complex_sum_bounded_by, d0⟩ (p0 y hy U W U W u0 u0) (p0 x hx U' W' U' W' h_in_span_2 h_in_span_2)
    (fun a => ⟨growth_subalgebra x hx y hy (Ξ *ᵥ fun i => (a i : ℕ)) ((x1 _).2 ⟨_, rfl⟩) U W U' W' u0 h_in_span_2, holomorphic_function.det (S := bounded_integrality_implies_subring) ((holomorphic_function.mul (fun i j =>
      IsIntegral.map (starRingEnd ℂ).toIntAlgHom (double_submodule_via_product.bounded_integrality_implies_subring P₁.mul_inv j i)) (integer_matrix_subring_membership _ _)).mul ((c0_prime_bound _).mul (h_snd_unpair.bounded_integrality_implies_subring P'.mul_inv)))⟩) (by
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, ← Pi.zero_def, mulVec_zero, e0, map_zero, add_zero, Matrix.one_mul]
      exact ⟨degree_bound_preservation_vanishing_ideal_approximation_3 _ u1 cone_u_mem, degree_bound_preservation_vanishing_ideal_approximation_3 _ w_of_EE_identity h_col0_eq_one, fin_castAdd_ne_natAdd (trace_norm_lt_one_implies_x_small x hx y hy) w_is_grade_zero period_matrix_prop⟩) fun s hs => by
      have := derivation_six_is_zero (s • fun I => ∏ j, ((extract_row_from_torus (τ y) * W)ᴴ * complex_exponential_at_rational (J (Fin g) ℤ) * complex_exponential_at_rational δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← cauchy_binet_formula_diophantine_bounded_representation, Matrix.mul_assoc _ (complex_exponential_at_rational δ'⁻¹.1), inverse_left_action (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := nonvanishing_submatrix (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (computable_pred_nat_le_computable_function_closure_5 (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (tor_extended_result (reindexed_product_function h hy) δ k₁.left_kernel_of_one_minus_eps (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero mu_prime_at_base (pow_ne_zero _ w_is_grade_zero), ?_⟩
  rintro (S | S) <;> refine almost_complex_lattice_automorphic.W.matrix_determinant_and_nullspace.mono ?_ fin
  · convert bound_mul_diophantine_approximation_bounds_7 t E2 (bound_monotone_exponent t (house_pow_le_pow_house t (m_divisible_by_three p (by omega)) (pair_height_add t d1 d3 P₁.mul_inv double_submodule_via_product (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * transpose_relation D.L ℂ)
      fun i j => bound_monotone_exponent t (k := 1) ?_))) using 1
    · rw [Sum.elim_inl, conditional_select, ← Matrix.mul_assoc, det_mul _ U, mul_pow]
      field_simp
    · convert hint _ (bound_composed y hy.1 _ _ (S.2 i) (k₁.hP j)) using 1
      rw [Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, transpose_relation, matrix_quadratic_form_bounds.torus_fourier_theta_series.int_matrix_to_complex_entry]
  · convert bound_mul_diophantine_approximation_bounds_7 t A_succ2_E1 (bound_monotone_exponent t (house_pow_le_pow_house t (m_divisible_by_three b (by omega)) (pair_height_add t d2 D4_vec_mul_injective (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ) w_of_WEx_identity
      (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * (J (Fin g) ℂ)ᵀ) fun i j => bound_monotone_exponent t (k := 1) ?_))) using 1
    · rw [Sum.elim_inr, embed_to_r_vector, ← Matrix.mul_assoc, det_mul _ W, ← (symm_tau_J_relations (reindexed_product_function h hy).1).2, ← det_transpose (_ * _ * _), transpose_mul,
        transpose_mul, transpose_transpose, Matrix.mul_assoc]
      ring
    · convert hint (-(S.1ᵀ i ⬝ᵥ J (Fin g) ℤ *ᵥ δ⁻¹.1ᵀ j)) (by
        convert (tor_extended_result (reindexed_product_function h hy) δ k₁.left_kernel_of_one_minus_eps j).2 _ (S.2 i) using 1
        · generalize S.1 = S
          rw [Int.cast_neg, abs_neg, ← Matrix.map_J _ (Int.castRingHom ℝ)]
          simp [dotProduct, mulVec, int_matrix_to_real_matrix_quadratic_form_bounds, -Fintype.sum_sum_type, -Matrix.map_J]
        · exact pow_one _) using 1
      rw [J_transpose, ← j_invariant_under_embedding, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, matrix_quadratic_form_bounds.torus_fourier_theta_series.int_matrix_to_complex_entry, -Fintype.sum_sum_type]

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
