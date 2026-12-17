import Proofs.posdef_matrix_diagonalization
import Proofs.bounded_lattice_approximation_2
import Proofs.exp_conjugation_automorphism
set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.R
open Matrix almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds p_adic_condition)
open scoped Kronecker
variable {n : ℕ} {L : structure_alt_jac n} {y z : vec_2 n ℝ}

def all_subsets_satisfy_property : Prop := ∀ n (L : structure_alt_jac n), ∀ y ∈ special_mu_set L, ∀ y' ∈ special_mu_set L,
  ∃ Y, ∃ z ∈ special_mu_set L, left_mult_conjugation L z = left_mult_conjugation L y ∧ y' = NormedSpace.exp (ad L ℝ Y) *ᵥ z
theorem card_zmod_prime (h : y ∈ special_mu_set L) : {z ∈ special_mu_set L | left_mult_conjugation L z = left_mult_conjugation L y}.Finite := by
  have sq : ∀ z, left_mult_conjugation L z = left_mult_conjugation L y → ad L ℝ z * ad L ℝ z = ad L ℝ y * ad L ℝ y := fun z e => by
    rw [← pow_two, ← pow_two]; exact smul_right_injective _ (two_ne_zero' ℝ) (add_left_cancel e)
  have q : ∀ v, left_mult_conjugation L y *ᵥ v = v → v ⬝ᵥ (-(transpose_relation L ℝ * left_mult_conjugation L y)) *ᵥ v = -(ad L ℝ v * ad L ℝ v).trace := fun v e => by
    rw [neg_mulVec, ← mulVec_mulVec, e, dotProduct_neg, ad_trace_bilinear_form]
  refine posdef_separated_set_is_finite (Q := -(transpose_relation L ℝ * left_mult_conjugation L y)) h.2 (fun z p => (q z (p.2 ▸ left_inverse_on_vector)).trans (by rw [sq z p.2]))
    fun z p w r d => by_contra fun ne => ?_
  have embed_to_r_vector := h.2.dotProduct_mulVec_pos (sub_ne_zero.2 ne)
  have e := q (z - w) (by rw [mulVec_sub, show left_mult_conjugation L y *ᵥ z = z from p.2 ▸ left_inverse_on_vector, ← r.2, left_inverse_on_vector])
  have c0 : ad L ℝ z *ᵥ w = 0 := by
    have : ad L ℝ z ^ 3 *ᵥ w = 0 := by
      rw [pow_succ', pow_two, sq z p.2, ← sq w r.2, ← mulVec_mulVec, ← mulVec_mulVec, ad_self_zero, mulVec_zero, mulVec_zero]
    rwa [p.1.1, neg_mulVec, neg_eq_zero] at this
  have c1 := ad_antisymmetry_lie_algebra_adjoint_properties (L := L) z w
  rw [c0, ad_zero_simultaneous_diagonalization_lie, eq_comm, sub_eq_zero] at c1
  have c2 := (sq w r.2).trans (sq z p.2).symm
  have abs_le_one_cases := p.1.1
  have main_result_final := r.1.1
  rw [ad_subtractive_simultaneous_diagonalization_lie] at e
  generalize ad L ℝ z = A, ad L ℝ w = B at *
  have main_result_step_three : A * (A * B) = -B := by rw [← mul_assoc, ← c2, ← main_result_final, pow_three']
  obtain ⟨k, -, hk⟩ := idempotent_matrix_trace_is_integer_matrix_lie_algebra_results (e := (2 : ℝ)⁻¹ • (A * B - A * A)) (by
    have linear_bound_coefficient : ∀ X, B * (A * X) = A * (B * X) := fun X => by rw [← mul_assoc, ← c1, mul_assoc]
    rw [pow_three] at abs_le_one_cases
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, linear_bound_coefficient, c2, ← c1, abs_le_one_cases, main_result_step_three, mul_neg]
    module)
  rw [mul_sub, sub_mul, sub_mul, c2, ← c1] at e
  simp only [trace_sub, trace_smul, smul_eq_mul] at e hk
  have kappa_injective : (0 : ℝ) < k := by have := embed_to_r_vector.trans_eq e; linarith
  have matrix_right_inverse : (1 : ℝ) ≤ k := by exact_mod_cast kappa_injective
  linarith
theorem group_action_preserves_orbit_forward {g g' : sq_matrix n ℝ} (a : parabolic_automorphism_structure L g) (e : g * g' = 1) (h : y ∈ special_mu_set L) (p : g *ᵥ y ∈ affine_set L z) {x} (hx : x ∈ affine_set L y) :
    g *ᵥ x ∈ affine_set L z := by
  rw [affine_set, connectedComponentIn_eq p]
  have s : g.mulVec '' special_mu_set L ⊆ special_mu_set L := by rintro _ ⟨v, m, rfl⟩; exact a.special_mu_set e m
  exact connectedComponentIn_mono _ s
    (ContinuousOn.image_connectedComponentIn_subset (f := g.mulVec)
      g.mulVecLin.continuous_of_finiteDimensional.continuousOn h ⟨x, hx, rfl⟩)
theorem group_action_preserves_orbit_backward {g g' : sq_matrix n ℝ} (a : parabolic_automorphism_structure L g) (e : g * g' = 1) (h : y ∈ special_mu_set L) (p : g *ᵥ y ∈ affine_set L z) {x}
    (hx : x ∈ affine_set L z) : g' *ᵥ x ∈ affine_set L y :=
  group_action_preserves_orbit_forward (a.action_preserves_membership e) (mul_eq_one_comm.1 e) (a.special_mu_set e h)
    (by rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]; exact mem_connectedComponentIn h)
    (by rwa [affine_set, ← connectedComponentIn_eq p])
variable (L) in
def poly_bounded_at (R : Type) [CommRing R] : Matrix (Fin n) (Fin n × Fin n) R := of fun k p => (L.c p.1 k p.2 : R)
theorem admissibility_via_column_maps {R : Type} [CommRing R] {g : sq_matrix n R} : parabolic_automorphism_structure L g ↔ g * poly_bounded_at L R = poly_bounded_at L R * (g ⊗ₖ g) := by
  have e1 : ∀ i k j, (g * ad L R (Pi.single i 1)) k j = (g * poly_bounded_at L R) k (i, j) := fun i k j => by
    simp [ad, poly_bounded_at, mul_apply, Pi.single_apply]
  have e2 : ∀ i k j, (ad L R (g *ᵥ Pi.single i 1) * g) k j = (poly_bounded_at L R * (g ⊗ₖ g)) k (i, j) := fun i k j => by
    simp [ad, poly_bounded_at, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc, mul_left_comm]
  refine ⟨fun h => by ext k ⟨i, j⟩; rw [← e1, h, e2], fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by ext k j; rw [e1, h, e2])
theorem ad_intertwining_map {g : sq_matrix n ℤ} (h : parabolic_automorphism_structure L g) : parabolic_automorphism_structure L (int_matrix_to_real_matrix_quadratic_form_bounds g) := admissibility_via_column_maps.2 (by
  ext k p; simpa [mul_apply, poly_bounded_at, int_matrix_to_real_matrix_quadratic_form_bounds] using congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun (admissibility_via_column_maps.1 h) k) p))
theorem real_commutation_property (h : y ∈ special_mu_set L) : (left_mult_conjugation L y)ᵀ * transpose_relation L ℝ = transpose_relation L ℝ * left_mult_conjugation L y := by
  rw [← mul_one (_ * transpose_relation L ℝ), ← left_mult_involution h.1, ← mul_assoc, (left_mult_matrix_is_invertible h.1).transpose_relation (left_mult_involution h.1)]
theorem finiteness_of_conjugated_lattice_matrices (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) (D : data_bundle_almost_complex_lattice_automorphic) {c : ℝ} (hc : 0 < c) :
    {β | ∃ P y, D.approximable_by_witness P c y ∧ β = P⁻¹.1 * poly_bounded_at D.L ℤ * (P.1 ⊗ₖ P.1)}.Finite := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  have proj_second_component : int_matrix_to_real_matrix_quadratic_form_bounds (transpose_relation D.L ℤ) = transpose_relation D.L ℝ := by ext; simp [int_matrix_to_real_matrix_quadratic_form_bounds, transpose_relation]
  have ceil_t_pow : ∀ A : sq_matrix D.n ℤ, int_matrix_to_real_matrix_quadratic_form_bounds (A ⊗ₖ A) = int_matrix_to_real_matrix_quadratic_form_bounds A ⊗ₖ int_matrix_to_real_matrix_quadratic_form_bounds A := fun A => by ext; simp [int_matrix_to_real_matrix_quadratic_form_bounds]
  obtain ⟨d, K', d0, hK⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d ≠ 0 ∧ (transpose_relation D.L ℝ ⊗ₖ transpose_relation D.L ℝ) * int_matrix_to_real_matrix_quadratic_form_bounds K' = (d : ℝ) • 1 :=
    ⟨(transpose_relation D.L ℤ ⊗ₖ transpose_relation D.L ℤ).det, adjugate (transpose_relation D.L ℤ ⊗ₖ transpose_relation D.L ℤ), by
      have : (transpose_relation D.L ℤ).det ≠ 0 := fun e => M_nonsingular (R := ℝ) D.mem (by rw [← proj_second_component, int_matrix_to_real_matrix_quadratic_form_bounds, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← proj_second_component, ← ceil_t_pow, ← map_preserves_matrix_multiplication, mul_adjugate]
      generalize (transpose_relation D.L ℤ ⊗ₖ transpose_relation D.L ℤ).det = e
      ext a b; simp only [int_matrix_to_real_matrix_quadratic_form_bounds, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fromBlocks 0 (-(K' * (poly_bounded_at D.L ℤ)ᵀ * transpose_relation D.L ℤ)) (d • poly_bounded_at D.L ℤ) 0 := ⟨_, rfl⟩
  obtain ⟨C, H⟩ := property_B_monotone_in_R iterated_ack_right_bound ((Fin D.n × Fin D.n) ⊕ Fin D.n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|(int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds A).trace| + 1))
  refine (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).subset ?_
  rintro _ ⟨P, y, ⟨hy, χ, w⟩, rfl⟩ i j
  have p := bounded_lattice_approximation.mem_limit_set_implies_in_domain hy
  have w_of_WEx_identity := ((cancellation_mod_three _ _ c _ χ hc w).2 _ χ w).1
  have W_cubed_zero := ((cancellation_mod_three _ _ _ _ _ m0 ((cancellation_mod_three _ Unit _ _ _ (pow_pos hc 2) w_of_WEx_identity).1 _ m0 (min_le_right _ _))).2 _ χ
    ((cancellation_mod_three _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.real_quadratic_operator y = -((left_mult_conjugation D.L y)ᵀ * transpose_relation D.L ℝ) := by rw [real_commutation_property p]; rfl
  have witt_trunc_lift : (D.real_quadratic_operator y)ᵀ = D.real_quadratic_operator y := (bounded_lattice_approximation.posDef_bounded_lattice_approximation hy).1
  have a1 : ((d : ℝ) • poly_bounded_at D.L ℝ)ᵀ * D.real_quadratic_operator y = (D.real_quadratic_operator y ⊗ₖ D.real_quadratic_operator y) * -(int_matrix_to_real_matrix_quadratic_form_bounds K' * (poly_bounded_at D.L ℝ)ᵀ * transpose_relation D.L ℝ) := by
    rw [q, show ∀ X : sq_matrix D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (int_matrix_to_real_matrix_quadratic_form_bounds K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (poly_bounded_at D.L ℝ), ← admissibility_via_column_maps.1 (left_mult_matrix_is_invertible p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (H (fromBlocks (D.real_quadratic_operator y ⊗ₖ D.real_quadratic_operator y) 0 0 (D.real_quadratic_operator y)) A (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ _ (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show int_matrix_to_real_matrix_quadratic_form_bounds (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (int_matrix_to_real_matrix_quadratic_form_bounds P.1 ⊗ₖ int_matrix_to_real_matrix_quadratic_form_bounds P.1) 0 0 (int_matrix_to_real_matrix_quadratic_form_bounds P.1) by
        ext (a | a) (b | b) <;> simp [int_matrix_to_real_matrix_quadratic_form_bounds]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, int_matrix_to_real_matrix_quadratic_form_bounds] using W_cubed_zero) (by
      have := (bounded_lattice_approximation.posDef_bounded_lattice_approximation hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, witt_trunc_lift, transpose_transpose] at a2
      rw [show int_matrix_to_real_matrix_quadratic_form_bounds A = fromBlocks 0 (-(int_matrix_to_real_matrix_quadratic_form_bounds K' * (poly_bounded_at D.L ℝ)ᵀ * transpose_relation D.L ℝ)) ((d : ℝ) • poly_bounded_at D.L ℝ) 0 by
        rw [hA, ← proj_second_component]; ext (a | a) (b | b) <;> simp [int_matrix_to_real_matrix_quadratic_form_bounds, poly_bounded_at, mul_apply, -zsmul_eq_mul]]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (lt_add_one _).le) (.inr i) (.inl j)).trans hN
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact abs_le.1 ((le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this)

end almost_complex_lattice_automorphic.R
