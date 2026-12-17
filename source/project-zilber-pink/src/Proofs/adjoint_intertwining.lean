import Proofs.matrix_entries_subring
import Proofs.weighted_adjoint_eigenvalues

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.spectral_decomposition_core.C
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.R almost_complex_lattice_automorphic.E.p_adic_complete_regular
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds p_adic_condition)
open scoped Kronecker
variable {n : ℕ} {L L' : structure_alt_jac n}

section
variable {R : Type} [CommRing R] {g g' : sq_matrix n R}
variable (L L') in
def ad_intertwining_condition (g : sq_matrix n R) : Prop := ∀ x, g * ad L R x = ad L' R (g *ᵥ x) * g
theorem ad_single_entry_identity (g : sq_matrix n R) (i k j) : (ad L R (g *ᵥ Pi.single i 1) * g) k j = (poly_bounded_at L R * (g ⊗ₖ g)) k (i, j) := by
  simp [ad, poly_bounded_at, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc, mul_left_comm]
theorem ad_intertwining_iff_tensor : ad_intertwining_condition L L' g ↔ g * poly_bounded_at L R = poly_bounded_at L' R * (g ⊗ₖ g) := by
  have e1 : ∀ i k j, (g * ad L R (Pi.single i 1)) k j = (g * poly_bounded_at L R) k (i, j) := fun i k j => by
    simp [ad, poly_bounded_at, mul_apply, Pi.single_apply]
  refine ⟨fun h => by ext k ⟨i, j⟩; rw [← e1, h, ad_single_entry_identity], fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by ext k j; rw [e1, h, ad_single_entry_identity])
theorem ad_intertwining_condition.ad_linear_expansion (h : ad_intertwining_condition L L' g) (e : g * g' = 1) (x : vec_2 n R) : ad L' R (g *ᵥ x) = g * ad L R x * g' := by
  rw [h, mul_assoc, e, mul_one]
theorem ad_intertwining_condition.transpose_relation (h : ad_intertwining_condition L L' g) (e : g * g' = 1) : gᵀ * transpose_relation L' R * g = transpose_relation L R := matrix_bilinear_form_injective fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, h.ad_linear_expansion e v, ← mul_assoc,
    ← mul_assoc, ← h, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem det_in_subring_ad_intertwining_approximation {S : Subring R} (h : monotone_predicate_le S g) : g.det ∈ S := by
  rw [det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => h _ _)
end
theorem ad_intertwining_condition.special_mu_set {g g' : sq_matrix n ℝ} (a : ad_intertwining_condition L L' g) (e : g * g' = 1) {y : vec_2 n ℝ} (h : y ∈ special_mu_set L) : g *ᵥ y ∈ special_mu_set L' := by
  have e' := mul_eq_one_comm.1 e
  refine ⟨?_, ?_⟩
  · rw [a.ad_linear_expansion e]
    linear_combination (norm := noncomm_ring) g * h.1 * g' + g * ad L ℝ y * e' * ad L ℝ y * g' * g * ad L ℝ y * g' +
      g * ad L ℝ y * ad L ℝ y * e' * ad L ℝ y * g'
  · have := h.2.conjTranspose_mul_mul_same (B := g') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
    change (g'ᵀ * -(almost_complex_lattice_automorphic.transpose_relation L ℝ * left_mult_conjugation L y) * g').PosDef at this
    change (-(almost_complex_lattice_automorphic.transpose_relation L' ℝ * left_mult_conjugation L' (g *ᵥ y))).PosDef
    have t : left_mult_conjugation L' (g *ᵥ y) = g * left_mult_conjugation L y * g' := by
      simp only [left_mult_conjugation, a.ad_linear_expansion e, two_smul]
      linear_combination (norm := noncomm_ring) 2 * (g * ad L ℝ y * e' * ad L ℝ y * g') - e
    convert this using 1
    rw [t, ← a.transpose_relation e]
    simp only [mul_neg, neg_mul, ← mul_assoc]
    rw [← transpose_mul, e, transpose_one, one_mul]
theorem ad_intertwining_condition.replace_form {α α' : sq_matrix n ℚ} (a : ad_intertwining_condition L L' α) (e : α * α' = 1) : ad_intertwining_condition L L' (map_to_real_x α) ∧ map_to_real_x α * map_to_real_x α' = 1 :=
  ⟨ad_intertwining_iff_tensor.2 (by ext k p; simpa [mul_apply, poly_bounded_at, map_to_real_x] using congrArg (Rat.cast : ℚ → ℝ) (congrFun₂ (ad_intertwining_iff_tensor.1 a) k p)),
    (map_mul (le_pow_base_bound ℝ) α α').symm.trans (by rw [e, map_one])⟩
theorem ad_intertwining_condition.lift_map_ring_equiv_compat {α α' : sq_matrix n ℚ} (a : ad_intertwining_condition L L' α) (e : α * α' = 1) {J J'} (h : J ∈ almost_complex_lattice_automorphic.special_mu_set L) (h' : J' ∈ almost_complex_lattice_automorphic.special_mu_set L') (p : map_to_real_x α *ᵥ J ∈ affine_set L' J') :
    data_bundle_almost_complex_lattice_automorphic.matroid_isomorphism ⟨n, L, J, h⟩ ⟨n, L', J', h'⟩ α := by
  refine ⟨(rank_of_isUnit α (IsUnit.of_mul_eq_one _ e)).trans (Fintype.card_fin n), rfl, a, fun x hx => ?_⟩
  change map_to_real_x α *ᵥ x ∈ affine_set L' J'
  rw [affine_set, connectedComponentIn_eq p]
  have s : (map_to_real_x α).mulVec '' almost_complex_lattice_automorphic.special_mu_set L ⊆ almost_complex_lattice_automorphic.special_mu_set L' := by rintro _ ⟨v, m, rfl⟩; exact (a.replace_form e).1.special_mu_set (a.replace_form e).2 m
  exact connectedComponentIn_mono _ s (ContinuousOn.image_connectedComponentIn_subset (f := (map_to_real_x α).mulVec)
    (map_to_real_x α).mulVecLin.continuous_of_finiteDimensional.continuousOn h ⟨x, hx, rfl⟩)

theorem lie_subalgebra_of_predicate {e e' : sq_matrix n ℚ} (i : e * e' = 1) {β : Matrix (Fin n) (Fin n × Fin n) ℤ}
    (h : ∀ k p, (β k p : ℚ) = (e' * poly_bounded_at L ℚ * (e ⊗ₖ e)) k p) : ∃ L', poly_bounded_at L' ℤ = β ∧ ad_intertwining_condition L L' e' := by
  obtain ⟨c, hc⟩ : ∃ c : Fin n → sq_matrix n ℤ, ∀ i k j, c i k j = β k (i, j) := ⟨fun i => of fun k j => β k (i, j), fun _ _ _ => rfl⟩
  have c2 : ∀ i, (c i).map (Int.cast : ℤ → ℚ) = e' * (ad L ℚ (e *ᵥ Pi.single i 1) * e) := fun i => Matrix.ext fun k j => by
    rw [map_apply, hc, h, Matrix.mul_assoc, mul_apply, mul_apply]
    simp only [ad_single_entry_identity]
  have submatrix_2 : ∀ x : vec_2 n ℚ, ∑ i, x i • (c i).map (Int.cast : ℤ → ℚ) = e' * (ad L ℚ (e *ᵥ x) * e) := fun x => by
    rw [congrArg e.mulVec (pi_eq_sum_univ' x)]
    simp only [ad_eq_linear_map, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  have hw : ∀ i j, (fun a => (c i a j : ℚ)) = e' *ᵥ ad L ℚ (e *ᵥ Pi.single i 1) *ᵥ e *ᵥ Pi.single j 1 := fun i j => by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← c2, mulVec_single_one]; rfl
  have k : ∀ X, e * (e' * X) = X := fun X => by rw [← mul_assoc, i, one_mul]
  refine ⟨⟨c, fun i j a => ?_, fun i j => Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_⟩, Matrix.ext fun k p => hc _ _ _, fun x => ?_⟩
  · have := hw i j
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, ← hw] at this
    exact_mod_cast show (c i a j : ℚ) = -(c j a i : ℚ) from congrFun this a
  · have s : (∑ a, c i a j • c a).map (Int.cast : ℤ → ℚ) = ∑ a, (c i a j : ℚ) • (c a).map (Int.cast : ℤ → ℚ) :=
      Matrix.ext fun p q => by simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    have t : (c i * c j - c j * c i).map (Int.cast : ℤ → ℚ) = (c i).map (Int.cast : ℤ → ℚ) * (c j).map (Int.cast : ℤ → ℚ) -
        (c j).map (Int.cast : ℤ → ℚ) * (c i).map (Int.cast : ℤ → ℚ) := Matrix.ext fun p q => by simp [mul_apply]
    refine t.trans (Eq.trans ?_ (s.trans (submatrix_2 _)).symm)
    rw [hw, mulVec_mulVec _ e, ‹e * e' = 1›, one_mulVec, ad_antisymmetry_lie_algebra_adjoint_properties, c2, c2]
    simp only [mul_sub, sub_mul, mul_assoc, k]
  · refine Eq.trans ?_ (congrArg (· * e') (submatrix_2 _)).symm
    rw [mulVec_mulVec, i, one_mulVec, mul_assoc, mul_assoc, i, mul_one]

theorem block_matrix_trace_formula_ad_intertwining_approximation (h : (transpose_relation L ℝ).det ≠ 0) {K : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} {d : ℝ} (hK : (transpose_relation L ℝ ⊗ₖ transpose_relation L ℝ) * K = d • 1) :
    (fromBlocks 0 (-(K * (poly_bounded_at L ℝ)ᵀ * transpose_relation L ℝ)) (d • poly_bounded_at L ℝ) 0 * fromBlocks 0 (-(K * (poly_bounded_at L ℝ)ᵀ * transpose_relation L ℝ)) (d • poly_bounded_at L ℝ) 0).trace =
      2 * d ^ 2 * n := by
  obtain ⟨M, m⟩ : ∃ M, M * transpose_relation L ℝ = 1 := ⟨_, nonsing_inv_mul _ h.isUnit⟩
  obtain rfl : K = d • (M ⊗ₖ M) := by
    rw [← Matrix.one_mul K, ← one_kronecker_one, ← m, mul_kronecker_mul, Matrix.mul_assoc, hK, Matrix.mul_smul, Matrix.mul_one]
  have g : ∀ i j i' j', ((poly_bounded_at L ℝ)ᵀ * transpose_relation L ℝ * poly_bounded_at L ℝ) (i, j) (i', j') =
      -(transpose_relation L ℝ * (ad L ℝ (Pi.single i 1) * ad L ℝ (Pi.single i' 1))) j j' := fun i j i' j' => by
    rw [← mul_assoc, ← Matrix.neg_apply, ← neg_mul, ← eq_neg_of_add_eq_zero_left (ad_antisymmetry_simultaneous_diagonalization_lie _)]
    simp [ad, poly_bounded_at, mul_apply, Pi.single_apply]
  have g2 : ∀ i i', ∑ j', ∑ j, M j' j * ((poly_bounded_at L ℝ)ᵀ * transpose_relation L ℝ * poly_bounded_at L ℝ) (i, j) (i', j') = -transpose_relation L ℝ i i' := fun i i' => by
    have := ad_trace_bilinear_form (L := L) (R := ℝ) (Pi.single i 1) (Pi.single i' 1)
    rw [single_dotProduct, one_mul, mulVec_single_one, ← Matrix.one_mul (_ * _), ← m, Matrix.mul_assoc] at this
    simp only [g, mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg this.symm
  have t : ((M ⊗ₖ M) * ((poly_bounded_at L ℝ)ᵀ * transpose_relation L ℝ * poly_bounded_at L ℝ)).trace = -n := by
    generalize (poly_bounded_at L ℝ)ᵀ * transpose_relation L ℝ * poly_bounded_at L ℝ = G at g2
    have := congrArg trace m
    rw [trace_one, Fintype.card_fin] at this
    rw [← this]
    simp only [trace, diag, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, mul_assoc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [← Finset.mul_sum, g2, mul_neg]
  have tb : ∀ (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (B : sq_matrix n ℝ), (fromBlocks A 0 0 B).trace = A.trace + B.trace := fun A B => by
    simp [trace]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, tb]
  rw [trace_mul_comm (d • poly_bounded_at L ℝ)]
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, trace_neg, trace_smul, Matrix.mul_assoc, smul_eq_mul] at t ⊢
  rw [t]; ring

theorem bounded_entries_of_transformed_lattice (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) (n : ℕ) (Δ : ℤ) {c : ℝ} (hc : 0 < c) : ∃ N : ℕ, ∀ D : data_bundle_almost_complex_lattice_automorphic, D.n = n → (transpose_relation D.L ℤ).det = Δ →
    ∀ P y, D.approximable_by_witness P c y → ∀ i j, |(P⁻¹.1 * poly_bounded_at D.L ℤ * (P.1 ⊗ₖ P.1)) i j| ≤ N := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  obtain ⟨C, H⟩ := property_B_monotone_in_R iterated_ack_right_bound ((Fin n × Fin n) ⊕ Fin n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|2 * ((Δ ^ n * Δ ^ n : ℤ) : ℝ) ^ 2 * n| + 1))
  refine ⟨N, ?_⟩
  rintro D rfl rfl P y ⟨hy, χ, w⟩ i j
  have proj_second_component : int_matrix_to_real_matrix_quadratic_form_bounds (transpose_relation D.L ℤ) = transpose_relation D.L ℝ := by ext; simp [int_matrix_to_real_matrix_quadratic_form_bounds, transpose_relation]
  have ceil_t_pow : ∀ A : sq_matrix D.n ℤ, int_matrix_to_real_matrix_quadratic_form_bounds (A ⊗ₖ A) = int_matrix_to_real_matrix_quadratic_form_bounds A ⊗ₖ int_matrix_to_real_matrix_quadratic_form_bounds A := fun A => by ext; simp [int_matrix_to_real_matrix_quadratic_form_bounds]
  obtain ⟨d, K', d1, d0, hK⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d = (transpose_relation D.L ℤ).det ^ D.n * (transpose_relation D.L ℤ).det ^ D.n ∧ d ≠ 0 ∧
      (transpose_relation D.L ℝ ⊗ₖ transpose_relation D.L ℝ) * int_matrix_to_real_matrix_quadratic_form_bounds K' = (d : ℝ) • 1 :=
    ⟨(transpose_relation D.L ℤ ⊗ₖ transpose_relation D.L ℤ).det, adjugate (transpose_relation D.L ℤ ⊗ₖ transpose_relation D.L ℤ), by rw [det_kronecker, Fintype.card_fin], by
      have : (transpose_relation D.L ℤ).det ≠ 0 := fun e => M_nonsingular (R := ℝ) D.mem (by rw [← proj_second_component, int_matrix_to_real_matrix_quadratic_form_bounds, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← proj_second_component, ← ceil_t_pow, ← map_preserves_matrix_multiplication, mul_adjugate]
      generalize (transpose_relation D.L ℤ ⊗ₖ transpose_relation D.L ℤ).det = e
      ext a b; simp only [int_matrix_to_real_matrix_quadratic_form_bounds, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fromBlocks 0 (-(K' * (poly_bounded_at D.L ℤ)ᵀ * transpose_relation D.L ℤ)) (d • poly_bounded_at D.L ℤ) 0 := ⟨_, rfl⟩
  have eA : int_matrix_to_real_matrix_quadratic_form_bounds A = fromBlocks 0 (-(int_matrix_to_real_matrix_quadratic_form_bounds K' * (poly_bounded_at D.L ℝ)ᵀ * transpose_relation D.L ℝ)) ((d : ℝ) • poly_bounded_at D.L ℝ) 0 := by
    rw [hA, ← proj_second_component]; ext (a | a) (b | b) <;> simp [int_matrix_to_real_matrix_quadratic_form_bounds, poly_bounded_at, mul_apply, -zsmul_eq_mul]
  rw [← d1, ← block_matrix_trace_formula_ad_intertwining_approximation (M_nonsingular D.mem) hK, ← eA] at hN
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
      rw [eA]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (lt_add_one _).le) (.inr i) (.inl j)).trans hN
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this


theorem trivial_polynomial_system (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) (n : ℕ) (Δ : ℤ) : ∃ 𝒟 : Set (structure_alt_jac n × vec_2 n ℝ), 𝒟.Finite ∧
    ∀ (L : structure_alt_jac n) J (h : J ∈ special_mu_set L), (transpose_relation L ℤ).det = Δ →
      ∃ p ∈ 𝒟, ∃ (h' : p.2 ∈ special_mu_set p.1) (κ : gl_int n), data_bundle_almost_complex_lattice_automorphic.matroid_isomorphism ⟨n, L, J, h⟩ ⟨n, p.1, p.2, h'⟩ (int_vec_to_rat κ) := by
  obtain ⟨c, hc, H⟩ := level3_element_fixes_z gamma_existence_2 choice_q_H_pi_bound n
  obtain ⟨N, hN⟩ := bounded_entries_of_transformed_lattice cancellation_mod_three iterated_ack_right_bound n Δ hc
  choose! y hy using fun (L : structure_alt_jac n) (h : (special_mu_set L).Nonempty) => h
  have f : {L : structure_alt_jac n | (special_mu_set L).Nonempty ∧ ∀ i j, |poly_bounded_at L ℤ i j| ≤ N}.Finite := Set.Finite.of_finite_image (f := fun L => poly_bounded_at L ℤ)
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).subset
      (Set.image_subset_iff.2 fun L u i j => abs_le.1 (u.2 i j))) (by
      rintro ⟨c, _, _⟩ - ⟨c', _, _⟩ - e
      obtain rfl : c = c' := funext fun i => Matrix.ext fun k j => congrFun₂ e k (i, j)
      rfl)
  refine ⟨_, f.biUnion fun L u => (card_zmod_prime (hy L u.1)).image (Prod.mk L), fun L J h d => ?_⟩
  have m : J ∈ data_bundle_almost_complex_lattice_automorphic.X ⟨n, L, J, h⟩ := mem_connectedComponentIn h
  obtain ⟨P, χ, w⟩ := H _ (bounded_lattice_approximation.posDef_bounded_lattice_approximation m)
  obtain ⟨L', e, a⟩ := lie_subalgebra_of_predicate (L := L) (gl_int_to_matrix_R_inv (R := ℚ) P).1 (β := P⁻¹.1 * poly_bounded_at L ℤ * (P.1 ⊗ₖ P.1)) fun k p => by
    simp only [mul_apply, poly_bounded_at, of_apply, map_apply, kroneckerMap_apply, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have i := (gl_int_to_matrix_R_inv (R := ℚ) P).2
  have p := (a.replace_form i).1.special_mu_set (a.replace_form i).2 h
  obtain ⟨Y, -, z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := eval_shift_hom (hy L' ⟨_, p⟩) p
  exact ⟨(L', z), Set.mem_biUnion (x := L') ⟨⟨_, p⟩, e ▸ hN ⟨n, L, J, h⟩ rfl d P J ⟨m, χ, w⟩⟩ ⟨z, ⟨integer_matrix_one, total_scale⟩, rfl⟩, integer_matrix_one, P⁻¹,
    a.lift_map_ring_equiv_compat i h integer_matrix_one (power_p_minus_one_in_closure ▸ exp_ad_preserves_set Y (mem_connectedComponentIn integer_matrix_one))⟩

theorem local_lattice_approximation (ℓ : ℕ) [Fact ℓ.Prime] {J₀} (h₀ : J₀ ∈ special_mu_set L) (g : sq_matrix n ℚ_[ℓ]) (u : IsUnit g) (a : parabolic_automorphism_structure L g) : ∃ (L' : structure_alt_jac n) (J : vec_2 n ℝ)
    (h : J ∈ special_mu_set L') (e : ℕ) (A A' : sq_matrix n ℤ) (α : sq_matrix n ℚ), data_bundle_almost_complex_lattice_automorphic.matroid_isomorphism ⟨n, L, J₀, h₀⟩ ⟨n, L', J, h⟩ α ∧ (transpose_relation L' ℤ).det = (transpose_relation L ℤ).det ∧
      A.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α ∧ A'.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α⁻¹ ∧
      (∀ i k, ‖(α.map Rat.cast * g⁻¹ : sq_matrix n ℚ_[ℓ]) i k‖ ≤ 1) ∧ ∀ i k, ‖(g * α⁻¹.map Rat.cast : sq_matrix n ℚ_[ℓ]) i k‖ ≤ 1 := by
  have i := mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 u)
  obtain ⟨e, e', j, s, s', b, b'⟩ := energy_vector i
  replace b := matrix_norm_one_iff_subring.1 b
  replace b' := matrix_norm_one_iff_subring.1 b'
  have j' := mul_eq_one_comm.1 j
  choose β hβ using fun k p => l_integral_norm_one_is_integer (bilinear_form_eval_in_subring (L := L) (T := 0) s s' (.inl (k, p))) (by
    have := bilinear_form_eval_in_subring (L := L) (T := 0) b b' (.inl (k, p))
    rwa [bilinear_form_eval_invariance a (mul_eq_one_comm.1 i) (by ext; simp [mulVec, dotProduct]), ← bilinear_form_eval_ring_hom_commutes] at this)
  obtain ⟨L', -, a'⟩ := lie_subalgebra_of_predicate (L := L) j (β := of β) fun k p => (hβ k p).symm
  have p := (a'.replace_form j').1.special_mu_set (a'.replace_form j').2 h₀
  have dg : ‖g.det‖ = 1 := by
    have := congrArg det (a.transpose_relation i)
    rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (M_nonsingular h₀)] at this
    rcases mul_self_eq_one_iff.1 this with v | v <;> simp [v]
  have dq : ∀ X : sq_matrix n ℚ, (le_pow_base_bound ℚ_[ℓ] X).det = (X.det : ℚ) := fun X => ((Rat.castHom ℚ_[ℓ]).map_det X).symm
  obtain ⟨z, hz⟩ := l_integral_norm_one_is_integer (det_in_subring_ad_intertwining_approximation s) (by
    have : ‖_‖ ≤ 1 := det_in_subring_ad_intertwining_approximation b
    rwa [det_mul, norm_mul, dg, one_mul, dq] at this)
  obtain ⟨z', hz'⟩ := l_integral_norm_one_is_integer (det_in_subring_ad_intertwining_approximation s') (by
    have : ‖_‖ ≤ 1 := det_in_subring_ad_intertwining_approximation b'
    rwa [det_mul, norm_mul, det_nonsing_inv, Ring.inverse_eq_inv, norm_inv, dg, inv_one, mul_one, dq] at this)
  have ex : ∀ X : sq_matrix n ℚ, monotone_predicate_le (representable_by_polynomial ℓ) X → ∀ᶠ m : ℕ in Filter.atTop, ∃ A : sq_matrix n ℤ, A.map (Int.cast : ℤ → ℚ) = (ℓ ^ m : ℚ) • X := fun X h => by
    choose k w hw using h
    filter_upwards [Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun q => Filter.eventually_ge_atTop (k p q)] with m hm
    refine ⟨of fun p q => ℓ ^ (m - k p q) * w p q, Matrix.ext fun p q => ?_⟩
    rw [map_apply, of_apply, Int.cast_mul, ← hw, Int.cast_pow, Int.cast_natCast, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hm p q)]
    rfl
  obtain ⟨m, ⟨A, hA⟩, A', hA'⟩ := ((ex e' s').and (ex e s)).exists
  refine ⟨L', _, p, m, A, A', e', a'.lift_map_ring_equiv_compat j' h₀ p (mem_connectedComponentIn p), ?_, hA, ?_⟩
  · have k : ∀ L : structure_alt_jac n, (transpose_relation L ℚ).det = (transpose_relation L ℤ).det := fun L => by rw [Int.cast_det]; rfl
    have t := congrArg det (a'.transpose_relation j')
    have t' := congrArg det j
    rw [det_mul, hz, hz', det_one] at t'
    rw [det_mul, det_mul, det_transpose, hz', k, k] at t
    norm_cast at t t'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' t' with v | v <;> simpa [v.2]       using t
  · rw [inv_eq_left_inv j]
    exact ⟨hA', b', b⟩
end almost_complex_lattice_automorphic.spectral_decomposition_core.C
