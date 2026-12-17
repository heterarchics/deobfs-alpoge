import Proofs.p_adic_congruence_approx
import Proofs.lie_algebra_commutation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
open Matrix data_bundle_almost_complex_lattice_automorphic
open L (parabolic_automorphism_structure left_mult_conjugation left_mult_matrix_is_invertible)
open R (poly_bounded_at admissibility_via_column_maps)
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds p_adic_condition)
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling)
open scoped Kronecker
variable {n : ℕ} {Λ : structure_alt_jac n} {S S' : Type} [CommRing S] [CommRing S'] {P Q : sq_matrix n S}

theorem property_B_monotone_in_R (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) (κ : Type) [Fintype κ] [DecidableEq κ] {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q A P P' : Matrix κ κ ℝ)
    (Z : Matrix κ κ ℤ) χ (ν : ℝ), P * P' = 1 → int_matrix_to_real_matrix_quadratic_form_bounds Z = P' * A * P → p_adic_condition c (Pᵀ * Q * P) χ → Q.det ≠ 0 → Aᵀ * Q = Q * A → 0 < ν →
      (A * A).trace ≤ ν → ∀ i j, |(Z i j : ℝ)| ≤ C * ν := (R.property_B_monotone_in_R iterated_ack_right_bound κ hc).imp fun C H Q A P P' Z χ ν e z w d s h0 t => by
  have o : int_matrix_to_real_matrix_quadratic_form_bounds (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, P * (P' * X) = X := fun X => by rw [← mul_assoc, e, one_mul]
  have g_inverse_lipschitz : ∀ X, P'ᵀ * (Pᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e, transpose_one, one_mul]
  have := (isUnit_det_of_right_inverse e).ne_zero
  simpa only [mul_one, one_mul] using H (Pᵀ * Q * P) Z 1 1 χ ν (mul_one _) (by rwa [o, transpose_one, one_mul, mul_one])
    (by rw [det_mul, det_mul, det_transpose]; positivity) (by
      simp only [z, transpose_mul, mul_assoc, e2, g_inverse_lipschitz]; rw [← mul_assoc _ Q, s, mul_assoc]) h0 (by
      simp only [z, mul_assoc, e2]; rwa [trace_mul_comm, mul_assoc, mul_assoc, e, mul_one])
theorem ad_intertwining_map (f : S →+* S') (h : parabolic_automorphism_structure Λ P) : parabolic_automorphism_structure Λ (P.map f) := admissibility_via_column_maps.2 (by
  ext k p; simpa [mul_apply, poly_bounded_at] using congrArg f (congrFun (congrFun (admissibility_via_column_maps.1 h) k) p))
abbrev peirce_condition (n : ℕ) := (Fin n × Fin n) ⊕ Fin n
def bounded_degree_condition_witness_weighted_valuation (P : sq_matrix n S) : Matrix (peirce_condition n) (peirce_condition n) S := fromBlocks (P ⊗ₖ P) 0 0 P
theorem block_matrix_multiplicative : bounded_degree_condition_witness_weighted_valuation (P * Q) = bounded_degree_condition_witness_weighted_valuation P * bounded_degree_condition_witness_weighted_valuation Q := by simp [bounded_degree_condition_witness_weighted_valuation, fromBlocks_multiply, mul_kronecker_mul]
theorem adjugate_mul_eq_one (h : P * Q = 1) : bounded_degree_condition_witness_weighted_valuation P * bounded_degree_condition_witness_weighted_valuation Q = 1 := by rw [← block_matrix_multiplicative, h, bounded_degree_condition_witness_weighted_valuation, one_kronecker_one, fromBlocks_one]
theorem adjugate_map_ring_hom (f : S →+* S') : (bounded_degree_condition_witness_weighted_valuation P).map f = bounded_degree_condition_witness_weighted_valuation (P.map f) := by ext (a | a) (b | b) <;> simp [bounded_degree_condition_witness_weighted_valuation]
theorem adjugate_transpose_2 : (bounded_degree_condition_witness_weighted_valuation P)ᵀ = bounded_degree_condition_witness_weighted_valuation Pᵀ := by ext (a | a) (b | b) <;> simp [bounded_degree_condition_witness_weighted_valuation]
theorem adjugate_mem_subring_matrix {A : Subring S} (h : P ∈ A.matrix) : bounded_degree_condition_witness_weighted_valuation P ∈ A.matrix := by
  rintro (a | a) (b | b)
  exacts [A.mul_mem (h _ _) (h _ _), zero_mem _, zero_mem _, h _ _]
variable (Λ S) in
def unitary_condition := adjugate (transpose_relation Λ S ⊗ₖ transpose_relation Λ S)
variable (Λ S) in
def matrix_entrywise_analytic_analytic_matrix_implicit_function : Matrix (peirce_condition n) (peirce_condition n) S := fromBlocks 0 (-(unitary_condition Λ S * (poly_bounded_at Λ S)ᵀ * transpose_relation Λ S)) ((transpose_relation Λ S ⊗ₖ transpose_relation Λ S).det • poly_bounded_at Λ S) 0
theorem block_inverse_map_ring_hom (f : S →+* S') : (matrix_entrywise_analytic_analytic_matrix_implicit_function Λ S).map f = matrix_entrywise_analytic_analytic_matrix_implicit_function Λ S' := by
  have k : f.mapMatrix (transpose_relation Λ S ⊗ₖ transpose_relation Λ S) = transpose_relation Λ S' ⊗ₖ transpose_relation Λ S' := by ext; simp [transpose_relation]
  rw [matrix_entrywise_analytic_analytic_matrix_implicit_function, matrix_entrywise_analytic_analytic_matrix_implicit_function, unitary_condition, unitary_condition, ← k, ← f.map_adjugate, ← f.map_det]
  generalize transpose_relation Λ S ⊗ₖ transpose_relation Λ S = K
  generalize adjugate K = K', K.det = d
  ext (a | a) (b | b) <;> simp [poly_bounded_at, transpose_relation, mul_apply]
theorem block_inverse_mem_subring_matrix (A : Subring S) : matrix_entrywise_analytic_analytic_matrix_implicit_function Λ S ∈ A.matrix := block_inverse_map_ring_hom (Int.castRingHom S) ▸ fun i j => intCast_mem A (matrix_entrywise_analytic_analytic_matrix_implicit_function Λ ℤ i j)
theorem tensor_det_nonzero_charzero {F : Type} [Field F] [CharZero F] (D : data_bundle_almost_complex_lattice_automorphic) : (transpose_relation D.L F ⊗ₖ transpose_relation D.L F).det ≠ 0 := by
  rw [det_kronecker]; exact mul_ne_zero (pow_ne_zero _ (L.M_nonsingular D.mem)) (pow_ne_zero _ (L.M_nonsingular D.mem))
theorem block_inverse_commutes_with_inverse (u : IsUnit (transpose_relation Λ S ⊗ₖ transpose_relation Λ S)) (h : parabolic_automorphism_structure Λ P) (e : P * Q = 1) : matrix_entrywise_analytic_analytic_matrix_implicit_function Λ S * bounded_degree_condition_witness_weighted_valuation P = bounded_degree_condition_witness_weighted_valuation P * matrix_entrywise_analytic_analytic_matrix_implicit_function Λ S := by
  have matrix_right_inverse : transpose_relation Λ S * P = Qᵀ * transpose_relation Λ S := by
    nth_rewrite 2 [← h.transpose_relation e]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, e, transpose_one, one_mul]
  have matrix_left_inverse : (P ⊗ₖ P) * unitary_condition Λ S = unitary_condition Λ S * (Q ⊗ₖ Q)ᵀ := u.mul_left_cancel (by
    rw [← mul_assoc, ← mul_assoc, ← mul_kronecker_mul, matrix_right_inverse, mul_kronecker_mul, kroneckerMap_transpose, mul_assoc, unitary_condition, mul_adjugate,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
  simp only [matrix_entrywise_analytic_analytic_matrix_implicit_function, bounded_degree_condition_witness_weighted_valuation, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
    admissibility_via_column_maps.1 h, Matrix.mul_neg, Matrix.neg_mul, smul_zero, neg_zero]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_left_inverse, Matrix.mul_assoc _ _ P, matrix_right_inverse, Matrix.mul_assoc _ _ (poly_bounded_at Λ S)ᵀ, ← transpose_mul,
    ← admissibility_via_column_maps.1 (h.action_preserves_membership e), transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
theorem block_inverse_transpose_commutes_real (D : data_bundle_almost_complex_lattice_automorphic) : (matrix_entrywise_analytic_analytic_matrix_implicit_function D.L ℝ)ᵀ * bounded_degree_condition_witness_weighted_valuation (D.real_quadratic_operator D.y₀) = bounded_degree_condition_witness_weighted_valuation (D.real_quadratic_operator D.y₀) * matrix_entrywise_analytic_analytic_matrix_implicit_function D.L ℝ := by
  have q : D.real_quadratic_operator D.y₀ = -((left_mult_conjugation D.L D.y₀)ᵀ * transpose_relation D.L ℝ) := by rw [R.real_commutation_property D.mem]; rfl
  have witt_trunc_lift : (D.real_quadratic_operator D.y₀)ᵀ = D.real_quadratic_operator D.y₀ := D.mem.2.1
  have a1 : ((transpose_relation D.L ℝ ⊗ₖ transpose_relation D.L ℝ).det • poly_bounded_at D.L ℝ)ᵀ * D.real_quadratic_operator D.y₀ =
      (D.real_quadratic_operator D.y₀ ⊗ₖ D.real_quadratic_operator D.y₀) * -(unitary_condition D.L ℝ * (poly_bounded_at D.L ℝ)ᵀ * transpose_relation D.L ℝ) := by
    rw [q, show ∀ X : sq_matrix D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (unitary_condition D.L ℝ),
      unitary_condition, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (poly_bounded_at D.L ℝ), ← admissibility_via_column_maps.1 (left_mult_matrix_is_invertible D.mem.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have a2 := congrArg transpose a1
  rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, witt_trunc_lift, transpose_transpose] at a2
  simp only [matrix_entrywise_analytic_analytic_matrix_implicit_function, bounded_degree_condition_witness_weighted_valuation, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, a1, a2]
def filter_mul_step (f : S →+* S') : (sq_matrix n S)ˣ →* (sq_matrix n S')ˣ := Units.map f.mapMatrix.toMonoidHom
variable (D : data_bundle_almost_complex_lattice_automorphic)
def TransferData (P : (sq_matrix D.n ℚ)ˣ) : Prop := (∃ N, is_clearable_by_scaling N P.1) ∧ ∀ l : primes_neq_p 0, ∃ g k : (sq_matrix D.n ℚ_[l.1.1])ˣ, parabolic_automorphism_structure D.L g.1 ∧
  k.1 ∈ (PadicInt.subring _).matrix ∧ k⁻¹.1 ∈ (PadicInt.subring _).matrix ∧ filter_mul_step (Rat.castHom _) P = g * k
def divisibility_structure (c : ℝ) := {P // TransferData D P ∧ ∃ χ, p_adic_condition c ((filter_mul_step (Rat.castHom ℝ) P).1ᵀ * D.real_quadratic_operator D.y₀ * (filter_mul_step (Rat.castHom ℝ) P).1) χ}
variable {D}
theorem sl2_weight_integer (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) {c : ℝ} (hc : 0 < c) :
    (Set.range fun P : divisibility_structure D c => P.1⁻¹.1 * poly_bounded_at D.L ℚ * (P.1.1 ⊗ₖ P.1.1)).Finite := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  obtain ⟨C, H⟩ := property_B_monotone_in_R iterated_ack_right_bound (peirce_condition D.n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|(matrix_entrywise_analytic_analytic_matrix_implicit_function D.L ℝ * matrix_entrywise_analytic_analytic_matrix_implicit_function D.L ℝ).trace| + 1))
  refine ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).image fun Z : Matrix (peirce_condition D.n) (peirce_condition D.n) ℤ =>
    (transpose_relation D.L ℚ ⊗ₖ transpose_relation D.L ℚ).det⁻¹ • (Z.map (Int.cast : ℤ → ℚ)).toBlocks₂₁).subset ?_
  rintro _ ⟨⟨P, ⟨_, combined_gauge_map⟩, χ, w⟩, rfl⟩
  have w_of_WEx_identity := ((cancellation_mod_three _ _ c _ χ hc w).2 _ χ w).1
  have W_cubed_zero := ((cancellation_mod_three _ _ _ _ _ m0 ((cancellation_mod_three _ Unit _ _ _ (pow_pos hc 2) w_of_WEx_identity).1 _ m0 (min_le_right _ _))).2 _ χ
    ((cancellation_mod_three _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have y : ∀ (F : Type) [Field F] [CharZero F], (bounded_degree_condition_witness_weighted_valuation P⁻¹.1 * matrix_entrywise_analytic_analytic_matrix_implicit_function D.L ℚ * bounded_degree_condition_witness_weighted_valuation P.1).map (Rat.castHom F) =
      bounded_degree_condition_witness_weighted_valuation (filter_mul_step (Rat.castHom F) P)⁻¹.1 * matrix_entrywise_analytic_analytic_matrix_implicit_function D.L F * bounded_degree_condition_witness_weighted_valuation (filter_mul_step (Rat.castHom F) P).1 := fun F _ _ => by
    rw [Matrix.map_mul, Matrix.map_mul, adjugate_map_ring_hom, adjugate_map_ring_hom, block_inverse_map_ring_hom]; rfl
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : Matrix _ _ ℤ, Z.map (Int.cast : ℤ → ℚ) = bounded_degree_condition_witness_weighted_valuation P⁻¹.1 * matrix_entrywise_analytic_analytic_matrix_implicit_function D.L ℚ * bounded_degree_condition_witness_weighted_valuation P.1 :=
    ⟨.map _ Rat.num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl =>
      norm_le_one_denominator_coprime (q := ⟨⟨l, hl⟩, hl.ne_zero⟩) (by
        obtain ⟨g, k, a, b, b', e⟩ := combined_gauge_map ⟨⟨l, hl⟩, hl.ne_zero⟩
        have := mul_mem (mul_mem (adjugate_mem_subring_matrix b') (block_inverse_mem_subring_matrix (Λ := D.L) _)) (adjugate_mem_subring_matrix b)
        rw [← one_mul (matrix_entrywise_analytic_analytic_matrix_implicit_function _ _), ← adjugate_mul_eq_one g.inv_mul, mul_assoc (bounded_degree_condition_witness_weighted_valuation g⁻¹.1), ← block_inverse_commutes_with_inverse ((isUnit_iff_isUnit_det _).2 (tensor_det_nonzero_charzero D).isUnit) a g.mul_inv,
          ← mul_assoc, ← mul_assoc, mul_assoc _ (bounded_degree_condition_witness_weighted_valuation g.1), ← block_matrix_multiplicative, ← block_matrix_multiplicative, ← Units.val_mul, ← Units.val_mul, ← _root_.mul_inv_rev,
          ← e, ← y] at this
        exact this i j))⟩
  refine ⟨Z, fun i j => abs_le.1 ?_, ?_⟩
  · exact_mod_cast (H _ _ _ _ Z _ _ (adjugate_mul_eq_one (Units.mul_inv _)) (by rw [← y, ← one_point_weighted_sum_probabilistic_independence_bounds]; ext; simp [int_matrix_to_real_matrix_quadratic_form_bounds])
      (by rw [adjugate_transpose_2, ← block_matrix_multiplicative, ← block_matrix_multiplicative]; exact W_cubed_zero) (by
        have : 0 < (D.real_quadratic_operator D.y₀).det := D.mem.2.det_pos
        rw [bounded_degree_condition_witness_weighted_valuation, det_fromBlocks_zero₂₁, det_kronecker]; positivity) (block_inverse_transpose_commutes_real D) (by positivity)
      ((le_abs_self _).trans (lt_add_one _).le) i j).trans hN
  · simp only [one_point_weighted_sum_probabilistic_independence_bounds, bounded_degree_condition_witness_weighted_valuation, matrix_entrywise_analytic_analytic_matrix_implicit_function, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, toBlocks_fromBlocks₂₁,
      Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ (tensor_det_nonzero_charzero (F := ℚ) D)]
theorem int_unit_maps_to_good (γ : gl_int n) : is_clearable_by_scaling 1 (filter_mul_step (Int.castRingHom ℚ) γ).1 := ⟨one_pos, ((isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero, γ.1, γ⁻¹.1,
  by rw [Nat.cast_one, one_smul]; rfl, by rw [Nat.cast_one, one_smul, ← coe_units_inv]; rfl⟩
theorem p_adic_unit_matrix_entries_integral {N : ℕ} {P : (sq_matrix n ℚ)ˣ} (h : is_clearable_by_scaling N P.1) (l : primes_neq_p 0) (c : N.Coprime l.1.1) :
    (filter_mul_step (Rat.castHom _) P).1 ∈ (PadicInt.subring l.1.1).matrix ∧ (filter_mul_step (Rat.castHom _) P)⁻¹.1 ∈ (PadicInt.subring l.1.1).matrix := by
  have := (omega_T_property.1 (unit_val_is_unit_conjugate (p := 0) h)).2 l
  rw [← mul_one (1 : ℝ)] at this
  nth_rewrite 1 [← Padic.norm_natCast_eq_one_iff.2 c.symm] at this
  nth_rewrite 2 [← Padic.norm_natCast_eq_one_iff.2 c.symm] at this
  exact ⟨(iff_exists_scaled h.1).1 this.1, (iff_exists_scaled h.1).1 this.2⟩
theorem TransferData.mul {P} (h : TransferData D P) (γ : gl_int D.n) : TransferData D (P * filter_mul_step (Int.castRingHom ℚ) γ) :=
  ⟨h.1.elim fun _ a => ⟨_, is_clearable_by_scaling.integral_mul_p_adic_valuation_galois_2_2 a (int_unit_maps_to_good γ)⟩, fun l =>
    let ⟨g, k, a, b, c, d⟩ := h.2 l; let ⟨b', c'⟩ := p_adic_unit_matrix_entries_integral (int_unit_maps_to_good γ) l (Nat.coprime_one_left _)
    ⟨g, k * _, a, mul_mem b b', mul_mem c' c, by rw [map_mul, d, mul_assoc]⟩⟩
theorem lift_to_extended_index {p N : ℕ} (hp : p.Prime) {a : U D.n p} (h : parabolic_automorphism_structure D.L a.1) (d : dual_basis_pair_for_submodule N a) : ∃ P, TransferData D P ∧ dual_basis_pair_for_submodule 1 (a⁻¹ * rational_units_to_U_map p P) := by
  obtain ⟨N, c, d⟩ : ∃ N : ℕ, N.Coprime p ∧ dual_basis_pair_for_submodule N a := by
    obtain ⟨M, m0, c, -, e⟩ := K.index_var hp d.1
    have : ∀ (q : primes_neq_p p) (b : sq_matrix D.n (contraction_like_map p)), norm_bounded_by_p_adic_valuation_galois_2 q 1 ((N : contraction_like_map p) • b) → norm_bounded_by_p_adic_valuation_galois_2 q 1 ((M : contraction_like_map p) • b) := fun q b k => by
      rw [← mul_inv_cancel₀ (K.norm_self_positive q d.1).ne', iff_exists_scaled d.1] at k
      rwa [← mul_inv_cancel₀ (K.norm_self_positive q m0).ne', iff_exists_scaled m0, e]
    exact ⟨M, c, omega_T_property.2 ⟨m0, fun q => ((omega_T_property.1 d).2 q).imp (this q _) (this q _)⟩⟩
  have n0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
  obtain ⟨B, hB⟩ := integer_matrix_congruence_mod_p (pow_pos d.1 2).ne' d.2.2.1
  obtain ⟨P, X, Y, X', Y', e1, e2, g_inverse_lipschitz⟩ := almost_complex_lattice_automorphic.isderm_structure.energy_vector B (M := N ^ 2) (by exact_mod_cast (pow_pos d.1 2).ne')
  have i : (N : ℚ)⁻¹ • map_int_to_rat P * (N : ℚ)⁻¹ • map_int_to_rat Y' = 1 := by
    rw [smul_mul_smul_comm, ← mul_integral_extension_automorphism_2, ← g_inverse_lipschitz, ← Nat.cast_pow, coe_int_smul_compat, K.norm_one_integral_extension_automorphism, smul_smul, Nat.cast_pow, ← pow_two, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ n0), one_smul]
  let P₀ : (sq_matrix D.n ℚ)ˣ := ⟨_, _, i, mul_eq_one_comm.1 i⟩
  have bounded_of_succ : is_clearable_by_scaling N P₀.1 := ⟨d.1, ((isUnit_iff_isUnit_det _).1 P₀.isUnit).ne_zero, P, Y', (smul_inv_smul₀ n0 _).symm,
    coe_units_inv P₀ ▸ (smul_inv_smul₀ n0 _).symm⟩
  have ε : to_rat_alg_hom p (N : ℚ)⁻¹ * N = 1 := by rw [← map_natCast (to_rat_alg_hom p), ← map_mul, inv_mul_cancel₀ n0, map_one]
  have s : ∀ A : sq_matrix D.n ℚ, semiconj_map p ((N : ℚ)⁻¹ • A) = to_rat_alg_hom p (N : ℚ)⁻¹ • semiconj_map p A := fun A => Matrix.ext fun i j => map_mul (to_rat_alg_hom p) _ _
  obtain ⟨E, hE⟩ : ∃ E, semiconj_map p (map_int_to_rat B) - (N : contraction_like_map p) • a.1 = (N : contraction_like_map p) ^ 2 • E :=
    ⟨to_rat_alg_hom p (N : ℚ)⁻¹ ^ 2 • _, by rw [smul_smul, ← mul_pow, mul_comm, ε, one_pow, one_smul]⟩
  have residue_field_alg_instance : ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 E := fun q => (iff_exists_scaled (pow_pos d.1 2)).1 (by rw [mul_one, Nat.cast_pow (α := contraction_like_map p), ← hE]; exact equiv_iff_valuation.1 hB q)
  let φ : sq_matrix D.n ℤ →+* sq_matrix D.n (contraction_like_map p) := (to_rat_alg_hom p).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := almost_complex_lattice_automorphic.isderm_structure.unit_adjustment_identity (P := φ P) (X := φ X) (Y := φ Y) (X' := φ X') (Y' := φ Y') ε a.inv_mul
    (by rw [← eq_add_of_sub_eq' hE, e1, map_add, map_mul, map_zsmul, ← Int.cast_smul_eq_zsmul (contraction_like_map p), Int.cast_pow, Int.cast_natCast]; rfl)
    ((eq_add_of_sub_eq' hE).symm.trans ((congrArg φ e2).trans (map_mul φ _ _)))
    ((congrArg₂ (· * ·) (s _) (s _)).symm.trans (rational_units_to_U_map p P₀).inv_mul)
  have k : dual_basis_pair_for_submodule 1 (a⁻¹ * rational_units_to_U_map p P₀) := unit_norm_condition_at_one_iff.2 fun q =>
    ⟨congruence_respects_equality ((congrArg (a⁻¹.1 * ·) (s _)).trans matrix_right_inverse) <| (int_reduction_norm_bounded X).add (((omega_T_property.1 d).2 q).2.hasDeriv_mul_eventuallyEq (((residue_field_alg_instance q).hasDeriv_mul_eventuallyEq (int_reduction_norm_bounded X)).add (int_reduction_norm_bounded Y))),
      congruence_respects_equality ((congrArg (· * a.1) (s _)).trans (matrix_left_inverse.trans (sub_eq_add_neg _ _))) <| (int_reduction_norm_bounded X').add ((int_reduction_norm_bounded Y').hasDeriv_mul_eventuallyEq (residue_field_alg_instance q)).neg_2⟩
  refine ⟨P₀, ⟨⟨N, bounded_of_succ⟩, fun l => ?_⟩, k⟩
  by_cases e : l.1.1 = p
  · exact ⟨1, _, fun x => by simp, (p_adic_unit_matrix_entries_integral bounded_of_succ l (e ▸ c)).1, (p_adic_unit_matrix_entries_integral bounded_of_succ l (e ▸ c)).2, (one_mul _).symm⟩
  · let f := Pi.evalRingHom (fun q : primes_neq_p p => ℚ_[q.1.1]) ⟨l.1, e⟩
    exact ⟨filter_mul_step f a, filter_mul_step f (a⁻¹ * rational_units_to_U_map p P₀), ad_intertwining_map f h, (unit_norm_condition_at_one_iff.1 k ⟨l.1, e⟩).1, (unit_norm_condition_at_one_iff.1 k ⟨l.1, e⟩).2, by
      rw [← map_mul, mul_inv_cancel_left]; rfl⟩
theorem rational_approximation_under_opaque_hypotheses (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) : rational_approximation_property_p_adic_valuation_galois_2 := fun D => by
  obtain ⟨c, hc, H⟩ := R.level3_element_fixes_z gamma_existence_2 choice_q_H_pi_bound D.n
  let ρ := filter_mul_step (n := D.n) (Rat.castHom ℝ)
  have ex : ∀ P, TransferData D P → ∃ (γ : gl_int D.n) (y : divisibility_structure D c), y.1 = P * filter_mul_step (Int.castRingHom ℚ) γ := fun P h => by
    obtain ⟨γ, χ, w⟩ := H _ (D.mem.2.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (ρ P).isUnit))
    refine ⟨γ, ⟨_, h.mul γ, χ, ?_⟩, rfl⟩
    rw [map_mul, Units.val_mul, show (filter_mul_step (Rat.castHom ℝ) (filter_mul_step (Int.castRingHom ℚ) γ)).1 = int_matrix_to_real_matrix_quadratic_form_bounds γ.1 from
      Matrix.ext fun _ _ => Rat.cast_intCast _, transpose_mul]
    simpa only [mul_assoc, conjTranspose_eq_transpose_of_trivial, data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator] using w
  cases isEmpty_or_nonempty (divisibility_structure D c)
  · refine ⟨1, ∅, by simp, fun p N a hp property_N d => ?_⟩
    obtain ⟨a, rfl⟩ := property_N.1
    obtain ⟨P, g, -⟩ := lift_to_extended_index hp property_N.2 d
    exact isEmptyElim (ex P g).choose_spec.choose
  let β := fun y : divisibility_structure D c => y.1⁻¹.1 * poly_bounded_at D.L ℚ * (y.1.1 ⊗ₖ y.1.1)
  have hm : ∀ a b, β a = β b → parabolic_automorphism_structure D.L (a.1 * b.1⁻¹).1 := fun a b e => admissibility_via_column_maps.2 (by
    have := congrArg (fun X => a.1.1 * X * (b.1⁻¹.1 ⊗ₖ b.1⁻¹.1)) e
    simp only [β, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  have h1 : ∀ y, parabolic_automorphism_structure D.L (ρ _).1 := fun y => ad_intertwining_map _ (hm (Function.invFun β (β y)) y (Function.invFun_eq ⟨y, rfl⟩))
  choose Y z integer_matrix_one total_scale power_p_minus_one_in_closure using fun y => R.base_result_lie_algebra_commutation _ _ _ D.mem _ ((h1 y).special_mu_set (Units.mul_inv _) D.mem)
  have four_vector_interleave := fun y => (power_p_minus_one_in_closure y).symm ▸ L.exp_ad_preserves_set (Y y) (mem_connectedComponentIn (integer_matrix_one y))
  let f := fun y => (β y, z y)
  have fin : (Set.range f).Finite := ((sl2_weight_integer cancellation_mod_three iterated_ack_right_bound hc).prod (R.card_zmod_prime D.mem)).subset
    (Set.range_subset_iff.2 fun y => ⟨⟨y, rfl⟩, integer_matrix_one y, total_scale y⟩)
  choose M hM using fun y : divisibility_structure D c => y.2.1.1
  classical
  refine ⟨∏ t ∈ fin.toFinset, M (Function.invFun f t), fin.toFinset.image fun t => (Function.invFun f t).1.1,
    Finset.forall_mem_image.2 fun t m => ?_, fun p N a hp property_N d => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ m]
    exact is_clearable_by_scaling.mul (hM _) (Finset.prod_pos fun _ _ => (hM _).1)
  obtain ⟨a, rfl⟩ := property_N.1
  obtain ⟨P, g, k⟩ := lift_to_extended_index hp property_N.2 d
  obtain ⟨γ, y, hy⟩ := ex P g
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFun f (f y) := ⟨_, rfl⟩
  obtain ⟨e1, e2⟩ : β y = β x ∧ z y = z x := Prod.mk.inj (hx ▸ Function.invFun_eq ⟨_, rfl⟩ : f x = f y).symm
  have a1 := hm _ _ e1
  have a2 : parabolic_automorphism_structure D.L (ρ _).1 := ad_intertwining_map _ a1
  have m : (ρ (y.1 * x.1⁻¹)).1 *ᵥ D.y₀ ∈ D.X := by
    have := R.group_action_preserves_orbit_backward (h1 y) (Units.mul_inv _) D.mem (four_vector_interleave y) (e2 ▸ four_vector_interleave x)
    rwa [mulVec_mulVec, ← Units.val_mul, ← map_inv, ← map_mul, e1, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  obtain ⟨d0, -, A, B, d1, d2⟩ := is_clearable_by_scaling.integral_mul_p_adic_valuation_galois_2_2 (hM y) (is_clearable_by_scaling.action_preserves_membership (hM x) x.1.inv_mul)
  refine ⟨x.1.1, Finset.mem_image.2 ⟨_, fin.mem_toFinset.2 ⟨y, rfl⟩, hx ▸ rfl⟩, _, (y.1 * x.1⁻¹).1, K.iff_integral_extension_automorphism.2 ⟨d0, ?_,
    ⟨a1, fun _ => R.group_action_preserves_orbit_forward a2 (Units.mul_inv _) D.mem m⟩, ?_, ⟨A, d1⟩, B, d2⟩, ?_⟩
  · rw [← coe_units_inv, Units.mul_inv]
  · rw [← coe_units_inv]
    exact ⟨a1.action_preserves_membership (Units.mul_inv _), fun _ => R.group_action_preserves_orbit_backward a2 (Units.mul_inv _) D.mem m⟩
  · rw [← Units.val_mul, inv_mul_cancel_right, hy, ← coe_units_inv]
    exact (k.mul (unit_val_is_unit_conjugate (int_unit_maps_to_good γ))).of_exists_and_bound (y := a⁻¹ * rational_units_to_U_map p (P * _)) (by rw [map_mul, mul_assoc]) (mul_one 1)

theorem central_element_fixed_point_implies_adjoin_generation (central_element_fixed_point_property : central_element_fixed_point) : adjoin_generation_property := fun D 𝔱 x s m i => by
  obtain ⟨t, a, b⟩ := (central_element_fixed_point_property D 𝔱 x m).2
  obtain ⟨P, e⟩ := almost_complex_lattice_automorphic.isderm_structure.perm_constant_on_fibers (f := toLin' (ad D.L ℚ (cast_vec_int_to_rat t))) (s := toLin' s) (W := 𝔱) (fun z h => ⟨(m.2 z).1 h _ a, i.2.2 z h⟩)
    (by rwa [Module.finrank_fin_fun, minpoly_toLin']) (fun z h => bounded_lattice_approximation.lie_module_property ⟨m.1.1, m.1.2.1, fun v k => by
      rw [commutes_with_span m.1.2.2 ((m.2 v).1 k)]; exact zero_mem _⟩ h fun v k => by
      rw [toLin'_apply, L.ad_skew_orthogonality, (m.2 v).1 k _ a, mulVec_zero, dotProduct_zero, neg_zero])
    (Commute.map (show Commute s _ from (i.1.1 _).trans (by rw [i.2.2 _ a])) toLinAlgEquiv')
  refine ⟨_, a, toLinAlgEquiv'.injective (e.trans (Polynomial.aeval_algHom_apply toLinAlgEquiv' _ P)) ▸ ?_⟩
  exact Polynomial.aeval_mem_adjoin_singleton _ _

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
