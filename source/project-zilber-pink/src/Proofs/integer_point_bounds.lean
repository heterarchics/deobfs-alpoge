import Proofs.algebraic_bounded_conjugates
import Proofs.submodule_height_bounds
import Proofs.zero_locus_orbit_invariance
import Proofs.equivariant_homomorphism
import Proofs.homogeneous_poly_scaling_bounds_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.bounded_integer_solutions
open Matrix almost_complex_lattice_automorphic.L
open transcendence_flatness_framework.E (polynomially_bounded_polynomial_bounded_homomorphism)
open frobenius_lift_framework (map_int_to_rat)

theorem mul_integral_extension_automorphism_2 {n : ℕ} (A B : sq_matrix n ℤ) : map_int_to_rat (A * B) = map_int_to_rat A * map_int_to_rat B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_int_to_zmod {n N : ℕ} {A : sq_matrix n ℤ} {δ : sq_matrix n ℚ} (h : map_int_to_rat A = (N : ℚ) • δ) : matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds A = (N : ℝ) • map_to_real_x δ := Matrix.ext fun i j => by
  have : (A i j : ℚ) = N * δ i j := congrFun₂ h i j
  change (A i j : ℝ) = N * (δ i j : ℝ)
  exact_mod_cast this
theorem truncated_composition_in_kernel (bs : transfer_structure_congruence.existence_of_special_jets) (D : data_bundle_almost_complex_lattice_automorphic) (P : gl_int D.n) {c : ℝ} (c0 : 0 < c) : ∃ b : ℕ, ∀ x (δ δ' : sq_matrix D.n ℚ) (N : ℕ) A B, D.approximable_by_witness P c x →
    x ∈ D.X → D.Hom D δ → δ * δ' = 1 → 0 < N → map_int_to_rat A = (N : ℚ) • δ → map_int_to_rat B = (N : ℚ) • δ' → (∀ y ∈ D.X, map_to_real_x δ *ᵥ y = y ↔ y = x) →
    ∃ t : vec_2 D.n ℤ, E.root_data_structure D ⊤ t x ∧ |t ⬝ᵥ transpose_relation D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ) := by
  obtain ⟨C, hC⟩ := bs D P P c c0
  obtain ⟨c₁, h₁⟩ := transfer_structure_congruence.integral_lift_result.equiv_extension_pointwise_iff D.n
  obtain ⟨c₂, h₂⟩ := bounded_coefficient_existence_lie_adjugation_intertwining D
  obtain ⟨b, hb⟩ := (polynomially_bounded_polynomial_bounded_homomorphism.c (∑ i, ∑ j, (transpose_relation D.L ℤ i j).natAbs)).mul ((((((((((polynomially_bounded_polynomial_bounded_homomorphism.c ⌈C⌉₊).mul ((polynomially_bounded_polynomial_bounded_homomorphism.identity_is_polynomial_growth.mul polynomially_bounded_polynomial_bounded_homomorphism.identity_is_polynomial_growth).mul (polynomially_bounded_polynomial_bounded_homomorphism.c (D.n + 1)))).add
    polynomially_bounded_polynomial_bounded_homomorphism.identity_is_polynomial_growth).add (polynomially_bounded_polynomial_bounded_homomorphism.c 2)).pow c₁).add (polynomially_bounded_polynomial_bounded_homomorphism.c (total_degree_sum D))).add (polynomially_bounded_polynomial_bounded_homomorphism.c 2)).pow c₂).pow 2))
  refine ⟨b, fun x δ δ' N A B r m h i triangular_action_conditions a a' f => ?_⟩
  have i' : map_to_real_x δ * map_to_real_x δ' = 1 := by rw [← rat_det_mul, i]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have three_p_pow_j_pos : (map_to_real_x δ)ᵀ * D.real_quadratic_operator (map_to_real_x δ *ᵥ x) = D.real_quadratic_operator x * map_to_real_x δ' := by
    change _ * -(transpose_relation D.L ℝ * left_mult_conjugation D.L _) = -(transpose_relation D.L ℝ * left_mult_conjugation D.L x) * _
    rw [parabolic_automorphism_structure.left_mult_conjugation (hom_equivariance_of_ad h) i', mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, parabolic_automorphism_structure.transpose_relation (hom_equivariance_of_ad h) i']
  rw [(f x m).2 rfl] at three_p_pow_j_pos
  have mul_e2_eq_self : B * A = (N * N : ℤ) • 1 := Matrix.ext fun p q => Int.cast_injective (α := ℚ) (by
    have := congrFun₂ (mul_integral_extension_automorphism_2 B A) p q
    rw [a, a', smul_mul_smul_comm, mul_eq_one_comm.1 i] at this
    refine this.trans ?_
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero])
  have extract_witness_from_existential_bounded_field_degree_framework := hC x x A B (N * N * (D.n + 1) : ℕ) r r (by rw [matrix_int_to_zmod a, matrix_int_to_zmod a', transpose_smul, smul_mul_assoc, mul_smul_comm, three_p_pow_j_pos])
    (by positivity) (by
      rw [mul_e2_eq_self, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_left _ D.n.le_succ)
  have matrix_entry_bound_conjTranspose : transfer_structure_congruence.integral_lift_result.involutive_structure (fixed_subspace_of_delta δ) (⌈C⌉₊ * (N * N * (D.n + 1)) + N) := by
    refine ⟨Set.range (A - (N : ℤ) • (1 : sq_matrix D.n ℤ) : sq_matrix D.n ℤ), ?_, fun v => ?_⟩
    · rintro _ ⟨p, rfl⟩ q
      have l : |A p q| ≤ (⌈C⌉₊ * (N * N * (D.n + 1)) : ℕ) := by
        exact_mod_cast (extract_witness_from_existential_bounded_field_degree_framework p q).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
      rw [Matrix.sub_apply, Nat.cast_add]
      refine (abs_sub _ _).trans (add_le_add l ?_)
      rw [Matrix.smul_apply, one_apply]
      split_ifs <;> simp
    · rw [mem_fixed_subspace_iff, ← sub_eq_zero, funext_iff]
      refine (forall_congr' fun p => ?_).trans Set.forall_mem_range.symm
      have : cast_vec_int_to_rat ((A - (N : ℤ) • (1 : sq_matrix D.n ℤ) : sq_matrix D.n ℤ) p) = (N : ℚ) • (δ - 1 : sq_matrix D.n ℚ) p := funext fun q => by
        have : (A p q : ℚ) = N * δ p q := congrFun₂ a p q
        simp only [cast_vec_int_to_rat, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, one_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, this,
          Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub]
      rw [this, dotProduct_smul, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 triangular_action_conditions.ne'), dotProduct_comm]
      exact Eq.congr_left (congrFun (show δ *ᵥ v - v = (δ - 1) *ᵥ v by rw [sub_mulVec, one_mulVec]) p)
  obtain ⟨t, p, s⟩ := h₂ x δ _ h m f (h₁ _ _ matrix_entry_bound_conjTranspose)
  refine ⟨t, p, le_trans ?_ (Int.ofNat_le.2 (hb N))⟩
  beta_reduce
  rw [Nat.cast_mul, Nat.cast_pow _ 2, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  generalize (_ + _ + 2 : ℤ) ^ c₂ = Y at s ⊢
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, Int.natCast_natAbs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [mul_left_comm, abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (s i) (s j) (abs_nonneg _) ((abs_nonneg _).trans (s i))) (abs_nonneg _)
theorem linear_form_in_ideal (re : self_referential_property) (bs : transfer_structure_congruence.existence_of_special_jets) : bounded_integer_point_property := fun D _ => by
  obtain ⟨c, PP, c0, gamma_existence_2⟩ := re D
  choose b hb using fun P => truncated_composition_in_kernel bs D P c0
  refine ⟨∑ P ∈ PP, b P, fun x δ N h ⟨triangular_action_conditions, d, A, B, a, a'⟩ m f => ?_⟩
  obtain ⟨γ, g, P, hP, r⟩ := gamma_existence_2 x m
  have u := transfer_structure_congruence.bounded_finite_fiber_structure.gamma_in_level3_implies_L_property g
  have u' := transfer_structure_congruence.bounded_finite_fiber_structure.gamma_in_level3_implies_L_property (inv_mem g)
  have e : ∀ y, map_to_real_x (int_vec_to_rat γ * δ * int_vec_to_rat γ⁻¹) *ᵥ y = multiplicative_action_instance γ (map_to_real_x δ *ᵥ multiplicative_action_instance γ⁻¹ y) := fun y => by
    rw [rat_det_mul, rat_det_mul, ← mulVec_mulVec, ← mulVec_mulVec, congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ), congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ⁻¹)]
  have k : ∀ y, multiplicative_action_instance γ⁻¹ (multiplicative_action_instance γ y) = y := fun y => by rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]
  have k' : ∀ y, multiplicative_action_instance γ (multiplicative_action_instance γ⁻¹ y) = y := fun y => by rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, mul_inv_cancel, bounded_lattice_approximation.gl_rep_one]
  have z : ∀ {A ε}, map_int_to_rat A = (N : ℚ) • ε → map_int_to_rat (γ.1 * A * γ⁻¹.1) = (N : ℚ) • (int_vec_to_rat γ * ε * int_vec_to_rat γ⁻¹) := fun q => by
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, q, mul_smul_comm, smul_mul_assoc]; rfl
  have i : int_vec_to_rat γ * int_vec_to_rat γ⁻¹ = 1 ∧ int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 := gl_int_to_matrix_R_inv γ
  obtain ⟨t, p, s⟩ := hb P _ (int_vec_to_rat γ * δ * int_vec_to_rat γ⁻¹) (int_vec_to_rat γ * δ⁻¹ * int_vec_to_rat γ⁻¹) N _ _ r (u.2.le ⟨x, m, rfl⟩) ⟨parabolic_automorphism_structure.mul (parabolic_automorphism_structure.mul (ad_int_equivariance u) h.1) (ad_int_equivariance u'), fun y w =>
    (congrArg (· ∈ D.X) (e y)).mpr (u.2.le ⟨_, h.2 _ (u'.2.le ⟨y, w, rfl⟩), rfl⟩)⟩ (by
      rw [mul_assoc, ← mul_assoc (int_vec_to_rat γ⁻¹), ← mul_assoc (int_vec_to_rat γ⁻¹), i.2, one_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, i.1])
    triangular_action_conditions (z a) (z a') fun y w => by
      rw [e]
      exact ⟨fun q => (k' y).symm.trans (congrArg _ ((f _ (u'.2.le ⟨y, w, rfl⟩)).1 ((k _).symm.trans (congrArg _ q)))),
        fun q => by rw [q, k]; exact congrArg _ ((f x m).2 rfl)⟩
  refine ⟨γ⁻¹.1 *ᵥ t, ⟨trivial, fun v _ q => ?_⟩, le_of_eq_of_le (congrArg _ ?_) (s.trans (Int.ofNat_le.2
    (Nat.pow_le_pow_right (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hP))))⟩
  · have := parabolic_automorphism_structure.commutator_x (ad_int_equivariance (R := ℚ) u) v (int_vec_to_rat γ⁻¹ *ᵥ cast_vec_int_to_rat t)
    rw [mulVec_mulVec _ (gl_int_to_matrix_R ℚ γ) (int_vec_to_rat γ⁻¹), show gl_int_to_matrix_R ℚ γ * int_vec_to_rat γ⁻¹ = 1 from i.1, one_mulVec, show int_vec_to_rat γ⁻¹ *ᵥ cast_vec_int_to_rat t = _ from (bounded_lattice_approximation.embedding_mul_vec _ t).symm,
      q, mulVec_zero] at this
    have w := p.2 _ trivial this.symm
    rw [← coe_matrix_vecMul_commute, show map_to_real_x (gl_int_to_matrix_R ℚ γ) *ᵥ int_to_rat_coe v = _ from congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ) _] at w
    exact (k _).symm.trans ((congrArg _ ((parabolic_automorphism_structure.commutator_x (ad_int_equivariance (R := ℝ) u) x (int_to_rat_coe v)).trans w)).trans (mulVec_zero _))
  · conv_rhs => rw [← parabolic_automorphism_structure.transpose_relation u'.1 γ.inv_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.bounded_integer_solutions
