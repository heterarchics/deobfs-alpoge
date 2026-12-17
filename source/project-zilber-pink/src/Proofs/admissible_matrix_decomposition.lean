import Proofs.antisymmetric_lie_algebra
import Proofs.adjoint_map_lie_properties
import Proofs.entrywise_matrix_regularity
import Proofs.deformation_positive_definite

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.N
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
open matrix_quadratic_form_bounds (triplet_structure matrix_over symm_implies cast_to_complex tau_matrix extract_row_from_torus toC)
open matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.vanishing_ideal_cone_geometry (unitary_embedding embed_lower_right_mul_self embed_lower_right_apply det_norm_mul_vec_bound)
variable {g : ℕ}

structure structure_admissible_data (D : data_bundle_almost_complex_lattice_automorphic) (π : triplet_structure g → vec_2 D.n ℝ) (n : triplet_structure g →ₗ[ℂ] vec_2 D.n ℂ) : Prop where
  mem : ∀ τ ∈ symm_implies g, π τ ∈ D.X
  nil : ∀ S, ad D.L ℂ (n S) ^ 3 = 0
  add : ∀ S S', D.e2 (n (S + S')) = D.e2 (n S) * D.e2 (n S')
  tr : ∀ τ ∈ symm_implies g, ∀ τ' ∈ symm_implies g, D.structure_morphism_data (n (τ' - τ)) (π τ) (π τ')
  int : ∀ S : triplet_structure g, S.IsSymm → (∀ i j, S i j ∈ (⊥ : Subring ℂ)) → ∀ i, n S i ∈ (⊥ : Subring ℂ)
  extract_witness_from_existential_bounded_field_degree_framework : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ, matrix_quadratic_form_bounds.hermite_reduction_conditions c τ → ‖n τ + (2 * I) • unit_conjugate (π τ)‖ ≤ C
  inj : ∀ τ ∈ symm_implies g, ∀ S : triplet_structure g, S.IsSymm → D.pm (π τ) *ᵥ n S = 0 → S = 0

theorem squared_preservation {c : ℝ} (hc : 0 < c) {τ : triplet_structure g} (h : matrix_quadratic_form_bounds.hermite_reduction_conditions c τ) : matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.main_arithmetic_geometry_results (c * c) τ := fun m => by
  refine le_trans ?_ (h.2.2.2.1 m)
  rw [mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h.2.1 a) (sq_nonneg _)) hc.le

def real_cast_bound_at_level : Matrix (Fin g) (Fin g) ℝ →+* triplet_structure g := ofRealHom.mapMatrix
theorem tau_block_decomposition (τ : triplet_structure g) : τ = real_cast_bound_at_level (τ.map re) + I • real_cast_bound_at_level (τ.map im) ∧ toC (cast_to_complex τ) = fromBlocks (real_cast_bound_at_level (τ.map re) * real_cast_bound_at_level (τ.map im)⁻¹)
    (-(real_cast_bound_at_level (τ.map im) + real_cast_bound_at_level (τ.map re) * real_cast_bound_at_level (τ.map im)⁻¹ * real_cast_bound_at_level (τ.map re))) (real_cast_bound_at_level (τ.map im)⁻¹) (-(real_cast_bound_at_level (τ.map im)⁻¹ * real_cast_bound_at_level (τ.map re))) := by
  refine ⟨Matrix.ext fun i j => by simp [real_cast_bound_at_level, mul_comm I], ?_⟩
  simp only [← map_mul, ← map_add, ← map_neg]
  exact fromBlocks_map _ _ _ _ _
theorem eigenvalue_and_symmetry_properties {τ : triplet_structure g} (h : τ ∈ symm_implies g) : toC (cast_to_complex τ) * extract_row_from_torus τ = I • extract_row_from_torus τ ∧ tau_matrix τ * toC (cast_to_complex τ) = -I • tau_matrix τ := by
  have u := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have a := congrArg real_cast_bound_at_level (mul_nonsing_inv _ u)
  have b := congrArg real_cast_bound_at_level (nonsing_inv_mul _ u)
  obtain ⟨e, e'⟩ := tau_block_decomposition τ
  rw [map_mul, map_one] at a b
  rw [e']
  generalize real_cast_bound_at_level (τ.map re) = X, real_cast_bound_at_level (τ.map im) = Y, real_cast_bound_at_level (τ.map im)⁻¹ = Z at *
  subst e
  have s : ∀ (c : ℂ) (A B : triplet_structure g), c • fromRows A B = fromRows (c • A) (c • B) ∧ c • fromCols A B = fromCols (c • A) (c • B) :=
    fun c A B => ⟨by ext (i | i) j <;> rfl, by ext i (j | j) <;> rfl⟩
  have a' : Y * (Z * X) = X := by rw [← mul_assoc, a, one_mul]
  rw [tau_matrix, extract_row_from_torus, fromBlocks_mul_fromRows, fromCols_mul_fromBlocks, (s _ _ _).1, (s _ _ _).2]
  refine ⟨congrArg₂ _ ?_ ?_, congrArg₂ _ ?_ ?_⟩ <;>
    simp only [mul_add, add_mul, neg_mul, mul_neg, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, a, b, a', smul_add,
      smul_neg, smul_smul, I_mul_I, neg_smul, one_smul] <;> abel
theorem bilinear_identity_fromCols_fromRows (τ : triplet_structure g) : extract_row_from_torus τ * fromCols (0 : triplet_structure g) (1 : triplet_structure g) + fromRows (1 : triplet_structure g) (0 : triplet_structure g) * tau_matrix τ = 1 := by
  rw [tau_matrix, extract_row_from_torus, fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]
  simp
theorem gauss_sum_quadratic_form_identity (τ S : triplet_structure g) : unitary_embedding S * extract_row_from_torus τ = extract_row_from_torus (τ + S) - extract_row_from_torus τ ∧ tau_matrix τ * unitary_embedding S = tau_matrix (τ - S) - tau_matrix τ ∧ tau_matrix τ * unitary_embedding S * extract_row_from_torus τ = S := by
  refine ⟨?_, ?_, ?_⟩
  · rw [embed_lower_right_apply, extract_row_from_torus, fromBlocks_mul_fromRows]
    ext (i | i) j <;> simp [extract_row_from_torus]
  · rw [embed_lower_right_apply, tau_matrix, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp [tau_matrix]
  · simp [embed_lower_right_apply, tau_matrix, extract_row_from_torus, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem nilpotency_of_symmetric_block_matrix {R : Type} [CommRing R] {S : Matrix (Fin g) (Fin g) R} (h : S.IsSymm) : matrix_quadratic_form_bounds.anti_commutes_with_J (fromBlocks 0 S 0 0) := by
  simp [matrix_quadratic_form_bounds.anti_commutes_with_J, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, h.eq]

def special_theta_set (p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ) : matrix_over g ℂ :=
  fromBlocks (I • (real_cast_bound_at_level p.1 * real_cast_bound_at_level p.2)) (real_cast_bound_at_level p.1 - I • (real_cast_bound_at_level p.1 * real_cast_bound_at_level p.2 * real_cast_bound_at_level p.1)) (I • real_cast_bound_at_level p.2) (-I • (real_cast_bound_at_level p.2 * real_cast_bound_at_level p.1))
theorem pair_to_block_matrix_continuous : Continuous (special_theta_set (g := g)) := by
  have r : Continuous (real_cast_bound_at_level (g := g)) := continuous_id.matrix_map continuous_ofReal
  unfold special_theta_set
  fun_prop

theorem nonunit_iff_valuation_lt_one {D : data_bundle_almost_complex_lattice_automorphic} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {π : triplet_structure g → vec_2 D.n ℝ} (s : transfer_structure_congruence.is_valid_representation_pair D ρ π) : ∃ n, structure_admissible_data D π n := by
  obtain ⟨b, -, h⟩ := good_config_implies_basis s
  have j := h.coord_injective (R := ℂ)
  obtain ⟨l, hl⟩ := (threshold_count ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  replace hl : ∀ x, l (threshold_count ℂ b x) = x := LinearMap.congr_fun hl
  obtain ⟨n, E, e0, e1, e2⟩ : ∃ (n : triplet_structure g →ₗ[ℂ] vec_2 D.n ℂ) (E : triplet_structure g →ₗ[ℂ] matrix_over g ℂ), (∀ S, threshold_count ℂ b (n S) = E S) ∧
      (∀ S S', E S * E S' = 0) ∧ ∀ S : triplet_structure g, S.IsSymm → E S = unitary_embedding S := by
    let σ : triplet_structure g →ₗ[ℂ] triplet_structure g := (2 : ℂ)⁻¹ • (LinearMap.id + (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap)
    refine ⟨l ∘ₗ unitary_embedding ∘ₗ σ, unitary_embedding ∘ₗ σ, fun S => ?_, fun _ _ => embed_lower_right_mul_self _ _, fun S u => congrArg unitary_embedding ?_⟩
    · obtain ⟨x, e⟩ := h.coord_surjective_onto_special (A := unitary_embedding (σ S)) (nilpotency_of_symmetric_block_matrix (S := (2 : ℂ)⁻¹ • (S + Sᵀ)) ((isSymm_add_transpose_self S).smul _))
      change threshold_count ℂ b (l (unitary_embedding (σ S))) = unitary_embedding (σ S)
      rw [← e, hl]
    · change (2 : ℂ)⁻¹ • (S + Sᵀ) = S
      rw [u.eq]
      module
  have g_inverse_lipschitz : ∀ S S' (A : matrix_over g ℂ), E S * (E S' * A) = 0 := fun S S' A => by rw [← mul_assoc, e1, zero_mul]
  have eventually_property_c_at_top : ∀ S x, threshold_count ℂ b (D.e2 (n S) *ᵥ x) = (1 + E S) * threshold_count ℂ b x * (1 - E S) := fun S x => by
    simp only [transcendence_degree.e2_action_expansion, map_add, map_smul, h.commutator_x, e0, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, g_inverse_lipschitz, mul_one, one_mul,
      mul_zero]
    module
  have bounded_height_and_index_main_implication : ∀ τ ∈ symm_implies g, threshold_count ℂ b (unit_conjugate (π τ)) = (2 : ℂ)⁻¹ • toC (cast_to_complex τ) := fun τ t => by
    rw [h.cast_to_complex τ t, show unit_conjugate (π τ) = ofRealHom ∘ π τ from rfl, ← coord_map_ring_hom]
    ext p q
    simp [toC]
  refine ⟨n, fun τ t => h.bij.1 t, fun S => fin4_to_finsupp fun x => j ?_, fun S S' => fin4_to_finsupp fun x => j ?_, fun τ t τ' t' => ⟨h.bij.1 t',
    N.matrix_regularity_and_sqrt.pos_sqrt_vec_eigen_one (j ?_)⟩, fun S u z i => ?_, fun c hc => ?_, fun τ t S u k => ?_⟩
  · simp only [pow_three, ← mulVec_mulVec, h.commutator_x, e0, mul_sub, sub_mul, mul_assoc, e1, g_inverse_lipschitz, mul_zero, zero_mul, zero_mulVec, map_zero,
      sub_self]
  · simp only [← mulVec_mulVec, eventually_property_c_at_top, map_add E, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, g_inverse_lipschitz, mul_one, one_mul, mul_zero]
    abel
  · obtain ⟨a1, a2⟩ := eigenvalue_and_symmetry_properties t
    obtain ⟨bound_iterated, k_leq_R_bound⟩ := eigenvalue_and_symmetry_properties t'
    have c1 : (1 - unitary_embedding (τ' - τ)) * extract_row_from_torus τ' = extract_row_from_torus τ := by
      rw [sub_eq_add_neg 1, ← map_neg, Matrix.add_mul, (gauss_sum_quadratic_form_identity _ _).1]; simp
    have c2 : (1 + unitary_embedding (τ' - τ)) * extract_row_from_torus τ = extract_row_from_torus τ' := by rw [Matrix.add_mul, (gauss_sum_quadratic_form_identity _ _).1]; simp
    have abs_le_one_cases : tau_matrix τ' * (1 + unitary_embedding (τ' - τ)) = tau_matrix τ := by rw [Matrix.mul_add, (gauss_sum_quadratic_form_identity _ _).2.1]; simp
    have main_result_step_three : tau_matrix τ * (1 - unitary_embedding (τ' - τ)) = tau_matrix τ' := by
      rw [sub_eq_add_neg 1, ← map_neg, Matrix.mul_add, (gauss_sum_quadratic_form_identity _ _).2.1]; simp
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, h.commutator_x, map_smul, map_sub, eventually_property_c_at_top, bounded_height_and_index_main_implication τ t, bounded_height_and_index_main_implication τ' t', e2 _ (t'.1.sub t.1), mul_smul_comm, smul_mul_assoc _ (_ * _), ← smul_sub]
    obtain ⟨V, hV⟩ : ∃ V, V = toC (cast_to_complex τ') - (1 + unitary_embedding (τ' - τ)) * toC (cast_to_complex τ) * (1 - unitary_embedding (τ' - τ)) := ⟨_, rfl⟩
    have d1 : V * extract_row_from_torus τ' = 0 := by
      rw [hV, Matrix.sub_mul, Matrix.mul_assoc, c1, Matrix.mul_assoc, a1, Matrix.mul_smul, c2, bound_iterated, sub_self]
    have d2 : tau_matrix τ' * V = 0 := by
      rw [hV, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, abs_le_one_cases, a2, Matrix.smul_mul, main_result_step_three, k_leq_R_bound, sub_self]
    have d3 : toC (cast_to_complex τ') * V = I • V := by
      rw [← one_mul V, ← bilinear_identity_fromCols_fromRows τ', add_mul, Matrix.mul_assoc _ (tau_matrix τ'), d2, Matrix.mul_zero, add_zero, Matrix.mul_assoc,
        ← Matrix.mul_assoc (toC _), bound_iterated, Matrix.smul_mul]
    have D4_vec_mul_injective : V * toC (cast_to_complex τ') = -I • V := by
      rw [← mul_one V, ← bilinear_identity_fromCols_fromRows τ', mul_add, ← Matrix.mul_assoc V (extract_row_from_torus τ'), d1, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc V,
        Matrix.mul_assoc _ (tau_matrix τ'), k_leq_R_bound, Matrix.mul_smul]
    simp only [← hV, mul_smul_comm, smul_mul_assoc, d3, D4_vec_mul_injective]
    module
  · choose S' hS using fun p q => Subring.mem_bot.1 (z p q)
    obtain ⟨a, e⟩ := h.surjectivity_alpha _ (nilpotency_of_symmetric_block_matrix (S := of S') (IsSymm.ext fun p q => Int.cast_injective (α := ℂ)
      ((hS _ _).trans ((u.apply _ _).trans (hS _ _).symm))))
    refine Subring.mem_bot.2 ⟨a i, congrFun (j (a₁ := Int.castRingHom ℂ ∘ a) ?_) i⟩
    rw [e0, e2 _ u, ← coord_map_ring_hom, e]
    ext (p | p) (q | q) <;> simp [embed_lower_right_apply, hS]
  · obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Fin g → Fin g → ℝ) 1).prod
      (isCompact_closedBall (0 : Fin g → Fin g → ℝ) (1 / (c * c)))).exists_bound_of_continuousOn
      (f := l ∘ special_theta_set) (l.continuous_of_finiteDimensional.comp pair_to_block_matrix_continuous).continuousOn
    refine ⟨C, fun τ t => ?_⟩
    obtain ⟨Z, integer_matrix_one, -, power_p_minus_one_in_closure⟩ := det_norm_mul_vec_bound (τ.map im) _ (mul_pos hc hc) (squared_preservation hc t)
    refine le_of_eq_of_le (congrArg _ ?_) (hC (τ.map re, Z) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2
      fun p => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun q => (t.2.2.2.2 p q).trans (by norm_num)), mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => power_p_minus_one_in_closure p q)⟩)
    rw [← hl (_ + _), map_add, map_smul, e0, e2 _ t.1.1, bounded_height_and_index_main_implication _ t.1, (tau_block_decomposition τ).2, inv_eq_right_inv integer_matrix_one, embed_lower_right_apply, smul_smul,
      fromBlocks_smul, fromBlocks_add, show 2 * I * 2⁻¹ = I by ring, zero_add, zero_add, zero_add]
    change _ = l (special_theta_set (τ.map re, Z))
    rw [special_theta_set]
    congr 2
    · conv_lhs => lhs; rw [(tau_block_decomposition τ).1]
      module
    · module
  · obtain ⟨a1, a2⟩ := eigenvalue_and_symmetry_properties t
    have f : ∀ x, tau_matrix τ * threshold_count ℂ b (D.embed_right_real (π τ) *ᵥ x) * extract_row_from_torus τ = -I • (tau_matrix τ * threshold_count ℂ b x * extract_row_from_torus τ) := fun x => by
      rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, h.commutator_x, bounded_height_and_index_main_implication τ t, Matrix.mul_sub, Matrix.sub_mul, smul_mul_assoc, mul_smul_comm, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc, a2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (toC _), a1,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
      module
    have := congrArg (fun x => tau_matrix τ * threshold_count ℂ b x * extract_row_from_torus τ) k
    simp only [data_bundle_almost_complex_lattice_automorphic.pm, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, map_smul, map_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, f, e0, e2 S u, (gauss_sum_quadratic_form_identity τ S).2.2, map_zero, Matrix.mul_zero, Matrix.zero_mul, smul_smul,
      mul_neg, neg_mul, I_mul_I, neg_neg] at this
    rw [← this]
    module
end automorphic_transfer_framework.N
