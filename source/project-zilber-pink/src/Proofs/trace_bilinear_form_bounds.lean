import Proofs.bilinear_form_matrix
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.G
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section gen
variable {n : Type} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n] in
theorem posSemidef_implies_symm {H : Matrix n n ℝ} (h : H.PosSemidef) : Hᵀ = H := by
  have := h.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
theorem zero_from_trace_condition {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) {y : Matrix n n ℝ} (h0 : y ≠ 0) :
    0 < (y * P * yᵀ * Q).trace := by
  have boolean_component_weight : vec yᵀ ≠ 0 := by rwa [Ne, vec_eq_zero_iff, transpose_eq_zero]
  have h := (hQ.kronecker hP).dotProduct_mulVec_pos boolean_component_weight
  rw [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, posSemidef_implies_symm hQ.posSemidef, transpose_transpose] at h
  simpa only [Matrix.mul_assoc] using h
def reindex_family_via_equiv_structure_transfer_via_reindexing (P Q : Matrix n n ℝ) : LinearMap.BilinForm ℝ (Matrix n n ℝ) :=
  LinearMap.mk₂ ℝ (fun y z => (y * P * zᵀ * Q).trace) (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [add_mul, mul_add]) (fun _ _ _ => by simp)
theorem block_matrix_ring_equiv_apply (P Q y z : Matrix n n ℝ) : reindex_family_via_equiv_structure_transfer_via_reindexing P Q y z = (y * P * zᵀ * Q).trace := rfl
omit [DecidableEq n] in
theorem trace_product_symm {P Q : Matrix n n ℝ} (hP : Pᵀ = P) (hQ : Qᵀ = Q) (y z : Matrix n n ℝ) :
    (y * P * zᵀ * Q).trace = (z * P * yᵀ * Q).trace := by
  rw [← trace_transpose]
  simp only [transpose_mul, hP, hQ, transpose_transpose]
  rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
theorem bilinear_form_inequality_triple_map {V : Type} [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (φ : V → V) (M : ℝ)
    (hM : 0 < M) (property_B_monotone_in_R : ∀ y z, Q (φ y) z = Q y (φ z)) (nn : ∀ y, 0 ≤ Q y y) (wronskian_growth_bound : ∀ y, φ (φ (φ y)) = M • φ y) (y : V) :
    Q (φ y) (φ y) ≤ M * Q y y := by
  have h := nn (M • y - φ (φ y))
  have e1 := property_B_monotone_in_R y (φ y)
  have e2 := property_B_monotone_in_R (φ y) y
  have g_inverse_lipschitz := property_B_monotone_in_R (φ y) (φ (φ y))
  rw [wronskian_growth_bound] at g_inverse_lipschitz
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h g_inverse_lipschitz
  rw [g_inverse_lipschitz, e2, ← e1] at h
  by_contra hc
  nlinarith [mul_pos hM (sub_pos.2 (not_le.1 hc))]
theorem posSemidef_offdiag_bound {P : Matrix n n ℝ} (h : P.PosSemidef) (i j : n) : 2 * |P i j| ≤ P i i + P j j := by
  have s : P j i = P i j := congrFun (congrFun (posSemidef_implies_symm h) i) j
  have a := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at a b
  cases abs_cases (P i j) <;> linarith
theorem commuting_element_trace_bound {H v : Matrix n n ℝ} {N : ℝ} (hH : H.PosDef) (hN : 0 < N) (hs : vᵀ * H = H * v)
    (boolean_component_weight : v * v = N • v) : (∀ y, ((y * v - v * y) * H⁻¹ * (y * v - v * y)ᵀ * H).trace ≤ N ^ 2 * (y * H⁻¹ * yᵀ * H).trace) ∧
    ∀ b, shift_le_out b H → shift_le_out b H⁻¹ → shift_le_out (Fintype.card n * (b * (N * b))) v := by
  have hd : IsUnit H.det := (isUnit_iff_isUnit_det _).1 hH.isUnit
  have i_two_ge_one := mul_nonsing_inv H hd
  have inv_gamma_mul_eq_one := nonsing_inv_mul H hd
  have hs' : v * H⁻¹ = H⁻¹ * vᵀ := by
    linear_combination (norm := noncomm_ring) H⁻¹ * vᵀ * i_two_ge_one - inv_gamma_mul_eq_one * v * H⁻¹ - H⁻¹ * hs * H⁻¹
  have hv' : ∀ z, v * (v * z) = N • (v * z) := fun z => by rw [← mul_assoc, boolean_component_weight, smul_mul_assoc]
  refine ⟨fun y => bilinear_form_inequality_triple_map (reindex_family_via_equiv_structure_transfer_via_reindexing H⁻¹ H) (fun y => y * v - v * y) _ (by positivity) (fun y z => ?_) (fun y => ?_)
    (fun y => ?_) y, fun b h1 h2 => ?_⟩
  · simp only [map_sub, LinearMap.sub_apply, block_matrix_ring_equiv_apply, transpose_mul]
    congr 1
    · rw [mul_assoc y, hs']; simp only [mul_assoc]
    · simp only [mul_assoc, hs]
      rw [trace_mul_comm]; simp only [mul_assoc]
  · by_cases h0 : y = 0
    · simp [h0]
    · exact (zero_from_trace_condition hH.inv hH h0).le
  · simp only [mul_sub, sub_mul, mul_assoc, boolean_component_weight, hv', mul_smul_comm, smul_mul_assoc, smul_sub]
    module
  · have p1 : (H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same v).smul (inv_pos.2 hN).le
      rwa [conjTranspose_eq_transpose_of_trivial, hs, mul_assoc, boolean_component_weight, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ hN.ne', one_smul] at this
    have p2 : (N • H - H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same (N • 1 - v)).smul (inv_pos.2 hN).le
      have e : (N • 1 - v)ᵀ * H * (N • 1 - v) = N • (N • H - H * v) := by
        simp only [transpose_sub, transpose_smul, transpose_one, sub_mul, hs, mul_sub, mul_assoc, boolean_component_weight, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one]
        module
      rwa [conjTranspose_eq_transpose_of_trivial, e, smul_smul, inv_mul_cancel₀ hN.ne', one_smul] at this
    have d : ∀ i, (H * v) i i ≤ N * b := fun i => by
      have := p2.diag_nonneg (i := i)
      have h3 := (le_abs_self _).trans (h1 i i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
      nlinarith
    have k : shift_le_out (N * b) (H * v) := fun i j => by
      have := posSemidef_offdiag_bound p1 i j
      rw [Real.norm_eq_abs]; linarith [d i, d j]
    have := mul_closed_in h2 k
    rwa [← mul_assoc H⁻¹, inv_gamma_mul_eq_one, one_mul] at this
end gen

theorem left_J_mul_preserves_property {B : ℝ} {x : matrix_over g ℝ} (h : shift_le_out B x) : shift_le_out B (J (Fin g) ℝ * x) := by
  rintro (i | i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inr i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inl i) j
theorem right_J_mul_preserves_property {B : ℝ} {x : matrix_over g ℝ} (h : shift_le_out B x) : shift_le_out B (x * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inr j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inl j)
theorem conjugation_by_imaginary_unit (a : matrix_over g ℝ) (h : a * a = -1) (z : indexed_function g ℝ) : positive_definite_endomorphism a z = (-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ := by
  have k := polar_cubic_identity a h
  have e : commutator_kronecker a * commutator_kronecker a = (-a) ⊗ₖ aᵀ + (-a) ⊗ₖ aᵀ - 1 - 1 := lin_map_injective fun A => by
    simp only [lin_map_sub, lin_map_add, lin_map_mul_composition, lin_map_commutator, action_tensor_product, lin_map_one_id, transpose_transpose]
    linear_combination (norm := noncomm_ring) h * A + A * h
  have h_sq_le_pow4 : (diophantine_approx_class a a ^ 2 * (diophantine_approx_class a a ^ 2 + 16) : Module.End ℝ (indexed_function g ℝ)) z = 24 • ((-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ - z) := by
    simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, bracket_expand, Module.End.ofNat_apply]
    generalize commutator_kronecker a = E at k e
    generalize (-a) ⊗ₖ aᵀ = T at e
    linear_combination (norm := noncomm_ring) E * k * z - 4 * k * z * E - 4 * E * z * k + z * E * k + 12 * e * z
      + 12 * z * e + 6 * e * z * E * E + 6 * (T + T - 1 - 1) * z * e
  rw [positive_definite_endomorphism, LinearMap.add_apply, LinearMap.smul_apply, h_sq_le_pow4, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem main_implication_positive_definite_group_action_estimates : main_implication_positive_definite_number_theoretic_transfer := fun l1 _ g => ⟨1, le_rfl, fun τ hτ => by
  obtain ⟨h1, h2, h3, -⟩ := (l1 g).1 τ hτ
  have left_kernel_of_one_minus_eps := J_squared (Fin g) ℝ
  have hT := J_transpose (Fin g) ℝ
  unfold neg_j_times_tau at h3
  unfold anti_commutes_with_J at h2
  generalize cast_to_complex τ = a at *
  have e1 : (-a)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * a := by
    rw [transpose_neg]; linear_combination (norm := noncomm_ring) -h2
  have e2 : J (Fin g) ℝ * (-a)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_neg]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h2 * J (Fin g) ℝ - J (Fin g) ℝ * aᵀ * left_kernel_of_one_minus_eps
      - left_kernel_of_one_minus_eps * a * J (Fin g) ℝ
  have g_inverse_lipschitz : J (Fin g) ℝ * a * (a * J (Fin g) ℝ) = 1 := by
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h1 * J (Fin g) ℝ - left_kernel_of_one_minus_eps
  have eventually_property_c_at_top : a * J (Fin g) ℝ * (J (Fin g) ℝ * a) = 1 := by
    linear_combination (norm := noncomm_ring) a * left_kernel_of_one_minus_eps * a - h1
  have bounded_height_and_index_main_implication : (a * J (Fin g) ℝ)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_mul, hT, ← e2, transpose_neg]; simp
  have hi : ((J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ))⁻¹ = (a * J (Fin g) ℝ) ⊗ₖ (J (Fin g) ℝ * a) :=
    Matrix.inv_eq_right_inv (by rw [← mul_kronecker_mul, g_inverse_lipschitz, eventually_property_c_at_top, one_kronecker_one])
  refine ⟨(J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ), ?_, fun y z => ?_, fun B hB => ?_, fun A B => ?_⟩
  · have := h3.kronecker h3.inv
    rw [Matrix.inv_eq_right_inv (B := -(a * J (Fin g) ℝ)) (by rw [neg_mul_neg, g_inverse_lipschitz])] at this
    convert this using 1
    ext p q; simp [kroneckerMap_apply]
  · rw [hi, conjugation_by_imaginary_unit a h1, majorant_bound_xkt, flat_instance_indexed_norm_entropy_fiber]
    conv_rhs => rw [← e2, mul_kronecker_mul, e2, ← e1, mul_kronecker_mul]
    simp only [transpose_mul, ← kroneckerMap_transpose, transpose_transpose, mul_assoc]
  · rw [hi, pow_two]
    exact ⟨entrywise_bound_kronecker (left_J_mul_preserves_property hB) (right_J_mul_preserves_property hB), entrywise_bound_kronecker (right_J_mul_preserves_property hB) (left_J_mul_preserves_property hB)⟩
  · have : ∀ A B : matrix_over g ℝ, orbit_embedding A ⬝ᵥ orbit_embedding B = (Aᵀ * B).trace := fun A B => by
      simp only [orbit_embedding, dotProduct, trace, diag_apply, Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    change orbit_embedding A ⬝ᵥ orbit_embedding (primrec_fst_of_tuple _ B) = _
    rw [this, action_tensor_product, bounded_height_and_index_main_implication]; simp only [mul_assoc]⟩

theorem toR_maps_lie_into_integral_form {𝔩 : Lie g} {A : matrix_over g ℚ} (h : A ∈ 𝔩) : toR A ∈ real_span_lie 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem integral_form_monotone {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : real_span_lie 𝔩 ≤ real_span_lie 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem element_is_positive (choice_cp_log_q_bound : analytic_coordinate_subalgebra) {𝔩 : Lie g} (h : anti_commuting_with_J 𝔩) {Y : matrix_over g ℝ} (hY : Y ∈ real_span_lie 𝔩) : anti_commutes_with_J Y := by
  obtain ⟨𝔰, a, b⟩ := (choice_cp_log_q_bound g).2.1
  exact (b Y).1 (integral_form_monotone (fun A hA => (a A).2 (h A hA)) hY)
theorem int_to_rat_mul (x y : matrix_over g ℤ) : omega_is_good (x * y) = omega_is_good x * omega_is_good y := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem toR_preserves_matrix_mul (x y : matrix_over g ℚ) : toR (x * y) = toR x * toR y := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toR_preserves_matrix_sub (x y : matrix_over g ℚ) : toR (x - y) = toR x - toR y := by ext; simp [toR]
theorem mem_lie_iff_algebra_map {α : multiplicative_submultiplicative g} {𝔩 coset_elem : Lie g} (h : compatible_data (omega_is_good α.1) 𝔩 coset_elem) (A : matrix_over g ℚ) : A ∈ 𝔩 ↔ conjugate_by_gamma_group_action_analytic_solution ℚ α A ∈ coset_elem := by
  rw [h A, show (omega_is_good α.1)⁻¹ = coord_is_special ℚ α⁻¹ from norm_inv_eq_inv_norm α]; rfl
theorem trace_invariant_under_algebra_map {R : Type} [CommRing R] (α : multiplicative_submultiplicative g) (x : matrix_over g R) : (conjugate_by_gamma_group_action_analytic_solution R α x).trace = x.trace := by
  rw [conjugate_by_gamma_group_action_analytic_solution, trace_mul_comm, ← mul_assoc, gamma_matrix_norm_inverse_left, one_mul]

theorem bounded_communicator_implication_group_action_estimates : bounded_communicator_implication_number_theoretic_transfer := fun l1 _ choice_cp_log_q_bound le_H_plus_one_times_pi _ t2 g => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (fin_g_coproduct g × fin_g_coproduct g) + 1, le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, q_bracket_bound, pm_identity, ev_negation_identity⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, iterate_ack_four_le_ack_six⟩ := le_H_plus_one_times_pi g 𝔩 τ hn
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := iterate_ack_four_le_ack_six N v hp
  change ∀ Y, primrec_fst_of_tuple (int_to_real_matrix v) Y ∈ _ at bound_iterated
  change ∀ Y ∈ _, primrec_fst_of_tuple (int_to_real_matrix v) Y = _ at k_leq_R_bound
  change ∀ Y Z, (primrec_fst_of_tuple (int_to_real_matrix v) Y * Z).trace = (Y * primrec_fst_of_tuple (int_to_real_matrix v) Z).trace at card_le_two_pow_T
  change ∀ Y, primrec_fst_of_tuple (int_to_real_matrix v) _ = _ * primrec_fst_of_tuple (int_to_real_matrix v) Y - primrec_fst_of_tuple (int_to_real_matrix v) Y * _ at block_matrix_assembly
  change ∀ A B, orbit_embedding A ⬝ᵥ H *ᵥ orbit_embedding B = _ at ev_negation_identity
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have boolean_component_weight : int_to_real_matrix v * int_to_real_matrix v = (N : ℝ) • int_to_real_matrix v := lin_map_injective fun Y => by rw [lin_map_mul_composition, lin_map_smul, k_leq_R_bound _ (bound_iterated Y)]
  have left_kernel_of_one_minus_eps := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ real_span_lie 𝔩, ∀ B, orbit_embedding Y ⬝ᵥ H *ᵥ orbit_embedding B = (cast_to_complex τ * Y * cast_to_complex τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (element_is_positive choice_cp_log_q_bound hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * cast_to_complex τ * B * cast_to_complex τ) = Y * cast_to_complex τ * B * cast_to_complex τ := by
      linear_combination (norm := noncomm_ring) -(left_kernel_of_one_minus_eps * Y * cast_to_complex τ * B * cast_to_complex τ)
    rw [ev_negation_identity, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (int_to_real_matrix v)ᵀ * H * int_to_real_matrix v = (N : ℝ) • ((int_to_real_matrix v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (bound_iterated (pair_well_formed x)) (pair_well_formed y)
    have e2 := k _ (bound_iterated (pair_well_formed x)) (primrec_fst_of_tuple (int_to_real_matrix v) (pair_well_formed y))
    rw [← card_le_two_pow_T, k_leq_R_bound _ (a1 _ (bound_iterated (pair_well_formed x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (int_to_real_matrix v *ᵥ x) ⬝ᵥ H *ᵥ (int_to_real_matrix v *ᵥ y) = _ • ((int_to_real_matrix v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (int_to_real_matrix v)ᵀ * H = H * int_to_real_matrix v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, posSemidef_implies_symm hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := commuting_element_trace_bound hH hN hs boolean_component_weight
  refine ⟨lin_map_injective fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((choice_cp_log_q_bound g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α coset_elem hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [bracket_expand, lin_map_sub, lin_map_mul_composition, lin_map_commutator, lin_map_zero, block_matrix_assembly, sub_self]
  · rw [q_bracket_bound, q_bracket_bound]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (zero_from_trace_condition hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine bound_mono_real (entrywise_bound_int_cast_iff.1 (f2 _ (pm_identity B h).1 (pm_identity B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => primrec_fst_of_tuple z (toR A)) hx
    simp only [bracket_expand, lin_map_sub, lin_map_mul_composition, lin_map_commutator, lin_map_zero, k_leq_R_bound _ (toR_maps_lie_into_integral_form hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((real_span_lie 𝔩).smul_mem_iff hN.ne').1 (e ▸ bound_iterated _)
  · obtain ⟨c1, c2⟩ := hp.2 (primrec_fst_of_tuple (kronecker_conjugation_matrix α⁻¹) A)
    have e : ∀ (β : multiplicative_submultiplicative g) X, omega_is_good (primrec_fst_of_tuple (kronecker_conjugation_matrix β) X) = conjugate_by_gamma_group_action_analytic_solution ℚ β (omega_is_good X) := fun β X => by
      rw [conjugation_over_int, int_to_rat_mul, int_to_rat_mul]; rfl
    rw [lin_map_mul_composition, lin_map_mul_composition, e]
    refine ⟨(mem_lie_iff_algebra_map hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (conjugate_by_gamma_group_action_analytic_solution ℚ α⁻¹ Y) ((mem_lie_iff_algebra_map hc _).2 (by rwa [group_action_inv_left_group_action_estimates]))
    rw [← trace_invariant_under_algebra_map α, group_action_mul_linear, group_action_sub, group_action_inv_left_group_action_estimates, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← group_action_inv_left_group_action_estimates α (omega_is_good A)]
    simp only [conjugate_by_gamma_group_action_analytic_solution, mul_smul_comm, smul_mul_assoc]

end matrix_quadratic_form_bounds.number_theoretic_transfer.G
