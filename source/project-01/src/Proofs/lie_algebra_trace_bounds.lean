import Proofs.matrix_ring_homomorphism

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.matrix_bound_from_data.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem adjoin_surjectivity {Q : real_matrix g ℝ} (hQ : Q.PosSemidef) (h : J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1) :
    ∃ τ ∈ symm_implies g, cast_to_complex τ = J (Fin g) ℝ * Q := by
  have hp : Q.PosDef := hQ.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse
    (B := -(J (Fin g) ℝ * Q * J (Fin g) ℝ)) (by rw [neg_mul, mul_assoc, h, neg_neg])))
  obtain ⟨c, d, e, b, rfl⟩ : ∃ c d e b, Q = fromBlocks c d e b :=
    ⟨_, _, _, _, (fromBlocks_toBlocks Q).symm⟩
  have hc : c.PosDef := hp.submatrix Sum.inl_injective
  have hs := hp.1.eq
  rw [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, fromBlocks_inj] at hs
  rw [show J (Fin g) ℝ * fromBlocks c d e b = fromBlocks (-e) (-b) c d by
    simp [J, fromBlocks_multiply]] at h ⊢
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj] at h
  obtain ⟨h1, -, h2, -⟩ := h
  have u := (isUnit_iff_isUnit_det _).1 hc.isUnit
  have nat_index_eq := mul_nonsing_inv c u
  have pair_two_eq_add := nonsing_inv_mul c u
  have s1 : c⁻¹ᵀ = c⁻¹ := by rw [transpose_nonsing_inv, hs.1]
  have s2 : (-(e * c⁻¹))ᵀ = -(e * c⁻¹) := by
    rw [transpose_neg, transpose_mul, s1, hs.2.1]
    linear_combination (norm := noncomm_ring) c⁻¹ * d * nat_index_eq - c⁻¹ * h2 * c⁻¹ - pair_two_eq_add * (e * c⁻¹)
  refine ⟨of fun i j => ⟨(-(e * c⁻¹)) i j, c⁻¹ i j⟩, ⟨Matrix.ext fun i j => Complex.ext
    (congrFun (congrFun s2 i) j) (congrFun (congrFun s1 i) j), hc.inv⟩, ?_⟩
  change fromBlocks (-(e * c⁻¹) * c⁻¹⁻¹) (-(c⁻¹ + -(e * c⁻¹) * c⁻¹⁻¹ * -(e * c⁻¹))) c⁻¹⁻¹
    (-(c⁻¹⁻¹ * -(e * c⁻¹))) = _
  rw [nonsing_inv_nonsing_inv c u, fromBlocks_inj]
  refine ⟨?_, ?_, rfl, ?_⟩
  · linear_combination (norm := noncomm_ring) (-e) * pair_two_eq_add
  · linear_combination (norm := noncomm_ring) (-e) * pair_two_eq_add * (e * c⁻¹) - h1 * c⁻¹ - b * nat_index_eq
  · linear_combination (norm := noncomm_ring) d * nat_index_eq - h2 * c⁻¹

theorem matrix_entry_bounded_by_trace {Q : real_matrix g ℝ} (h : Q.PosSemidef) (i j) : |Q i j| ≤ Q.trace := by
  have k : ∀ i, Q i i ≤ Q.trace := fun i => Finset.single_le_sum (f := fun i => Q i i)
    (fun i _ => h.diag_nonneg) (Finset.mem_univ i)
  have d := (h.submatrix ![i, j]).det_nonneg
  have s : Q j i = Q i j := h.1.apply i j
  rw [det_fin_two] at d
  change 0 ≤ Q i i * Q j j - Q i j * Q j i at d
  have := mul_le_mul (k i) (k j) h.diag_nonneg h.trace_nonneg
  exact abs_le_of_sq_le_sq (by rw [s] at d; linarith) h.trace_nonneg

theorem trace_zero_implies_zero_for_posdef {Q Y : real_matrix g ℝ} (hQ : Q.PosDef) (h : (Yᵀ * Q * Y).trace = 0) : Y = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same Y).trace_eq_zero_iff.1 h
  rw [mul_assoc] at this
  exact Matrix.ext fun i j => by_contra fun h0 => (hQ.dotProduct_mulVec_pos (x := fun i => Y i j)
    fun h => h0 (congrFun h i)).ne' (congrFun (congrFun this j) j)

theorem exists_minimal_trace_element_in_coset (h1 : inverse_sq_list) (𝔫 : Lie g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    ∃ τ₁ ∈ shifted_set 𝔫 τ, ∀ τ' ∈ shifted_set 𝔫 τ, (neg_j_times_tau τ₁).trace ≤ (neg_j_times_tau τ').trace := by
  let K : Set (real_matrix g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧
    J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ J (Fin g) ℝ * Q - cast_to_complex τ ∈ real_span_lie 𝔫 ∧ Q.trace ≤ (neg_j_times_tau τ).trace}
  have hK : IsCompact K := (isCompact_Icc (a := -(neg_j_times_tau τ).trace) (b := (neg_j_times_tau τ).trace)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and
        (((real_span_lie 𝔫).closed_of_finiteDimensional.preimage (f := fun Q => J (Fin g) ℝ * Q - cast_to_complex τ)
          (by fun_prop)).and (isClosed_le (by fun_prop) continuous_const))))
    fun Q hQ i j => abs_le.1 ((matrix_entry_bounded_by_trace (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2.2)
  have hm : ∀ τ' ∈ shifted_set 𝔫 τ, (neg_j_times_tau τ').trace ≤ (neg_j_times_tau τ).trace → neg_j_times_tau τ' ∈ K := fun τ' h h' =>
    ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ' h.1).2.2.1.posSemidef,
      by rw [jacobian_mul_eq, ((h1 g).1 τ' h.1).1], by rw [jacobian_mul_eq]; exact h.2, h'⟩
  obtain ⟨Q, hQ, exists_orthogonal_nilpotent_element⟩ := hK.exists_isMinOn ⟨_, hm τ ⟨hτ, by simp⟩ le_rfl⟩ (f := trace)
    (continuous_id.matrix_trace).continuousOn
  obtain ⟨τ₁, h, e⟩ := adjoin_surjectivity (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1
  refine ⟨τ₁, ⟨h, e ▸ hQ.2.2.1⟩, fun τ' h' => ?_⟩
  rw [show neg_j_times_tau τ₁ = Q by simp [neg_j_times_tau, e, ← mul_assoc, J_squared]]
  exact (le_total _ _).elim (fun h => exists_orthogonal_nilpotent_element (hm τ' h' h)) hQ.2.2.2.trans

theorem trace_inequality_for_minimal_weight (h1 : inverse_sq_list) (reduction_coordinate_height_dichotomy : block_matrix_decomposition_2) (h7 : field_extension_approximation) (z_sub_x_ne_zero : saturation_subalgebra) {𝔫 : Lie g} {τ : valuation_ring_structure g} (h : compatible_tau_lie 𝔫 τ)
    (hm : ∀ τ' ∈ shifted_set 𝔫 τ, (neg_j_times_tau τ).trace ≤ (neg_j_times_tau τ').trace) {Y : real_matrix g ℝ} (hY : Y ∈ real_span_lie 𝔫)
    (ha : cast_to_complex τ * Y + Y * cast_to_complex τ = 0) : 0 ≤ (J (Fin g) ℝ * (cast_to_complex τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, a_le_t_minus_invR_times_J_with_Q⟩ := reduction_coordinate_height_dichotomy g τ h.1
  obtain ⟨-, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := box_power Y ha (property_implies_lie_lattice_entry_bounds h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ field_sum_sq_bound τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp a_le_t_minus_invR_times_J_with_Q fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have matrix_divisibility_implies_subspace_preservation := ge_of_tendsto (((by fun_prop : Continuous fun A : real_matrix g ℝ =>
    (J (Fin g) ℝ * (cast_to_complex τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr poly_f
    have d1 := hm _ ((z_sub_x_ne_zero g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((card_le_two_pow_threshold 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (box_scalar_multiple _ hr).1
    rw [show real_part_scaled_conjugate τ ((r : ℂ) • s) = r • Y by
      rw [← s2, real_part_scaled_conjugate, real_part_scaled_conjugate, exists_measurable, exists_measurable, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [neg_j_times_tau, Function.comp_apply] at d1 ⊢
    generalize cast_to_complex (inverse_cayley_shift τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = cast_to_complex τ - r • (cast_to_complex τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) poly_f)
  rw [mul_add, trace_add] at matrix_divisibility_implies_subspace_preservation
  linarith

theorem analytic_one (h1 : inverse_sq_list) (h3 : pade_approximation_main) (h5 : gram_matrix_determinant) (reduction_coordinate_height_dichotomy : block_matrix_decomposition_2) (h7 : field_extension_approximation) (z_sub_x_ne_zero : saturation_subalgebra) (h_sub_ne_zero : galois_gl_finite_fiber) : analytic_diophantine_approximation :=
    fun g 𝔫 τ X t h hX ht H => by
  obtain ⟨τ₁, m1, rho_inv_mul_eq_one⟩ := exists_minimal_trace_element_in_coset h1 𝔫 h.1
  obtain ⟨n1, e, -⟩ := (h_sub_ne_zero g 𝔫 τ h).2.1 τ₁ m1
  rw [← e] at rho_inv_mul_eq_one
  obtain ⟨aeval_ring_hom_transcendence_composite_result, -, h_main_implication, -⟩ := (h1 g).1 τ₁ n1.1
  refine ⟨τ₁, m1, ht, fun A hA hc => ?_⟩
  have nat_index_eq : ∀ Z ∈ real_span_lie 𝔫, (toR (int_to_rat_matrix t) * Z).trace = X * (J (Fin g) ℝ * Z).trace := fun Z morphism_evaluation_at_points => by
    have := trace_zero_in_span_toR (Z := toR _) (fun A hA => by rw [← toR_preserves_matrix_mul, toR_preserves_trace, H A hA, Rat.cast_zero]) morphism_evaluation_at_points
    rw [toR_preserves_matrix_sub, toR_smul, intEmbed_symplectic_form, toR_map_jordan_block, sub_mul, smul_mul_assoc, trace_sub, trace_smul, smul_eq_mul,
      Rat.cast_natCast] at this
    linarith
  have and_of_pred : ∀ B, cast_to_complex τ₁ * (cast_to_complex τ₁ * B - B * cast_to_complex τ₁) + (cast_to_complex τ₁ * B - B * cast_to_complex τ₁) * cast_to_complex τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) aeval_ring_hom_transcendence_composite_result * B - B * aeval_ring_hom_transcendence_composite_result
  have pair_two_eq_add : ∀ Y ∈ real_span_lie 𝔫, cast_to_complex τ₁ * Y + Y * cast_to_complex τ₁ = 0 → (J (Fin g) ℝ * Y).trace = 0 := fun Y hY ha => by
    have e : cast_to_complex τ₁ * (cast_to_complex τ₁ * Y - Y * cast_to_complex τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) aeval_ring_hom_transcendence_composite_result * (Y + Y) - cast_to_complex τ₁ * ha
    have c1 := trace_inequality_for_minimal_weight h1 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero n1 rho_inv_mul_eq_one (commutator_in_span_toR n1 hY) (and_of_pred Y)
    have c2 := trace_inequality_for_minimal_weight h1 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero n1 rho_inv_mul_eq_one (neg_mem (commutator_in_span_toR n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, and_of_pred, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith
  have pair_three_eq_mul := (h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (commutator_in_span_toR n1 (toR_mem_span_toR ht)))
    fun Z morphism_evaluation_at_points => by rw [trace_jacobi_identity, nat_index_eq _ (commutator_in_span_toR n1 morphism_evaluation_at_points), pair_two_eq_add _ (commutator_in_span_toR n1 morphism_evaluation_at_points) (and_of_pred Z), mul_zero]
  replace hc := congrArg toR hc
  rw [toR_preserves_matrix_mul, toR_preserves_matrix_mul] at hc
  have hY := commutator_in_span_toR n1 (toR_mem_span_toR hA)
  have ha := and_of_pred (toR A)
  have pair_four_eq_neg : toR (int_to_rat_matrix t) * (cast_to_complex τ₁ * toR A - toR A * cast_to_complex τ₁) -
      (cast_to_complex τ₁ * toR A - toR A * cast_to_complex τ₁) * toR (int_to_rat_matrix t) = 0 := by
    linear_combination (norm := noncomm_ring) pair_three_eq_mul * toR A - toR A * pair_three_eq_mul - cast_to_complex τ₁ * hc + hc * cast_to_complex τ₁
  rw [← sub_eq_zero]
  generalize cast_to_complex τ₁ * toR A - toR A * cast_to_complex τ₁ = Y at hY ha pair_four_eq_neg
  have pair_five_eq_inv := nat_index_eq _ (((h3 g).2.2 𝔫).2.2.1 Y hY _ (commutator_in_span_toR n1 hY))
  have s : Yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Y = 0 := property_implies_lie_lattice_entry_bounds n1.2.1 hY
  rw [← trace_jacobi_identity, pair_four_eq_neg, zero_mul, trace_zero, show J (Fin g) ℝ * (Y * (cast_to_complex τ₁ * Y - Y * cast_to_complex τ₁) -
      (cast_to_complex τ₁ * Y - Y * cast_to_complex τ₁) * Y) = 4 • (Yᵀ * neg_j_times_tau τ₁ * Y) by
    rw [neg_j_times_tau]
    linear_combination (norm := noncomm_ring) 4 • (s * (cast_to_complex τ₁ * Y)) - J (Fin g) ℝ * ha * Y -
      J (Fin g) ℝ * Y * ha, trace_smul] at pair_five_eq_inv
  exact trace_zero_implies_zero_for_posdef h_main_implication (by simpa [hX.ne'] using pair_five_eq_inv)

theorem algebraic_independent_extension_to_complex_conclusion (h1 : inverse_sq_list) (pade_approximation_hyp : pade_approximation_main) (h4 : analytic_coordinate_subalgebra) (h_galois_finite_fiber : galois_gl_finite_fiber) (h_lie_decomposition : axiom_dimension_formula) : lie_element_determined_by_data :=
    fun g 𝔫 t τ₁ τ₂ h hw p1 p2 => by
  obtain ⟨𝔷, term_one_x, total_scale⟩ := (h4 g).2.2.2.1 {int_to_rat_matrix t}
  obtain ⟨aeval_ring_hom_transcendence_composite_result, -, j_cusp_form_discriminant_decay, -⟩ := (h1 g).1 τ₁ h.1
  obtain ⟨h_main_implication, -, commutator_prop_imp, -⟩ := (h1 g).1 τ₂ hw.1
  have k := commutes_with_span (𝔩 := 𝔫 ⊓ 𝔷) (fun A hA => p1.2 A hA.1 ((term_one_x A).1 hA.2 _ rfl)) ((real_span_inf h4 𝔫 𝔷).ge
    ⟨hw.2, (total_scale _).2 fun B hB => by rw [hB, sub_mul, mul_sub, p1.2 _ p1.1 rfl, p2.2 _ p1.1 rfl]⟩)
  refine (h1 g).2.1 hw.1 h.1 ((j_cusp_form_discriminant_decay.add commutator_prop_imp).isUnit.mul_left_cancel ?_)
  rw [neg_j_times_tau, neg_j_times_tau]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (aeval_ring_hom_transcendence_composite_result - h_main_implication - k)

theorem height_decrease_and_nor_bound_conclusion (h1 : inverse_sq_list) (h4 : analytic_coordinate_subalgebra) (eval_sum_result : field_descent_valuation) : polynomial_pairing := fun g 𝔫 t τ τ₁ h hm h0 hw p => by
  obtain ⟨𝔷, term_one_x, total_scale⟩ := (h4 g).2.2.2.1 {int_to_rat_matrix t}
  have k := ((h4 g).2.2.2.2 τ₁ hw.1).2
  refine lt_of_le_of_ne (k _ (sub_add_cancel (cast_to_complex τ₁) (cast_to_complex τ) ▸ add_mem (carrier_monotone hm hw.2)
    ((h4 g).2.2.2.2 τ h.1.1).1.2.2)) fun e => h0 (le_bot_iff.1
      ((((eval_sum_result g 𝔫 τ).2 h).1 τ₁ hw).2 ⊥ fun Y hY => ?_))
  have nat_index_eq := (hm.trans e.ge).trans (k 𝔷 ((total_scale _).2 fun B hB => hB ▸ p.2 _ p.1 rfl))
  have pair_two_eq_add := commutes_with_span (fun A hA => p.2 A hA ((term_one_x A).1 (nat_index_eq hA) _ rfl)) hY.1
  have pair_three_eq_mul : cast_to_complex τ₁ * Y + Y * cast_to_complex τ₁ = 0 := hY.2
  have aeval_ring_hom_transcendence_composite_result := ((h1 g).1 τ₁ hw.1).1
  have : Y + Y = 0 := by
    linear_combination (norm := noncomm_ring) aeval_ring_hom_transcendence_composite_result * (Y + Y) - cast_to_complex τ₁ * (pair_two_eq_add + pair_three_eq_mul)
  rw [← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at this
  exact this ▸ zero_mem _

end matrix_quadratic_form_bounds.matrix_bound_from_data.T
