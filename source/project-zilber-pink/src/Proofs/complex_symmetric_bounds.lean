import Mathlib
import Proofs.lifted_set_symplectic
import Proofs.symmetric_matrix_foundation_2
import Proofs.reindex_finset_card_bound
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem distance_translation_invariance_good_uniformization_hypotheses {g r : ℕ} {R : Type} [Field R] (x y : is_product_function g r R) : make_tuple x (y - x) = make_tuple x y := by
  simp only [make_tuple, transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem real_matrix_lifts_to_complex {m n : Type} {L : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℝ} (h : x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L) : real_cast_bound_at_level x ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact Submodule.subset_span ⟨a, ha, by ext i j; simp [real_cast_bound_at_level]⟩
  | zero => exact (show real_cast_bound_at_level (0 : Matrix m n ℝ) = 0 by ext i j; simp [real_cast_bound_at_level]) ▸ Submodule.zero_mem _
  | add y z _ _ hy hz => exact (show real_cast_bound_at_level y + real_cast_bound_at_level z = real_cast_bound_at_level (y + z) by ext i j; simp [real_cast_bound_at_level]) ▸ Submodule.add_mem _ hy hz
  | smul t y _ hy => exact (show (t : ℂ) • real_cast_bound_at_level y = real_cast_bound_at_level (t • y) by ext i j; simp [real_cast_bound_at_level]) ▸ Submodule.smul_mem _ _ hy

theorem character_value_inverse_product {G : ℕ} (γ : multiplicative_submultiplicative G) : omega_is_good γ.1 * omega_is_good γ⁻¹.1 = 1 := by
  have : (γ.1 * γ⁻¹.1).map (Int.castRingHom ℚ) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul] at this
  exact this
theorem norm_inv_unit {G : ℕ} (γ : multiplicative_submultiplicative G) : (omega_is_good γ.1)⁻¹ = omega_is_good γ⁻¹.1 := Matrix.inv_eq_right_inv (character_value_inverse_product γ)

theorem conjugate_preserves_rationality {g r : ℕ} {β β' Y : matrix_over (g + r) ℚ} (h : stabilizes_low_vectors β) (h' : stabilizes_low_vectors β') (hb : β * β' = 1) (hY : is_block_upper_triangular Y) :
    is_block_upper_triangular (β * Y * β') := by
  obtain ⟨h1, c, h2⟩ := hY
  refine ⟨?_, c, fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec, h'.2, h2, mulVec_smul, h.2]⟩
  have left_kernel_of_one_minus_eps := SymplecticGroup.mem_iff'.1 h.1
  have e1 : βᵀ * J (Fin (g + r)) ℚ = J (Fin (g + r)) ℚ * β' := by
    conv_rhs => rw [← left_kernel_of_one_minus_eps, Matrix.mul_assoc, hb, Matrix.mul_one]
  have e2 : J (Fin (g + r)) ℚ * β = β'ᵀ * J (Fin (g + r)) ℚ := by
    conv_rhs => rw [← left_kernel_of_one_minus_eps, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hb, transpose_one, Matrix.one_mul]
  unfold anti_commutes_with_J at h1 ⊢
  calc _ = β'ᵀ * Yᵀ * (βᵀ * J _ ℚ) + J _ ℚ * β * Y * β' := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = β'ᵀ * (Yᵀ * J _ ℚ + J _ ℚ * Y) * β' := by
        rw [e1, e2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]

section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (full_point (g + r) d e)}
  {Γ : Subgroup (multiplicative_submultiplicative (g + r))}
def auxiliary_element_data (X : extended_data_structure h S Γ g r) (x : upper_triangle_function (g + r)) : triplet_structure (g + r) := scaled_y0 (sym (X.pr x)) (X.v x) (real_cast_bound_at_level (X.s₁ x) + I • real_cast_bound_at_level (X.s₂ x))
def embedding_data_multivariate_system_framework (X : extended_data_structure h S Γ g r) (v : is_product_function g r ℚ) (s : neighborhood_structure r ℚ) : Prop := s.IsSymm ∧
  (∀ p ∈ S, sym p.2.1 = mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v s) (auxiliary_element_data X p.2.1)) ∧
    ∀ γ : Γ, omega_is_good γ.1.1 * six_zero_instance 1 v s = six_zero_instance 1 v s * six_zero_instance (coord_is_special ℚ (X.π γ)) (X.b γ) (X.c γ)
theorem complex_symmetric_is_symmetric (X : extended_data_structure h S Γ g r) {p : full_point (g + r) d e} (hp : p ∈ S) :
    (real_cast_bound_at_level (X.s₁ p.2.1) + I • real_cast_bound_at_level (X.s₂ p.2.1)).IsSymm :=
  ((X.ran p hp).2.2.2.1.map _).add (((X.ran p hp).2.2.2.2.map _).smul I)
theorem block_matrix_property (statement_bounded_integer_lifts_and_rational_submodules : symplectic_embedding_axioms) (v : is_product_function g r ℚ) {s : neighborhood_structure r ℚ} (hs : s.IsSymm) : stabilizes_low_vectors (six_zero_instance 1 v s) :=
  (((statement_bounded_integer_lifts_and_rational_submodules g r).1 ℚ).1 _).2 ⟨1, one_mem _, v, s, hs, rfl⟩

theorem transfer_valid_data (choice_q_H_pi_bound : symplectic_action_axiom) (seminorm_axioms_3 : seminorm_axioms) (statement_bounded_integer_lifts_and_rational_submodules : symplectic_embedding_axioms) (h_orbit_axioms : orbit_decomposition_axioms) (main_existence_result_stack_matrix_and_group_action : complex_conjugation_axioms) {X Y : extended_data_structure h S Γ g r} {v v₀ : is_product_function g r ℚ}
    {s : neighborhood_structure r ℚ} (hT : structure_morphism_data X Y v₀) (hF : embedding_data_multivariate_system_framework X v s) : ∃ v' s', embedding_data_multivariate_system_framework Y v' s' := by
  have hmul := ((statement_bounded_integer_lifts_and_rational_submodules g r).1 ℚ).2.2
  have e0 := (hmul 1 (one_mem _) v s).2.1 1 v₀ 0
  rw [Matrix.mul_one] at e0
  have hpr : Y.pr = X.pr := congrArg equivariant_projection.pr hT.1
  have hπ : Y.π = X.π := congrArg equivariant_projection.π hT.1
  refine ⟨v + (1 : matrix_over g ℚ) * v₀, s + 0 + (2 : ℚ)⁻¹ • make_tuple v ((1 : matrix_over g ℚ) * v₀),
    (hF.1.add isSymm_zero).add (((seminorm_axioms_3 g r).1 ℚ 0 0 0 0 0 v ((1 : matrix_over g ℚ) * v₀) 0 0).2.2.2.1.smul _),
    fun p hp => ?_, fun γ => ?_⟩
  · obtain ⟨hm, -, -, -, hact⟩ := (h_orbit_axioms g r).2.1 _ (Y.analytic p hp).2 (Y.v p.2.1) _ (complex_symmetric_is_symmetric Y hp)
    rw [← e0, auxiliary_element_data, ((main_existence_result_stack_matrix_and_group_action g r _ hm).2.2.2 _ (block_matrix_property statement_bounded_integer_lifts_and_rational_submodules v₀ isSymm_zero)).2.2 _ (block_matrix_property statement_bounded_integer_lifts_and_rational_submodules v hF.1),
      hact 1 (one_mem _) v₀ 0 isSymm_zero, hF.2.1 p hp, auxiliary_element_data, ((choice_q_H_pi_bound g).2.2.1 _).1, hpr,
      show toR (1 : matrix_over g ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul,
      (hT.2.1 _).1, (hT.2.1 _).2.1, (hT.2.1 _).2.2, sub_add_cancel, distance_translation_invariance_good_uniformization_hypotheses]
    congr 2
    ext i j
    simp [real_cast_bound_at_level, map_to_real_x]
    ring
  · rw [← e0, ← Matrix.mul_assoc, hF.2.2, Matrix.mul_assoc, Matrix.mul_assoc,
      (hmul (coord_is_special ℚ (X.π γ)) ((choice_q_H_pi_bound g).2.1 (X.π γ)).1 _ _).2.1, (hmul 1 (one_mem _) _ _).2.1 (coord_is_special ℚ (Y.π γ)), hπ, (hT.2.2 γ).1,
      (hT.2.2 γ).2]
    simp only [Matrix.one_mul, Matrix.mul_one, distance_translation_invariance_good_uniformization_hypotheses]
    congr 2 <;> abel
end

theorem main_result_chain_two : main_theorem_chain_two_good_uniformization_hypotheses := by
  intro choice_q_H_pi_bound action_preserves_subspace_and_rank seminorm_axioms_3 statement_bounded_integer_lifts_and_rational_submodules h_orbit_axioms main_existence_result_stack_matrix_and_group_action h_submodule_prop main_result_stabilizer_classification prove_group_action_analyticity mon exists_intermediate_set R_valuation_height_diophantine_approximation lift_uniqueness_mod_p product_over_galois_family w_of_EE_identity w_of_WEx_identity span g r d e _ _ h S Γ hM
  obtain ⟨X, hX1, hX2⟩ := product_over_galois_family g r d e h S Γ hM
  obtain ⟨v₀, Y, B, y, hT, hW⟩ := w_of_EE_identity _ g r d e h S Γ hM.block_to_move_alt hM.conn X
  obtain ⟨𝔫, quadratic_form_real_part_nonnegativity⟩ := mon _ d e h S Γ hM.block_to_move_alt hM.conn g Y.toequivariant_projection
  obtain ⟨v₁, Z, L, hT', one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := w_of_WEx_identity _ g r d e h S Γ hM.block_to_move_alt hM.conn Y B y hW 𝔫 quadratic_form_real_part_nonnegativity
  have h_mem_pair_2 : ∀ p ∈ S, sym (X.pr p.2.1) = delta_i (sym p.2.1) := fun p hp => by
    rw [(hX1 _).1]; exact sym_is_symm_inv (hM.mem p hp).2.1
  have hF0 : embedding_data_multivariate_system_framework X 0 0 := by
    refine ⟨isSymm_zero, fun p hp => ?_, fun γ => ?_⟩
    · rw [((statement_bounded_integer_lifts_and_rational_submodules g r).1 ℚ).2.1, ((choice_q_H_pi_bound _).2.2.1 _).1, auxiliary_element_data, h_mem_pair_2 p hp, (hX1 _).2.1, (hX1 _).2.2.1, (hX1 _).2.2.2]
      conv_lhs => rw [← ((h_orbit_axioms g r).1 _ (hM.mem p hp)).1]
      congr 1
      ext i j
      simp [real_cast_bound_at_level, mul_comm I]
    · rw [((statement_bounded_integer_lifts_and_rational_submodules g r).1 ℚ).2.1, Matrix.mul_one, Matrix.one_mul]
      exact (hX2 γ).2
  obtain ⟨_, _, spectrum_map_composition⟩ := transfer_valid_data choice_q_H_pi_bound seminorm_axioms_3 statement_bounded_integer_lifts_and_rational_submodules h_orbit_axioms main_existence_result_stack_matrix_and_group_action hT hF0
  obtain ⟨v, s, hs, existence_special_eigenvector, h_fiber_bound_5⟩ := transfer_valid_data choice_q_H_pi_bound seminorm_axioms_3 statement_bounded_integer_lifts_and_rational_submodules h_orbit_axioms main_existence_result_stack_matrix_and_group_action hT' spectrum_map_composition
  have hper : Z.toequivariant_projection = X.toequivariant_projection := hT'.1.trans hT.1
  have hτ : ∀ p ∈ S, delta_i (sym p.2.1) = sym (Z.pr p.2.1) := fun p hp => by
    rw [show Z.pr = X.pr from congrArg equivariant_projection.pr hper, h_mem_pair_2 p hp]
  have hα := block_matrix_property statement_bounded_integer_lifts_and_rational_submodules v hs
  set α := six_zero_instance 1 v s with h_alpha_snd_2
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα.1
  obtain ⟨𝔩, h_exists_7⟩ := (action_preserves_subspace_and_rank _ α hα.1).1 (mk false 𝔫 B L)
  obtain ⟨main_conjunction_third_group_holds, e0, e1, e2⟩ := (seminorm_axioms_3 g r).2.2.2 false 𝔫 B L one_point_weighted_sum_probabilistic_independence_bounds.three_way_shifted_sum
  have hn := one_point_weighted_sum_probabilistic_independence_bounds.mon
  have lie_slice_prop : ∀ p ∈ S, matrix_quadratic_form_bounds.compatible_tau_lie 𝔫 (sym (Z.pr p.2.1)) := fun p hp => ⟨(Z.analytic p hp).2, hn.sp, fun A hA =>
    hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩
  have h_slice_property : ∀ p ∈ S, ∀ q ∈ S, sym (Z.pr q.2.1) ∈ matrix_quadratic_form_bounds.shifted_set 𝔫 (sym (Z.pr p.2.1)) := fun p hp q hq =>
    ⟨(Z.analytic q hq).2, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  have hc : ∀ p ∈ S, auxiliary_element_data Z p.2.1 ∈ extended_siegel_domain g r ∧ delta_i (auxiliary_element_data Z p.2.1) = sym (Z.pr p.2.1) ∧ abs_ev (auxiliary_element_data Z p.2.1) = Z.v p.2.1 ∧
      at_5 (auxiliary_element_data Z p.2.1) = real_cast_bound_at_level (Z.s₁ p.2.1) + I • real_cast_bound_at_level (Z.s₂ p.2.1) := fun p hp => by
    obtain ⟨a, b, c, d, -⟩ := (h_orbit_axioms g r).2.1 _ (Z.analytic p hp).2 (Z.v p.2.1) _ (complex_symmetric_is_symmetric Z hp)
    exact ⟨a, b, c, d⟩
  have h_dom : ∀ p ∈ S, theta_series_lie_algebra.compatible_tau_lie (mk false 𝔫 B L) (auxiliary_element_data Z p.2.1) := fun p hp => by
    rw [((main_result_stabilizer_classification g r _ (hc p hp).1).2.1 𝔫 B L one_point_weighted_sum_probabilistic_independence_bounds.three_way_shifted_sum).2, (hc p hp).2.1, (hc p hp).2.2.1]
    exact ⟨lie_slice_prop p hp, one_point_weighted_sum_probabilistic_independence_bounds.top_divides_y0 p hp⟩
  have hww : central_element g r ∈ (mk false 𝔫 B L).normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro A hA
    obtain ⟨c, hc0, a, ha, x, hx, T, hT, rfl⟩ := (main_conjunction_third_group_holds A).1 hA
    rw [hc0 rfl, Ring.lie_def, central_element, ((seminorm_axioms_3 g r).1 ℚ 1 0 0 0 a 0 x 0 T).2.2.2.2 (by simp [anti_commutes_with_J]) (one_point_weighted_sum_probabilistic_independence_bounds.three_way_shifted_sum.1 a ha), main_conjunction_third_group_holds]
    refine ⟨0, fun _ => rfl, _, ?_, _, ?_, _, ?_, rfl⟩
    · simp
    · simpa using hx
    · simpa [make_tuple] using L.smul_mem 2 hT
  have hws : ∀ p ∈ S, ∀ q ∈ S, auxiliary_element_data Z q.2.1 ∈ theta_series_lie_algebra.shifted_set (mk false 𝔫 B L) (auxiliary_element_data Z p.2.1) := fun p hp q hq => by
    rw [(((main_result_stabilizer_classification g r _ (hc p hp).1).2.2.1 _ (h_dom p hp).2.1 hww).2.2.2 (h_dom p hp)).2.1, e0, e1, e2]
    obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := hc q hq
    obtain ⟨-, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := hc p hp
    obtain ⟨d1, d2, d3⟩ := one_point_weighted_sum_probabilistic_independence_bounds.tau_difference_formula q hq p hp
    refine ⟨a1, by rw [a2, k_leq_R_bound]; exact h_slice_property p hp q hq, by rw [a3, card_le_two_pow_T]; exact d1, ?_⟩
    rw [a_le_t_minus_invR_times_J_with_Q, block_matrix_assembly]
    convert Submodule.add_mem _ (real_matrix_lifts_to_complex d2) (Submodule.smul_mem _ I (real_matrix_lifts_to_complex d3)) using 1
    ext i j
    simp [real_cast_bound_at_level]
    ring
  obtain ⟨h_trace_hyp, normalized_cross_term⟩ := lift_uniqueness_mod_p _ d e h S Γ hM.block_to_move_alt hM.conn g Z.toequivariant_projection 𝔫 hn
  refine ⟨𝔩, 𝔫, ?_, fun A hA => ?_, ⟨v, s, B, L, hs, one_point_weighted_sum_probabilistic_independence_bounds.three_way_shifted_sum, h_exists_7⟩, h_trace_hyp, fun γ hγ => ⟨hM.h_fixes_low_vectors γ hγ, ?_, fun A => ?_⟩,
    fun 𝔪 hm => hn.least 𝔪 ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨matrix_right_inverse, -, unit_shift_lemma, -⟩ := ((h_submodule_prop g r α hα).2.2.2 _ _ h_exists_7).2.2 _ (hc p hp).1
    rw [← existence_special_eigenvector p hp] at matrix_right_inverse unit_shift_lemma
    refine ⟨matrix_right_inverse (h_dom p hp), ?_, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact unit_shift_lemma ▸ ⟨_, hws p hp q hq, (existence_special_eigenvector q hq).symm⟩
    · rw [hτ p hp]
      exact ⟨lie_slice_prop p hp, fun 𝔪 hm => exists_intermediate_set _ d e h S Γ hM.block_to_move_alt hM.conn g Z.toequivariant_projection 𝔫 hn p hp 𝔪
        (by rw [basis_composition_equals_pp_of_projection] at hm; exact hm)⟩
    · rintro _ ⟨q, hq, rfl⟩
      rw [hτ p hp, hτ q hq]
      exact h_slice_property p hp q hq
  · have h1 : α * α⁻¹ = 1 := mul_nonsing_inv _ hu
    have h2 : α⁻¹ * α = 1 := nonsing_inv_mul _ hu
    have hk : ∀ Y : matrix_over (g + r) ℚ, α * (α⁻¹ * Y * α) * α⁻¹ = Y := fun Y => by
      simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    obtain ⟨c, hc0, a, ha, x, hx, T, hT, h_poly_coeff_nonneg⟩ := (main_conjunction_third_group_holds _).1 ((h_exists_7 (α⁻¹ * A * α)).2 (by rwa [hk]))
    rw [hc0 rfl] at h_poly_coeff_nonneg
    obtain ⟨s', t, hst⟩ := span g r Γ Z.π Z.b Z.c B L one_point_weighted_sum_probabilistic_independence_bounds.direct_sum_submodule_correspondence_instance a (one_point_weighted_sum_probabilistic_independence_bounds.three_way_shifted_sum.1 a ha)
      ((R_valuation_height_diophantine_approximation _ d e h S Γ hM.block_to_move_alt hM.conn g Z.toequivariant_projection).2 𝔫 hn a ha) x hx T hT
    refine ⟨s'.card, fun j => t (s'.equivFin.symm j), fun j => (s'.equivFin.symm j).1.1,
      fun j => (s'.equivFin.symm j).1.2, fun Y hY => ?_⟩
    have h3 := congrArg (fun W => α * W * α⁻¹) (hst _ (conjugate_preserves_rationality (h_submodule_prop g r α hα).1 hα h2 hY))
    have h4 : ∀ γ : Γ, six_zero_instance (coord_is_special ℚ (Z.π γ)) (Z.b γ) (Z.c γ) = α⁻¹ * omega_is_good γ.1.1 * α := fun γ => by
      rw [Matrix.mul_assoc, h_fiber_bound_5, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    have h5 : ∀ P Q : matrix_over (g + r) ℚ, α⁻¹ * P * α * (α⁻¹ * Q * α) = α⁻¹ * (P * Q) * α := fun P Q => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc α, h1, Matrix.one_mul]
    have reduction_coordinate_height_dichotomy : ∀ γ : Γ, (α⁻¹ * omega_is_good γ.1.1 * α)⁻¹ = α⁻¹ * omega_is_good γ.1⁻¹.1 * α := fun γ =>
      Matrix.inv_eq_right_inv (by rw [h5, character_value_inverse_product, Matrix.mul_one, h2])
    simp only [← h_poly_coeff_nonneg, h4, reduction_coordinate_height_dichotomy, h5, Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, hk] at h3
    rw [h3, ← Finset.sum_coe_sort, ← s'.equivFin.symm.sum_comp]
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hM.block_to_move_alt.u_range_countable _ hγ p hp, ((prove_group_action_analyticity _ _).2 _ ((hM.block_to_move_alt.mem p hp).2 _ hγ)).2.1⟩
  · have h1 : submatrix_top_left_sum_type γ.1 = (Z.π ⟨γ, hγ⟩).1 := by
      rw [show Z.π = X.π from congrArg equivariant_projection.π hper]; exact (hX2 ⟨γ, hγ⟩).1.symm
    rw [h1, norm_inv_unit]
    refine ⟨normalized_cross_term ⟨γ, hγ⟩ A, fun hA => ?_⟩
    have h2 := normalized_cross_term (⟨γ, hγ⟩ : Γ)⁻¹ _ hA
    have h3 := character_value_inverse_product (Z.π ⟨γ, hγ⟩)⁻¹
    rw [inv_inv] at h3
    rw [map_inv, conjugate_by_gamma_group_action_analytic_solution, inv_inv] at h2
    change omega_is_good _ * _ * omega_is_good _ ∈ 𝔫 at h2
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, Matrix.one_mul, Matrix.mul_assoc, h3, Matrix.mul_one] at h2
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have := hm _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
    rwa [hτ p hp, hτ q hq] at this

end theta_series_lie_algebra.good_uniformization_hypotheses
