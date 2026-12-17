import Proofs.scalar_extension_submodule
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem mk_element_membership_iff (m1 : seminorm_axioms) {𝔫 : Lie g} {B : Submodule ℚ (is_product_function g r ℚ)} {L : Sub r} (h : principal_element_conditions 𝔫 B L) (A : matrix_over (g + r) ℚ) :
    A ∈ mk false 𝔫 B L ↔ ∃ a ∈ 𝔫, ∃ v ∈ B, ∃ S ∈ L, A = submodule_of_sub 0 a v S := by
  rw [((m1 g r).2.2.2 false 𝔫 B L h).1]
  exact ⟨fun ⟨c, hc, h⟩ => hc rfl ▸ h, fun h => ⟨0, fun _ => rfl, h⟩⟩
theorem toC_preserves_construction (a : matrix_over g ℚ) (v : is_product_function g r ℚ) (S : neighborhood_structure r ℚ) :
    theta_series_lie_algebra.toC (submodule_of_sub 0 a v S) = submodule_of_sub 0 (theta_series_lie_algebra.toC a) (v.map Rat.cast) (S.map Rat.cast) := by rw [toC_rational, Rat.cast_zero]
theorem zero_matrix_maps_to_zero {m n : Type} : (0 : Matrix m n ℚ).map (Rat.cast : ℚ → ℂ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem toC_zero_is_zero : theta_series_lie_algebra.toC (0 : matrix_over g ℚ) = 0 := zero_matrix_maps_to_zero
theorem aeval_sub_2 {G : ℕ} (T : triplet_structure G) (x y : matrix_over G ℂ) : ev T (x - y) = ev T x - ev T y := by
  simp only [ev, Matrix.mul_sub, Matrix.sub_mul]

theorem ev_vanishing_on_special_element (m1 : seminorm_axioms) (galois_division_valuation : complex_conjugation_axioms) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) {ζ : matrix_over g ℂ} (h1 : anti_commutes_with_J ζ)
    (h2 : ζ * real_cast_bound_at_level (cast_to_complex (delta_i T)) = real_cast_bound_at_level (cast_to_complex (delta_i T)) * ζ) :
    ev T (submodule_of_sub 0 ζ (-(ζ * real_cast_bound_at_level (abs_ev T))) (-((2 : ℂ)⁻¹ • make_tuple (real_cast_bound_at_level (abs_ev T)) (ζ * real_cast_bound_at_level (abs_ev T))))) = 0 := by
  obtain ⟨matrix_right_inverse, -, matrix_left_inverse, -⟩ := galois_division_valuation g r T hT
  have left_kernel_of_one_minus_eps : anti_commutes_with_J (real_cast_bound_at_level (cast_to_complex (delta_i T))) := symmetric_element_satisfies_property hT.2.1
  rw [complexify_preserves_matrix_mul] at matrix_left_inverse
  generalize real_cast_bound_at_level (abs_ev T) = u at *
  generalize real_cast_bound_at_level (cast_to_complex (delta_i T)) = j at *
  have h3 : make_tuple (ζ * u) (j * u) = 0 := by
    have h4 : make_tuple (ζ * u) (j * u) = -make_tuple (ζ * u) (j * u) := by
      conv_lhs => rw [antisym_adjoint_relation h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← antisym_adjoint_relation left_kernel_of_one_minus_eps, antisymmetric_symmetric_maps_and_von_mangoldt_structure]
    exact (smul_eq_zero.1 ((two_smul ℂ _).trans (add_eq_zero_iff_eq_neg.2 h4))).resolve_left two_ne_zero
  have h4 : submodule_of_sub 0 ζ (-(ζ * u)) (-((2 : ℂ)⁻¹ • make_tuple u (ζ * u))) * to_onnf_abbrev T =
      to_onnf_abbrev T * submodule_of_sub 0 ζ (-(ζ * u)) (-((2 : ℂ)⁻¹ • make_tuple u (ζ * u))) := by
    rw [← sub_eq_zero, matrix_left_inverse, bracket_formula m1 h1 left_kernel_of_one_minus_eps, ← mk_zero_x]
    congr 1
    · rw [h2, sub_self]
    · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
      module
    · rw [antisymmetric_symmetric_maps_and_von_mangoldt_structure u, ← equals_symmetric_maps_and_von_mangoldt_structure (-(ζ * u)), map_sub, map_smul, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
        equals_symmetric_maps_and_von_mangoldt_structure, equals_symmetric_maps_and_von_mangoldt_structure, h3]
      module
  rw [eigenvalue_iff_charpoly_root matrix_right_inverse, Matrix.sub_mul, ← h4, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_one (I • _), Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.mul_sub, Matrix.mul_assoc, shifted_operator_product_zero matrix_right_inverse, Matrix.mul_zero]

theorem hypothesis_chain_a_holds_symmetric_maps_and_von_mangoldt_structure : evaluation_agreement_hypothesis_chain := by
  intro m1 galois_division_valuation stabilizer_axioms M_of zero_preserving_integer_lift g r 𝔫 B L T H three_way_shifted_sum hN lift_uniqueness_mod_p hH hUp hM
  have hT : T ∈ extended_siegel_domain g r := hN.1
  obtain ⟨n0, -, shift_two⟩ := ((stabilizer_axioms g r T hT).2.1 𝔫 B L three_way_shifted_sum).2.1 hN
  have z0 : anti_commutes_with_J (0 : matrix_over g ℂ) := zero_is_central
  have cons_bit_subring : ∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, anti_commutes_with_J a := fun a ha => complex_span_elements_integral three_way_shifted_sum.1 ha
  have hA1 : ∀ A ∈ mk false 𝔫 B L, ∀ x ∈ H, theta_series_lie_algebra.toC A * x - x * theta_series_lie_algebra.toC A ∈ H := fun A hA x hx => by
    obtain ⟨a, v, S, h1, h2, rfl, -⟩ := hUp x hx
    exact hM A hA H 0 a v S h1 h2 hH fun y hy => hH y hy _ hx
  have hA2 : ∀ a ∈ 𝔫, ∀ a' ∈ 𝔫, ∀ v ∈ B, submodule_of_sub 0 (theta_series_lie_algebra.toC a * theta_series_lie_algebra.toC a' - theta_series_lie_algebra.toC a' * theta_series_lie_algebra.toC a)
      (theta_series_lie_algebra.toC a * v.map (Rat.cast : ℚ → ℂ)) 0 ∈ H := fun a ha a' ha' v boolean_component_weight => by
    have h1 := hM _ ((mk_element_membership_iff m1 three_way_shifted_sum _).2 ⟨a, ha, 0, B.zero_mem, 0, L.zero_mem, rfl⟩) H 0 (theta_series_lie_algebra.toC a')
      (v.map Rat.cast) 0 (toC_preserves_integrality (three_way_shifted_sum.1 a' ha')) isSymm_zero hH fun x hx => by
        have h2 := H.neg_mem (hA1 _ ((mk_element_membership_iff m1 three_way_shifted_sum _).2 ⟨a', ha', v, boolean_component_weight, 0, L.zero_mem, rfl⟩) x hx)
        rwa [neg_sub, toC_preserves_construction, zero_matrix_maps_to_zero] at h2
    rwa [toC_preserves_construction, center_construction_commutator_zero_cocycle m1 (toC_preserves_integrality (three_way_shifted_sum.1 a ha)) (toC_preserves_integrality (three_way_shifted_sum.1 a' ha')), zero_matrix_maps_to_zero, Matrix.mul_zero, sub_zero,
      bracket_left_zero] at h1
  obtain ⟨H0, h_alg_indep_apply⟩ : ∃ H0 : Submodule ℂ (matrix_over g ℂ), ∀ a, a ∈ H0 ↔ submodule_of_sub 0 a (0 : is_product_function g r ℂ) 0 ∈ H :=
    ⟨H.comap (tuple_to_linear_map m1 ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _), fun _ => Iff.rfl⟩
  obtain ⟨N, mem_adjoin_inverse_eval⟩ : ∃ N : Submodule ℂ (is_product_function g r ℂ), ∀ x, x ∈ N ↔ submodule_of_sub 0 0 x 0 ∈ H ∧
      ∀ y : is_product_function g r ℂ, (∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, a * y = 0) → make_tuple x y = 0 :=
    ⟨H.comap (tuple_to_linear_map m1 ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _) ⊓
      ⨅ (y : is_product_function g r ℂ) (_ : ∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, a * y = 0), LinearMap.ker ((bilinear_form_from_column ℂ).flip y), fun x => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]; rfl⟩
  have hn : ∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, submodule_of_sub 0 a (0 : is_product_function g r ℂ) 0 ∈ H := fun a ha =>
    (h_alg_indep_apply a).1 (span_le_iff H0 (fun A hA => span_element_cast_in_submodule H0 (by
      rintro _ ⟨a, ha, a', ha', rfl⟩
      have h1 := hA2 a ha a' ha' 0 B.zero_mem
      rw [zero_matrix_maps_to_zero, Matrix.mul_zero, ← toC_mul_real_matrices, ← toC_mul_real_matrices, ← toC_sub_real_matrices] at h1
      exact (h_alg_indep_apply _).2 h1) (lift_uniqueness_mod_p A hA)) ha)
  have hact : ∀ (ζ : matrix_over g ℂ) (v : is_product_function g r ℂ) (S : neighborhood_structure r ℂ), anti_commutes_with_J ζ →
      (∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, ζ * b = b * ζ) → submodule_of_sub 0 ζ v S ∈ H → ∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, a * v ∈ N := by
    intro ζ v S h1 h2 h3 a ha
    have h4 := hH _ (hn a ha) _ h3
    rw [center_construction_commutator_zero_cocycle m1 (cons_bit_subring a ha) h1, h2 a ha, sub_self, Matrix.mul_zero, sub_zero, bracket_left_zero] at h4
    exact (mem_adjoin_inverse_eval _).2 ⟨h4, fun y hy => by rw [antisym_adjoint_relation (cons_bit_subring a ha), hy a ha, bracket_right_zero, neg_zero]⟩
  have hst : ∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, ∀ x ∈ N, a * x ∈ N := fun a ha x hx =>
    hact 0 x 0 z0 (fun _ _ => by rw [Matrix.zero_mul, Matrix.mul_zero]) ((mem_adjoin_inverse_eval x).1 hx).1 a ha
  have h_dim_bound : ∀ x ∈ N, ∀ x' ∈ N, submodule_of_sub 0 0 (0 : is_product_function g r ℂ) (make_tuple x x') ∈ H := fun x hx x' hx' => by
    have h1 := hH _ ((mem_adjoin_inverse_eval x).1 hx).1 _ ((mem_adjoin_inverse_eval x').1 hx').1
    rwa [center_construction_commutator_zero_cocycle m1 z0 z0, sub_self, Matrix.zero_mul, Matrix.zero_mul, sub_self] at h1
  have product_sum_eval : ∀ h ∈ H, ∃ (n ζ : matrix_over g ℂ) (x y : is_product_function g r ℂ) (S : neighborhood_structure r ℂ),
      h = submodule_of_sub 0 (n + ζ) (x + y) S ∧ n ∈ theta_series_lie_algebra.cons_bit 𝔫 ∧ anti_commutes_with_J ζ ∧
      ζ * real_cast_bound_at_level (cast_to_complex (delta_i T)) = real_cast_bound_at_level (cast_to_complex (delta_i T)) * ζ ∧ (∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, ζ * b = b * ζ) ∧
      (∀ z : matrix_over g ℂ, (∀ b ∈ theta_series_lie_algebra.cons_bit 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧
      (∀ y : is_product_function g r ℂ, (∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, a * y = 0) → ζ * y = 0) ∧ x ∈ N ∧ (∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, a * y = 0) ∧
      submodule_of_sub 0 ζ y S ∈ H ∧ ∀ x ∈ N, ζ * x ∈ N := by
    intro h hh
    obtain ⟨a, v, S, h1, -, rfl, h2, h3⟩ := hUp h hh
    obtain ⟨ζ, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality⟩ := zero_preserving_integer_lift g 𝔫 _ a n0 h1 h2 h3
    have ackermann_7_realization : ∀ y : is_product_function g r ℂ, (∀ a ∈ theta_series_lie_algebra.cons_bit 𝔫, a * y = 0) → ζ * y = 0 := fun y hy => by
      ext i j
      exact congrFun (bounded_isotropic_set_cardinality (fun k => y k j) fun b hb => funext fun i => congrFun (congrFun (hy b hb) i) j) i
    have h4 := H.sub_mem hh (hn _ matrix_right_inverse)
    rw [tuple_sub m1, sub_self, sub_sub_cancel, sub_zero, sub_zero] at h4
    obtain ⟨y, one_le_y_x, y2⟩ := M_of g r 𝔫 _ N v n0 fun b hb => ⟨hact ζ v S matrix_left_inverse pair_four_eq_neg_2 h4 b hb, hst b hb⟩
    have h5 := H.sub_mem h4 ((mem_adjoin_inverse_eval _).1 one_le_y_x).1
    rw [tuple_sub m1, sub_self, sub_sub_cancel, sub_zero, sub_zero] at h5
    refine ⟨a - ζ, ζ, v - y, y, S, by rw [sub_add_cancel, sub_add_cancel], matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, ackermann_7_realization, one_le_y_x, y2, h5,
      fun x hx => ?_⟩
    have reduction_coordinate_height_dichotomy := hH _ h5 _ ((mem_adjoin_inverse_eval x).1 hx).1
    rw [center_construction_commutator_zero_cocycle m1 matrix_left_inverse z0, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.zero_mul, sub_zero, antisymmetric_symmetric_maps_and_von_mangoldt_structure,
      ((mem_adjoin_inverse_eval x).1 hx).2 y y2, neg_zero] at reduction_coordinate_height_dichotomy
    exact (mem_adjoin_inverse_eval _).2 ⟨reduction_coordinate_height_dichotomy, fun y hy => by rw [antisym_adjoint_relation matrix_left_inverse, ackermann_7_realization y hy, bracket_right_zero, neg_zero]⟩
  have hw : ∀ (a : matrix_over g ℂ) (v : is_product_function g r ℂ) S, anti_commutes_with_J a →
      submodule_of_sub 0 a v S * submodule_of_sub 1 0 0 0 - submodule_of_sub 1 0 0 0 * submodule_of_sub 0 a v S = submodule_of_sub 0 0 v ((2 : ℂ) • S) := fun a v S ha => by
    rw [bracket_formula m1 ha z0]; simp [bracket_right_zero]
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (matrix_over (g + r) ℂ), ∀ z, z ∈ U ↔
      ∃ h ∈ H, h * submodule_of_sub 1 0 (0 : is_product_function g r ℂ) 0 - submodule_of_sub 1 0 0 0 * h = z :=
    ⟨H.map (LinearMap.mulRight ℂ (submodule_of_sub 1 0 0 0) - LinearMap.mulLeft ℂ (submodule_of_sub 1 0 0 0)), fun _ => Iff.rfl⟩
  intro A hA
  obtain ⟨h, hh, e⟩ := (hU _).1 (hM A hA U 1 0 0 0 z0 isSymm_zero (fun k hk z hz => by
    obtain ⟨h, hh, rfl⟩ := (hU z).1 hz
    obtain ⟨n, ζ, x, y, S, rfl, a1, a2, -, a_le_t_minus_invR_times_J_with_Q, -, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, a_9_le_g_r, -⟩ := product_sum_eval h hh
    obtain ⟨n', ζ', x', y', S', rfl, bound_iterated, k_leq_R_bound, -, -, le_two_pow_T, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold, implies_nine_le, nine_le_witness⟩ := product_sum_eval k hk
    have s1 : anti_commutes_with_J (n' + ζ') := (antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℂ).add_mem (cons_bit_subring _ bound_iterated) k_leq_R_bound
    rw [hw _ _ _ ((antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℂ).add_mem (cons_bit_subring _ a1) a2), center_construction_commutator_zero_cocycle m1 s1 z0]
    have h1 := hH _ implies_nine_le _ a_9_le_g_r
    rw [center_construction_commutator_zero_cocycle m1 k_leq_R_bound a2, le_two_pow_T ζ a_le_t_minus_invR_times_J_with_Q, sub_self, poly_struct_invariance y iterated_ackermann_bound_galois_descent_iterated_bounds, iterate_ack_four_le_ack_six y' h_bound_le_threshold, sub_self] at h1
    refine (hU _).2 ⟨_, H.add_mem ((mem_adjoin_inverse_eval _).1 (N.add_mem (hst _ bound_iterated x a7) (nine_le_witness x a7))).1
      (H.smul_mem (2 : ℂ)⁻¹ (H.add_mem (h_dim_bound x' p_adic_quotient_comp x a7) h1)), ?_⟩
    rw [tuple_add m1, tuple_smul m1, tuple_add m1]
    simp only [add_zero, mul_zero, smul_zero, zero_add]
    rw [hw _ _ _ z0, smul_inv_smul₀ two_ne_zero]
    congr 1
    · simp
    · simp [Matrix.mul_add, Matrix.add_mul, poly_struct_invariance y iterated_ackermann_bound_galois_descent_iterated_bounds, iterated_ackermann_bound_galois_descent_iterated_bounds n' bound_iterated]
    · rw [← equals_symmetric_maps_and_von_mangoldt_structure (x' + y'), map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, equals_symmetric_maps_and_von_mangoldt_structure, equals_symmetric_maps_and_von_mangoldt_structure,
        equals_symmetric_maps_and_von_mangoldt_structure, equals_symmetric_maps_and_von_mangoldt_structure, antisymmetric_symmetric_maps_and_von_mangoldt_structure y' x, ((mem_adjoin_inverse_eval x).1 a7).2 y' h_bound_le_threshold, ((mem_adjoin_inverse_eval x').1 p_adic_quotient_comp).2 y iterated_ackermann_bound_galois_descent_iterated_bounds, neg_zero, add_zero,
        zero_add]) fun x hx => (hU _).2 ⟨x, hx, rfl⟩)
  obtain ⟨a, ha, v, boolean_component_weight, S, hS, rfl⟩ := (mk_element_membership_iff m1 three_way_shifted_sum A).1 hA
  obtain ⟨n, ζ, x, y, S', rfl, a1, a2, a3, -, -, iterate_ack_four_le_ack_six, a7, -, a_9_le_g_r, h_ackermann_bound_2⟩ := product_sum_eval h hh
  rw [toC_preserves_construction, hw _ _ _ (toC_preserves_integrality (three_way_shifted_sum.1 a ha)), hw _ _ _ ((antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℂ).add_mem (cons_bit_subring _ a1) a2)] at e
  obtain ⟨-, e1, e2⟩ := tuple_eq_iff m1 e
  have g_inverse_lipschitz := smul_right_injective _ (two_ne_zero (α := ℂ)) e2
  have hB : ∀ a ∈ 𝔫, ∀ a' ∈ 𝔫, theta_series_lie_algebra.toC a * (theta_series_lie_algebra.toC a' * real_cast_bound_at_level (abs_ev T)) ∈ N := fun a ha a' ha' => by
    have h1 := real_matrix_lifts_to_complex (shift_two a' ha')
    rw [complexify_preserves_matrix_mul, toR, map_rat_cast_idempotent] at h1
    refine span_le_of_cast_in_submodule (N.comap (mulLeftLinearMap (Fin r) ℂ (theta_series_lie_algebra.toC a))) (fun w hw => (mem_adjoin_inverse_eval _).2 ⟨?_, fun y hy => ?_⟩) h1
    · have h2 := hA2 a ha 0 𝔫.zero_mem w hw
      rwa [toC_zero_is_zero, Matrix.mul_zero, Matrix.zero_mul, sub_self] at h2
    · rw [mulLeftLinearMap_apply, antisym_adjoint_relation (toC_preserves_integrality (three_way_shifted_sum.1 a ha)), hy _ (toC_mem_complex_span ha), bracket_right_zero, neg_zero]
  obtain ⟨y₀, one_le_y_x, y2⟩ := M_of g r 𝔫 _ N (real_cast_bound_at_level (abs_ev T)) n0 fun b hb => ⟨span_le_iff
    (N.comap (mulRightLinearMap (fin_g_coproduct g) ℂ (real_cast_bound_at_level (abs_ev T)))) (fun A hA => span_element_cast_in_submodule _ (by
      rintro _ ⟨a, ha, a', ha', rfl⟩
      change theta_series_lie_algebra.toC (a * a' - a' * a) * real_cast_bound_at_level (abs_ev T) ∈ N
      rw [toC_sub_real_matrices, toC_mul_real_matrices, toC_mul_real_matrices, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      exact N.sub_mem (hB a ha a' ha') (hB a' ha' a ha)) (lift_uniqueness_mod_p A hA)) hb, hst b hb⟩
  have h1 := h_ackermann_bound_2 _ one_le_y_x
  rw [Matrix.mul_sub, iterate_ack_four_le_ack_six y₀ y2, sub_zero] at h1
  have h2 := h_dim_bound _ one_le_y_x _ h1
  rw [← equals_symmetric_maps_and_von_mangoldt_structure, map_sub, LinearMap.sub_apply, equals_symmetric_maps_and_von_mangoldt_structure, equals_symmetric_maps_and_von_mangoldt_structure, antisymmetric_symmetric_maps_and_von_mangoldt_structure y₀, ((mem_adjoin_inverse_eval _).1 h1).2 y₀ y2, neg_zero,
    sub_zero] at h2
  refine ⟨_, H.sub_mem (H.add_mem (H.add_mem (hn _ (toC_mem_complex_span ha)) ((mem_adjoin_inverse_eval x).1 a7).1) a_9_le_g_r)
    (H.add_mem ((mem_adjoin_inverse_eval _).1 h1).1 (H.smul_mem (2 : ℂ)⁻¹ h2)), ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← aeval_sub_2, ← ev_vanishing_on_special_element m1 galois_division_valuation hT a2 a3, toC_preserves_construction, tuple_smul m1, tuple_add m1, tuple_add m1, tuple_add m1,
    tuple_sub m1, tuple_sub m1, ← e1, ← g_inverse_lipschitz]
  congr 2 <;> simp

end theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
