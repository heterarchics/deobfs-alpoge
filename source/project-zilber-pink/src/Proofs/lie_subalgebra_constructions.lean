import Proofs.nilpotent_lie_subalgebra
import Proofs.matrix_trace_idempotent_bound
import Proofs.lie_algebra_conjugation
import Proofs.theta_series_local_chart
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def double_copy_subalgebra (𝔪 : Lie (g + r)) : Lie ((g + g) + (r + r)) := lie_subalgebra_of_predicate (fun Y => block_extract_lower_right false true Y = 0 ∧ block_extract_lower_right true false Y = 0 ∧
    block_extract_lower_right true true Y ∈ 𝔪) ⟨rfl, rfl, zero_mem _⟩
  (fun a b h k => by
    simp only [block_add, h.1, h.2.1, k.1, k.2.1, add_zero, true_and]; exact add_mem h.2.2 k.2.2)
  (fun c a h => by simp only [block_smul, h.1, h.2.1, smul_zero, true_and]; exact 𝔪.smul_mem c h.2.2)
  fun a b h k => by
    simp only [block_sub, block_mul, h.1, h.2.1, k.1, k.2.1, mul_zero, zero_mul, add_zero, zero_add, sub_self, true_and]
    exact ad_real_span_closure h.2.2 k.2.2
theorem projection_mem_subalgebra {𝔪 : Lie (g + r)} {Y} (h : Y ∈ theta_series_lie_algebra.cons_bit (double_copy_subalgebra 𝔪)) : block_extract_lower_right true true Y ∈ theta_series_lie_algebra.cons_bit 𝔪 :=
  lie_complex_extension_criterion.2 fun l => (lie_complex_extension_criterion.1 h l).2.2
def graph_subalgebra (r : ℕ) (𝔪 : Lie g) : Lie (g + r) := lie_subalgebra_of_predicate (fun A => (∃ c, good_data c A) ∧ submatrix_top_left_sum_type A ∈ 𝔪) ⟨⟨0, congruent_zero⟩, zero_mem _⟩
  (fun _ _ h k => ⟨add_mem (S := Lie _) (s := theta_proportionality g r) h.1 k.1, add_mem h.2 k.2⟩)
  (fun c _ h => ⟨(theta_proportionality g r).smul_mem c h.1, 𝔪.smul_mem c h.2⟩)
  fun _ _ ⟨⟨_, a⟩, h⟩ ⟨⟨_, b⟩, k⟩ => ⟨⟨_, a.commutator_x b⟩, by rw [sub_lie_subalgebra_constructions_and_rational_maps, map_mul_of_scalar a b, map_mul_of_scalar b a]; exact ad_real_span_closure h k⟩
theorem real_part_in_generated_subalgebra {𝔪 : Lie g} {Y : matrix_over (g + r) ℂ} {X : matrix_over g ℝ} (h : Y ∈ theta_series_lie_algebra.cons_bit (graph_subalgebra r 𝔪)) (e : submatrix_top_left_sum_type Y = real_cast_bound_at_level X) : X ∈ real_span_lie 𝔪 :=
  (real_matrix_lifts_to_complex (U := 𝔪.toSubmodule)).1 (e ▸ mem_extension_iff_map.2 fun l => (lie_complex_extension_criterion.1 h l).2)
theorem relation_symmetry_inverse {G : ℕ} {α : matrix_over G ℚ} (d : IsUnit α.det) {a b : Lie G} (h : matrix_quadratic_form_bounds.compatible_data α a b) : matrix_quadratic_form_bounds.compatible_data α⁻¹ b a := fun A => by
  rw [h, nonsing_inv_nonsing_inv _ d, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ d, one_mul, mul_assoc,
    mul_nonsing_inv _ d, mul_one]
theorem sub_object_satisfies_condition : automorphic_data_structure_automorphic_equivariance_bounds (symmetric_submodule r) := fun S hS => by
  induction hS using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
namespace period_domain_seminorm_axiom_bundle
variable (F : period_domain_seminorm_axiom_bundle) {T : triplet_structure (g + r)} {𝔲 : Sub r}
include F
theorem existence_of_commuting_projection (auxiliary_integral_basis_result : integral_basis_statement) (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ e : ℕ, ∀ (a : Bool → triplet_structure (g + r)) (N : ℕ), (∀ j, bounded_element_condition c (a j)) →
    spectral_gap_data (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) N → ∃ 𝔮, spectral_gap_data 𝔮 ((N + 2) ^ e) ∧ theta_series_lie_algebra.minimal_sub_object (a true) ≤ 𝔮 ∧ 𝔮 ≤ lie_subalgebra_construction ⊥ (a true) ∧
      ∀ T : Bool → triplet_structure (g + r), (∀ j, T j ∈ extended_siegel_domain g r) → theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) (base_three_property_automorphism_valuation_transfer T) → to_onnf_abbrev (T true) ∈ theta_series_lie_algebra.cons_bit (theta_series_lie_algebra.minimal_sub_object (a true)) := by
  obtain ⟨e, auxiliary_integral_basis_result⟩ := auxiliary_integral_basis_result (g + g) (r + r) c hc
  refine ⟨e, fun a N ha sz => ?_⟩
  obtain ⟨m, gb⟩ := F.prod_additive fun j => (ha j).1
  have ad := F.predicate_holds_on_subalgebra m bottom_is_subalgebra
  obtain ⟨h, _, h1, h2, -⟩ := auxiliary_integral_basis_result _ _ N (((F.card_bound_2 g r g r).1 _ _).2.1 c (ha false) (ha true)) ad sz
  have bound_iterated : to_onnf_abbrev (base_three_property_automorphism_valuation_transfer a) ∈ theta_series_lie_algebra.cons_bit (double_copy_subalgebra (theta_series_lie_algebra.minimal_sub_object (a true))) := lie_complex_extension_criterion.2 fun l => by
    rw [gb, graded_pair_map _ (map_zero l)]
    exact ⟨block_diag_extract _ _ _, block_diag_extract _ _ _, by rw [block_diag_extract, if_pos rfl]; exact lie_complex_extension_criterion.1 (F.projection_satisfies_relation (ha true).1).2.2 l⟩
  have k_leq_R_bound : combined_lie_algebra ⊥ (base_three_property_automorphism_valuation_transfer a) ≤ double_copy_subalgebra (theta_series_lie_algebra.minimal_sub_object (a true)) := sup_le (F.point_stabilizer_le_submodule m bound_iterated) (bot_le_lie_ideal _)
  let 𝔮 : Lie (g + r) := lie_subalgebra_of_predicate (fun A => ∃ Y ∈ lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a) ⊓ double_copy_subalgebra ⊤, block_extract_lower_right true true Y = A) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩; exact ⟨_, add_mem h k, rfl⟩)
    (by rintro c _ ⟨Y, h, rfl⟩; exact ⟨_, LieSubalgebra.smul_mem _ c h, rfl⟩) (by
      rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩
      exact ⟨_, ad_real_span_closure h k, by rw [block_sub, block_mul, block_mul, h.2.1, k.2.1]; simp⟩)
  have q_bracket_bound : ∀ Y ∈ lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a), block_extract_lower_right true true Y ∈ 𝔮 := fun Y hY => by
    obtain ⟨one_le_y_x, y2⟩ := membership_in_ideal_characterization.1 hY
    obtain ⟨d, y2⟩ := iff_decomposition.1 y2
    refine ⟨block_diag fun j => block_extract_lower_right j j Y, ⟨membership_in_ideal_characterization.2 ⟨fun b hb => ?_, iff_decomposition.2 ⟨d, block_diag_is_scalar_of_components y2.block_extract_lower_right⟩⟩, block_diag_extract _ _ _, block_diag_extract _ _ _,
      trivial⟩, block_diag_extract _ _ _⟩
    obtain ⟨matrix_right_inverse, matrix_left_inverse, -⟩ := k_leq_R_bound hb
    obtain ⟨unit_shift_lemma, pair_four_eq_neg_2, -⟩ := k_leq_R_bound (one_le_y_x b hb)
    refine (congrArg (· ∈ combined_lie_algebra ⊥ (base_three_property_automorphism_valuation_transfer a)) (block_matrix_ext fun s t => ?_)).mpr (one_le_y_x b hb)
    rw [block_sub, block_diag_mul_left, block_diag_mul_right]
    cases s <;> cases t
    · rw [block_sub, block_mul, block_mul, matrix_right_inverse, matrix_left_inverse]; simp
    · rw [matrix_right_inverse, unit_shift_lemma]; simp
    · rw [matrix_left_inverse, pair_four_eq_neg_2]; simp
    · rw [block_sub, block_mul, block_mul, matrix_right_inverse, matrix_left_inverse]; simp
  refine ⟨𝔮, ⟨1, identity_satisfies_galois_action_height_bounds, ?_⟩, F.point_stabilizer_le_submodule (ha true).1 (lie_complex_extension_criterion.2 fun l => ?_), ?_, fun T hT k => ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have one_le_y_x : Y ∈ Submodule.span ℚ (Set.range fun k => omega_is_good (h k)) := mem_extension_implies_mem (K := ℂ) (Submodule.span_le.2
      (by rintro _ ⟨k, rfl⟩; exact map_mem_extension (Submodule.subset_span ⟨k, rfl⟩)) (h2.le (complexification_of_lie_element hY.1)))
    refine (Submodule.mem_comap (f := block_extract_linear_map true true)).1 (Submodule.span_le.2 ?_ one_le_y_x)
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨q_bracket_bound _ (mem_extension_implies_mem (K := ℂ) (U := (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)).toSubmodule)
      (h2.ge (Submodule.subset_span ⟨k, rfl⟩))), block_extract_lower_right true true (h k), fun i j => by exact_mod_cast (h1 k _ _).1,
      (mul_right_one _).symm⟩
  · have := q_bracket_bound _ (lie_complex_extension_criterion.1 ad.2.2 l)
    rwa [gb, graded_pair_map _ (map_zero l), block_diag_extract, if_pos rfl] at this
  · rintro _ ⟨Y, hY, rfl⟩
    have := projection_mem_subalgebra (span_le_iff k_leq_R_bound (F.commutator_maps_between_subalgebras m bottom_is_subalgebra (complexification_of_lie_element hY.1)))
    rw [gb, block_sub, block_diag_mul_left, block_diag_mul_right] at this
    exact F.rational_element_membership_via_commutator (ha true).1 bottom_is_subalgebra (iff_decomposition.2 ((iff_decomposition.1 (membership_in_ideal_characterization.1 hY.1).2).imp fun _ h => h.block_extract_lower_right true))
      (span_le_iff (le_sup_left.trans (F.level_bound_propagation (ha true).1 bottom_is_subalgebra)) this)
  · have := projection_mem_subalgebra (F.affine_set m k bound_iterated)
    rwa [(F.prod_additive hT).2, block_diag_extract, if_pos rfl] at this
theorem operator_inequality_bound (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (h : T ∈ extended_siegel_domain g r) (u : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) : combined_lie_algebra 𝔲 T ≤ graph_subalgebra r (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) :=
  sup_le (F.point_stabilizer_le_submodule h (lie_complex_extension_criterion.2 fun l => ⟨⟨_, (F.complex_structure_on_cartan h).weight_div_mul_left l⟩, by
    change (submatrix_top_left_sum_type (to_onnf_abbrev T)).map l ∈ _
    rw [F.projection_of_cartan_image h]
    exact mem_extension_iff_map.1 ((real_matrix_lifts_to_complex (U := (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)).toSubmodule)).2 ((choice_cp_log_q_bound g).2.2.2.2 _ h.2).1.2.2) l⟩)) fun x hx =>
    ⟨iff_decomposition.1 ((F.holds_for_section h u).2.1 x ((le_sup_right : pair_well_formed g 𝔲 ≤ combined_lie_algebra 𝔲 T) hx)), by
      obtain ⟨S, -, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 x).1 hx
      rw [F.of_eq_b]; exact zero_mem _⟩
theorem image_under_map_in_normalizer (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (h : T ∈ extended_siegel_domain g r) (u : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {A} (hA : A ∈ lie_subalgebra_construction 𝔲 T) : submatrix_top_left_sum_type A ∈ (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)).normalizer := by
  obtain ⟨c, hc⟩ := iff_decomposition.1 (membership_in_ideal_characterization.1 hA).2
  refine p_adic_norm_formula choice_cp_log_q_bound h.2 (real_part_in_generated_subalgebra (span_le_iff (F.operator_inequality_bound choice_cp_log_q_bound h u) (F.commutator_maps_between_subalgebras h u (complexification_of_lie_element hA))) ?_)
  rw [sub_lie_subalgebra_constructions_and_rational_maps, map_mul_of_scalar hc.matrix_map_K_to_C (F.complex_structure_on_cartan h), map_mul_of_scalar (F.complex_structure_on_cartan h) hc.matrix_map_K_to_C, F.projection_of_cartan_image h, map_sub_distributive, complexify_preserves_matrix_mul, complexify_preserves_matrix_mul, map_commutes_with_complexification]; rfl
theorem additive_linearity (t : ℚ) (a a' : matrix_over g ℚ) (v v' : theta_series_lie_algebra.is_product_function g r ℚ) (S S' : neighborhood_structure r ℚ) :
    submodule_of_sub 0 a v S + t • submodule_of_sub 0 a' v' S' = submodule_of_sub 0 (a + t • a') (v + t • v') (S + t • S') := by
  simpa only [mul_zero, add_zero] using ((F.m1 g r).1 ℚ 0 0 t a a' v v' S S').1
theorem tuple_eq_iff {c c' : ℚ} {a a' : matrix_over g ℚ} {v v' : theta_series_lie_algebra.is_product_function g r ℚ} {S S' : neighborhood_structure r ℚ} (h : submodule_of_sub c a v S = submodule_of_sub c' a' v' S') :
    a = a' ∧ v = v' ∧ S = S' := (((F.m1 g r).1 ℚ c c' 0 a a' v v' S S').2.1.1 h).2
theorem ad_mul_vec_in_module (h : T ∈ extended_siegel_domain g r) : ∃ w ∈ theta_series_lie_algebra.minimal_sub_object T, good_data (-1) w ∧ submatrix_top_left_sum_type w = 0 ∧ ∃ v, ∀ (b : theta_series_lie_algebra.is_product_function g r ℚ) S,
    submodule_of_sub 0 0 b S * w - w * submodule_of_sub 0 0 b S = submodule_of_sub 0 0 b (make_tuple b v + (2 : ℚ) • S) := by
  obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := F.exponential_integral_bound h
  obtain ⟨v, S', -, -, e⟩ := F.decomposition_of_scalar_element w_of_EE_identity
  refine ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity, v, fun b S => ?_⟩
  rw [e, w_of_WEx_identity, F.bracket_formula _ _ _ _ _ _ zero_is_central zero_is_central]
  simp
theorem membership_transfer_to_second_set (h : T ∈ extended_siegel_domain g r) {b : theta_series_lie_algebra.is_product_function g r ℚ} {S} (k : submodule_of_sub 0 0 b S ∈ lie_subalgebra_construction 𝔲 T) : ∃ S', submodule_of_sub 0 0 b S' ∈ combined_lie_algebra 𝔲 T := by
  obtain ⟨w, w_is_grade_zero, -, -, v, e⟩ := F.ad_mul_vec_in_module h
  exact ⟨_, e b S ▸ (membership_in_ideal_characterization.1 k).1 w ((le_sup_left : theta_series_lie_algebra.minimal_sub_object T ≤ combined_lie_algebra 𝔲 T) w_is_grade_zero)⟩
theorem zero_parameter_membership (h : T ∈ extended_siegel_domain g r) {b : theta_series_lie_algebra.is_product_function g r ℚ} {S} (k : submodule_of_sub 0 0 b S ∈ combined_lie_algebra (symmetric_submodule r) T) :
    submodule_of_sub 0 0 b 0 ∈ combined_lie_algebra (symmetric_submodule r) T := by
  obtain ⟨c, hc⟩ := iff_decomposition.1 ((F.holds_for_section h sub_object_satisfies_condition).2.1 _ k)
  obtain ⟨v, S', -, s, e⟩ := F.decomposition_of_scalar_element hc
  have := add_mem k (LieSubalgebra.smul_mem _ (-1) ((le_sup_right : pair_well_formed g _ ≤ combined_lie_algebra (symmetric_submodule r) T)
    (((F.m1 g r).2.2.1 _ _).2 ⟨S, Submodule.subset_span ((F.tuple_eq_iff e).2.2 ▸ s), rfl⟩)))
  rw [F.additive_linearity] at this
  simpa using this
theorem g_at_base (b : theta_series_lie_algebra.is_product_function g r ℚ) {c : neighborhood_structure r ℚ} (hc : c.IsSymm) : stabilizes_low_vectors (six_zero_instance 1 b c) ∧ IsUnit (six_zero_instance 1 b c).det ∧
    (∀ a v S, anti_commutes_with_J a → six_zero_instance 1 b c * submodule_of_sub 0 a v S * (six_zero_instance 1 b c)⁻¹ =
      submodule_of_sub 0 a (v - a * b) (S + make_tuple b v - (2 : ℚ)⁻¹ • make_tuple b (a * b))) ∧
    ∀ T ∈ extended_siegel_domain g r, mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b c)⁻¹ T ∈ extended_siegel_domain g r ∧ mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b c) (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b c)⁻¹ T) = T ∧
      delta_i (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b c)⁻¹ T) = delta_i T ∧ abs_ev (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b c)⁻¹ T) = abs_ev T - map_to_real_x b := by
  obtain ⟨a1, -, a3⟩ := (F.double_poly_map g r).1 ℚ
  have p : stabilizes_low_vectors (six_zero_instance 1 b c) := (a1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have d := SymplecticGroup.symplectic_det p.1
  refine ⟨p, d, fun a v S h => ?_, fun T h => ?_⟩
  · rw [(a3 1 (one_mem _) b c).2.2 0 a v S h, mul_assoc, mul_nonsing_inv _ d]; simp
  · obtain ⟨m, -, k⟩ := (F.galois_division_valuation g r T h).2.2.2 _ (F.galois_analytic_div g r _ p).1
    have e := k _ p
    rw [mul_nonsing_inv _ d, ((F.choice_q_H_pi_bound _).2.2.1 T).1] at e
    refine ⟨m, e.symm, ?_⟩
    generalize mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b c)⁻¹ T = T' at m e
    obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := (F.ad_J_is_idempotent_cubed g r).1 T' m
    have e2 := ((F.ad_J_is_idempotent_cubed g r).2.1 _ m.2 (abs_ev T') _ k_leq_R_bound).2.2.2.2 1 (one_mem _) b c hc
    rw [show toR (1 : matrix_over g ℚ) = 1 from map_one_matrix_lie_subalgebra_constructions_and_rational_maps, Matrix.one_mul, ((F.choice_q_H_pi_bound _).2.2.1 _).1] at e2
    have g_inverse_lipschitz := (F.ad_J_is_idempotent_cubed g r).2.1 _ m.2 (abs_ev T' + map_to_real_x b) (at_5 T' + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (abs_ev T')))
      (k_leq_R_bound.add (((hc.map _).add (((F.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _)).map _))
    rw [e, ← congrArg (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b c)) bound_iterated]
    exact ⟨((congrArg delta_i e2).trans g_inverse_lipschitz.2.1).symm, eq_sub_of_add_eq ((congrArg abs_ev e2).trans g_inverse_lipschitz.2.2.1).symm⟩
end period_domain_seminorm_axiom_bundle
theorem matrix_submodule_rank_preservation {m n k : Type} [Fintype n] {U : Submodule ℚ (Matrix n k ℚ)} {ε : Matrix m n ℚ} {e : Matrix m n ℤ}
    {q N K N' : ℕ} (hq : 0 < q) (he : e.map (Int.cast : ℤ → ℚ) = (q : ℚ) • ε) (b : shift_le_out K e) (h : bounded_rational_submodule U N)
    (le : Fintype.card n * (K * N) ≤ N') : bounded_rational_submodule (U.map (left_mul_end ε)) N' := by
  rintro _ ⟨A, hA, rfl⟩
  refine (Submodule.mem_comap (f := left_mul_end ε)).1 (Submodule.span_le.2 ?_ (h hA))
  rintro _ ⟨a, B, hB, rfl⟩
  refine Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hq.ne')).1 (Submodule.subset_span
    ⟨Submodule.smul_mem _ _ (Submodule.mem_map_of_mem a), e * B, matrix_bounded_iff_entrywise.1 (bound_mono_real (mul_closed_in b (matrix_bounded_iff_entrywise.2 hB)) (by exact_mod_cast le)), ?_⟩))
  rw [show (e * B).map (Int.cast : ℤ → ℚ) = _ from Matrix.map_mul (f := Int.castRingHom ℚ)]
  exact (congrArg (· * _) he).trans (Matrix.smul_mul _ _ _)

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
