import Proofs.matrix_rat_linear_map
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure period_domain_seminorm_axiom_bundle : Prop where
  (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (pair_descent : orbit_topology_axioms) (card_bound_2 : pair_product_compatibility_axioms)
section
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
omit [Algebra ℚ K] in
theorem commute_with_base_change_Q : matrix_map_K_to_C K (imag_det_def g r ℚ) = imag_det_def g r K := ideal_map_x (Rat.castHom K)
omit [Algebra ℚ K] in
theorem commute_with_base_change_pp : matrix_map_K_to_C K (pp g r ℚ) = pp g r K := ideal_pp_map (Rat.castHom K)
omit [Algebra ℚ K] in
theorem rational_property_preserved_under_complexification {G : ℕ} {A : matrix_over G ℚ} (h : anti_commutes_with_J A) : anti_commutes_with_J (matrix_map_K_to_C K A) := by
  have := congrArg (matrix_map_K_to_C K) h
  rwa [map_add_matrix, matrix_cast_mul, matrix_cast_mul, map_all_ones_matrix, map_zero_matrix] at this
omit [CharZero K] in
theorem property_preserved_under_linear_map {G : ℕ} {Y : matrix_over G K} (h : anti_commutes_with_J Y) (l : K →ₗ[ℚ] ℚ) : anti_commutes_with_J (Y.map l) := by
  have := congrArg (fun M : matrix_over G K => M.map l) h
  simp only [← map_all_ones_matrix (K := K), linear_map_add, linear_map_mul_left, linear_map_mul_right, Matrix.map_zero _ (map_zero l)] at this
  exact this
omit [Algebra ℚ K] in
theorem good_data.matrix_map_K_to_C {c : ℚ} {A : matrix_over (g + r) ℚ} (h : good_data c A) : good_data (c : K) (matrix_map_K_to_C K A) :=
  ⟨rational_property_preserved_under_complexification h.1, by rw [← commute_with_base_change_Q, ← matrix_cast_mul, h.2, map_smul_matrix]⟩
theorem good_data.weight_div_mul_left {c : K} {Y : matrix_over (g + r) K} (h : good_data c Y) (l : K →ₗ[ℚ] ℚ) : good_data (l c) (Y.map l) :=
  ⟨property_preserved_under_linear_map h.1 l, by rw [← linear_map_mul_right, commute_with_base_change_Q, h.2, ← commute_with_base_change_Q, linear_map_smul_cast]⟩
end
def theta_proportionality (g r : ℕ) : Lie (g + r) := lie_subalgebra_of_predicate (fun A => ∃ c, good_data c A) ⟨0, congruent_zero⟩ (fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩)
  (fun c _ ⟨_, h⟩ => ⟨_, h.smul c⟩) fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.commutator_x k⟩
theorem membership_in_ideal_characterization {𝔲 : Sub r} {T : triplet_structure (g + r)} {A : matrix_over (g + r) ℚ} :
    A ∈ lie_subalgebra_construction 𝔲 T ↔ (∀ b ∈ combined_lie_algebra 𝔲 T, A * b - b * A ∈ combined_lie_algebra 𝔲 T) ∧ is_block_upper_triangular A :=
  (LieSubalgebra.mem_inf _ _ _).trans (and_congr normalizer_iff_bracket_in_subalgebra ⟨fun h => iff_decomposition.2
    (LieSubalgebra.lieSpan_le (K := theta_proportionality g r).2 (fun _ h => iff_decomposition.1 h) h), fun h => LieSubalgebra.subset_lieSpan h⟩)
theorem lie_complex_extension_criterion {G : ℕ} {𝔩 : Lie G} {Y : matrix_over G ℂ} : Y ∈ theta_series_lie_algebra.cons_bit 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 :=
  mem_extension_iff_map (U := 𝔩.toSubmodule)
theorem complexification_of_lie_element {G : ℕ} {𝔩 : Lie G} {A : matrix_over G ℚ} (h : A ∈ 𝔩) : matrix_map_K_to_C ℂ A ∈ theta_series_lie_algebra.cons_bit 𝔩 := map_mem_extension (U := 𝔩.toSubmodule) h
theorem span_le_iff {G : ℕ} {𝔩 coset_elem : Lie G} (h : 𝔩 ≤ coset_elem) : theta_series_lie_algebra.cons_bit 𝔩 ≤ theta_series_lie_algebra.cons_bit coset_elem := Submodule.span_mono (Set.image_mono h)
theorem bilinear_on_spans {G : ℕ} {U V W : Lie G} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) :
    ∀ Y ∈ theta_series_lie_algebra.cons_bit U, ∀ Z ∈ theta_series_lie_algebra.cons_bit V, Y * Z - Z * Y ∈ theta_series_lie_algebra.cons_bit W :=
  commutator_preserves_extension (U := U.toSubmodule) (V := V.toSubmodule) (W := W.toSubmodule) h
theorem complex_lie_element_has_scalar_property {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, is_block_upper_triangular A) {Y : matrix_over (g + r) ℂ} (hY : Y ∈ theta_series_lie_algebra.cons_bit 𝔩) : ∃ c, good_data c Y := by
  induction hY using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; obtain ⟨c, hc⟩ := iff_decomposition.1 (h A hA); exact ⟨_, hc.matrix_map_K_to_C⟩
  | zero => exact ⟨0, congruent_zero⟩
  | add x y _ _ hx hy => exact ⟨_, hx.choose_spec.add hy.choose_spec⟩
  | smul a x _ hx => exact ⟨_, hx.choose_spec.smul a⟩
theorem property_preserved_under_group_action_lie_subalgebra_constructions_and_rational_maps {A : matrix_over (g + r) ℚ} (h : is_block_upper_triangular A) {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) : is_block_upper_triangular (conjugate_by_gamma_group_action_analytic_solution ℚ γ A) :=
  iff_decomposition.2 ((iff_decomposition.1 h).imp fun _ h => h.local_data_structure_p_adic_valuation_galois_2 k)
theorem complexify_preserves_matrix_mul {m n k : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) : real_cast_bound_at_level (A * B) = real_cast_bound_at_level A * real_cast_bound_at_level B :=
  Matrix.map_mul (f := ofRealHom)
theorem map_sub_distributive {m n : Type} (A B : Matrix m n ℝ) : real_cast_bound_at_level (A - B) = real_cast_bound_at_level A - real_cast_bound_at_level B := by ext; simp [real_cast_bound_at_level]
theorem map_commutes_with_complexification {m n : Type} (A : Matrix m n ℚ) : real_cast_bound_at_level (matrix_map_K_to_C ℝ A) = matrix_map_K_to_C ℂ A := by ext; simp [real_cast_bound_at_level]
theorem map_commutes_with_group_action_lie_subalgebra_constructions_and_rational_maps_3 {G : ℕ} (γ : multiplicative_submultiplicative G) (A : matrix_over G ℝ) : real_cast_bound_at_level (conjugate_by_gamma_group_action_analytic_solution ℝ γ A) = conjugate_by_gamma_group_action_analytic_solution ℂ γ (real_cast_bound_at_level A) := by
  rw [conjugate_by_gamma_group_action_analytic_solution, complexify_preserves_matrix_mul, complexify_preserves_matrix_mul, ← map_perm_matrix (K := ℝ) γ, ← map_perm_matrix (K := ℝ) γ⁻¹, map_commutes_with_complexification, map_commutes_with_complexification, map_perm_matrix, map_perm_matrix]; rfl

namespace period_domain_seminorm_axiom_bundle
variable (F : period_domain_seminorm_axiom_bundle) {T : triplet_structure (g + r)} {𝔲 : Sub r}
include F
theorem projection_satisfies_relation (h : T ∈ extended_siegel_domain g r) : theta_series_lie_algebra.good_sequence_properties (theta_series_lie_algebra.minimal_sub_object T) T := ((F.transfer_integral_closure g r).2.2 T h).1
theorem point_stabilizer_le_submodule (h : T ∈ extended_siegel_domain g r) {𝔥 : Lie (g + r)} (k : to_onnf_abbrev T ∈ theta_series_lie_algebra.cons_bit 𝔥) : theta_series_lie_algebra.minimal_sub_object T ≤ 𝔥 := ((F.transfer_integral_closure g r).2.2 T h).2.1 𝔥 k
theorem holds_for_section (h : T ∈ extended_siegel_domain g r) (u : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) : theta_series_lie_algebra.good_sequence_properties (combined_lie_algebra 𝔲 T) T := (((F.transfer_integral_closure g r).2.2 T h).2.2.2.2.2 𝔲 u).1
theorem top_divides_y0 {𝔥 : Lie (g + r)} (h : theta_series_lie_algebra.good_sequence_properties 𝔥 T) : theta_series_lie_algebra.compatible_tau_lie 𝔥 T := (((F.transfer_integral_closure g r).2.2 T h.1).2.2.1 𝔥 h).1
theorem predicate_iff (h : T ∈ extended_siegel_domain g r) {𝔩 : Lie (g + r)} (k : ∀ A ∈ 𝔩, is_block_upper_triangular A) : theta_series_lie_algebra.compatible_tau_lie 𝔩 T ↔ theta_series_lie_algebra.minimal_sub_object T ≤ 𝔩.normalizer :=
  ((F.transfer_integral_closure g r).2.2 T h).2.2.2.1 𝔩 k
theorem complex_structure_on_cartan (h : T ∈ extended_siegel_domain g r) : good_data (-I) (to_onnf_abbrev T) :=
  ⟨(complex_lie_element_has_scalar_property (F.projection_satisfies_relation h).2.1 (F.projection_satisfies_relation h).2.2).choose_spec.1, eigenvector_iff_diag_eigenvalue.1 (((F.galois_division_valuation g r T h).2.1 _).2 rfl).2.2⟩
theorem shifted_operator_product_zero (h : T ∈ extended_siegel_domain g r) : to_onnf_abbrev T * to_onnf_abbrev T = -1 := by
  have d := (F.galois_division_valuation g r T h).1.isUnit
  have e : (fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
    rw [← fromBlocks_one, fromBlocks_neg, fromBlocks_multiply]; simp [smul_smul]
  unfold to_onnf_abbrev
  generalize (fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ) = D at e
  linear_combination (norm := noncomm_ring) lifted_char_poly_eval T * D * nonsing_inv_mul _ d * D * (lifted_char_poly_eval T)⁻¹ + lifted_char_poly_eval T * e * (lifted_char_poly_eval T)⁻¹
    - mul_nonsing_inv _ d
theorem of_eq_b {R : Type} [Field R] (c : R) (a : matrix_over g R) (v : theta_series_lie_algebra.is_product_function g r R) (S : neighborhood_structure r R) : submatrix_top_left_sum_type (submodule_of_sub c a v S) = a :=
  ((F.m1 g r).1 R c c c a a v v S S).2.2.1
theorem projection_of_cartan_image (h : T ∈ extended_siegel_domain g r) : submatrix_top_left_sum_type (to_onnf_abbrev T) = real_cast_bound_at_level (cast_to_complex (delta_i T)) := by rw [(F.galois_division_valuation g r T h).2.2.1, F.of_eq_b]
theorem of_symm_c {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) : stabilizes_low_vectors (omega_is_good γ.1) := ((F.double_poly_map g r).2.2.1 γ k).1
theorem action_via_norm {G : ℕ} (γ : matrix_over G ℤ) (τ : triplet_structure G) : multiplicative_action_instance γ τ = mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ) τ := (F.choice_q_H_pi_bound G).1 γ τ
theorem action_preserves_cartan_and_transforms_image (h : T ∈ extended_siegel_domain g r) {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) :
    multiplicative_action_instance γ.1 T ∈ extended_siegel_domain g r ∧ to_onnf_abbrev (multiplicative_action_instance γ.1 T) = conjugate_by_gamma_group_action_analytic_solution ℂ γ (to_onnf_abbrev T) := by
  obtain ⟨a, b, -⟩ := (F.galois_division_valuation g r T h).2.2.2 _ (F.of_symm_c k)
  rw [F.action_via_norm, b, show theta_series_lie_algebra.toC (omega_is_good γ.1) = coord_is_special ℂ γ from map_perm_matrix γ, norm_inv_eq_inv_norm]
  exact ⟨a, rfl⟩
theorem action_is_composition_cartan_decomposition_and_conjugation_properties (h : T ∈ extended_siegel_domain g r) {γ δ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) (k' : fixes_low_vectors δ) :
    multiplicative_action_instance (γ * δ).1 T = multiplicative_action_instance γ.1 (multiplicative_action_instance δ.1 T) := by
  rw [F.action_via_norm, F.action_via_norm, F.action_via_norm, Submonoid.coe_mul, number_theoretic_transfer.G.int_to_rat_mul]
  exact ((F.galois_division_valuation g r T h).2.2.2 _ (F.of_symm_c k')).2.2 _ (F.of_symm_c k)
theorem action_inverse_compose_id (h : T ∈ extended_siegel_domain g r) {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) : multiplicative_action_instance (γ⁻¹).1 (multiplicative_action_instance γ.1 T) = T := by
  rw [← F.action_is_composition_cartan_decomposition_and_conjugation_properties h (units_inv k) k, inv_mul_cancel, number_theoretic_transfer.G.gl_rep_one F.choice_q_H_pi_bound]
theorem tau_projection_commutes_with_action (h : T ∈ extended_siegel_domain g r) {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) {γ₀ : multiplicative_submultiplicative g} (e : γ₀.1 = submatrix_top_left_sum_type γ.1) :
    delta_i (multiplicative_action_instance γ.1 T) = multiplicative_action_instance γ₀.1 (delta_i T) := by
  obtain ⟨a, b⟩ := F.action_preserves_cartan_and_transforms_image h k
  obtain ⟨c, d⟩ := equivariance_of_embedding F.choice_q_H_pi_bound γ₀ (τ := delta_i T) h.2
  refine (F.l1 g).2.1 a.2 c (Matrix.map_injective ofReal_injective ?_)
  change real_cast_bound_at_level (cast_to_complex (delta_i _)) = real_cast_bound_at_level _
  rw [← F.projection_of_cartan_image a, b, map_compatible_with_action (F.complex_structure_on_cartan h) k e, F.projection_of_cartan_image h, d, map_commutes_with_group_action_lie_subalgebra_constructions_and_rational_maps_3]
theorem cartan_image_continuous : ContinuousOn to_onnf_abbrev (extended_siegel_domain g r) := fun T h => by
  have c1 : Continuous (extract_row_from_torus : triplet_structure (g + r) → _) := continuous_matrix fun a b => by
    rcases a with a | a
    · exact continuous_id.matrix_elem a b
    · exact continuous_const
  have c2 : Continuous (lifted_char_poly_eval : triplet_structure (g + r) → _) := continuous_matrix fun a b => by
    rcases b with b | b
    · exact c1.matrix_elem a b
    · induction b using Fin.addCases with
      | left b => simpa [lifted_char_poly_eval] using (c1.matrix_elem a (Fin.castAdd r b)).star
      | right b => simpa [lifted_char_poly_eval] using continuous_const
  have e : (fun T : triplet_structure (g + r) => (lifted_char_poly_eval T)⁻¹) = fun T => ((lifted_char_poly_eval T).det)⁻¹ • (lifted_char_poly_eval T).adjugate := by
    funext σ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have abs_le_one_cases : ContinuousAt (fun T : triplet_structure (g + r) => (lifted_char_poly_eval T)⁻¹) T :=
    e ▸ ((c2.matrix_det.continuousAt).inv₀ (F.galois_division_valuation g r T h).1).smul c2.matrix_adjugate.continuousAt
  exact ((c2.continuousAt.mul continuousAt_const).mul abs_le_one_cases).continuousWithinAt
theorem decomposition_of_scalar_element {R : Type} [Field R] {c : R} {A : matrix_over (g + r) R} (h : good_data c A) :
    ∃ (v : theta_series_lie_algebra.is_product_function g r R) (S : neighborhood_structure r R), anti_commutes_with_J (submatrix_top_left_sum_type A) ∧ S.IsSymm ∧ A = submodule_of_sub (-c) (submatrix_top_left_sum_type A) v S := by
  obtain ⟨a, v, S, h1, h2, h3⟩ := ((F.m1 g r).2.1 R A (-c)).1 ⟨h.1, by rw [neg_neg]; exact eigenvector_iff_diag_eigenvalue.2 h.2⟩
  have : submatrix_top_left_sum_type A = a := by rw [h3, F.of_eq_b]
  exact ⟨v, S, this ▸ h1, h2, this ▸ h3⟩
theorem bracket_formula {R : Type} [Field R] (c c' : R) {a a' : matrix_over g R} (v v' : theta_series_lie_algebra.is_product_function g r R) (S S' : neighborhood_structure r R) (h : anti_commutes_with_J a)
    (h' : anti_commutes_with_J a') : submodule_of_sub c a v S * submodule_of_sub c' a' v' S' - submodule_of_sub c' a' v' S' * submodule_of_sub c a v S =
      submodule_of_sub 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (make_tuple v v' + (2 * c') • S - (2 * c) • S') :=
  ((F.m1 g r).1 R c c' c a a' v v' S S').2.2.2.2 h h'
theorem commutator_preservation {A u : matrix_over (g + r) ℚ} (h : is_block_upper_triangular A) (hu : u ∈ pair_well_formed g 𝔲) : A * u - u * A ∈ pair_well_formed g 𝔲 := by
  obtain ⟨c, h⟩ := iff_decomposition.1 h
  obtain ⟨v, S, h1, -, h3⟩ := F.decomposition_of_scalar_element h
  obtain ⟨S', k, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 u).1 hu
  refine ((F.m1 g r).2.2.1 𝔲 _).2 ⟨(2 * c) • S', 𝔲.smul_mem _ k, ?_⟩
  rw [h3, F.bracket_formula _ _ _ _ _ _ h1 zero_is_central]
  simp [make_tuple]
theorem level_bound_propagation (h : T ∈ extended_siegel_domain g r) (u : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) : combined_lie_algebra 𝔲 T ≤ lie_subalgebra_construction 𝔲 T := fun A hA =>
  membership_in_ideal_characterization.2 ⟨fun _ hb => ad_real_span_closure hA hb, (F.holds_for_section h u).2.1 A hA⟩
theorem predicate_holds_on_subalgebra (h : T ∈ extended_siegel_domain g r) (u : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) : theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction 𝔲 T) T :=
  ⟨h, fun _ hA => (membership_in_ideal_characterization.1 hA).2, span_le_iff (F.level_bound_propagation h u) (F.holds_for_section h u).2.2⟩
theorem commutator_maps_between_subalgebras (h : T ∈ extended_siegel_domain g r) (u : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {Y : matrix_over (g + r) ℂ} (k : Y ∈ theta_series_lie_algebra.cons_bit (lie_subalgebra_construction 𝔲 T)) :
    Y * to_onnf_abbrev T - to_onnf_abbrev T * Y ∈ theta_series_lie_algebra.cons_bit (combined_lie_algebra 𝔲 T) := bilinear_on_spans (fun _ hA => (membership_in_ideal_characterization.1 hA).1) Y k _ (F.holds_for_section h u).2.2
theorem rational_element_membership_via_commutator (h : T ∈ extended_siegel_domain g r) (u : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {A : matrix_over (g + r) ℚ} (hA : is_block_upper_triangular A)
    (k : matrix_map_K_to_C ℂ A * to_onnf_abbrev T - to_onnf_abbrev T * matrix_map_K_to_C ℂ A ∈ theta_series_lie_algebra.cons_bit (lie_subalgebra_construction 𝔲 T)) : A ∈ lie_subalgebra_construction 𝔲 T := by
  have matrix_left_inverse := F.commutator_maps_between_subalgebras h u (span_le_iff (F.level_bound_propagation h u) (F.commutator_maps_between_subalgebras h u k))
  have unit_shift_lemma : matrix_map_K_to_C ℂ A * to_onnf_abbrev T - to_onnf_abbrev T * matrix_map_K_to_C ℂ A ∈ theta_series_lie_algebra.cons_bit (combined_lie_algebra 𝔲 T) := by
    refine (Submodule.smul_mem_iff _ (show ((4 : ℕ) : ℂ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert neg_mem matrix_left_inverse using 1
    have s := F.shifted_operator_product_zero h
    generalize to_onnf_abbrev T = j at *
    generalize matrix_map_K_to_C ℂ A = a
    linear_combination (norm := noncomm_ring) a * j * s - 3 * j * a * s + 3 * s * a * j - s * j * a
  have : combined_lie_algebra 𝔲 T ≤ approx_star A (combined_lie_algebra 𝔲 T) := sup_le (F.point_stabilizer_le_submodule h (star_mem_x (F.holds_for_section h u).2.2 unit_shift_lemma)) fun x hx =>
    ⟨(le_sup_right : pair_well_formed g 𝔲 ≤ combined_lie_algebra 𝔲 T) hx, (le_sup_right : pair_well_formed g 𝔲 ≤ combined_lie_algebra 𝔲 T) (F.commutator_preservation hA hx)⟩
  exact membership_in_ideal_characterization.2 ⟨fun b hb => (this hb).2, hA⟩
theorem normalizer_implies_membership (h : T ∈ extended_siegel_domain g r) (u : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {A : matrix_over (g + r) ℚ} (hA : is_block_upper_triangular A) (k : A ∈ (lie_subalgebra_construction 𝔲 T).normalizer) :
    A ∈ lie_subalgebra_construction 𝔲 T := F.rational_element_membership_via_commutator h u hA (bilinear_on_spans (fun _ hA => normalizer_iff_bracket_in_subalgebra.1 hA) _ (complexification_of_lie_element k) _ (F.predicate_holds_on_subalgebra h u).2.2)
theorem centralizer_inclusion (h : T ∈ extended_siegel_domain g r) (u : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) : theta_series_lie_algebra.shifted_set (lie_subalgebra_construction 𝔲 T) T ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T) T := by
  refine ((F.pair_descent g r _ T (F.top_divides_y0 (F.predicate_holds_on_subalgebra h u))).2.2.2.1 _ (F.top_divides_y0 (F.holds_for_section h u))).2.2.2.1.2 ?_
  rw [inf_eq_right.2 (F.level_bound_propagation h u)]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  have r1 : to_onnf_abbrev T * extract_row_from_torus T = I • extract_row_from_torus T := (((F.galois_division_valuation g r T h).2.1 _).2 rfl).1
  have e : tau_matrix T = (extract_row_from_torus T)ᵀ * J (Fin (g + r)) ℂ := by
    rw [extract_row_from_torus, transpose_fromRows, h.1.eq, J, fromCols_mul_fromBlocks]; simp [tau_matrix]
  have r2 : tau_matrix T * to_onnf_abbrev T = -(I • tau_matrix T) := by
    rw [e, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (F.complex_structure_on_cartan h).1, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← transpose_mul, r1, transpose_smul, Matrix.smul_mul]
  let f : matrix_over (g + r) ℂ →ₗ[ℂ] triplet_structure (g + r) :=
    ⟨⟨fun Y => tau_matrix T * Y * extract_row_from_torus T, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩
  have k : tau_matrix T * (matrix_map_K_to_C ℂ A * to_onnf_abbrev T - to_onnf_abbrev T * matrix_map_K_to_C ℂ A) * extract_row_from_torus T ∈ idempotent_trace_decomposition (combined_lie_algebra 𝔲 T) T :=
    linear_map_preserves_extension (U := (combined_lie_algebra 𝔲 T).toSubmodule) f (idempotent_trace_decomposition (combined_lie_algebra 𝔲 T) T) (fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩) _ (F.commutator_maps_between_subalgebras h u (complexification_of_lie_element hA))
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc _ (to_onnf_abbrev T), r2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (to_onnf_abbrev T), r1,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, sub_neg_eq_add, ← add_smul] at k
  exact (Submodule.smul_mem_iff _ (by simp [← two_mul])).1 k
theorem subalgebra_action_compatibility (h : T ∈ extended_siegel_domain g r) {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) : matrix_quadratic_form_bounds.compatible_data (omega_is_good γ.1) (combined_lie_algebra 𝔲 T) (combined_lie_algebra 𝔲 (multiplicative_action_instance γ.1 T)) := by
  rw [F.action_via_norm]; exact (F.galois_analytic_div g r _ (F.of_symm_c k)).2.2.1 𝔲 T h
theorem galois_action_on_larger_subalgebra (h : T ∈ extended_siegel_domain g r) {γ : multiplicative_submultiplicative (g + r)} (k : fixes_low_vectors γ) : matrix_quadratic_form_bounds.compatible_data (omega_is_good γ.1) (lie_subalgebra_construction 𝔲 T) (lie_subalgebra_construction 𝔲 (multiplicative_action_instance γ.1 T)) := by
  have c := mem_lie_iff_algebra_map (F.subalgebra_action_compatibility (𝔲 := 𝔲) h k)
  refine conjugate_subalgebra_exists fun A => ?_
  rw [membership_in_ideal_characterization, membership_in_ideal_characterization]
  refine ⟨fun ⟨a, b⟩ => ⟨fun x hx => ?_, property_preserved_under_group_action_lie_subalgebra_constructions_and_rational_maps b k⟩, fun ⟨a, b⟩ => ⟨fun x hx => ?_, ?_⟩⟩
  · have := (c _).1 (a (conjugate_by_gamma_group_action_analytic_solution ℚ γ⁻¹ x) ((c _).2 (by rwa [group_action_inv_left_group_action_estimates])))
    rwa [conjugation_map_preserves_bracket, group_action_inv_left_group_action_estimates] at this
  · rw [c, conjugation_map_preserves_bracket]; exact a _ ((c x).1 hx)
  · have := property_preserved_under_group_action_lie_subalgebra_constructions_and_rational_maps b (units_inv k)
    rwa [group_action_inv_right] at this
theorem exponential_integral_bound (h : T ∈ extended_siegel_domain g r) : ∃ w ∈ theta_series_lie_algebra.minimal_sub_object T, good_data (-1) w ∧ submatrix_top_left_sum_type w = 0 := by
  obtain ⟨l, hl⟩ := exists_q_linear_form ℝ
  refine ⟨_, lie_complex_extension_criterion.1 (F.projection_satisfies_relation h).2.2 (l ∘ₗ imLm.restrictScalars ℚ), ?_, ?_⟩
  · have := (F.complex_structure_on_cartan h).weight_div_mul_left (l ∘ₗ imLm.restrictScalars ℚ)
    simpa [hl] using this
  · change (submatrix_top_left_sum_type (to_onnf_abbrev T)).map (l ∘ₗ imLm.restrictScalars ℚ) = (0 : matrix_over g ℚ)
    rw [F.projection_of_cartan_image h]; ext; simp [real_cast_bound_at_level]
end period_domain_seminorm_axiom_bundle

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
