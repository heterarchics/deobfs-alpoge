import Proofs.lie_algebra_filtration
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def span_of_pairwise_products (B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) : Sub r := Submodule.span ℚ {S | ∃ b ∈ B, ∃ b' ∈ B, S = make_tuple b b'}
def bilinear_form_from_column (R : Type) [Field R] : theta_series_lie_algebra.is_product_function g r R →ₗ[R] theta_series_lie_algebra.is_product_function g r R →ₗ[R] neighborhood_structure r R := LinearMap.mk₂ R make_tuple
  (fun _ _ _ => by simp only [make_tuple, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun _ _ _ => by simp [make_tuple, smul_sub]) (fun _ _ _ => by simp only [make_tuple, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  fun _ _ _ => by simp [make_tuple, smul_sub]
theorem pairwise_product_smul_left (c : ℚ) (p q : theta_series_lie_algebra.is_product_function g r ℚ) : make_tuple (c • p) q = c • make_tuple p q := by simp [make_tuple, smul_sub]
theorem pairwise_product_smul_right (c : ℚ) (p q : theta_series_lie_algebra.is_product_function g r ℚ) : make_tuple p (c • q) = c • make_tuple p q := by simp [make_tuple, smul_sub]
theorem pairwise_product_zero_right (p : theta_series_lie_algebra.is_product_function g r ℚ) : make_tuple p 0 = 0 := by simp [make_tuple]
theorem bounded_rational_matrix_lie_algebra_height_and_submodule.eq {m n : Type} {P a b : ℕ} {A B : Matrix m n ℚ} (h : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ a) A) (hP : 2 ≤ P) (k : a ≤ b) (e : B = A) :
    bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ b) B := e ▸ h.up (Nat.pow_le_pow_right (by omega) k)
theorem linear_map_preserves {m n W : Type} [AddCommGroup W] [Module ℚ W] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : bounded_rational_submodule U N)
    (f : Matrix m n ℚ →ₗ[ℚ] W) (K : Submodule ℚ W) (k : ∀ A ∈ U, bounded_rational_matrix_lie_algebra_height_and_submodule N A → f A ∈ K) : ∀ A ∈ U, f A ∈ K := fun _ hA =>
  (Submodule.span_le (p := K.comap f)).2 (by rintro A ⟨a, b⟩; exact k A a b) (h hA)
theorem period_domain_seminorm_axiom_bundle.bounded_span_generates_lie (F : period_domain_seminorm_axiom_bundle) {𝔨 : Lie g} {B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)} (three_way_shifted_sum : principal_element_conditions 𝔨 B (span_of_pairwise_products B)) {V : theta_series_lie_algebra.is_product_function g r ℚ}
    {N P : ℕ} (triangular_action_conditions : 0 < N) (hP : 2 ≤ P) (hn : Fintype.card (fin_g_coproduct g) ≤ P) (hN : 2 * N * N ≤ P) (hV : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ 1) V)
    (s1 : bounded_rational_submodule 𝔨.toSubmodule N) (s2 : bounded_rational_submodule B N) {𝔫 : Lie (g + r)}
    (c : matrix_quadratic_form_bounds.compatible_data (six_zero_instance 1 ((N : ℚ)⁻¹ • V) 0) (theta_series_lie_algebra.mk false 𝔨 B (span_of_pairwise_products B)) 𝔫) : bounded_rational_submodule 𝔫.toSubmodule (P ^ 10) := by
  obtain ⟨-, d, mem_A_zero_iff, -⟩ := F.g_at_base ((N : ℚ)⁻¹ • V) (c := 0) isSymm_zero
  generalize six_zero_instance 1 ((N : ℚ)⁻¹ • V) 0 = α at c d mem_A_zero_iff
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℚ (matrix_over g ℚ × theta_series_lie_algebra.is_product_function g r ℚ × neighborhood_structure r ℚ), ∀ a v S, (a, v, S) ∈ K ↔
      α * submodule_of_sub 0 a v S * α⁻¹ ∈ Submodule.span ℚ {A | A ∈ 𝔫.toSubmodule ∧ bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ 10) A} :=
    ⟨Submodule.comap (LinearMap.mulRight ℚ α⁻¹ ∘ₗ LinearMap.mulLeft ℚ α ∘ₗ F.tuple_to_linear_map g r) _, fun _ _ _ => Submodule.mem_comap⟩
  have height_bound_implications : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
  have h2 : 2 * N ≤ P := (Nat.le_mul_of_pos_right _ triangular_action_conditions).trans hN
  have h1 : N ≤ P ^ 1 := by rw [pow_one]; omega
  have twisted_eval_hom : ∀ (t : ℚ) a (v : theta_series_lie_algebra.is_product_function g r ℚ) S, t • submodule_of_sub 0 a v S = submodule_of_sub 0 (t • a) (t • v) (t • S) := fun t a v S =>
    ((F.tuple_to_linear_map g r).map_smul t (a, v, S)).symm
  have gen : ∀ a ∈ 𝔨, ∀ v ∈ B, ∀ S ∈ span_of_pairwise_products B, ∀ t : ℚ, t ≠ 0 → bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ 9) (t • a) →
      bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ 9) (t • (v - a * ((N : ℚ)⁻¹ • V : theta_series_lie_algebra.is_product_function g r ℚ) : theta_series_lie_algebra.is_product_function g r ℚ)) → bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ 9) (t • (S + make_tuple ((N : ℚ)⁻¹ • V) v -
        (2 : ℚ)⁻¹ • make_tuple ((N : ℚ)⁻¹ • V) (a * ((N : ℚ)⁻¹ • V : theta_series_lie_algebra.is_product_function g r ℚ)))) → (a, v, S) ∈ K :=
    fun a ha v boolean_component_weight S hS t t0 i_two_ge_one inv_gamma_mul_eq_one iterate_three_eq_compose => (hK _ _ _).2 ((Submodule.smul_mem_iff _ t0).1 (Submodule.subset_span
      ⟨𝔫.smul_mem t ((c _).1 ((F.mk_iff three_way_shifted_sum _).2 ⟨a, ha, v, boolean_component_weight, S, hS, rfl⟩)),
        (bounded_rational_matrix_lie_algebra_height_and_submodule.submodule_of_sub hP hn i_two_ge_one inv_gamma_mul_eq_one iterate_three_eq_compose).eq hP (by omega) (by rw [mem_A_zero_iff a v S (three_way_shifted_sum.1 a ha), twisted_eval_hom])⟩))
  have matrix_right_inverse : ∀ a ∈ 𝔨, (a, 0, 0) ∈ K := linear_map_preserves s1 (LinearMap.inl ℚ _ _) K fun a ha i =>
    have i := i.up h1
    gen a ha 0 (zero_mem _) 0 (zero_mem _) (2 * N * N : ℕ) (by positivity) ((i.smul hN).eq hP (by omega) rfl)
      (((i.mul hn hV).smul h2).neg_2.eq hP (by omega) (by
        rw [Matrix.mul_smul]; match_scalars; field_simp))
      (((hV.eq hP (by omega) rfl).make_tuple hP hn (i.mul hn hV)).neg_2.eq hP (by omega) (by
        rw [Matrix.mul_smul, pairwise_product_zero_right, pairwise_product_smul_left, pairwise_product_smul_right]; match_scalars; field_simp))
  have matrix_left_inverse : ∀ v ∈ B, (0, v, 0) ∈ K := linear_map_preserves s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) K fun v boolean_component_weight i =>
    have i := i.up h1
    gen 0 (zero_mem _) v boolean_component_weight 0 (zero_mem _) N height_bound_implications (by rw [smul_zero]; exact bounded_integer_lift_zero)
      ((i.smul (c := N) (by omega)).eq hP (by omega) (by rw [Matrix.zero_mul, sub_zero]))
      ((hV.make_tuple hP hn i).eq hP (by omega) (by rw [Matrix.zero_mul, pairwise_product_zero_right, pairwise_product_smul_left]; match_scalars; field_simp))
  have unit_shift_lemma : ∀ S ∈ span_of_pairwise_products B, (0, 0, S) ∈ K := fun S hS =>
    (Submodule.span_le (p := K.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _))).2 (by
      rintro _ ⟨b, hb, b', hb', rfl⟩
      exact linear_map_preserves s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ (bilinear_form_from_column ℚ).flip b') K (fun b hb i =>
        linear_map_preserves s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ bilinear_form_from_column ℚ b) K (fun b' hb' i' =>
          gen 0 (zero_mem _) 0 (zero_mem _) (make_tuple b b') (Submodule.subset_span ⟨b, hb, b', hb', rfl⟩) 1 one_ne_zero
            (by rw [smul_zero]; exact bounded_integer_lift_zero) (by rw [Matrix.zero_mul, sub_zero, smul_zero]; exact bounded_integer_lift_zero)
            (((i.up h1).make_tuple hP hn (i'.up h1)).eq hP (by omega) (by rw [Matrix.zero_mul, pairwise_product_zero_right]; simp))) b' hb') b hb) hS
  intro A hA
  obtain ⟨a, ha, v, boolean_component_weight, S, hS, e⟩ := (F.mk_iff three_way_shifted_sum _).1 ((relation_symmetry_inverse d c A).1 hA)
  have k := add_mem (add_mem (matrix_right_inverse a ha) (matrix_left_inverse v boolean_component_weight)) (unit_shift_lemma S hS)
  simp only [Prod.mk_add_mk, add_zero, zero_add] at k
  rw [hK, ← e, nonsing_inv_nonsing_inv _ d, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ d, one_mul, mul_assoc,
    mul_nonsing_inv _ d, mul_one] at k
  exact k

theorem period_domain_seminorm_axiom_bundle.torus_element_in_commutator (F : period_domain_seminorm_axiom_bundle) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (stabilizer_axioms : stabilizer_classification_axioms) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) {𝔲 : Sub r} (u : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {𝔨 : Lie g}
    {B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)} (three_way_shifted_sum : principal_element_conditions 𝔨 B (span_of_pairwise_products B)) {ε : matrix_over g ℝ} (e2 : εᵀ * J (Fin g) ℝ = J (Fin g) ℝ * ε)
    (matrix_right_inverse : ∀ Y ∈ real_span_lie 𝔨, ε * Y = Y) (matrix_left_inverse : ∀ b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, ε * b = b) (unit_shift_lemma : ∀ b ∈ B, submodule_of_sub 0 0 b 0 ∈ combined_lie_algebra (symmetric_submodule r) T)
    (over_matrix_identity : ε * cast_to_complex (delta_i T) ∈ real_span_lie 𝔨) (boolean_component_weight : ε * abs_ev T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B) (w_of_EE_identity : matrix_quadratic_form_bounds.shifted_set 𝔨 (delta_i T) ⊆ matrix_quadratic_form_bounds.shifted_set (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) (delta_i T))
    (w_of_WEx_identity : ∃ τ' ∈ matrix_quadratic_form_bounds.shifted_set 𝔨 (delta_i T), τ' ≠ delta_i T) : strict_inequality_condition 𝔲 (theta_series_lie_algebra.mk false 𝔨 B (span_of_pairwise_products B)) T := by
  have cm : ∀ Y, anti_commutes_with_J Y → anti_commutes_with_J (ε * Y) → Y * ε = ε * Y := fun Y a b => by
    unfold anti_commutes_with_J at a b
    rw [transpose_mul] at b
    linear_combination (norm := noncomm_ring) J_squared (Fin g) ℝ * (Y * ε - ε * Y) - J (Fin g) ℝ * a * ε
      + J (Fin g) ℝ * b - J (Fin g) ℝ * Yᵀ * e2
  have vec_to_int := cm _ ((F.l1 g).1 (delta_i T) h.2).2.1 (element_is_positive choice_cp_log_q_bound three_way_shifted_sum.1 over_matrix_identity)
  have pair_four_eq_neg_2 : ∀ Y ∈ real_span_lie 𝔨, Y * ε = Y := fun Y hY =>
    (cm Y (element_is_positive choice_cp_log_q_bound three_way_shifted_sum.1 hY) ((matrix_right_inverse Y hY).symm ▸ element_is_positive choice_cp_log_q_bound three_way_shifted_sum.1 hY)).trans (matrix_right_inverse Y hY)
  have m := span_mul_closure (K := ℝ) (U := 𝔨.toSubmodule) three_way_shifted_sum.2.2.1
  have top_divides_y0 : theta_series_lie_algebra.compatible_tau_lie (theta_series_lie_algebra.mk false 𝔨 B (span_of_pairwise_products B)) T := ((stabilizer_axioms g r T h).2.1 _ _ _ three_way_shifted_sum).2.2 ⟨⟨h.2, three_way_shifted_sum.1, fun A hA => by
    convert lie_bracket_span_closure (fun _ a _ b => ad_real_span_closure a b) _ over_matrix_identity _ (toR_maps_lie_into_integral_form hA) using 1
    linear_combination (norm := noncomm_ring) vec_to_int * toR A - cast_to_complex (delta_i T) * matrix_right_inverse _ (toR_maps_lie_into_integral_form hA)
      + pair_four_eq_neg_2 _ (toR_maps_lie_into_integral_form hA) * cast_to_complex (delta_i T)⟩, fun b hb => ⟨by
    have := m _ over_matrix_identity _ (map_mem_extension hb)
    rwa [← vec_to_int, Matrix.mul_assoc, matrix_left_inverse _ (map_mem_extension hb)] at this, by
    have e := matrix_left_inverse _ (map_mem_extension hb)
    have : make_tuple (ε * abs_ev T) (matrix_map_K_to_C ℝ b) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ (span_of_pairwise_products B) := linear_map_preserves_extension ((bilinear_form_from_column ℝ).flip (matrix_map_K_to_C ℝ b)) _ (fun b' hb' => by
      have := map_mem_extension (K := ℝ) (U := span_of_pairwise_products B) (Submodule.subset_span ⟨b', hb', b, hb, rfl⟩)
      rwa [make_tuple, map_sub_matrix_lie_subalgebra_constructions_and_rational_maps, matrix_cast_mul, matrix_cast_mul, matrix_cast_mul, matrix_cast_mul, map_all_ones_matrix] at this) _ boolean_component_weight
    rwa [make_tuple, transpose_mul, Matrix.mul_assoc _ εᵀ, e2, Matrix.mul_assoc (abs_ev T)ᵀ, Matrix.mul_assoc _ ε, e,
      ← Matrix.mul_assoc (abs_ev T)ᵀ, ← Matrix.mul_assoc _ ε, Matrix.mul_assoc _ _ ε, ← e2, ← Matrix.mul_assoc _ εᵀ,
      ← transpose_mul, e] at this⟩, fun a ha => by
    have := m _ (toR_maps_lie_into_integral_form ha) _ boolean_component_weight
    rwa [← Matrix.mul_assoc, pair_four_eq_neg_2 _ (toR_maps_lie_into_integral_form ha)] at this⟩
  refine ⟨top_divides_y0, fun x hx => ⟨hx.1, span_le_iff le_sup_left (lie_algebra_filtration_subset_inclusion F choice_cp_log_q_bound g r T _ _ _ three_way_shifted_sum top_divides_y0 le_rfl unit_shift_lemma w_of_EE_identity hx).2⟩, fun k => ?_⟩
  obtain ⟨τ', t1, t2⟩ := w_of_WEx_identity
  obtain ⟨one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term, -⟩ := (F.ad_J_is_idempotent_cubed g r).2.1 τ' t1.1 (abs_ev T) _ ((F.ad_J_is_idempotent_cubed g r).1 T h).2.1
  have := (((stabilizer_axioms g r T h).2.2.1 _ top_divides_y0.2.1 (normalizer_iff_bracket_in_subalgebra.2 fun A hA => by
    obtain ⟨a, ha, v, boolean_component_weight, S, hS, rfl⟩ := (F.mk_iff three_way_shifted_sum _).1 hA
    refine (F.mk_iff three_way_shifted_sum _).2 ⟨0, zero_mem _, -v, neg_mem boolean_component_weight, -((2 : ℚ) • S), neg_mem (Submodule.smul_mem _ _ hS), ?_⟩
    rw [central_element, F.bracket_formula _ _ _ _ _ _ zero_is_central (three_way_shifted_sum.1 a ha)]
    simp [make_tuple])).2.2.2 top_divides_y0).2.1.ge ⟨one_le_y_x, by rwa [((F.m1 g r).2.2.2 false _ _ _ three_way_shifted_sum).2.1, y2],
      by rw [h_zero_set_cover, sub_self]; exact zero_mem _, by rw [def_delta_weighted_term, sub_self]; exact zero_mem _⟩
  have z : submatrix_top_left_sum_type (to_onnf_abbrev (scaled_y0 τ' (abs_ev T) (at_5 T)) - to_onnf_abbrev T) = 0 := linear_map_preserves_extension (U := (pair_well_formed g 𝔲).toSubmodule) (module_restriction_map ℂ) ⊥ (fun A hA => by
    obtain ⟨S, -, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 A).1 hA
    change matrix_map_K_to_C ℂ (submatrix_top_left_sum_type (submodule_of_sub 0 0 (0 : theta_series_lie_algebra.is_product_function g r ℚ) S)) = 0
    rw [F.of_eq_b, map_zero_matrix]) _ (k this).2
  rw [sub_lie_subalgebra_constructions_and_rational_maps, F.projection_of_cartan_image one_le_y_x, F.projection_of_cartan_image h, y2, sub_eq_zero] at z
  exact t2 ((F.l1 g).2.1 t1.1 h.2 (Matrix.map_injective ofReal_injective z))

theorem floor_power_bound_existence_under_lattice_axioms (F : period_domain_seminorm_axiom_bundle) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (stabilizer_axioms : stabilizer_classification_axioms) : floor_power_bound_existence := fun g r => by
  obtain ⟨c, hc⟩ := exists_power_bound ((Fintype.card (fin_g_coproduct g) + 2) ^ 10) (2 * 10)
  refine ⟨c, fun X 𝔲 u T h ⟨γ, N, hγ, hN, e, 𝔨, B, v₀, triangular_action_conditions, e1, e2, _, bv, sk, s1, s2, matrix_right_inverse, matrix_left_inverse, over_matrix_identity, boolean_component_weight, w_of_EE_identity, w_of_WEx_identity⟩ => ?_⟩
  have m := (F.action_preserves_cartan_and_transforms_image h hγ).1
  have ii := F.action_inverse_compose_id h hγ
  generalize multiplicative_action_instance γ.1 T = T₁ at matrix_left_inverse over_matrix_identity boolean_component_weight w_of_EE_identity w_of_WEx_identity m ii
  have three_way_shifted_sum : principal_element_conditions 𝔨 B (span_of_pairwise_products B) := ⟨sk, fun S hS => sub_object_satisfies_condition S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (matrix_right_inverse a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, mem_A_zero_iff, spec_condition_a⟩ := F.g_at_base ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := spec_condition_a T₁ m
  obtain ⟨𝔫, c1⟩ := existence_of_isomorphic_lie d (theta_series_lie_algebra.mk false 𝔨 B (span_of_pairwise_products B))
  obtain ⟨exponential_size_witness, c2⟩ := exists_equivariant_conjugate γ⁻¹ 𝔫
  have height_bound_implications : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
  have un : ∀ {κ : Type} (b : Matrix (fin_g_coproduct g) κ ℚ), omega_is_good e * b = N • b → ((N : ℝ)⁻¹ • matrix_map_K_to_C ℝ (omega_is_good e)) * matrix_map_K_to_C ℝ b - matrix_map_K_to_C ℝ b = 0 :=
    fun b k => by
      rw [Matrix.smul_mul, ← matrix_cast_mul, k, ← Nat.cast_smul_eq_nsmul ℚ, map_smul_matrix, Rat.cast_natCast, smul_smul,
        inv_mul_cancel₀ height_bound_implications, one_smul, sub_self]
  have double_submodule_via_product : ∀ b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, ((N : ℝ)⁻¹ • matrix_map_K_to_C ℝ (omega_is_good e)) * b = b := fun b hb =>
    sub_eq_zero.1 (linear_map_preserves_extension (left_mul_end _ - LinearMap.id) ⊥ (fun b hb => un b (matrix_left_inverse b hb).1) b hb)
  have i0 := F.torus_element_in_commutator choice_cp_log_q_bound stabilizer_axioms t1 u three_way_shifted_sum (ε := (N : ℝ)⁻¹ • matrix_map_K_to_C ℝ (omega_is_good e)) (by
      have := congrArg (fun M => matrix_map_K_to_C ℝ (omega_is_good M)) e2
      simp only [number_theoretic_transfer.G.int_to_rat_mul, matrix_cast_mul, show omega_is_good (J (Fin g) ℤ) = J (Fin g) ℚ by
        ext (i | i) (j | j) <;> simp [omega_is_good, J, one_apply], map_all_ones_matrix] at this
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this)
    (fun Y hY => sub_eq_zero.1 (linear_map_preserves_generated_submodule (left_mul_end _ - LinearMap.id) ⊥ (fun b hb => un b (matrix_right_inverse b hb).1) Y hY)) double_submodule_via_product
    (fun b hb => by
      rw [(F.galois_analytic_div g r _ p).2.2.1 _ _ t1, t2, mem_A_zero_iff _ _ _ zero_is_central]
      have := add_mem (matrix_left_inverse b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : theta_series_lie_algebra.pair_well_formed g _ ≤ combined_lie_algebra (symmetric_submodule r) T₁)
        (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
          ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
      rw [F.additive_linearity] at this
      generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
      simpa [show make_tuple b₀ 0 = 0 by simp [make_tuple]] using this)
    (by rw [sum_bounded_by_next_growth, smul_mul_assoc]; exact Submodule.smul_mem _ _ over_matrix_identity) (by
      have k := Submodule.smul_mem _ (N : ℝ)⁻¹ boolean_component_weight
      have k' := sub_eq_zero.1 (un (omega_is_good e) (by
        rw [← number_theoretic_transfer.G.int_to_rat_mul, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e))
      rw [← double_submodule_via_product _ k, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, show toR (omega_is_good e) = matrix_map_K_to_C ℝ (omega_is_good e) from rfl, k',
        smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_sub] at k
      rw [opaque_implication_3]
      convert k using 3
      ext; simp [map_to_real_x]) (sum_bounded_by_next_growth ▸ w_of_EE_identity) (sum_bounded_by_next_growth ▸ w_of_WEx_identity)
  have i_two_ge_one := F.strict_condition_preserved_under_map (F.of_symm_c (units_inv hγ)) c2 (F.strict_condition_preserved_under_map p c1 i0)
  rw [t2, ← F.action_via_norm, ii] at i_two_ge_one
  have sp := F.bounded_span_generates_lie three_way_shifted_sum (P := (Fintype.card (fin_g_coproduct g) + 2) * (N + 2) ^ 2) triangular_action_conditions (by nlinarith [Nat.zero_le (Fintype.card (fin_g_coproduct g) * (N + 2) ^ 2)])
    ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by nlinarith [Nat.zero_le (Fintype.card (fin_g_coproduct g) * (N + 2) ^ 2)])
    (bounded_rational_matrix_lie_algebra_height_and_submodule.up (a := N ^ 2) ⟨v₀, matrix_bounded_iff_entrywise.1 (by exact_mod_cast bv), rfl⟩
      (by nlinarith [Nat.zero_le (Fintype.card (fin_g_coproduct g) * (N + 2) ^ 2)])) s1 s2 c1
  refine ⟨exponential_size_witness, i_two_ge_one.1, i_two_ge_one.2.1, i_two_ge_one.2.2, (F.transpose_2 (units_inv hγ) c2).1 _ (and_le_E6 ⟨1, identity_satisfies_galois_action_height_bounds, sp.trans (Submodule.span_mono
    fun A ⟨a, Z, integer_matrix_one, total_scale⟩ => ⟨a, Z, integer_matrix_one, total_scale.trans (mul_right_one A).symm⟩)⟩ (Nat.le_floor ?_))⟩
  rw [mul_pow, ← pow_mul]
  refine (Nat.cast_le.2 (hc N)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) c

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
