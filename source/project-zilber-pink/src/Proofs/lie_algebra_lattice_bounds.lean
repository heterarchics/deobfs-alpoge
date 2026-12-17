import Proofs.lie_algebra_approximation
import Proofs.reduced_triangular_bound
import Proofs.representation_denominator_bound
import Proofs.matrix_trace_idempotent_bound
import Proofs.lie_subalgebra_constructions
import Proofs.lie_algebra_approximation_3
import Proofs.pairwise_product_span
import Proofs.lie_subalgebra_embedding
set_option autoImplicit false
noncomputable section

section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem lie_algebra_integral_point (l1 : inverse_sq_list) (bounded_integer_linear_systems_result : linear_diophantine_approximation_bound) (g : ℕ) (R₀ : ℕ) (hB₀ : approximation_growth_bounds.growth_param_conditions R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ approximation_growth_bounds.E 7 R₀ ∧
    ∀ (𝔥 : Lie g) τ (N : ℕ) (ε : matrix_over g ℚ), matrix_quadratic_form_bounds.good_sequence_properties 𝔥 τ →
    bounded_rational_submodule 𝔥.toSubmodule N → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → (∀ A ∈ 𝔥, A * ε = ε * A) →
    (∀ φ : matrix_over g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) → ∃ (q : ℕ) (e : matrix_over g ℤ), 0 < q ∧ q ≤ (N + 2) ^ c ∧
      shift_le_out ((N + 2) ^ c : ℕ) e ∧ omega_is_good e = (q : ℚ) • ε := by
  obtain ⟨c₁, weight_equiv_neg, bounded_integer_linear_systems_result⟩ := bounded_integer_linear_systems_result (fin_g_coproduct g × fin_g_coproduct g) _ (hB₀.E 1) (good_triples_height.R.card_product_bounded_by_E hB₀ hg₀)
  rw [approximation_growth_bounds.E_add_cancel] at weight_equiv_neg
  have h_degree_bound_37 := good_triples_height.R.card_fintype_bounded_by_E hB₀ hg₀
  set n := Fintype.card (fin_g_coproduct g)
  obtain ⟨c₂, power_bound_witness, h2⟩ := good_triples_height.R.exists_power_bound (n + n * n + 4) (2 * (2 * c₁ + 2))
  refine ⟨c₂ * c₁, (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 6) hB₀ ?_) (by norm_num); rw [power_bound_witness]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide)),
    fun 𝔥 τ N ε ad sp e1 e2 g_inverse_lipschitz eventually_property_c_at_top => ?_⟩
  let ι := {A : matrix_over g ℤ // shift_le_out N A ∧ omega_is_good A ∈ 𝔥} × (fin_g_coproduct g × fin_g_coproduct g)
  have cm : ∀ X : matrix_over g ℚ, (∀ i : ι, (omega_is_good i.1.1 * X - X * omega_is_good i.1.1) i.2.1 i.2.2 = 0) → ∀ A ∈ 𝔥, A * X = X * A :=
    fun X h A hA => sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker (LinearMap.mulRight ℚ X - LinearMap.mulLeft ℚ X))).2
      (by rintro _ ⟨a, B, b, rfl⟩; exact Matrix.ext fun i j => h (⟨B, matrix_bounded_iff_entrywise.2 b, a⟩, (i, j))) (sp hA))
  have vec_to_int : ∀ X : matrix_over g ℚ, (∀ A ∈ 𝔥, A * X = X * A) → matrix_map_K_to_C ℝ X * cast_to_complex τ = cast_to_complex τ * matrix_map_K_to_C ℝ X := fun X h =>
    sub_eq_zero.1 (ad_L_bracket_in_submodule (U := ⊥) (fun A hA => by
      change matrix_map_K_to_C ℝ X * matrix_map_K_to_C ℝ A - matrix_map_K_to_C ℝ A * matrix_map_K_to_C ℝ X = 0
      rw [← matrix_cast_mul, ← matrix_cast_mul, h A hA, sub_self]) _ ad.2.2)
  have bound_iterated : ∀ (i : ι) k, |commutator_kronecker i.1.1 i.2 k| ≤ (2 * N : ℕ) := fun i k =>
    matrix_bounded_iff_entrywise.1 (by push_cast; exact entrywise_bound_triangle_ineq i.1.2.1) _ _
  set P := (N + 2) ^ (2 * c₁ + 2) with hP
  have p1 : 2 * N + 2 ≤ (N + 2) ^ 2 := by nlinarith
  have p2 : (2 * N + 2) ^ c₁ ≤ P := by
    rw [hP, pow_add, pow_mul]
    exact (Nat.pow_le_pow_left p1 _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have two_pow_le_ack_three : 2 * N + 2 ≤ P := p1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have pow_four_le_two_pow : n + n * (n * (P * P)) + P + 2 ≤ (N + 2) ^ c₂ := by
    have := h2 N
    rw [mul_comm 2, pow_mul, ← hP] at this
    have ad_H_is_diagonalizable : P ≤ P * P := Nat.le_mul_self P
    nlinarith [Nat.mul_le_mul_left n (show 1 ≤ P * P by omega)]
  let ι' := {φ : matrix_over g ℤ // shift_le_out P φ ∧ ∀ A ∈ 𝔥, A * omega_is_good φ = omega_is_good φ * A}
  have A_succ2_E1 : matrix_map_K_to_C ℝ ε * matrix_map_K_to_C ℝ ε = matrix_map_K_to_C ℝ ε := by rw [← matrix_cast_mul, e1]
  have ex : ∀ φ : ι', ∃ y : ℤ, (y : ℝ) = (φ.1.map (Int.cast : ℤ → ℝ) * matrix_map_K_to_C ℝ ε).trace := fun φ =>
    rational_to_real_matrix_lie_algebra.integer_trace_rational φ.1 (matrix_map_K_to_C ℝ ε) (omega_is_good φ.1 * ε).trace (by
      rw [← toR_jacobian_eq]; change _ * (matrix_map_K_to_C ℝ _ * _) = matrix_map_K_to_C ℝ _ * _
      rw [← matrix_cast_mul, ← matrix_cast_mul, ← mul_assoc, ← eventually_property_c_at_top _ φ.2.2, mul_assoc, e1]) (by rw [← trace_commutes_with_base_change, matrix_cast_mul, ← toR_jacobian_eq]; rfl)
  choose y hy using ex
  obtain ⟨q, z, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := (bounded_integer_linear_systems_result (ι ⊕ ι') (n + n * (n * (P * P)) + P)
    (Sum.elim (fun i => commutator_kronecker i.1.1 i.2) fun φ k => φ.1 k.2 k.1) (Sum.elim 0 y) (by
      rintro (i | φ)
      · exact ⟨by simp; positivity, fun k => (bound_iterated i k).trans (by exact_mod_cast (by omega))⟩
      · refine ⟨?_, fun k => (matrix_bounded_iff_entrywise.1 φ.2.1 _ _).trans (by exact_mod_cast (by omega))⟩
        have := trace_bound_for_idempotent_commuting l1 ad.1 A_succ2_E1 (by rw [← map_all_ones_matrix, ← matrix_cast_mul, ← e2, matrix_cast_mul]; rfl) (vec_to_int ε g_inverse_lipschitz)
          (toR_jacobian_eq φ.1 ▸ vec_to_int _ φ.2.2) (entrywise_bound_int_cast_iff.2 φ.2.1)
        rw [← hy] at this
        have k : 2 * |y φ| ≤ n + n * (n * (P * P)) := by exact_mod_cast this
        have := abs_nonneg (y φ)
        change |y φ| ≤ _
        push_cast; linarith [Int.natCast_nonneg P])).2 ⟨orbit_embedding (matrix_map_K_to_C ℝ ε), by
      rintro (i | φ)
      · refine (row i.1.1 _ i.2).trans ?_
        rw [← toR_jacobian_eq]; change (matrix_map_K_to_C ℝ (omega_is_good i.1.1) * matrix_map_K_to_C ℝ ε - matrix_map_K_to_C ℝ ε * matrix_map_K_to_C ℝ (omega_is_good i.1.1)) _ _ = _
        rw [← matrix_cast_mul, ← matrix_cast_mul, g_inverse_lipschitz _ i.1.2.2]; simp
      · exact (inf_sup_bound_Q φ.1 _).trans (hy φ).symm⟩
  have cast_vec_int_to_rat : ∀ z : fin_g_coproduct g × fin_g_coproduct g → ℤ, (∀ i : ι, ∑ k, commutator_kronecker i.1.1 i.2 k * z k = 0) →
      ∀ A ∈ 𝔥, A * omega_is_good (number_theoretic_transfer.G.pair_well_formed z) = omega_is_good (number_theoretic_transfer.G.pair_well_formed z) * A := fun z h => cm _ fun i =>
    (row i.1.1 (fun k => (z k : ℚ)) i.2).symm.trans (by exact_mod_cast h i)
  have le : (n + n * (n * (P * P)) + P + 2) ^ c₁ ≤ (N + 2) ^ (c₂ * c₁) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left pow_four_le_two_pow _
  refine ⟨q, number_theoretic_transfer.G.pair_well_formed z, q_bracket_bound, pm_identity.trans le, matrix_bounded_iff_entrywise.2 fun i j => (ev_negation_identity (i, j)).trans (by exact_mod_cast le), sub_eq_zero.1 ?_⟩
  have d1 : ∀ A ∈ 𝔥, A * (omega_is_good (number_theoretic_transfer.G.pair_well_formed z) - (q : ℚ) • ε) = (omega_is_good (number_theoretic_transfer.G.pair_well_formed z) - (q : ℚ) • ε) * A := fun A hA => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, g_inverse_lipschitz A hA, cast_vec_int_to_rat z (fun i => by simpa using four_arg_typed_product (.inl i)) A hA]
  have d2 : ∀ φ : ι', (omega_is_good φ.1 * (omega_is_good (number_theoretic_transfer.G.pair_well_formed z) - (q : ℚ) • ε)).trace = 0 := fun φ => by
    have matrix_right_inverse : (omega_is_good φ.1 * omega_is_good (number_theoretic_transfer.G.pair_well_formed z)).trace = q * y φ :=
      (inf_sup_bound_Q φ.1 fun k => (z k : ℚ)).symm.trans (by exact_mod_cast four_arg_typed_product (.inr φ))
    have matrix_left_inverse : (omega_is_good φ.1 * ε).trace = y φ := Rat.cast_injective (α := ℝ) (by
      rw [← trace_commutes_with_base_change, matrix_cast_mul, Rat.cast_intCast, hy, ← toR_jacobian_eq]; rfl)
    rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, matrix_right_inverse, matrix_left_inverse, smul_eq_mul, sub_self]
  generalize omega_is_good (number_theoretic_transfer.G.pair_well_formed z) - (q : ℚ) • ε = δ at *
  let f : (fin_g_coproduct g × fin_g_coproduct g → ℚ) →ₗ[ℚ] ℚ := traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulRight ℚ δ ∘ₗ
    ⟨⟨number_theoretic_transfer.G.pair_well_formed, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have d3 : (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ).trace = 0 := (Submodule.span_le (p := LinearMap.ker f)).2
    (by rintro _ ⟨w, w_of_EE_identity, w_of_WEx_identity, rfl⟩
        exact d2 ⟨number_theoretic_transfer.G.pair_well_formed w, matrix_bounded_iff_entrywise.2 fun i j => (w_of_EE_identity (i, j)).trans (by exact_mod_cast p2), cast_vec_int_to_rat w w_of_WEx_identity⟩)
    ((bounded_integer_linear_systems_result ι (2 * N) (fun i => commutator_kronecker i.1.1 i.2) 0 fun i => ⟨by simp, bound_iterated i⟩).1 (orbit_embedding (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ)) fun i => by
      refine (row i.1.1 _ i.2).trans ?_
      have s := ad.2.1 _ i.1.2.2
      have k := congrArg transpose (d1 _ i.1.2.2)
      have left_kernel_of_one_minus_eps := J_squared (Fin g) ℚ
      rw [transpose_mul, transpose_mul] at k
      unfold anti_commutes_with_J at s
      change (omega_is_good i.1.1 * (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ) - J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * omega_is_good i.1.1) _ _ = 0
      generalize omega_is_good i.1.1 = A at *
      generalize J (Fin g) ℚ = j at *
      rw [show A * (j * δᵀ * j) - j * δᵀ * j * A = 0 by
        linear_combination (norm := noncomm_ring) j * k * j - j * δᵀ * s - j * s * j * δᵀ * j + left_kernel_of_one_minus_eps * A * j * δᵀ * j
          + j * Aᵀ * left_kernel_of_one_minus_eps * δᵀ * j]
      rfl)
  refine map_injective_matrix (K := ℝ) (((trace_inequality_for_commuting_element l1 ad.1 (vec_to_int δ d1)).2 ?_).trans map_zero_matrix.symm)
  have := trace_commutes_with_base_change (K := ℝ) (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ)
  rw [d3, matrix_cast_mul, matrix_cast_mul, matrix_cast_mul, map_all_ones_matrix, Rat.cast_zero] at this
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc]; exact this
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem period_domain_seminorm_axiom_bundle.ramsey_exists_extension (F : period_domain_seminorm_axiom_bundle) (auxiliary_integral_basis_result : lie_algebra_dual_basis_bound) (g r : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hB₀ : approximation_growth_bounds.growth_param_conditions R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀)
    (hc₀ : c⁻¹ ≤ approximation_growth_bounds.E 1 R₀) : ∃ e : ℕ, e ≤ approximation_growth_bounds.E 11 R₀ ∧ ∀ (a : Bool → triplet_structure (g + r)) (N : ℕ), (∀ j, bounded_element_condition c (a j)) →
    spectral_gap_data (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) N → ∃ 𝔮, spectral_gap_data 𝔮 ((N + 2) ^ e) ∧ theta_series_lie_algebra.minimal_sub_object (a true) ≤ 𝔮 ∧ 𝔮 ≤ lie_subalgebra_construction ⊥ (a true) ∧
      ∀ T : Bool → triplet_structure (g + r), (∀ j, T j ∈ extended_siegel_domain g r) → theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) (base_three_property_automorphism_valuation_transfer T) → to_onnf_abbrev (T true) ∈ theta_series_lie_algebra.cons_bit (theta_series_lie_algebra.minimal_sub_object (a true)) := by
  obtain ⟨e, h_aux_integral_result, auxiliary_integral_basis_result⟩ := auxiliary_integral_basis_result (g + g) (r + r) c hc _ (hB₀.E 1) (good_triples_height.R.sum_k_n_le_F_R hB₀ hg₀ hg₀) (good_triples_height.R.sum_k_n_le_F_R hB₀ hr₀ hr₀) hc₀
  rw [approximation_growth_bounds.E_add_cancel] at h_aux_integral_result
  refine ⟨e, h_aux_integral_result, fun a N ha sz => ?_⟩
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
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem period_domain_seminorm_axiom_bundle.lie_algebra_structure_existence (F : period_domain_seminorm_axiom_bundle) (stabilizer_axioms : stabilizer_classification_axioms) (ms : lie_algebra_integral_approximation) (g r : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hB₀ : approximation_growth_bounds.growth_param_conditions R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀)
    (hc₀ : c⁻¹ ≤ approximation_growth_bounds.E 1 R₀) : ∃ e : ℕ, e ≤ approximation_growth_bounds.E 11 R₀ ∧ ∀ (𝔮 : Lie (g + r)) a N,
    bounded_element_condition c a → theta_series_lie_algebra.good_sequence_properties 𝔮 a → spectral_gap_data 𝔮 N → ∃ (q : ℕ) (v₀ : theta_series_lie_algebra.is_product_function g r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)), 0 < q ∧
      q ≤ (N + 2) ^ e ∧ shift_le_out ((N + 2) ^ e : ℕ) v₀ ∧ bounded_rational_submodule 𝔥.toSubmodule ((N + 2) ^ e) ∧ bounded_rational_submodule B ((N + 2) ^ e) ∧
      (∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B) ∧ (∀ A ∈ 𝔥, ∃ A' ∈ 𝔮, submatrix_top_left_sum_type A' = A) ∧ (∀ b ∈ B, ∃ S, submodule_of_sub 0 0 b S ∈ 𝔮) ∧
      ∀ T, theta_series_lie_algebra.good_sequence_properties 𝔮 T → matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (delta_i T) ∧ abs_ev T - matrix_map_K_to_C ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B := by
  obtain ⟨e, h_aux_integral_result, ms⟩ := ms g r c hc _ (hB₀.E 1) (approximation_growth_bounds.le_R_implies_le_E 1 hg₀) (approximation_growth_bounds.le_R_implies_le_E 1 hr₀) hc₀
  rw [approximation_growth_bounds.E_add_cancel] at h_aux_integral_result
  refine ⟨e, h_aux_integral_result, fun 𝔮 a N red ad sz => ?_⟩
  obtain ⟨q, v₀, s₀, 𝔩, q_bracket_bound, pm_identity, s1, v1, -, matrix_conjugate, w_of_EE_identity, w_of_WEx_identity, h_nonvanishing_12, p1', -⟩ := ms 𝔮 a N red (F.top_divides_y0 ad) sz
  obtain ⟨p, d, mem_A_zero_iff, spec_condition_a⟩ := F.g_at_base ((q : ℚ)⁻¹ • v₀.map Int.cast) ((s1.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have tr := fun T (h : theta_series_lie_algebra.good_sequence_properties 𝔮 T) => (((F.galois_analytic_div g r _ (F.galois_analytic_div g r _ p).1).2.2.2 _ _ (relation_symmetry_inverse d matrix_conjugate)).2.2 T h.1).2.1 h
  obtain ⟨three_way_shifted_sum, le, eq, -⟩ := (stabilizer_axioms g r a ad.1).2.2.1 𝔩 (tr a ad).2.1 w_of_EE_identity
  have mem : ∀ A ∈ zeta_eval_pair 𝔩, ∀ v ∈ poly_q_is 𝔩, _ ∈ 𝔮 := fun A hA v boolean_component_weight => mem_A_zero_iff A v 0 (three_way_shifted_sum.1 A hA) ▸
    (matrix_conjugate _).1 (le ((((F.m1 g r).2.2.2 false _ _ _ three_way_shifted_sum).1 _).2 ⟨0, fun _ => rfl, A, hA, v, boolean_component_weight, 0, zero_mem _, rfl⟩))
  refine ⟨q, v₀, _, _, q_bracket_bound, pm_identity, matrix_bounded_iff_entrywise.2 (by exact_mod_cast v1), h_nonvanishing_12, p1', three_way_shifted_sum.2.2.1,
    fun A hA => ⟨_, mem A hA 0 (zero_mem _), F.of_eq_b _ _ _ _⟩, fun b hb => ?_, fun T h => ?_⟩
  · have := mem 0 (zero_mem _) b hb
    rw [Matrix.zero_mul, sub_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨t1, -, sum_bounded_by_next_growth, opaque_implication_3⟩ := spec_condition_a T h.1
    have := ((stabilizer_axioms g r _ t1).2.1 _ _ _ three_way_shifted_sum).1.1 ((congrArg (theta_series_lie_algebra.good_sequence_properties · _) (eq (w_of_WEx_identity ad))).mp (tr T h))
    rw [sum_bounded_by_next_growth, opaque_implication_3] at this
    exact ⟨this.1, this.2.1⟩
theorem unipotent_element_existence (F : period_domain_seminorm_axiom_bundle) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (stabilizer_axioms : stabilizer_classification_axioms) (ms : lie_algebra_integral_approximation) (auxiliary_integral_basis_result : lie_algebra_dual_basis_bound) (bounded_integer_linear_systems_result : linear_diophantine_approximation_bound) (g r : ℕ) {c₀ : ℝ}
    (hc : 0 < c₀) (R₀ : ℕ) (hB₀ : approximation_growth_bounds.growth_param_conditions R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (hc₀ : c₀⁻¹ ≤ approximation_growth_bounds.E 1 R₀) : ∃ c : ℕ, c ≤ approximation_growth_bounds.E 20 R₀ ∧
    ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative (g + r)) π 𝒯 (R : G) (N : ℕ), triangular_structure ρ π 𝒯 →
    (coord_is_special ℚ (ρ true R) - 1) * (coord_is_special ℚ (ρ true R) - 1) = 0 → anti_commutes_with_J (coord_is_special ℚ (ρ true R) - 1) → submatrix_top_left_sum_type (coord_is_special ℚ (ρ true R) - 1) ≠ 0 →
    ∀ a ∈ 𝒯, (∀ j, bounded_element_condition c₀ (a j)) → spectral_gap_data (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) N → (∀ T ∈ 𝒯, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) (base_three_property_automorphism_valuation_transfer T)) → ∀ s ∈ 𝒯,
    (∀ γ, coord_is_special ℚ (ρ true (γ * R * γ⁻¹)) - 1 ∈ lie_subalgebra_construction (symmetric_submodule r) (s true)) → ∃ N' ≤ (N + 2) ^ c, involutive_structure N' (s true) := by
  obtain ⟨c₁, weight_equiv_neg, existence_of_commuting_projection⟩ := F.ramsey_exists_extension auxiliary_integral_basis_result g r hc R₀ hB₀ hg₀ hr₀ hc₀
  obtain ⟨c₂, beta_prop, diag_weight_shift⟩ := F.lie_algebra_structure_existence stabilizer_axioms ms g r hc R₀ hB₀ hg₀ hr₀ hc₀
  obtain ⟨c₃, subspace_preservation, integer_scaling⟩ := lie_algebra_integral_point F.l1 bounded_integer_linear_systems_result g R₀ hB₀ hg₀
  have h_degree_bound_37 := good_triples_height.R.card_fintype_bounded_by_E hB₀ hg₀
  obtain ⟨c₄, h_power_bound_3, p_is_nonunit⟩ := good_triples_height.R.exists_power_bound (Fintype.card (fin_g_coproduct g) + 1) (((c₁ + 2) * c₂ + 2) * (c₃ + 1) * 4)
  refine ⟨c₄, (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 11) hB₀ ?_) (by norm_num); rw [h_power_bound_3]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide)),
    fun G _ ρ π 𝒯 R N D r1 r2 minimum_exponential_sum_implies_zero_derivative a ha red sz ad s hs nu => ?_⟩
  have m := D.mem
  obtain ⟨𝔮, integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave⟩ := existence_of_commuting_projection a N red sz
  have val_in_ring_of_int : ∀ T ∈ 𝒯, theta_series_lie_algebra.good_sequence_properties 𝔮 (T true) := fun T h =>
    ⟨m T h _, fun A hA => (membership_in_ideal_characterization.1 (power_p_minus_one_in_closure hA)).2, span_le_iff total_scale (four_vector_interleave T (m T h) (ad T h))⟩
  obtain ⟨q, v₀, 𝔥, B, q0, q_bracket_bound, bv, s1, s2, hb, h1, h2, h3⟩ := diag_weight_shift 𝔮 _ _ (red true) (val_in_ring_of_int a ha) integer_matrix_one
  have analytic : ∀ γ δ, conjugate_by_gamma_group_action_analytic_solution ℚ (ρ true γ) (coord_is_special ℚ (ρ true δ) - 1) = coord_is_special ℚ (ρ true (γ * δ * γ⁻¹)) - 1 := fun γ δ => by
    rw [group_rep_minus_one_conjugation, map_mul, map_mul, map_inv]
  have sum_of_coefficients : ∀ δ, submatrix_top_left_sum_type (coord_is_special ℚ (ρ true δ) - 1) = coord_is_special ℚ (π true δ) - 1 := fun δ => by
    rw [sub_lie_subalgebra_constructions_and_rational_maps, truncation_preserves_one, coord_is_special, coord_is_special, (D.h_fixes_low_vectors true δ).2]; rfl
  have conditional_select : ∀ γ, good_data 0 (coord_is_special ℚ (ρ true (γ * R * γ⁻¹)) - 1) := fun γ => analytic γ R ▸ good_data.local_data_structure_p_adic_valuation_galois_2
    ⟨r2, by rw [sub_mul, unit_mul_R (D.h_fixes_low_vectors true R).1]; simp⟩ (D.h_fixes_low_vectors true γ).1
  have c0_prime_bound : ∀ γ, (coord_is_special ℚ (π true (γ * R * γ⁻¹)) - 1) * (coord_is_special ℚ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← sum_of_coefficients, ← map_mul_of_scalar (conditional_select γ) (conditional_select γ), ← analytic, ← group_action_mul_linear, r1, conjugation_map_zero]; rfl
  have gamma_nilpotent_sq : ∀ γ, (coord_is_special ℝ (π true (γ * R * γ⁻¹)) - 1) * (coord_is_special ℝ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← rational_to_field_rep_compatibility, ← matrix_cast_mul, c0_prime_bound, map_zero_matrix]
  have xs : ∀ γ, anti_commutes_with_J (coord_is_special ℚ (π true (γ * R * γ⁻¹)) - 1) := fun γ => by
    obtain ⟨_, _, h, -⟩ := F.decomposition_of_scalar_element (conditional_select γ)
    rwa [sum_of_coefficients] at h
  obtain ⟨𝒰, u1, double_submodule_via_product⟩ := lie_subalgebra_existence_nilpotent D.pure R c0_prime_bound xs
  have ideal_map_preservation : ∀ T ∈ 𝒯, cast_to_complex (delta_i (T true)) ∈ real_span_lie (matrix_quadratic_form_bounds.minimal_sub_object (delta_i (a true))) := fun T h =>
    real_part_in_generated_subalgebra (span_le_iff (le_sup_left.trans (F.operator_inequality_bound choice_cp_log_q_bound (m a ha _) bottom_is_subalgebra)) (four_vector_interleave T (m T h) (ad T h))) (F.projection_of_cartan_image (m T h _))
  have ja : ∀ δ, conjugate_by_gamma_group_action_analytic_solution ℝ (π true δ) (cast_to_complex (delta_i (a true))) ∈ real_span_lie (matrix_quadratic_form_bounds.minimal_sub_object (delta_i (a true))) := fun δ => by
    have := ideal_map_preservation _ (D.lift_matrix_invariance δ a ha)
    rwa [F.tau_projection_commutes_with_action (m a ha _) (D.h_fixes_low_vectors true δ).1 (D.h_fixes_low_vectors true δ).2, (equivariance_of_embedding F.choice_q_H_pi_bound _ (τ := delta_i _) (m a ha _).2).2] at this
  have le_add_dup : matrix_quadratic_form_bounds.compatible_tau_lie 𝒰 (delta_i (a true)) := double_submodule_via_product _ ⟨a, ha, rfl⟩
  have subgroup_finiteness_property_base : matrix_quadratic_form_bounds.compatible_tau_lie 𝒰 (delta_i (s true)) := double_submodule_via_product _ ⟨s, hs, rfl⟩
  obtain ⟨ε, 𝔨, E, matrix_right_inverse, matrix_left_inverse, g_inverse_lipschitz, eventually_property_c_at_top, hk, sk, over_matrix_identity, w_of_EE_identity⟩ := lie_algebra_extension_with_centralizing_element F.l1 choice_cp_log_q_bound le_H_plus_one_times_pi galois_gl_finite_fiber_3 u1 (by rintro _ ⟨γ, rfl⟩; exact c0_prime_bound γ) le_add_dup subgroup_finiteness_property_base
    (by rintro _ ⟨γ, rfl⟩
        refine p_adic_norm_formula choice_cp_log_q_bound le_add_dup.1 (product_in_ideal_level_two ?_)
        rw [rational_to_field_rep_compatibility, (unit_factor_two (gamma_nilpotent_sq γ) _).1, ← map_inv]; exact sub_mem (ja _) (ja _))
    (by rintro _ ⟨γ, rfl⟩; have := F.image_under_map_in_normalizer choice_cp_log_q_bound (m s hs _) sub_object_satisfies_condition (nu γ); rwa [sum_of_coefficients] at this) (ideal_map_preservation s hs) (h3 _ (val_in_ring_of_int a ha)).1
    fun A hA => by obtain ⟨A', x, rfl⟩ := h1 A hA; exact F.image_under_map_in_normalizer choice_cp_log_q_bound (m a ha _) bottom_is_subalgebra (power_p_minus_one_in_closure x)
  obtain ⟨q₁, e, p0, p1, be, he⟩ := integer_scaling 𝔥 _ _ ε (h3 _ (val_in_ring_of_int a ha)).1 (divisibility_monotone_lie_subalgebra_constructions_and_rational_maps s1 (pow_le_pow_bound N c₁ c₂)) E.idem E.adj g_inverse_lipschitz eventually_property_c_at_top
  have K1 := pow_le_pow_bound N ((c₁ + 2) * c₂) (c₃ + 1)
  have K2 := (Nat.pow_le_pow_right (n := (N + 2) ^ ((c₁ + 2) * c₂) + 2) (by omega) (Nat.le_succ c₃)).trans K1
  have base_case_prop := (pow_le_pow_bound N c₁ c₂).trans ((Nat.le_add_right _ 2).trans ((Nat.le_self_pow (Nat.succ_ne_zero c₃) _).trans K1))
  have residue_ring_homomorphism := p_is_nonunit N
  rw [pow_mul] at residue_ring_homomorphism
  have K0 : 0 < (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) := by positivity
  generalize (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) = K at K1 K2 base_case_prop residue_ring_homomorphism K0
  refine ⟨_, le_trans ?_ residue_ring_homomorphism, separating_extension q0 p0 K0 (bound_mono_real be (Nat.cast_le.2 K2)) (bound_mono_real bv (Nat.cast_le.2 base_case_prop)) he
    (divisibility_monotone_lie_subalgebra_constructions_and_rational_maps s1 base_case_prop) (divisibility_monotone_lie_subalgebra_constructions_and_rational_maps s2 base_case_prop) E.idem E.adj g_inverse_lipschitz hb hk sk (fun b h => ?_) over_matrix_identity (h3 _ (val_in_ring_of_int s hs)).2 w_of_EE_identity ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (p1.trans K2) (q_bracket_bound.trans base_case_prop))).trans_eq (by ring)
  · obtain ⟨b₁, one_le_y_x, y2⟩ := c_vertex_element F.l1 le_add_dup (fun x hx => hb x (matrix_right_inverse hx))
      (fun w hw => span_mul_closure (U := 𝔥.toSubmodule) hb _ (h3 _ (val_in_ring_of_int a ha)).1.2.2 _ (map_mem_extension hw)) b h
    have h_zero_set_cover := E.kill _ (matrix_map_K_to_C ℝ (b - b₁)) fun x hx => by rw [← matrix_cast_mul, y2 x hx, map_zero_matrix]
    have def_delta_weighted_term : matrix_map_K_to_C ℝ ε * matrix_map_K_to_C ℝ b₁ - matrix_map_K_to_C ℝ b₁ = 0 := linear_map_span_extension_lie_subalgebra_constructions_and_rational_maps (left_mul_end (matrix_map_K_to_C ℝ ε) - LinearMap.id) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change matrix_map_K_to_C ℝ ε * matrix_map_K_to_C ℝ (x * w) - matrix_map_K_to_C ℝ (x * w) = 0
      rw [matrix_cast_mul, ← Matrix.mul_assoc, E.unit (matrix_map_K_to_C ℝ x) (toR_maps_lie_into_integral_form hx), sub_self]) b₁ one_le_y_x
    rw [map_sub_matrix_lie_subalgebra_constructions_and_rational_maps, Matrix.mul_sub, sub_eq_zero.1 def_delta_weighted_term, ← matrix_cast_mul, sub_eq_zero] at h_zero_set_cover
    rw [map_injective_matrix h_zero_set_cover]
    have z0 : submodule_of_sub 0 0 (0 : theta_series_lie_algebra.is_product_function g r ℚ) 0 = 0 := by simpa using (F.additive_linearity (-1) 0 0 (0 : theta_series_lie_algebra.is_product_function g r ℚ) 0 0 0).symm
    let f : theta_series_lie_algebra.is_product_function g r ℚ →ₗ[ℚ] matrix_over (g + r) ℚ := ⟨⟨fun v => submodule_of_sub 0 0 v 0, fun v v' => by
      simpa using (F.additive_linearity 1 0 0 v v' 0 0).symm⟩, fun t v => by simpa [z0] using (F.additive_linearity t 0 0 0 v 0 0).symm⟩
    refine (Submodule.span_le (p := (combined_lie_algebra (symmetric_submodule r) (s true)).toSubmodule.comap f)).2 ?_ one_le_y_x
    rintro _ ⟨x, hx, w, hw, rfl⟩
    refine (Submodule.span_le (p := (combined_lie_algebra (symmetric_submodule r) (s true)).toSubmodule.comap (f ∘ₗ right_mul_end w))).2 ?_ (u1.le hx)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨S, t1⟩ := h2 w hw
    obtain ⟨S', t2⟩ := F.membership_transfer_to_second_set (m a ha _) (power_p_minus_one_in_closure t1)
    have implies_E := sub_module_action_property F D sub_object_satisfies_condition hs a ha
    have sum_bounded_by_next_growth := neg_mem (normalizer_iff_bracket_in_subalgebra.1 (sup_le ((F.predicate_iff implies_E.1 implies_E.2.1).1 implies_E) (bot_le_lie_ideal _) t2) _ fun δ => by
      rw [analytic δ (γ * R * γ⁻¹), show δ * (γ * R * γ⁻¹) * δ⁻¹ = δ * γ * R * (δ * γ)⁻¹ by group]; exact nu _) 1
    obtain ⟨v, S'', -, -, opaque_implication_3⟩ := F.decomposition_of_scalar_element (conditional_select γ)
    rw [map_one, mul_right_one, neg_sub, opaque_implication_3, sum_of_coefficients, F.bracket_formula _ _ _ _ _ _ (xs γ) zero_is_central] at sum_bounded_by_next_growth
    simp only [mul_zero, zero_mul, sub_zero, Matrix.zero_mul, zero_smul, add_zero, neg_zero] at sum_bounded_by_next_growth
    obtain ⟨_, implies_four_properties⟩ := F.membership_transfer_to_second_set (m s hs _) sum_bounded_by_next_growth
    exact F.zero_parameter_membership (m s hs _) implies_four_properties
  · obtain ⟨one_le_y_x, y2⟩ := equivariance_of_embedding F.choice_q_H_pi_bound (π true (1 * R * 1⁻¹)) subgroup_finiteness_property_base.1
    have h_zero_set_cover : coord_is_special ℝ (π true (1 * R * 1⁻¹)) - 1 ∈ real_span_lie 𝒰 := rational_to_field_rep_compatibility (K := ℝ) _ ▸ toR_maps_lie_into_integral_form (u1.ge (Submodule.subset_span ⟨1, rfl⟩))
    have def_delta_weighted_term := neg_mem (ad_L_bracket_in_submodule subgroup_finiteness_property_base.2.2 _ h_zero_set_cover)
    rw [neg_sub] at def_delta_weighted_term
    refine ⟨_, ⟨one_le_y_x, integral_form_monotone matrix_left_inverse (product_in_ideal_level_two ?_)⟩, fun h => minimum_exponential_sum_implies_zero_derivative ?_⟩
    · rw [y2, (unit_factor_two (gamma_nilpotent_sq 1) _).2]
      exact add_mem (nsmul_mem def_delta_weighted_term 2) (lie_bracket_span_closure (fun _ a _ b => ad_real_span_closure a b) _ h_zero_set_cover _ def_delta_weighted_term)
    · rw [h, conjugate_by_gamma_group_action_analytic_solution] at y2
      have h_self_of_nhds_2 := (trace_inequality_for_commuting_element F.l1 subgroup_finiteness_property_base.1 (z := coord_is_special ℝ (π true (1 * R * 1⁻¹)) - 1) (by
        have i := gamma_matrix_norm_inverse_left (R := ℝ) (π true (1 * R * 1⁻¹))
        generalize coord_is_special ℝ (π true (1 * R * 1⁻¹))⁻¹ = t' at y2 i
        generalize coord_is_special ℝ (π true (1 * R * 1⁻¹)) = t at y2 i
        linear_combination (norm := noncomm_ring) -(y2 * t) - t * cast_to_complex (delta_i (s true)) * i)).2 (by
          rw [eq_neg_of_add_eq_zero_left (element_is_positive choice_cp_log_q_bound subgroup_finiteness_property_base.2.1 h_zero_set_cover), neg_mul, mul_assoc (J (Fin g) ℝ), gamma_nilpotent_sq]; simp)
      rw [← rational_to_field_rep_compatibility, ← map_zero_matrix] at h_self_of_nhds_2
      rw [sum_of_coefficients]; simpa using map_injective_matrix h_self_of_nhds_2
theorem lie_algebra_reduction_normalizer_conclusion (F : period_domain_seminorm_axiom_bundle) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (red : N.reduction_main_conjunction) (stabilizer_axioms : stabilizer_classification_axioms) (ms : lie_algebra_integral_approximation) (auxiliary_integral_basis_result : lie_algebra_dual_basis_bound) (bounded_integer_linear_systems_result : linear_diophantine_approximation_bound) : representation_normalizer_conclusion :=
  fun g r R₀ hB₀ hg₀ hr₀ => by
  obtain ⟨c₀, hc, hc₀, red⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀⁻¹ ≤ approximation_growth_bounds.E 1 R₀ ∧ ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c₀ (multiplicative_action_instance γ.1 τ) :=
    ⟨1 / N.truncated_composition_in_kernel g, by unfold N.truncated_composition_in_kernel; positivity, by
      rw [one_div, inv_inv]; exact Nat.cast_le.2 (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 0) hB₀ ?_) (by norm_num); unfold N.truncated_composition_in_kernel; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide)),
      fun τ h => ((red g).1 τ h).imp fun _ => (red g).2 _⟩
  obtain ⟨c, h_bound_32, e0⟩ := unipotent_element_existence F choice_cp_log_q_bound le_H_plus_one_times_pi galois_gl_finite_fiber_3 stabilizer_axioms ms auxiliary_integral_basis_result bounded_integer_linear_systems_result g r hc R₀ hB₀ hg₀ hr₀ hc₀
  refine ⟨c, h_bound_32, fun G _ ρ π 𝒯 R N D r1 r2 minimum_exponential_sum_implies_zero_derivative a ha sz ad s hs nu => ?_⟩
  choose α hα hr using fun j => (F.ad_J_is_idempotent_cubed g r).2.2.2.2.2.2 c₀ red (a j) (D.mem a ha j)
  obtain ⟨π', D'⟩ := F.factorization_lift_existence D hα
  obtain ⟨δ, d1, -, -, D4_vec_mul_injective⟩ := F.bound_two_a hα
  have c := F.galois_action_on_larger_subalgebra (𝔲 := ⊥) (F.prod_additive (D.mem a ha)).1 d1
  rw [D4_vec_mul_injective a (D.mem a ha)] at c
  have e : ∀ x : multiplicative_submultiplicative (g + r), omega_is_good (x.1 - 1) = coord_is_special ℚ x - 1 := fun x => by
    have := map_sub (Int.castRingHom ℚ).mapMatrix x.1 1
    rw [map_one] at this; exact this
  have conditional_select : good_data 0 (coord_is_special ℚ (ρ true R) - 1) := ⟨by
    have h := congrArg (Int.castRingHom ℚ).mapMatrix r2
    rw [map_add, map_mul, map_mul, map_zero, show (Int.castRingHom ℚ).mapMatrix (J _ ℤ) = J _ ℚ by
      ext (i | i) (j | j) <;> simp [J, one_apply]] at h
    rw [← e]; exact h, by rw [sub_mul, unit_mul_R (D.h_fixes_low_vectors true R).1]; simp⟩
  obtain ⟨N', n1, shift_two⟩ := e0 G _ π' _ R N D' (by
      rw [conjugation_formula_group_action_estimates, ← group_rep_minus_one_conjugation, ← group_action_mul_linear, ← e, ← number_theoretic_transfer.G.int_to_rat_mul, r1, show omega_is_good 0 = 0 from Matrix.map_zero _ Int.cast_zero,
        conjugation_map_zero]) (by rw [conjugation_formula_group_action_estimates, ← group_rep_minus_one_conjugation]; exact action_preserves_isotropic _ _ conditional_select.1) (fun h => minimum_exponential_sum_implies_zero_derivative (by
      obtain ⟨α₀, e0⟩ := F.exists_preimage_under_projection_cartan_decomposition_and_conjugation_properties (hα true)
      rw [conjugation_formula_group_action_estimates, ← group_rep_minus_one_conjugation, map_compatible_with_action conditional_select (hα true) e0] at h
      have := congrArg (conjugate_by_gamma_group_action_analytic_solution ℚ α₀⁻¹) h
      rw [group_action_inv_right, conjugation_map_zero, ← e] at this
      rw [← sub_eq_zero, ← truncation_preserves_one (r := r)]
      ext i j
      exact Int.cast_eq_zero.1 (congrFun (congrFun this i) j))) _ ⟨a, ha, rfl⟩ hr ((F.transpose_2 d1 c).1 _ sz)
    (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (theta_series_lie_algebra.good_sequence_properties _) (D4_vec_mul_injective P (D.mem P hP))).mp (((F.transpose_2 d1 c).2 _).2 (ad P hP)))
    _ ⟨s, hs, rfl⟩ fun γ => by
      rw [conjugation_formula_group_action_estimates, ← group_rep_minus_one_conjugation]
      refine (mem_lie_iff_algebra_map (F.galois_action_on_larger_subalgebra (D.mem s hs true) (hα true)) _).1 (F.normalizer_implies_membership (D.mem s hs true) sub_object_satisfies_condition
        (iff_decomposition.2 ⟨0, ?_⟩) (e _ ▸ nu γ))
      rw [map_mul, map_mul, map_inv, ← group_rep_minus_one_conjugation]; exact conditional_select.local_data_structure_p_adic_valuation_galois_2 (D.h_fixes_low_vectors true γ).1
  exact ⟨α true, N', hα true, by exact_mod_cast n1, shift_two⟩
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem submodule_floor_bound_result (F : period_domain_seminorm_axiom_bundle) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (stabilizer_axioms : stabilizer_classification_axioms) : submodule_floor_bound := fun g r R₀ hB₀ hg₀ _ => by
  have h_degree_bound_37 := good_triples_height.R.card_fintype_bounded_by_E hB₀ hg₀
  obtain ⟨c, c_exists, hc⟩ := good_triples_height.R.exists_power_bound ((Fintype.card (fin_g_coproduct g) + 2) ^ 10) (2 * 10)
  refine ⟨c, (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 1) hB₀ ?_) (by norm_num); rw [c_exists]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide)),
    fun X 𝔲 u T h ⟨γ, N, hγ, hN, e, 𝔨, B, v₀, triangular_action_conditions, e1, e2, _, bv, sk, s1, s2, matrix_right_inverse, matrix_left_inverse, over_matrix_identity, boolean_component_weight, w_of_EE_identity, w_of_WEx_identity⟩ => ?_⟩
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
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem existence_bounded_diophantine_approximant (scaled_sum_in_span : number_theoretic_transfer.conjugation_span_bound_number_theoretic_transfer_3) (gp : bounded_coefficient_integer_solution) (G R₀ : ℕ) (hB₀ : approximation_growth_bounds.growth_param_conditions R₀) (hg₀ : G ≤ R₀) : ∃ c : ℕ, c ≤ approximation_growth_bounds.E 5 R₀ ∧
    ∀ (Γ : Type) [Group Γ] (σ σ' : Γ →* multiplicative_submultiplicative G) (α α' : multiplicative_submultiplicative G) (A : Set Γ)
    (y : indexed_function G ℤ) (K : ℕ) (B : ℝ), Submonoid.closure A = ⊤ → (∀ γ, approx_mod_integer 4 (σ γ).1 1) → (∀ γ, approx_mod_integer 4 (σ' γ).1 1) → 2 ≤ B →
    shift_le_out B (kronecker_conjugation_matrix α * y * kronecker_conjugation_matrix α'⁻¹) → number_theoretic_transfer.approx_condition_A (conjugated_representation α σ) A B → number_theoretic_transfer.approx_condition_A (conjugated_representation α' σ') A B → ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧
      (sc_reaches_class : ℝ) ≤ B ^ (K + 2) ^ c ∧ bounded_separated_set_def K c sc_reaches_class fun γ => kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹ := by
  obtain ⟨c₃, subspace_preservation, scaled_sum_in_span⟩ := scaled_sum_in_span G R₀ hB₀ hg₀
  obtain ⟨c₄, h_gp_exists, gp⟩ := gp ((fin_g_coproduct G × fin_g_coproduct G) × (fin_g_coproduct G × fin_g_coproduct G)) _ (hB₀.E 1) (good_triples_height.R.card_double_product_bounded_by_E hB₀ hg₀)
  rw [approximation_growth_bounds.E_add_cancel] at h_gp_exists
  refine ⟨c₃ + 1 + c₄, (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 4) hB₀ ?_) (by norm_num); repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide)),
    fun Γ _ σ σ' α α' A y K B gen f f' hB hy s s' => ?_⟩
  obtain ⟨b, -⟩ := scaled_sum_in_span Γ _ _ A _ _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  let e : indexed_function G ℤ →+ ((fin_g_coproduct G × fin_g_coproduct G) × (fin_g_coproduct G × fin_g_coproduct G) → ℤ) := AddMonoidHom.mk' (fun y q => y q.1 q.2) fun _ _ => rfl
  let e' : ((fin_g_coproduct G × fin_g_coproduct G) × (fin_g_coproduct G × fin_g_coproduct G) → ℤ) →+ indexed_function G ℤ :=
    AddMonoidHom.mk' (fun y => of fun a b => y (a, b)) fun _ _ => rfl
  have z : ∀ γ, kronecker_conjugation_matrix (conjugated_representation α σ γ) * (kronecker_conjugation_matrix α * y * kronecker_conjugation_matrix α'⁻¹) * kronecker_conjugation_matrix (conjugated_representation α' σ' γ)⁻¹ =
      kronecker_conjugation_matrix α * (kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹) * kronecker_conjugation_matrix α'⁻¹ := fun γ => by
    rw [conjugation_formula_group_action_estimates, conjugation_formula_group_action_estimates, _root_.conj_inv, matrix_rep_mul_group_action_estimates, matrix_rep_mul_group_action_estimates, matrix_rep_mul_group_action_estimates, matrix_rep_mul_group_action_estimates]
    linear_combination (norm := noncomm_ring) kronecker_conjugation_matrix α * kronecker_conjugation_matrix (σ γ) * matrix_rep_inv_left α * y * kronecker_conjugation_matrix α'⁻¹ * kronecker_conjugation_matrix α' * kronecker_conjugation_matrix (σ' γ)⁻¹ * kronecker_conjugation_matrix α'⁻¹
      + kronecker_conjugation_matrix α * kronecker_conjugation_matrix (σ γ) * y * matrix_rep_inv_left α' * kronecker_conjugation_matrix (σ' γ)⁻¹ * kronecker_conjugation_matrix α'⁻¹
  obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := gp Γ (fun γ => e (kronecker_conjugation_matrix (conjugated_representation α σ γ) * (kronecker_conjugation_matrix α * y * kronecker_conjugation_matrix α'⁻¹) * kronecker_conjugation_matrix (conjugated_representation α' σ' γ)⁻¹)) A K
    (B ^ (c₃ + 1)) gen (fun γ => by
      obtain ⟨M, h⟩ := twisted_product_property (conjugated_representation α σ) (conjugated_representation α' σ') (fun γ => conjugation_preserves_pairing α (f γ)) (fun γ => conjugation_preserves_pairing α' (f' γ))
        (kronecker_conjugation_matrix α * y * kronecker_conjugation_matrix α'⁻¹) γ
      exact ⟨e.comp (M.comp e'), fun δ => congrArg e (h δ)⟩) (hB.trans (power_ge_self hB _)) fun k γ hw i =>
      ((b k γ hw).1 i.1 i.2).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  have inv_gamma_mul_eq_one : ∀ x, kronecker_conjugation_matrix α⁻¹ * (kronecker_conjugation_matrix α * x * kronecker_conjugation_matrix α'⁻¹) * kronecker_conjugation_matrix α' = x := fun x => by
    linear_combination (norm := noncomm_ring) matrix_rep_inv_left α * x * kronecker_conjugation_matrix α'⁻¹ * kronecker_conjugation_matrix α' + x * matrix_rep_inv_left α'
  refine ⟨sc_reaches_class, n1, shift_two.trans ?_, fun l hl hd φ ⟨γ, h⟩ => ?_⟩
  · rw [← pow_mul, pow_add (K + 2)]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  · simp only [z] at degree_triple
    have := degree_triple l hl hd (φ.comp (((AddMonoidHom.mulRight (kronecker_conjugation_matrix α')).comp (AddMonoidHom.mulLeft (kronecker_conjugation_matrix α⁻¹))).comp e'))
    obtain ⟨j, k⟩ := this.resolve_left fun k => h ((congrArg φ (inv_gamma_mul_eq_one _)).symm.trans (k γ))
    refine ⟨j, monotone_in_c_predicate (fun γ ⟨γ', s, matrix_right_inverse, matrix_left_inverse⟩ => ⟨γ', s, fun i => ?_, matrix_left_inverse.trans (congrArg φ (inv_gamma_mul_eq_one _)).symm.dvd⟩) (by omega) k⟩
    have := det_divisible_left_mul (det_divisible_right_mul (kronecker_conjugation_matrix α) matrix_right_inverse) (kronecker_conjugation_matrix α'⁻¹) i.1 i.2
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
theorem secondary_group_result (F : period_domain_seminorm_axiom_bundle) (m_divisible_by_three : pade_approximation_main) (scaled_sum_in_span : number_theoretic_transfer.conjugation_span_bound_number_theoretic_transfer_3) (gp : bounded_coefficient_integer_solution) (e1 : group_representation_closure_property) (e2 : representation_normalizer_conclusion) (top_level_sigma_equals_base : mv_polynomial_solution_with_conjugation) : mv_polynomial_prime_divisibility_solution :=
  fun g r M c₀ d _ R₀ hB₀ hg₀ hr₀ h_continuous_bound hc₀ hd₀ => by
  obtain ⟨c₁, weight_equiv_neg, top_level_sigma_equals_base⟩ := top_level_sigma_equals_base g r c₀ d R₀ hB₀ hg₀ hr₀ hc₀ hd₀
  obtain ⟨c₂, beta_prop, few_optimal_unfold⟩ := existence_bounded_diophantine_approximant scaled_sum_in_span gp (g + r) _ (hB₀.E 1) (good_triples_height.R.sum_k_n_le_F_R hB₀ hg₀ hr₀)
  rw [approximation_growth_bounds.E_add_cancel] at beta_prop
  obtain ⟨c₃, subspace_preservation, e2⟩ := e2 g r R₀ hB₀ hg₀ hr₀
  obtain ⟨c₄, h_power_bound_3, pb⟩ := approximation_growth_bounds.exists_nat_ceil_dominates_power 3 (c₁ + c₂ + 1)
  refine ⟨c₁ + c₂ + (c₁ + 2) * c₃ + c₄, (by refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 40) hB₀ ?_) (by norm_num); rw [h_power_bound_3, Nat.ceil_ofNat]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.max) | (apply approximation_growth_bounds.Le.self_2; decide)),
    fun X hX => ?_⟩
  obtain ⟨B, h_box_exists, e1⟩ := e1 g r M (2 ^ X ^ c₁) (R₀ + 2 ^ X ^ c₁) (hB₀.mono (Nat.le_add_right _ _)) (le_add_right hg₀)
    (le_add_right hr₀) (le_add_right h_continuous_bound) (Nat.le_add_left _ _)
  refine ⟨B, good_triples_height.R.shift (hB₀.E 42) (approximation_growth_bounds.E_geq_R_monotone_lower_bound _ _) (approximation_growth_bounds.up weight_equiv_neg) le_rfl h_box_exists, fun e _ h S Γ ρ hd matrix_map_subtype => ?_⟩
  clear h_box_exists weight_equiv_neg beta_prop subspace_preservation h_power_bound_3
  obtain ⟨s, y, n, β, affine_transform, T, π, A, α, sum_of_coefficients, D, gen, bound_iterated, k_leq_R_bound, a, ha, s1, s2, ad⟩ := top_level_sigma_equals_base X e h S Γ ρ hX hd matrix_map_subtype
  refine ⟨s, y, n, β, affine_transform, T, sum_of_coefficients, fun K κ t => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hE : (2 : ℝ) ≤ 2 ^ X ^ c₁ := le_self_pow₀ (by norm_num) (by positivity)
  have lie_adj_intertwining : (2 : ℝ) ^ X ^ c₁ ≤ (2 ^ X ^ c₁) ^ 3 := power_ge_self hE 2
  have bracket_mul_vec_commute_phi : ∀ j γ, approx_mod_integer 4 (ρ j γ).1 1 := fun j γ p q => by
    have := (matrix_map_subtype.grp γ).2.1 (block_index_injection j p) (block_index_injection j q)
    rw [(matrix_map_subtype.grp γ).1, ← map_one_lie_subalgebra_constructions_and_rational_maps_3] at this
    change _ ∣ (block_extract_lower_right j j (block_diag fun j => (ρ j γ).1) - block_extract_lower_right j j (block_diag fun _ => 1) : matrix_over (g + r) ℤ) p q at this
    rwa [block_diag_extract, block_diag_extract, if_pos rfl, if_pos rfl] at this
  have sh : ∀ j, number_theoretic_transfer.approx_condition_A (conjugated_representation (α j) (ρ j)) A ((2 ^ X ^ c₁) ^ 3) := fun j γ k =>
    ⟨bound_mono_real ((bound_iterated j).2 γ (.inl k)).1 lie_adj_intertwining, bound_mono_real (inv_closed_in ((bound_iterated j).2 γ (.inl k)).1) lie_adj_intertwining⟩
  have hW : (1 : ℝ) ≤ ((2 ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have property_C_monotone : ((((2 : ℝ) ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂) ^ n ≤ Real.exp ((X + K) ^ (c₁ + c₂ + (c₁ + 2) * c₃ + c₄)) := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have := sum_of_coefficients.card
    simp only [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    refine Real.exp_le_exp.2 (le_trans ?_ ((pb _ (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c₄ _))))
    push_cast
    calc _ ≤ ((X : ℝ) + K) ^ c₁ * 3 * (X + K) ^ c₂ * (X + K) := by
          have h1 : (X : ℝ) ≤ X + K := by linarith
          have h2 : (K : ℝ) + 2 ≤ X + K := by linarith
          have h3 : (n : ℝ) ≤ X + K := by linarith
          gcongr
      _ = _ := by ring
  have hα := fun j => (bound_iterated j).1
  rcases t with t | t
  · obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := finite_sum_in_next_level hW (fun i => special_point_condition ρ (fun u => (β i u).1) (κ i) (T i) (.inl t : padic_matrix_convergence g r M)) _
      fun i ⟨st, b, l1, choice_q_H_pi_bound⟩ => few_optimal_unfold Γ (ρ true) (ρ false) (α true) (α false) A (kronecker_conjugation_matrix (κ i)) K _ gen (bracket_mul_vec_commute_phi _) (bracket_mul_vec_commute_phi _)
        (hE.trans lie_adj_intertwining) (by
          have := k_leq_R_bound i _ b (membership_implies_property_lie_subalgebra_constructions_and_rational_maps st.1) l1 choice_q_H_pi_bound
          rw [← matrix_rep_mul_group_action_estimates, ← matrix_rep_mul_group_action_estimates]
          exact bound_mono_real (entrywise_bound_kronecker this (entrywise_bound_transpose_group_action_estimates (inv_closed_in this))) (uniform_ball hE).1) (sh _) (sh _)
    refine ⟨sc_reaches_class, n1, shift_two.trans property_C_monotone, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    refine (degree_triple (fun L z => ∀ A, omega_is_good A ∈ lie_subalgebra_construction 𝔲 (coordinate_growth_bound false p.2.1) → ∃ B, omega_is_good B ∈ lie_subalgebra_construction 𝔲 (coordinate_growth_bound true p.2.1) ∧ approx_mod_integer L (primrec_fst_of_tuple z A) B)
      (fun i ⟨st, b, l1, choice_q_H_pi_bound⟩ => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i commutator_x => monotone_in_c_predicate
        (fun γ ⟨γ', ⟨s, _, s1, s2⟩, hh⟩ => ⟨γ', 1, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i commutator_x)⟩
    · by_contra ne
      have matrix_conjugate : ∀ γ, matrix_quadratic_form_bounds.compatible_data (omega_is_good (ρ true γ * κ i * (ρ false γ)⁻¹).1) (lie_subalgebra_construction 𝔲 (coordinate_growth_bound false p.2.1)) (lie_subalgebra_construction 𝔲 (coordinate_growth_bound true p.2.1)) :=
        fun γ => equal_dim_lie_subalgebra_equality (fun A hA => by_contra fun k => ne ((lie_algebra_weight_divisibility m_divisible_by_three hA (by rwa [action_eq_conjugation])).imp fun φ k =>
          ⟨⟨γ, by rw [← matrix_rep_mul_group_action_estimates, ← matrix_rep_mul_group_action_estimates]; exact k.1⟩, k.2⟩)) rk
      obtain ⟨π', D'⟩ := F.factorization_lift_existence D hα
      obtain ⟨δ, d1, -, -, D4_vec_mul_injective⟩ := F.bound_two_a hα
      have hκ := membership_implies_property_lie_subalgebra_constructions_and_rational_maps st.1
      have m := D.mem _ ⟨p, hp, rfl⟩
      have c := F.galois_action_on_larger_subalgebra (𝔲 := ⊥) (F.prod_additive (D.mem a ha)).1 d1
      rw [D4_vec_mul_injective a (D.mem a ha)] at c
      have cl : (fun j => cond j (multiplicative_action_instance (κ i).1 b) b) ∈ closure (p_prime_in_ring S) :=
        mem_closure_of_tendsto (f := fun x : ℝ => fun j => coordinate_growth_bound j (β i (x * I)).1) (b := atTop)
          (tendsto_pi_nhds.2 (by rintro (_ | _); exacts [l1.2, choice_q_H_pi_bound.2]))
          ((eventually_gt_atTop 0).mono fun x hx => ⟨_, (sum_of_coefficients.commutator_x i).2 _ (by simpa [good_uniformization_hypotheses.bounded_coefficient_condition_bounded_growth_radical] using hx), rfl⟩)
      have := e1 Γ _ π' _ 𝔲 (multiplicative_action_instance (α false).1 b) (α true * κ i * (α false)⁻¹) (X ^ c₁) t D' u
        (units_mul (units_mul (hα _) hκ) (units_inv (hα _))) (by exact_mod_cast k_leq_R_bound i _ b hκ l1 choice_q_H_pi_bound) (F.action_preserves_cartan_and_transforms_image l1.1 (hα _)).1
        (by
          convert F.closure_preserved_under_map hα D.mem (by rintro (_ | _); exacts [l1.1, choice_q_H_pi_bound.1]) cl using 1
          funext j; cases j
          · rfl
          · change multiplicative_action_instance _ (multiplicative_action_instance _ _) = multiplicative_action_instance _ (multiplicative_action_instance _ _)
            rw [← F.action_is_composition_cartan_decomposition_and_conjugation_properties l1.1 (units_mul (units_mul (hα _) hκ) (units_inv (hα _))) (hα _), inv_mul_cancel_right,
              F.action_is_composition_cartan_decomposition_and_conjugation_properties l1.1 (hα _) hκ]) _ ⟨a, ha, rfl⟩ ((F.transpose_2 d1 c).1 _ s1) s2
        (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (theta_series_lie_algebra.good_sequence_properties _) (D4_vec_mul_injective P (D.mem P hP))).mp (((F.transpose_2 d1 c).2 _).2 (ad P hP))) _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        (fun γ => by
          refine conjugation_map_apply (conj_map_sylvester (conj_map_sylvester (F.galois_action_on_larger_subalgebra (m true) (hα true)) (matrix_conjugate γ)) (ad_action_inverse (F.galois_action_on_larger_subalgebra (m false) (hα false)))) ?_
          simp only [conjugation_formula_group_action_estimates]; group) α hα
        (by rw [show (α true)⁻¹ * (α true * κ i * (α false)⁻¹) * α false = κ i by group]; exact st.1)
      simp only [map_submodule_by_linear, F.action_inverse_compose_id (m _) (hα _)] at this
      obtain ⟨⟨𝔮, N, q_bracket_bound, pm_identity⟩, ev_negation_identity⟩ := this
      exact no ⟨⟨𝔮, N, q_bracket_bound.trans (by rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)), pm_identity⟩, ev_negation_identity⟩
    · rw [s1 rfl, one_smul] at s2
      simp only [one_smul, ← matrix_rep_mul_group_action_estimates]
      exact difference_divisibility_lie_subalgebra_constructions_and_rational_maps s2
    · have := det_divisible_left_mul k.2 ((ρ true γ' * κ i * (ρ false γ')⁻¹)⁻¹).1
      simp only [volume_bound_measure] at this
      rw [sub_mul, mul_assoc B, inv_mul_cancel_left_2, mul_one] at this
      simp only [← matrix_rep_mul_group_action_estimates, conjugation_over_int]
      exact this
  · obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := finite_sum_in_next_level hW (fun i => special_point_condition ρ (fun u => (β i u).1) (κ i) (T i) (.inr t : padic_matrix_convergence g r M)) _
      fun i _ => few_optimal_unfold Γ (ρ true) (ρ true) (α true) (α true) A (commutator_kronecker ((ρ true (T i)).1 - 1)) K _ gen (bracket_mul_vec_commute_phi _) (bracket_mul_vec_commute_phi _)
        (hE.trans lie_adj_intertwining) (by
          rw [conjugation_commutes_with_embedding, mul_sub, sub_mul, mul_one, inv_mul_cancel_left_2]
          exact bound_mono_real (entrywise_bound_triangle_ineq (entrywise_bound_sub_group_action_estimates ((bound_iterated true).2 _ (.inr ⟨i, rfl⟩)).1 norm_bound_identity)) (uniform_ball hE).2) (sh _) (sh _)
    refine ⟨sc_reaches_class, n1, shift_two.trans property_C_monotone, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    simp only [conjugate_minus_one_identity] at degree_triple
    refine (degree_triple (fun L z => ∀ A, omega_is_good A ∈ lie_subalgebra_construction (symmetric_submodule r) (coordinate_growth_bound true p.2.1) → ∃ B, omega_is_good B ∈ lie_subalgebra_construction (symmetric_submodule r) (coordinate_growth_bound true p.2.1) ∧
      approx_mod_integer L (primrec_fst_of_tuple z A) B) (fun i commutator_x => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i commutator_x => monotone_in_c_predicate
        (fun γ ⟨γ', ⟨s, _, _, s2⟩, hh⟩ => ⟨γ', s, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i commutator_x)⟩
    · by_contra ne
      obtain ⟨γ, N, q_bracket_bound, pm_identity, ev_negation_identity⟩ := e2 Γ ρ π _ (T i) _ D (sum_of_coefficients.teichm_ller_lift i true).1 (sum_of_coefficients.teichm_ller_lift i true).2 commutator_x a ha s1 ad _ ⟨p, hp, rfl⟩
        fun γ => normalizer_iff_bracket_in_subalgebra.2 fun A hA => by_contra fun k => ne ((lie_algebra_weight_divisibility m_divisible_by_three (z := commutator_kronecker ((ρ true (γ * T i * γ⁻¹)).1 - 1)) hA (by
          rwa [show Matrix.map _ (Int.cast : ℤ → ℚ) = _ from polar_map_commutes (Int.castRingHom ℚ) _, lin_map_commutator])).imp
            fun φ k => ⟨⟨γ, k.1⟩, k.2⟩)
      refine no ⟨γ, N, q_bracket_bound, pm_identity.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith)
        (show (c₁ + 2) * c₃ ≤ _ by omega))), ev_negation_identity⟩
      have h5 : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
      have reduction_coordinate_height_dichotomy : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      rw [pow_mul, pow_add, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · rw [← polar_smul_x, ← polar_sub]; exact property_preserved_under_map_lie_subalgebra_constructions_and_rational_maps s2
    · rw [lin_map_commutator]; exact k.2
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
end
