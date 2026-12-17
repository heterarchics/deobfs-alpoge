import Proofs.pair_triple_doubling
import Proofs.bounded_field_degree_2
import Proofs.p_adic_frobenius_lift
import Proofs.adic_complete_predicate
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix
open frobenius_lift_framework (graded_structure)
variable {n l p N M : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : sq_matrix n A} {Z : vec_2 n A} {φ : A →+* A}
namespace hypothesis_structure_nonzero_weights
variable (E : hypothesis_structure_nonzero_weights H μ A)
include E
end hypothesis_structure_nonzero_weights
theorem opaque_theorem_12 (embed_to_r_vector : power_series_ring_properties) : level_three_pair_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.prime_bounded_dot_product_condition.up ( generic_predicate_from_adic_complete fun p n _ H μ Λ _ hp _ E A _ φ N G G' γ P a => by
  have E := E A _ P.2 (Ideal.mem_span_singleton_self _)
  refine ⟨E.pair_doubling_exponent a, fun k _ h => ⟨cancel_2 h (regular_det_of_regular_p P.1 a.up), (relation_mul_limit_integral_valuation · h)⟩, ?_⟩
  rintro m ψ _ galois_group_eq _ w ⟨g₀, α, α', β, β', rfl, h, e1, e2, rfl, g_inverse_lipschitz, rfl⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at h
  obtain ⟨⟨a1, one_le_I_one⟩, ⟨a2, one_le_two_pow_nat⟩, ⟨a3, positive_definite_preserved_by⟩, a_le_t_minus_invR_times_J_with_Q, k_times_Co_le⟩ := h
  obtain ⟨⟨g, b, e⟩, g', b', rfl⟩ := a.wn
  obtain rfl := regular_element_cancellation_weight_support_and_adic_conditions P.1 e
  have o : ∀ M : sq_matrix n A, (M.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* A) = M := fun M => rfl
  have eventually_property_c_at_top := phi_galois_ring_map_compat a.mapped_G_satisfies_condition MvPowerSeries.C (RingHom.ext w.2.2.2)
  have bounded_height_and_index_main_implication := congrArg (·.map ψ) e2
  have nonzero_weight_existence_main_implication_chains_2 := congrArg (·.map MvPowerSeries.constantCoeff) g_inverse_lipschitz
  simp only [commutes_with_all_tovs, Matrix.map_mul, map_weight_support_and_adic_conditions_4, o, one_le_two_pow_nat, k_times_Co_le, mul_one] at g_inverse_lipschitz eventually_property_c_at_top bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2
  refine ⟨⟨⟨⟨_, bounded_mul_F (bounded_mul_F (action_inverse_id (map_weight_support_and_adic_conditions_3 a3 ψ)) (map_weight_support_and_adic_conditions_3 b _)) a1, rfl⟩, _, bounded_mul_F (bounded_mul_F (map_weight_support_and_adic_conditions_3 b' MvPowerSeries.C) a2) (action_inverse_id a_le_t_minus_invR_times_J_with_Q), ?_⟩,
    by simpa using additive_weight_support_and_adic_conditions (zero_case_weight_support_and_adic_conditions (p := p) a_le_t_minus_invR_times_J_with_Q) (matrix_condition_map_ring_hom a.up _), ?_⟩, ?_, nonzero_weight_existence_main_implication_chains_2, by rw [Matrix.map_mul, k_times_Co_le, o, one_mul]⟩
  · rw [← mul_assoc, ← mul_assoc, ← g_inverse_lipschitz, mul_nonsing_inv_cancel_right _ _ (bounded_det_F a_le_t_minus_invR_times_J_with_Q)]
  · rw [commutes_with_all_tovs, ← mul_assoc, g_inverse_lipschitz, mul_assoc, e1, ← mul_assoc, eventually_property_c_at_top, Matrix.map_mul, ← mul_assoc _ (weight_condition_commute_frobenius p H μ _) (_ * α), mul_assoc (β'.map ψ),
      bounded_height_and_index_main_implication, mul_assoc _ (β.map ψ), mul_assoc (β.map ψ)⁻¹, mul_nonsing_inv_cancel_left _ _ (bounded_det_F (map_weight_support_and_adic_conditions_3 a3 ψ))]
    simp only [mul_assoc]
  · have : (β.map ψ).map MvPowerSeries.constantCoeff = 1 := by
      rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← positive_definite_preserved_by]
      exact Matrix.ext fun i j => DFunLike.congr_fun (constant_coeff_comp_commute embed_to_r_vector hp w) _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_weight_support_and_adic_conditions_4, inv_map_ring_hom (bounded_det_F (map_weight_support_and_adic_conditions_3 a3 ψ)), this, inv_one, one_mul, o, one_le_I_one, mul_one])
theorem lifting_property_level_3 : level_3_lifting_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.prime_bounded_dot_product_condition.up ( generic_predicate_from_adic_complete fun p n _ H μ Λ _ _ _ E B _ φ N G G' Γ P l r a u u' => by
  have E := E B _ P.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨k, g, matrix_right_inverse, matrix_left_inverse, g1, g2, c⟩ := E.lift_is_valuation P φ a.wn.1 u
  obtain ⟨k', g', k1', action_intertwines_real, modular_existence_of_good_triple, h_mul_le_mul_20, c'⟩ := E.lift_is_valuation P φ a.wn.2 u'
  have b : Pair p H μ Λ φ N _ _ (k' * Γ * k⁻¹) := ⟨⟨⟨g, g1, rfl⟩, g', modular_existence_of_good_triple, rfl⟩, conjugation_weight_support_and_adic_conditions k1' a.up (action_inverse_id matrix_right_inverse),
    sandwich_mul_distrib (phi_galois_inverse c (bounded_det_F matrix_right_inverse)) (sandwich_mul_distrib a.mapped_G_satisfies_condition c')⟩
  have e0 : exponent_q_P φ (weight_condition_commute_frobenius p H μ B * g) (k' * Γ * k⁻¹) N * k = k'.map (φ ^ N : B →+* B) * exponent_q_P φ G Γ N := by
    rw [exponent_q_P, exponent_q_P, mul_assoc, phi_galois_cocycle_identity c, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (bounded_det_F matrix_right_inverse),
      Matrix.map_mul, mul_assoc]
  generalize k' * Γ * k⁻¹ = Δ at b e0
  obtain ⟨V, v, hV⟩ : ∃ V, main_arithmetic_geometry_results H μ Λ V ∧ Δ *ᵥ E.h = (p : B) ^ N • E.h + V :=
    ⟨_, E.triple_vec_difference_divisibility P.1 b.up (E.indicator_energy_bound P modular_existence_of_good_triple g2 h_mul_le_mul_20 b.mapped_G_satisfies_condition (bounded_det_F g1)), (add_sub_cancel _ _).symm⟩
  obtain ⟨Y, -, y⟩ := E.approximate_function P.1 g1 g2
  obtain ⟨Y', -, y'⟩ := E.approximate_function P.1 modular_existence_of_good_triple h_mul_le_mul_20
  have e := congrArg (· *ᵥ E.h) b.mapped_G_satisfies_condition
  have y := y 1 0 fun _ e => (e rfl).elim
  have hφ : Δ.map φ *ᵥ E.h = (p : B) ^ N • E.h + φ ∘ V := by
    rw [← E.h_base_change φ E, phi_mul_vec_compat, hV]; ext i; simp
  rw [one_smul, add_zero] at y
  simp only [← mulVec_mulVec E.h (_ * g'), ← mulVec_mulVec E.h (Δ.map φ)] at e
  rw [hV, y' _ _ v, y, mulVec_add, mulVec_smul, mulVec_smul, hφ] at e
  choose W hW using fun i => truncated_composition_in_kernel l r (a := V i) ⟨((p : B) ^ N • Y' + g' *ᵥ V) i - (Δ.map φ *ᵥ ((1 : B) • Y + g *ᵥ 0)) i, P.1.left (by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination -this)⟩
  have it : ∀ j ≤ N, ∃ X, main_arithmetic_geometry_results H μ Λ X ∧ iterate_map_multiply φ (weight_condition_commute_frobenius p H μ B * g') j *ᵥ Δ *ᵥ E.h = (p : B) ^ (N + j) • E.h + (p : B) ^ (2 * j + 1) • X :=
    fun j => by
    induction j with
    | zero => exact fun _ => ⟨W, fun i z => v i fun q => z (P.1.left.mul_left_eq_zero_iff.1 ((hW i).symm.trans q)), by
        rw [iterate_map_multiply, one_mulVec, hV, show V = (p : B) • W from funext hW]; simp⟩
    | succ j ih =>
      intro h
      obtain ⟨X, x, e⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨Y, one_le_y_x, y⟩ := E.approximate_function P.1 (map_weight_support_and_adic_conditions_3 modular_existence_of_good_triple (φ ^ j)) (quotient_ker_map_first h_mul_le_mul_20 _)
      refine ⟨_, vector_weight_support.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (vector_weight_support.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) one_le_y_x ((p : B) ^ d)) (E.triple_mul_closure (map_weight_support_and_adic_conditions_3 modular_existence_of_good_triple (φ ^ j)) (quotient_ker_map_first h_mul_le_mul_20 _) x), ?_⟩
      rw [phi_galois_succ_decomposition, ← mulVec_mulVec, e, Matrix.map_mul, map_weight_support_and_adic_conditions_4, y _ _ (vector_weight_support.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x _), mulVec_smul]
      module
  obtain ⟨X, x, e⟩ := it N le_rfl
  have x' := vector_weight_support.neg_2 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x
  have x'' := vector_weight_support.smul x' (p : B)
  rw [mulVec_mulVec, phi_galois_cocycle_identity b.mapped_G_satisfies_condition, ← exponent_q_P] at e
  have U := (additive_weight_support_and_adic_conditions (zero_case_weight_support_and_adic_conditions (E.ex_mul_vec_eq_id x'')) (E.pair_doubling_exponent b).up).1 E.h
  rw [← mulVec_mulVec, e, mulVec_add, mulVec_smul, mulVec_smul, E.ex_mul_vec_add_shift x'', E.ex_properties x'' x,
    show _ • (E.h + _) + _ = (p : B) ^ (0 + 2 * N) • E.h by module, L.ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc, E.ad_h_maps_to_mu] at U
  refine E.left P.1 (twisted_discriminant P) (map_weight_support_and_adic_conditions_3 k1' (φ ^ N)) (quotient_ker_map_first action_intertwines_real _) x' ?_
  rw [← e0, ← mul_assoc]
  refine relation_mul_limit_integral_valuation (fun i j h => ?_) matrix_left_inverse
  have := congrFun₂ (regular_scalar_cancellation (P.1.pow _) U) i j
  obtain ⟨a1, a2⟩ := abs_le.1 (E.w i)
  obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := abs_le.1 (E.w j)
  rw [weight_diagonal_matrix, mul_diagonal, diagonal_mul] at this
  generalize (ex H _ * exponent_q_P φ _ Δ N : sq_matrix n B) i j = z at *
  generalize H.wt i ⬝ᵥ μ = s at *
  generalize H.wt j ⬝ᵥ μ = t at *
  have t2 := E.iterate_R_ge_two
  interval_cases s <;> interval_cases t <;> push_cast at this <;>
    first | linear_combination this | linear_combination Ring.inverse 2 * this - z * t2)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
