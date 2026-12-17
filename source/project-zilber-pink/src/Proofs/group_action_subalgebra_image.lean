import Proofs.graded_weight_factorization
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_ambient_group_axioms
open Matrix Finset basis_good_condition nat_le_mul_class
open L (ad_antisymmetric_simultaneous_diagonalization_lie ad_antisymmetry_lie_algebra_adjoint_properties ad_smul_linear_bilinear_symplectic_bounds ad_zero_simultaneous_diagonalization_lie ad_linear_map_simultaneous_diagonalization_lie)
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T) {e : sq_matrix n K} {s y : vec_2 n K} {i : ℤ}
  {k β : Fin R.m}
variable {R}
variable [CharZero K] (h : good_element_structure_graded_factorization_step R e)
include h
omit h
theorem group_action_preserves_subalgebra_image_graded_factorization_step [fast_growing_bounds_algebraic.T.Sc] (mod_p_ring_hom : main_theorem_statement_weight_decomposition_proximity) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.weight_inclusion := fun n => ⟨n * (2 * (n * n ^ 2).factorial * n), fun c hc L K _ _ T R e μ a d submatrix_2 sl t z o ta a0 idempotent_commutes_with_a complex_norm_bound => by
  have := (mod_p_ring_hom n n L L K T R e e e d d ⟨submatrix_2, submatrix_2, submatrix_2.1, rfl, fun a => (submatrix_2.2.2.1 _ (by rw [mulVec_mulVec, submatrix_2.1])).symm⟩ sl).2.2
  have h : good_element_structure_graded_factorization_step R e := ⟨submatrix_2, sl, ⟨this.1, fun k => (this.2 k).1⟩, fun k => (this.2 k).2.2⟩
  have id : e * e = e ∧ eᵀ * transpose_relation L K = transpose_relation L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0) :=
    ⟨submatrix_2.1, submatrix_2.2.1, fun a w => ⟨submatrix_2.2.2.1 a w, is_rat_of submatrix_2 w⟩⟩
  choose v _ q using (level_c_preservation R ta).1 complex_norm_bound
  obtain ⟨x, commutator_defect_with_ab, u, ex, rational_units_to_U_map, ⟨k, w, h_pi_val_discrete⟩, good_dim⟩ := h.top t z o ta q
  have star_pair_index : ∀ s ∈ T, ∀ (u : Fin R.m → ℤ), (∀ k, R.α k s = u k) → ∀ k, u (R.star_pair_index k) = -u k := fun s t u q k =>
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← q, ← q, ((R.span_covers_top s t).2 k).2])
  by_cases A : ∃ β, e *ᵥ R.z β = R.z β ∧ v β = 0 ∧ u β = 1
  · obtain ⟨β, b, index_three, bound_iterated⟩ := A
    have m := zero_w_in_G_zero R ta (index_three ▸ q β)
    refine ⟨a, x, _, _, False, ⟨⟨id, ⟨idempotent_commutes_with_a, b, b, h.c_i_nonzero (sub_mem commutator_defect_with_ab (h.int_weight_to_lie.1 x commutator_defect_with_ab)) fun k p => by rw [map_sub, h.mulVec_single_diag p commutator_defect_with_ab, sub_self], a0,
      (R.existence_of_commuting_projection β).1⟩, ⟨complex_norm_bound, (level_c_preservation R commutator_defect_with_ab).2 fun k => ⟨_, (rational_units_to_U_map k).1.trans (by norm_num), (rational_units_to_U_map k).2⟩, w_is_grade_zero R ta commutator_defect_with_ab, m, m⟩,
      fun y i j p p1 p2 y0_in_domain_X i0 => ?_, fun _ => zero_w_in_G_zero R commutator_defect_with_ab (bound_iterated ▸ (rational_units_to_U_map β).2), False.elim⟩, ⟨ta, commutator_defect_with_ab, ⟨β, rfl⟩, ⟨β, rfl⟩, .inl ex⟩,
      ta, idempotent_commutes_with_a, a0, complex_norm_bound⟩, fun i y m _ => ⟨fun z => z ▸ m, fun l => wt_subset_lo l m⟩⟩
    obtain ⟨k, w, f⟩ := h.ex ta p p1 y0_in_domain_X i0
    rw [f a ta i _ p1 (q k), f x commutator_defect_with_ab j _ p2 (rational_units_to_U_map k).2]
    exact ⟨(rational_units_to_U_map k).1, fun _ => good_dim k w⟩
  have B : ∀ β, e *ᵥ R.z β = R.z β → v β = 0 → u β = 0 := fun β b index_three => by
    have : u β ≠ 1 := fun z => A ⟨β, b, index_three, z⟩
    have : -u β ≠ 1 := fun z => A ⟨_, (h.star_pair_index β b).1, by rw [star_pair_index a ta v q, index_three, neg_zero], (star_pair_index x commutator_defect_with_ab u (fun k => (rational_units_to_U_map k).2) β).trans z⟩
    have := abs_le.1 (rational_units_to_U_map β).1
    omega
  obtain ⟨β, b, index_three⟩ := h.int_to_real_matrix_map w commutator_defect_with_ab rational_units_to_U_map
  obtain ⟨g, tg, eg, choose_approximation_element_filtration_pair_tov_chain, h_nhds_self⟩ := h.mul commutator_defect_with_ab rational_units_to_U_map
  have N : (0 : ℤ) < (n * n ^ 2).factorial := Int.natCast_pos.2 (Nat.factorial_pos _)
  have g_at_base : g ≠ 0 := fun z => mul_ne_zero N.ne' h_pi_val_discrete (Int.cast_eq_zero.1 ((h_nhds_self k w).symm.trans (by rw [z, map_zero])))
  have b' := h.star_pair_index β b
  have bound_iterated : u (R.star_pair_index β) = 0 := by rw [star_pair_index x commutator_defect_with_ab u fun k => (rational_units_to_U_map k).2, index_three, neg_zero]
  have e_map_i_idempotent : e *ᵥ R.c β = R.c β := commutator_x submatrix_2 b b'.1
  have z0 : ∀ k, e *ᵥ R.z k = R.z k → u k = 0 → R.z k ∈ wt L g 0 := fun k w z => zero_w_in_G_zero R tg (by rw [h_nhds_self k w, z, mul_zero])
  replace choose_approximation_element_filtration_pair_tov_chain := pure_shimura_bounds_composite_structure.bounded_weight_widen choose_approximation_element_filtration_pair_tov_chain hc
  refine ⟨g, R.c β, _, _, True, ⟨⟨id, ⟨eg, b, b'.1, by rw [e_map_i_idempotent, sub_self, ad_zero_simultaneous_diagonalization_lie, zero_mul], g_at_base, (R.existence_of_commuting_projection β).1⟩,
    ⟨choose_approximation_element_filtration_pair_tov_chain, b'.2.1, w_is_grade_zero R tg (c_k_in_T R β), z0 β b index_three, z0 _ b'.1 bound_iterated⟩, fun y i j p p1 p2 y0_in_domain_X i0 => ⟨?_, fun o => (o trivial).elim⟩,
    fun o => (o trivial).elim, fun _ => ⟨e_map_i_idempotent, zero_w_in_G_zero R (c_k_in_T R β) ((R.co β).2.1 ▸ combined_param R β β), zero_w_in_G_zero R (c_k_in_T R β) (by
      rw [combined_param, (matrix_entrywise_analytic_complex_structure_analytic_matrices β β).2, (R.co β).2.1]), rfl, (n * n ^ 2).factorial, fun y i p p1 y0_in_domain_X => or_iff_not_imp_left.2 fun i0 => ?_⟩⟩,
    ⟨tg, c_k_in_T R β, ⟨β, rfl⟩, ⟨_, rfl⟩, .inr e_map_i_idempotent⟩, tg, eg, g_at_base, choose_approximation_element_filtration_pair_tov_chain⟩, fun i y m p => ?_⟩
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 y0_in_domain_X i0
    rw [f g tg i _ p1 (h_nhds_self k w)] at i0
    rw [f _ (c_k_in_T R β) j _ p2 (combined_param R β k)]
    exact b'.2.2 k (fun r => i0 (by rw [r, index_three, mul_zero])) fun r => i0 (by rw [r, bound_iterated, mul_zero])
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 y0_in_domain_X i0
    rw [f g tg i _ p1 (h_nhds_self k w)] at i0 ⊢
    rw [abs_mul, abs_of_pos N, (rational_units_to_U_map k).1.antisymm (Int.one_le_abs (right_ne_zero_of_mul i0)), mul_one]
  · have f : ∀ k, R.π k *ᵥ y ≠ 0 → v k = i := fun k o => by_contra fun z =>
      o (pi_k_vanishes_on_other_weight_spaces R k ta m fun r => z (Int.cast_injective ((q k).symm.trans r)))
    exact ⟨fun z => lift_zero_mem R _ (w_is_grade_zero R tg (R.dec y).1) fun k o => z0 k (h.scaling_factor_existence p o) (B k (h.scaling_factor_existence p o) ((f k o).trans z)),
      fun l => lift_zero_mem R _ (wt_subset_lo le_rfl (w_is_grade_zero R tg (R.dec y).1)) fun k o => wt_subset_lo (mul_nonpos_of_nonneg_of_nonpos N.le
        (((f k o).trans_le l).eq_or_lt.elim (fun z => (B k (h.scaling_factor_existence p o) z).le)
          (nonpos_of_mul_nonneg_right (good_dim k (h.scaling_factor_existence p o))))) (zero_w_in_G_zero R tg (h_nhds_self k (h.scaling_factor_existence p o)))⟩⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.structure_ambient_group_axioms
