module
public import Proofs.unit_group_transfer
public import Proofs.lazard_transfer_bounded
public import Proofs.poly_transfer_iteration
public import Proofs.resultant_root_size_bounds
public import Proofs.ring_hom_map_lifting

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : subadditive_monotone_functional R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {s : graph_data_with_weight_condition} {ψ φ : Type}
include hG

theorem kernel_vanishing_condition.transfer_relation_rho_to_pi (h : kernel_vanishing_condition ν (G^[i + 80] b) π ρ) (hs : s.model_bounded (G^[i] b)) {c : cell_data s φ}
    (hc : c.model_bounded (G^[i] b)) {t : cell_solution_data s φ R} (ht : t.model_bounded ν (G^[i] b))
    (H : (t.pair_data_map ρ).validity_conditions_ring_homomorphism_compatibility c) : (t.pair_data_map π).validity_conditions_ring_homomorphism_compatibility c := by
  have key : ∀ x y : R, ν.size x ≤ G^[i + 79] b → ν.size y ≤ G^[i + 79] b → ρ x = ρ y → π x = π y :=
    fun x y hx hy hxy => h.eq hG hx hy hxy
  have hε : ∀ f, 8 * c.ε f ≤ G^[i + 2] b := fun f => hG.iterate_bound_1000 (by have := c.epsilon_upper_bound_one_over_hundred f; omega)
  have hq : ∀ f, ν.size (t.base.computable_inv_computable_function_closure_2 ^ (8 * c.ε f)) ≤ G^[i + 3] b := fun f =>
    ν.two_pow_q_le_C hG (hG.up ht.base.computable_inv_computable_function_closure_2 (by omega)) (hε f)
  refine ⟨(h.val_tendsto_inf hG (i := i + 60) (by omega)).unit_group_transfer hG hs ht.base H.base,
    h.lazard_transfer_generic hG hs ht.base ht.classes H.classes, fun f => ?_, fun f a => ?_, fun f k hk hk' => ?_,
    fun f a => ?_⟩
  · show π _ = 1
    rw [← map_one π]
    exact key _ _ (hG.up (ht.classes.scale f _) (by omega)) (ν.lam_ge_1 hG) (by rw [map_one]; exact H.scale_inr_true_eq_one f)
  · show π _ * π _ = π _ ^ _
    rw [← map_mul, ← map_pow]
    refine key _ _ (hG.up (ν.dual_scalar_mul_le hG (ht.quotient f a) (ht.classes.scale f _)) (by omega))
      (hG.up (hq f) (by omega)) ?_
    rw [map_mul, map_pow]
    exact H.theta_scale_eq f a
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hA : c.A * c.ε f ≤ G^[i] b :=
      (Nat.mul_le_mul_left c.A (c.epsilon_upper_bound_one_over_hundred f)).trans (by rw [mul_one]; exact hc.graded_unit_scaling_alg_hom)
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.two_pow_q_le_C hG ht.base.computable_inv_computable_function_closure_2 hA) (by omega)) ?_
    rw [map_pow]
    exact H.fiber_index_bound f k hk hk'
  · have hcard : (Finset.univ : Finset (Fin (fiber_dim_formula s.σ.g 4))).card ≤ G^[i + 6] b := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact fiber_dim_formula_iterate_upper_bound hG (i := i + 2) (hG.up hs.model.genus_2 (by omega)) (hG.iterate_bound_1000 (by norm_num))
    have hx : ν.size (∑ l, t.M f l * ((t.classes.table f (c.line f l)).τ (c.bump_function f l a)).coeff (c.index f l)) ≤
        G^[i + 7] b :=
      ν.norm_finset_sum_le_padic_norm_bounds_and_embeddings hG hcard fun l _ => hG.up (ν.dual_scalar_mul_le hG (hG.up (ht.matrix f l) (by omega))
        (ν.coeff_bound_via_house hG ((ht.classes.table f _).trace _) _)) (by omega)
    have hy : ν.size (if a = c.pivot then t.base.U * t.base.q ^ (8 * c.ε f) * t.classes.scale f (s.pivot_as_sum_inl a)
        else 0) ≤ G^[i + 5] b :=
      ν.size_ite_le_iterated_bound hG (ν.dual_scalar_mul_le hG (ν.dual_scalar_mul_le hG (hG.up ht.base.U (by omega))
        (ν.two_pow_q_le_C hG (hG.up ht.base.q (by omega)) (hε f))) (hG.up (ht.classes.scale f _) (by omega)))
        (ν.size_zero_le_iterated_bound hG)
    have hxy := key _ _ (hG.up hx (by omega)) (hG.up hy (by omega)) (by
      have := H.dual f a
      simp only [cell_solution_data.pair_data_map, table_data.pair_data_map, coefficient_data.pair_data_map, hilbert_iancu_auxiliary_data.pair_data_map, coeff_map] at this
      simp only [map_sum, map_mul, map_pow, apply_ite ρ, map_zero]
      exact this)
    simp only [map_sum, map_mul, map_pow, apply_ite π, map_zero] at hxy
    simp only [cell_solution_data.pair_data_map, table_data.pair_data_map, coefficient_data.pair_data_map, hilbert_iancu_auxiliary_data.pair_data_map, coeff_map]
    exact hxy

theorem kernel_vanishing_condition.transfer_relation_rho_to_pi_variant (h : kernel_vanishing_condition ν (G^[i + 80] b) π ρ) (hs : s.model_bounded (G^[i] b)) {c : extended_structure_with_pivot s ψ φ}
    (hc : c.model_bounded (G^[i] b)) {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ R} (ht : t.model_bounded ν (G^[i] b))
    (H : (t.pair_data_map ρ).validity_conditions_ring_homomorphism_compatibility c) : (t.pair_data_map π).validity_conditions_ring_homomorphism_compatibility c := by
  have key : ∀ x y : R, ν.size x ≤ G^[i + 79] b → ν.size y ≤ G^[i + 79] b → ρ x = ρ y → π x = π y :=
    fun x y hx hy hxy => h.eq hG hx hy hxy
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ f, ν.size (t.small c f) ≤ G^[i] b := fun f => ht.small_element_bound hG c f
  have complex_sign_to_zmod2 : ∀ k, ν.size (t.base.branch_scalar k) ≤ G^[i] b := fun k => ht.base.branch _
  refine ⟨(h.val_tendsto_inf hG (i := i + 60) (by omega)).unit_group_transfer hG hs ht.base H.base,
    h.lazard_transfer_generic hG hs ht.base ht.classes H.classes,
    fun f => (h.val_tendsto_inf hG (i := i + 60) (by omega)).transfer_relation_across_iterations hG hs ht.base (ht.pair f) hc.power (H.pair f),
    fun f => ?_, fun f k hk => ?_, fun f j k hjk => ?_, fun f j k hjk => ?_⟩
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hE : 8 * (8 * s.σ.g - 8) * c.ε f ≤ G^[i + 4] b :=
      (Nat.mul_le_mul_left _ (c.epsilon_upper_bound_one_over_hundred f)).trans (by
        rw [mul_one]
        exact hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 1) (by norm_num)) (eight_g_minus_eight_bound hG hs.model.genus_2))
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.two_pow_q_le_C hG (hG.up ht.base.q (by omega)) hE) (by omega)) ?_
    rw [map_pow]
    exact H.diagonal_base_case f
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hA : c.A * c.ε f ≤ G^[i] b :=
      (Nat.mul_le_mul_left c.A (c.epsilon_upper_bound_one_over_hundred f)).trans (by rw [mul_one]; exact hc.graded_unit_scaling_alg_hom)
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.two_pow_q_le_C hG ht.base.computable_inv_computable_function_closure_2 hA) (by omega)) ?_
    rw [map_pow]
    exact H.fiber_index_bound f k hk
  · have := H.part f j k hjk
    rw [full_data_linear_recurrence_and_polynomial_bounds.small_element_commutes_with_map, show (t.pair_data_map ρ).base = t.base.pair_data_map ρ from rfl, coefficient_data.map_compatible_with_ring_homomorphism_compatibility_4,
      coefficient_data.map_compatible_with_ring_homomorphism_compatibility_4] at this
    rw [full_data_linear_recurrence_and_polynomial_bounds.small_element_commutes_with_map, show (t.pair_data_map π).base = t.base.pair_data_map π from rfl, coefficient_data.map_compatible_with_ring_homomorphism_compatibility_4,
      coefficient_data.map_compatible_with_ring_homomorphism_compatibility_4]
    change (π _ - π _) * π _ ^ _ = π _ ^ _ * π _
    change (ρ _ - ρ _) * ρ _ ^ _ = ρ _ ^ _ * ρ _ at this
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul] at this
    exact key _ _ (hG.up (ν.dual_scalar_mul_le hG (ν.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (complex_sign_to_zmod2 k) (complex_sign_to_zmod2 j)) (ν.two_pow_q_le_C hG (hG.up (aeval_homogeneous_scaling_span_integrality_transcendence f) (by omega))
        (hG.up (hc.raise f j k) (by omega)))) (by omega))
      (hG.up (ν.dual_scalar_mul_le hG (ν.two_pow_q_le_C hG (aeval_homogeneous_scaling_span_integrality_transcendence f) (hc.lower f j k)) (hG.up (ht.part f j k) (by omega))) (by omega)) this
  · have := H.coeff_map_3 f j k hjk
    rw [full_data_linear_recurrence_and_polynomial_bounds.small_element_commutes_with_map] at this
    rw [full_data_linear_recurrence_and_polynomial_bounds.small_element_commutes_with_map]
    change π _ * π _ = _
    change ρ _ * ρ _ = _ at this
    rw [← map_mul]
    rw [← map_mul] at this
    exact key _ _ (hG.up (ν.dual_scalar_mul_le hG (ht.part f j k) (ht.coeff_map_3 f j k)) (by omega)) (hG.up (aeval_homogeneous_scaling_span_integrality_transcendence f) (by omega)) this

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
