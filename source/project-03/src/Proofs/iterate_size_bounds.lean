module
public import Proofs.polynomial_size_bounds_2
public import Proofs.bounded_data_structures

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R : Type} [CommRing R] {ν : subadditive_monotone_functional R} {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {s : graph_data_with_weight_condition}
include hG

namespace coefficient_data.model_bounded

variable {t : coefficient_data s R} (ht : t.model_bounded ν (G^[i] b))
include ht

theorem ratio_bounded_by_two (q : gowers_sphere_energy_bounds (Fin s.β.r)) : ν.size (t.boltzmann_factor q) ≤ G^[i + 2] b := by
  unfold coefficient_data.boltzmann_factor coefficient_data.branch_scalar tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map
  exact ν.dual_scalar_mul_le hG (ν.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (ht.branch _) (ht.branch _)) (hG.up (ht.branch _) (by omega))

theorem center_to_point_bounded (η : s.extended_vertex_type) : ν.size (t.sequence_term η) ≤ G^[i] b := by
  cases η with
  | inl c => exact ν.size_zero_le_iterated_bound hG
  | inr v => exact ht.branch _

theorem size_bound_eta_iterate_i_plus_one (η : s.extended_vertex_type) : ν.size (t.aux_diameter_fn η) ≤ G^[i + 1] b := by
  cases η with
  | inl c => exact ν.lam_ge_1 hG
  | inr v => exact ν.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (ht.branch _) (ht.branch _)

theorem size_bound_eta_iterate_i_alt (η : s.extended_vertex_type) : ν.size (t.branch_inverse_value η) ≤ G^[i] b := by
  cases η with
  | inl c => exact ν.lam_ge_1 hG
  | inr v => exact ht.branch _

variable (hs : s.model_bounded (G^[i] b))
include hs

theorem size_bound_size_bound_group_2 (c : s.σ.Γ) : ν.half_module.size (t.eqn_poly c) ≤ G^[i + 10] b :=
  hs.model.size_bound_size_bound_group_2 hG ht.core c

theorem size_bound_size_bound_group_3 (c : s.σ.Γ) (a : s.σ.poly_degree_bound_structure) : ν.half_module.size (t.num_poly c a) ≤ G^[i + 10] b :=
  hs.model.size_bound_size_bound_group_3 hG ht.core c a

theorem size_bound_iterate_i_plus_5 (η : s.extended_vertex_type) : ν.poly_height_instance.size (t.branch_polynomial_map η) ≤ G^[i + 5] b := by
  cases η with
  | inl c => exact hG.up (ν.indeterminate_size_bound hG (i := i)) (by omega)
  | inr v => exact hs.branch.size_bound_linear_map hG ht.branch

theorem size_bound_shifted_element (η : s.extended_vertex_type) : ν.poly_height_instance.size (t.derivative_poly η) ≤ G^[i + 7] b := by
  unfold coefficient_data.derivative_poly
  refine ν.poly_height_instance.dual_scalar_mul_le hG (hG.up (ν.constant_poly_size_bound hG (ht.size_bound_eta_iterate_i_alt hG η)) (by omega)) ?_
  exact ν.poly_height_instance.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (ht.size_bound_iterate_i_plus_5 hG hs η) (hG.up (ν.constant_poly_size_bound hG (ht.center_to_point_bounded hG η)) (by omega))

theorem size_bound_iterate_i_plus_16 (η : s.extended_vertex_type) : ν.half_module.size (t.auxiliary_polynomial_pair η) ≤ G^[i + 16] b := by
  cases η with
  | inl c =>
    simp only [coefficient_data.auxiliary_polynomial_pair]
    have hd := ν.poly_height_instance.derivative_size_bound hG (ht.size_bound_size_bound_group_2 hG hs c)
    exact hG.up (ν.half_module.two_pow_q_le_C hG hd (hG.up (hs.model.degree_param_bound hG) (by omega))) (by omega)
  | inr v =>
    simp only [coefficient_data.auxiliary_polynomial_pair]
    have boolean_component_weight := ν.determinant_size_bound hG (hG.fin_card_le_iterated_growth (hG.up hs.branch.values (show i ≤ i + 2 by omega)))
      (ht.ratio_bounded_by_two hG) v
    have hc := ν.comp_size_bound hG boolean_component_weight (ht.size_bound_shifted_element hG hs (.inr v))
    exact hG.up (ν.poly_height_instance.constant_poly_size_bound hG hc) (by omega)

theorem build_frame {sc : extended_fiber_index s.σ.g → R} (eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ c, ν.size (sc c) ≤ G^[i] b) (η : s.extended_vertex_type) :
    (t.build_frame sc η).model_bounded ν (G^[i + 20] b) where
  eqn_poly := hG.up (ht.size_bound_size_bound_group_2 hG hs _) (by omega)
  poly := hG.up (ht.size_bound_iterate_i_plus_5 hG hs η) (by omega)
  centre := hG.up (ht.center_to_point_bounded hG η) (by omega)
  radius := hG.up (ht.size_bound_eta_iterate_i_plus_one hG η) (by omega)
  branch_inverse_value := hG.up (ht.size_bound_eta_iterate_i_alt hG η) (by omega)
  denom := hG.up (ht.denom η) (by omega)
  num c := by
    have hC : ν.half_module.size (C (C (sc c))) ≤ G^[i + 17] b :=
      hG.up (ν.poly_height_instance.constant_poly_size_bound hG (ν.constant_poly_size_bound hG (eval2_homogeneous_scaling_compatible_embedding_lifting c))) (by omega)
    refine hG.up (ν.half_module.dual_scalar_mul_le hG hC ?_) (show i + 18 ≤ i + 20 by omega)
    rcases c with k | _ | _
    · have hw : k.1.1 ≤ G^[i + 10] b := hG.up (exp_decay_monotone_bound hG hs.model.genus_2 k.1) (by omega)
      have hp := ν.half_module.two_pow_q_le_C hG (hG.up (ht.coefficient_def η) (show i ≤ i + 10 by omega)) hw
      exact hG.up (ν.half_module.dual_scalar_mul_le hG (hG.up (ht.size_bound_size_bound_group_3 hG hs _ _) (by omega)) hp) (by omega)
    · exact hG.up (ν.poly_height_instance.indeterminate_size_bound hG (i := i)) (by omega)
    · exact hG.up (ht.size_bound_iterate_i_plus_16 hG hs η) (by omega)
  weight c := hG.up (hs.s_c_bound hG c) (by omega)

end coefficient_data.model_bounded

theorem hilbert_iancu_data.model_bounded.size_bound_shifted_element {κ : Type} {L : hilbert_iancu_data κ R} (h : L.model_bounded ν (G^[i] b)) :
    ν.poly_height_instance.size L.derivative_poly ≤ G^[i + 2] b := by
  unfold hilbert_iancu_data.derivative_poly
  exact ν.poly_height_instance.dual_scalar_mul_le hG (hG.up (ν.constant_poly_size_bound hG h.branch_inverse_value) (by omega)) (ν.poly_height_instance.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG h.poly (ν.constant_poly_size_bound hG h.centre))

theorem pair_data_linear_recurrence_and_polynomial_bounds.model_bounded.size_bound_polynomial_element {P : pair_data_linear_recurrence_and_polynomial_bounds R} (h : P.model_bounded ν (G^[i] b)) :
    ν.poly_height_instance.size P.def_pushforward_compose_group ≤ G^[i + 2] b := by
  unfold pair_data_linear_recurrence_and_polynomial_bounds.def_pushforward_compose_group
  exact ν.poly_height_instance.dual_scalar_mul_le hG (hG.up (ν.constant_poly_size_bound hG h.lcInv) (by omega)) (ν.poly_height_instance.coeff_bound_via_house hG h.eqn 0)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
