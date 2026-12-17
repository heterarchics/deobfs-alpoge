module
public import Proofs.poly_size_bounds
public import Proofs.admissible_family
public import Proofs.tree_matrix_places
public import Proofs.rooted_config_cover_construction
public import Proofs.witt_vector_coefficient_ratios

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding

structure hyperbolic_graph_data.model_bounded (σ : hyperbolic_graph_data) (n : ℕ) : Prop where
  genus_2 : σ.g ≤ n
  mk_coordinate_ring_data : Nat.card σ.Γ ≤ n
  sections : Nat.card σ.poly_degree_bound_structure ≤ n
  weight : ∀ t, σ.wt t ≤ n

structure tower_data_linear_recurrence_and_polynomial_bounds.model_bounded {σ : hyperbolic_graph_data} (β : tower_data_linear_recurrence_and_polynomial_bounds σ) (n : ℕ) : Prop where
  values : β.r ≤ n
  degree : β.d ≤ n
  eta : β.m ≤ n
  bezout_identity_for_norm_derivative : β.M ≤ n

structure graph_data_with_weight_condition.model_bounded (s : graph_data_with_weight_condition) (n : ℕ) : Prop where
  model : s.σ.model_bounded n
  branch : s.β.model_bounded n

structure cell_data.model_bounded {s : graph_data_with_weight_condition} {φ : Type} (c : cell_data s φ) (n : ℕ) : Prop where
  graded_unit_scaling_alg_hom : c.A ≤ n
  index : ∀ f l, c.index f l ≤ n

structure extended_structure_with_pivot.model_bounded {s : graph_data_with_weight_condition} {ψ φ : Type} (c : extended_structure_with_pivot s ψ φ) (n : ℕ) : Prop where
  graded_unit_scaling_alg_hom : c.A ≤ n
  power : c.power ≤ n
  raise : ∀ f k l, c.raise f k l ≤ n
  lower : ∀ f k l, c.lower f k l ≤ n

variable {m n : ℕ}

theorem hyperbolic_graph_data.model_bounded.mono {σ : hyperbolic_graph_data} (h : σ.model_bounded m) (hm : m ≤ n) : σ.model_bounded n :=
  ⟨h.genus_2.trans hm, h.mk_coordinate_ring_data.trans hm, h.sections.trans hm, fun t => (h.weight t).trans hm⟩

theorem tower_data_linear_recurrence_and_polynomial_bounds.model_bounded.mono {σ : hyperbolic_graph_data} {β : tower_data_linear_recurrence_and_polynomial_bounds σ} (h : β.model_bounded m) (hm : m ≤ n) : β.model_bounded n :=
  ⟨h.values.trans hm, h.degree.trans hm, h.eta.trans hm, h.bezout_identity_for_norm_derivative.trans hm⟩

theorem graph_data_with_weight_condition.model_bounded.mono {s : graph_data_with_weight_condition} (h : s.model_bounded m) (hm : m ≤ n) : s.model_bounded n :=
  ⟨h.model.mono hm, h.branch.mono hm⟩

theorem cell_data.model_bounded.mono {s : graph_data_with_weight_condition} {φ : Type} {c : cell_data s φ} (h : c.model_bounded m) (hm : m ≤ n) :
    c.model_bounded n :=
  ⟨h.graded_unit_scaling_alg_hom.trans hm, fun f l => (h.index f l).trans hm⟩

theorem extended_structure_with_pivot.model_bounded.mono {s : graph_data_with_weight_condition} {ψ φ : Type} {c : extended_structure_with_pivot s ψ φ} (h : c.model_bounded m) (hm : m ≤ n) :
    c.model_bounded n :=
  ⟨h.graded_unit_scaling_alg_hom.trans hm, h.power.trans hm, fun f k l => (h.raise f k l).trans hm, fun f k l => (h.lower f k l).trans hm⟩

private abbrev case_tag_sum_type (σ : hyperbolic_graph_data) : Type :=
  (σ.Γ × bounded_degree_index σ.degree_param_map_ring_hom_group) ⊕ (σ.Γ × Σ s : σ.poly_degree_bound_structure, bounded_degree_index (σ.wt s * σ.degree_param_map_ring_hom_group ^ 2)) ⊕
    (σ.Γ × bounded_degree_index (σ.degree_param_map_ring_hom_group + 8)) ⊕ (Fin 2 × Fin 3 × Fin 2 × bounded_degree_index (3 * σ.degree_param_map_ring_hom_group + 1)) ⊕
    (σ.Γ × (Fin (σ.degree_param_map_ring_hom_group + 1) × Fin (σ.degree_param_map_ring_hom_group - 1)) × bounded_degree_index (4 * σ.degree_param_map_ring_hom_group)) ⊕
    (σ.Γ × bounded_degree_index (4 * σ.degree_param_map_ring_hom_group ^ 3))

private def to_case_tag {σ : hyperbolic_graph_data} : σ.constraint_type_map_ring_hom_group → case_tag_sum_type σ
  | .eqn c q => .inl (c, q)
  | .num c s q => .inr (.inl (c, ⟨s, q⟩))
  | .unit c q => .inr (.inr (.inl (c, q)))
  | .cover b j b' q => .inr (.inr (.inr (.inl (b, j, b', q))))
  | .irred c a q => .inr (.inr (.inr (.inr (.inl (c, a, q)))))
  | .nonzero c q => .inr (.inr (.inr (.inr (.inr (c, q)))))

private theorem to_case_tag_injective {σ : hyperbolic_graph_data} : Function.Injective (to_case_tag (σ := σ)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [to_case_tag]

private def subterm_kind_to_fin {σ : hyperbolic_graph_data} {β : tower_data_linear_recurrence_and_polynomial_bounds σ} : β.tower_index → Fin β.d ⊕ Fin β.r ⊕ Fin β.r × Fin β.r
  | .coeff j => .inl j
  | .value k => .inr (.inl k)
  | .inverse k l => .inr (.inr (k, l))

private theorem subterm_kind_to_fin_injective {σ : hyperbolic_graph_data} {β : tower_data_linear_recurrence_and_polynomial_bounds σ} :
    Function.Injective (subterm_kind_to_fin (β := β)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [subterm_kind_to_fin]

variable {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ}
include hG

section integral_covering_and_lifting
variable {g d k : ℕ} (hg : g ≤ G^[i] b)
include hg

theorem eight_g_minus_eight_bound : 8 * g - 8 ≤ G^[i + 3] b :=
  hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i) (by norm_num)) (hG.up hg (by omega)))

theorem degree_bound_polynomial_iterate_upper_bound : degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g ≤ G^[i + 5] b := by
  have nonneg_eight_m0 : (8 * g - 8) ^ 4 ≤ G^[i + 4] b :=
    hG.two_pow_q_le_C (eight_g_minus_eight_bound hG hg) (hG.iterate_bound_1000 (i := i + 1) (by norm_num))
  show 8 * (8 * g - 8) ^ 4 ≤ G^[i + 5] b
  exact hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 2) (by norm_num)) nonneg_eight_m0

theorem explicit_height_bound_coefficient_iterate_upper_bound (hd : d ≤ G^[i] b) : quadratic_in_m_t g d ≤ G^[i + 4] b := by
  have h₁ : d + 1 ≤ G^[i + 3] b := hG.up (hG.iterate_succ_strict_growth hd) (by omega)
  have h₇ : 7 * (g - 1) ≤ G^[i + 3] b :=
    hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i) (by norm_num)) (hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings (hG.up hg (by omega)))
  show (d + 1) * (7 * (g - 1)) ≤ G^[i + 4] b
  exact hG.dual_scalar_mul_le h₁ h₇

theorem bounded_by_Q_set_cardinality_iterate_upper_bound (hd : d ≤ G^[i] b) : Nat.card (bounded_by_Q g d) ≤ G^[i + 8] b := by
  have hF : Nat.card (Fin (quadratic_in_m_t g d)) ≤ G^[i + 6] b :=
    hG.fin_card_le_iterated_growth (hG.up (explicit_height_bound_coefficient_iterate_upper_bound hG hg hd) (by omega))
  have hS : Nat.card (Fin (degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g + 1)) ≤ G^[i + 6] b := hG.fin_card_le_iterated_growth (hG.iterate_succ_strict_growth (degree_bound_polynomial_iterate_upper_bound hG hg))
  have h₃ : Nat.card (Fin 3) ≤ G^[i + 7] b := hG.fin_card_le_iterated_growth (hG.iterate_bound_1000 (i := i + 5) (by norm_num))
  exact hG.pi_finite_card_le_iterated_growth h₃ (hG.pi_finite_card_le_iterated_growth hF hS)

theorem fiber_dim_formula_iterate_upper_bound (hk : k ≤ G^[i] b) : fiber_dim_formula g k ≤ G^[i + 4] b := by
  have h₂ : 2 * k ≤ G^[i + 3] b := hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i) (by norm_num)) (hG.up hk (by omega))
  show (2 * k - 1) * (g - 1) ≤ G^[i + 4] b
  exact hG.dual_scalar_mul_le (hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings h₂) (hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings (hG.up hg (by omega)))

private theorem nested_linear_bound : 8 * (8 * g - 8) + 2 ≤ G^[i + 5] b :=
  hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 1) (by norm_num)) (eight_g_minus_eight_bound hG hg))
    (hG.iterate_bound_1000 (i := i + 2) (by norm_num))

theorem exp_decay_monotone_bound (k : valuation_subring_structure g) : k.1 ≤ G^[i + 5] b :=
  (Finset.mem_Icc.1 k.2).2.trans (nested_linear_bound hG hg)

theorem valuation_subring_cardinality_iterate_upper_bound : Nat.card (valuation_subring_structure g) ≤ G^[i + 6] b := by
  rw [Nat.card_eq_finsetCard, Nat.card_Icc]
  exact (Nat.sub_le _ _).trans (hG.iterate_succ_strict_growth (nested_linear_bound hG hg))

theorem fiber_index_type_card_bound : Nat.card (fiber_index_type g) ≤ G^[i + 10] b :=
  hG.sigma_card_le_iterated_growth (hG.up (valuation_subring_cardinality_iterate_upper_bound hG hg) (by omega)) fun k =>
    hG.fin_card_le_iterated_growth (fiber_dim_formula_iterate_upper_bound hG (i := i + 5) (hG.up hg (by omega)) (exp_decay_monotone_bound hG hg k))

theorem extended_fiber_index_card_bound : Nat.card (extended_fiber_index g) ≤ G^[i + 11] b :=
  hG.sum_type_card_le_iterated_growth (fiber_index_type_card_bound hG hg) (hG.bool_card_le_iterated_growth_instance (i := i + 9))

end integral_covering_and_lifting

namespace hyperbolic_graph_data.model_bounded
variable {σ : hyperbolic_graph_data} (h : σ.model_bounded (G^[i] b))
include h

theorem degree_param_bound : σ.degree_param_map_ring_hom_group ≤ G^[i + 3] b := eight_g_minus_eight_bound hG h.genus_2

theorem wt_times_sigma_sq_bound (t : σ.poly_degree_bound_structure) : σ.wt t * σ.degree_param_map_ring_hom_group ^ 2 ≤ G^[i + 5] b :=
  hG.dual_scalar_mul_le (hG.up (h.weight t) (by omega)) (hG.two_pow_q_le_C (h.degree_param_bound hG) (hG.iterate_bound_1000 (i := i + 1) (by norm_num)))

theorem card_sigma_bound_size_bound_group : Nat.card σ.constraint_type_map_ring_hom_group ≤ G^[i + 16] b := by
  have hp := h.degree_param_bound hG
  have hΓ : Nat.card σ.Γ ≤ G^[i + 10] b := hG.up h.mk_coordinate_ring_data (by omega)
  have hT : ∀ {d j : ℕ}, d ≤ G^[j] b → j + 2 ≤ i + 10 → Nat.card (bounded_degree_index d) ≤ G^[i + 10] b :=
    fun hd hj => hG.up (hG.finite_type_cardinality_bound hd) hj
  have hA : Nat.card (σ.Γ × bounded_degree_index σ.degree_param_map_ring_hom_group) ≤ G^[i + 11] b := hG.prod_card_le_iterated_growth hΓ (hT hp (by omega))
  have h_witness_15 : Nat.card σ.poly_degree_bound_structure ≤ G^[i + 9] b := hG.up h.sections (by omega)
  have hB : Nat.card (σ.Γ × Σ s : σ.poly_degree_bound_structure, bounded_degree_index (σ.wt s * σ.degree_param_map_ring_hom_group ^ 2)) ≤ G^[i + 11] b :=
    hG.prod_card_le_iterated_growth hΓ (hG.sigma_card_le_iterated_growth h_witness_15 fun t => hG.up (hG.finite_type_cardinality_bound (h.wt_times_sigma_sq_bound hG t)) (by omega))
  have hC : Nat.card (σ.Γ × bounded_degree_index (σ.degree_param_map_ring_hom_group + 8)) ≤ G^[i + 11] b :=
    hG.prod_card_le_iterated_growth hΓ (hT (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hp (hG.iterate_bound_1000 (i := i + 1) (by norm_num))) (by omega))
  have hD : Nat.card (Fin 2 × Fin 3 × Fin 2 × bounded_degree_index (3 * σ.degree_param_map_ring_hom_group + 1)) ≤ G^[i + 11] b := by
    have h3 : 3 * σ.degree_param_map_ring_hom_group + 1 ≤ G^[i + 5] b :=
      hG.iterate_succ_strict_growth (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 1) (by norm_num)) hp)
    have hn : ∀ {n : ℕ}, n ≤ 3 → Nat.card (Fin n) ≤ G^[i + 8] b :=
      fun hn => hG.fin_card_le_iterated_growth (hG.iterate_bound_1000 (i := i + 6) (by omega))
    have implies_chain_step : Nat.card (bounded_degree_index (3 * σ.degree_param_map_ring_hom_group + 1)) ≤ G^[i + 8] b := hG.up (hG.finite_type_cardinality_bound h3) (by omega)
    have h₁ : Nat.card (Fin 2 × bounded_degree_index (3 * σ.degree_param_map_ring_hom_group + 1)) ≤ G^[i + 9] b := hG.prod_card_le_iterated_growth (hn (by norm_num)) implies_chain_step
    have h₂ : Nat.card (Fin 3 × Fin 2 × bounded_degree_index (3 * σ.degree_param_map_ring_hom_group + 1)) ≤ G^[i + 10] b :=
      hG.prod_card_le_iterated_growth (hG.up (hn (n := 3) le_rfl) (by omega)) h₁
    exact hG.prod_card_le_iterated_growth (hG.up (hn (n := 2) (by norm_num)) (by omega)) h₂
  have hE : Nat.card (σ.Γ × (Fin (σ.degree_param_map_ring_hom_group + 1) × Fin (σ.degree_param_map_ring_hom_group - 1)) × bounded_degree_index (4 * σ.degree_param_map_ring_hom_group)) ≤
      G^[i + 11] b := by
    have h4 : 4 * σ.degree_param_map_ring_hom_group ≤ G^[i + 4] b := hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 1) (by norm_num)) hp
    have hp₁ : Nat.card (Fin (σ.degree_param_map_ring_hom_group + 1)) ≤ G^[i + 4] b := hG.fin_card_le_iterated_growth (hG.iterate_succ_strict_growth hp)
    have hp₂ : Nat.card (Fin (σ.degree_param_map_ring_hom_group - 1)) ≤ G^[i + 4] b := hG.fin_card_le_iterated_growth (hG.up (hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hp) (by omega))
    have height_product_bound_height_invariance_and_dependence : Nat.card (Fin (σ.degree_param_map_ring_hom_group + 1) × Fin (σ.degree_param_map_ring_hom_group - 1)) ≤ G^[i + 9] b :=
      hG.up (hG.prod_card_le_iterated_growth hp₁ hp₂) (by omega)
    have cumulative_implication : Nat.card (bounded_degree_index (4 * σ.degree_param_map_ring_hom_group)) ≤ G^[i + 9] b := hG.up (hG.finite_type_cardinality_bound h4) (by omega)
    have h₁ : Nat.card ((Fin (σ.degree_param_map_ring_hom_group + 1) × Fin (σ.degree_param_map_ring_hom_group - 1)) × bounded_degree_index (4 * σ.degree_param_map_ring_hom_group)) ≤ G^[i + 10] b :=
      hG.prod_card_le_iterated_growth height_product_bound_height_invariance_and_dependence cumulative_implication
    exact hG.prod_card_le_iterated_growth hΓ h₁
  have hF : Nat.card (σ.Γ × bounded_degree_index (4 * σ.degree_param_map_ring_hom_group ^ 3)) ≤ G^[i + 11] b := by
    have h_t_pow : 4 * σ.degree_param_map_ring_hom_group ^ 3 ≤ G^[i + 5] b :=
      hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 2) (by norm_num)) (hG.two_pow_q_le_C hp (hG.iterate_bound_1000 (i := i + 1) (by norm_num)))
    exact hG.prod_card_le_iterated_growth hΓ (hT h_t_pow (by omega))
  have hsum : Nat.card (case_tag_sum_type σ) ≤ G^[i + 16] b :=
    hG.sum_type_card_le_iterated_growth (hG.up hA (by omega)) (hG.sum_type_card_le_iterated_growth (hG.up hB (by omega)) (hG.sum_type_card_le_iterated_growth (hG.up hC (by omega))
      (hG.sum_type_card_le_iterated_growth (hG.up hD (by omega)) (hG.sum_type_card_le_iterated_growth hE hF))))
  exact hG.injective_card_le_iterated_growth to_case_tag_injective hsum

end hyperbolic_graph_data.model_bounded

theorem tower_data_linear_recurrence_and_polynomial_bounds.model_bounded.card_beta_bound {σ : hyperbolic_graph_data} {β : tower_data_linear_recurrence_and_polynomial_bounds σ} (h : β.model_bounded (G^[i] b)) :
    Nat.card β.tower_index ≤ G^[i + 3] b := by
  have hd : Nat.card (Fin β.d) ≤ G^[i + 2] b := hG.fin_card_le_iterated_growth (hG.up h.degree (by omega))
  have hr : Nat.card (Fin β.r) ≤ G^[i] b := hG.fin_card_le_iterated_growth h.values
  have h_r_le_r_prime : Nat.card (Fin β.r ⊕ Fin β.r × Fin β.r) ≤ G^[i + 2] b :=
    hG.sum_type_card_le_iterated_growth (hG.up hr (by omega)) (hG.prod_card_le_iterated_growth hr hr)
  exact hG.injective_card_le_iterated_growth subterm_kind_to_fin_injective (hG.sum_type_card_le_iterated_growth hd h_r_le_r_prime)

namespace graph_data_with_weight_condition.model_bounded
variable {s : graph_data_with_weight_condition} (h : s.model_bounded (G^[i] b))
include h

theorem degree_bound_bound : s.degree_bound_extended_vertex_fiber_types ≤ G^[i + 5] b :=
  hG.iterate_succ_strict_growth (hG.dual_scalar_mul_le (h.model.degree_param_bound hG) (hG.up h.branch.degree (by omega)))

theorem s_eta_bound (η : s.extended_vertex_type) : s.weight_map_extended_vertex_fiber_types η ≤ G^[i + 1] b := by
  cases η with
  | inl c => exact hG.lam_ge_1
  | inr v => exact hG.up h.branch.degree (by omega)

theorem s_c_bound (c : extended_fiber_index s.σ.g) : s.fiber_to_nat c ≤ G^[i + 5] b := by
  cases c with
  | inl k => exact exp_decay_monotone_bound hG h.model.genus_2 k.1
  | inr _ => exact Nat.zero_le _

theorem card_fin_bound_cardinality_degree_bounds_2 : Nat.card (pair_with_distinct_indices (Fin s.β.r)) ≤ G^[i + 3] b := by
  have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.fin_card_le_iterated_growth h.branch.values
  exact hG.up (hG.subtype_card_le_iterated_growth _ (hG.prod_card_le_iterated_growth (hG.finset_card_le_iterated_growth hr) (hG.prod_card_le_iterated_growth hr hr)))
    (by omega)

theorem card_fin_bound_cardinality_degree_bounds_3 : Nat.card (gowers_sphere_energy_bounds (Fin s.β.r)) ≤ G^[i + 3] b := by
  have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.fin_card_le_iterated_growth h.branch.values
  exact hG.prod_card_le_iterated_growth (hG.up hr (by omega)) (hG.prod_card_le_iterated_growth (hG.up hr (by omega)) (hG.prod_card_le_iterated_growth hr hr))

theorem extended_vertex_type_card_bound : Nat.card s.extended_vertex_type ≤ G^[i + 4] b :=
  hG.sum_type_card_le_iterated_growth (hG.up h.model.mk_coordinate_ring_data (by omega)) (h.card_fin_bound_cardinality_degree_bounds_2 hG)

theorem card_function_type_bound : Nat.card (extended_fiber_index s.σ.g → Fin s.degree_bound_extended_vertex_fiber_types) ≤ G^[i + 12] b :=
  hG.pi_finite_card_le_iterated_growth (extended_fiber_index_card_bound hG h.model.genus_2) (hG.fin_card_le_iterated_growth (hG.up (h.degree_bound_bound hG) (by omega)))

theorem four_sigma_squared_bound : s.four_sigma_squared ≤ G^[i + 5] b :=
  hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 2) (by norm_num))
    (hG.two_pow_q_le_C (h.model.degree_param_bound hG) (hG.iterate_bound_1000 (i := i + 1) (by norm_num)))

private theorem auxiliary_degree_sq_plus_r_tight_bound : s.auxiliary_degree_sq_plus_r ≤ G^[i + 5] b :=
  hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.two_pow_q_le_C (h.model.degree_param_bound hG) (hG.iterate_bound_1000 (i := i + 1) (by norm_num)))
    (hG.up h.branch.values (by omega))

theorem auxiliary_degree_sq_plus_r_loose_bound : s.auxiliary_degree_sq_plus_r ≤ G^[i + 12] b := hG.up (h.auxiliary_degree_sq_plus_r_tight_bound hG) (by omega)

theorem auxiliary_card_degree_expr_bounded_by_iterate : s.local_height_error_bound ≤ G^[i + 20] b := by
  have hF : Fintype.card (extended_fiber_index s.σ.g) ≤ G^[i + 11] b := by
    rw [← Nat.card_eq_fintype_card]; exact extended_fiber_index_card_bound hG h.model.genus_2
  have hT : s.degree_bound_extended_vertex_fiber_types ≤ G^[i + 11] b := hG.up (h.degree_bound_bound hG) (by omega)
  have z_sub_x_ne_zero : 8 * s.σ.degree_param_map_ring_hom_group + 2 ≤ G^[i + 5] b :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 1) (by norm_num)) (h.model.degree_param_bound hG))
      (hG.iterate_bound_1000 (i := i + 2) (by norm_num))
  have hP : (8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r ≤ G^[i + 12] b :=
    hG.up (hG.dual_scalar_mul_le z_sub_x_ne_zero (h.auxiliary_degree_sq_plus_r_tight_bound hG)) (by omega)
  unfold graph_data_with_weight_condition.local_height_error_bound
  exact hG.up (hG.dual_scalar_mul_le (hG.dual_scalar_mul_le hF hT) hP) (by omega)

end graph_data_with_weight_condition.model_bounded

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
