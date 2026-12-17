module
public import Proofs.polynomial_size_bounds_2
public import Proofs.monic_weierstrass_division
public import Proofs.polynomial_degree_bounds

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : subadditive_monotone_functional R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} {i b : ℕ} {σ : hyperbolic_graph_data}

private theorem eval_at_c_is_admissible (c : σ.Γ) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (ι := σ.constraint_type_map_ring_hom_group) fun _ _ x => hyperbolic_graph_data.eqn_poly x c :=
  fun _ _ _ _ f x => hyperbolic_graph_data.poly_c_map_ring_hom f x c

private theorem eval_with_param_is_admissible (c : σ.Γ) (t : σ.poly_degree_bound_structure) : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (ι := σ.constraint_type_map_ring_hom_group) fun _ _ x => hyperbolic_graph_data.num_poly x c t :=
  fun _ _ _ _ f x => hyperbolic_graph_data.poly_cs_map_ring_hom f x c t

private theorem combined_eval_is_admissible (c : σ.Γ) :
    commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (ι := σ.constraint_type_map_ring_hom_group) fun _ _ x => σ.aux_poly (hyperbolic_graph_data.eqn_poly x) (hyperbolic_graph_data.num_poly_base x) c :=
  hyperbolic_graph_data.preserves_poly_family_map_ring_hom_group_3 eval_at_c_is_admissible (fun t => eval_with_param_is_admissible σ.base_point_of_sigma t) c

private theorem ring_hom_map_preserves_relation {S : Type} [CommRing S] (f : R →+* S) (E : σ.Γ → R[X][Y]) (N : σ.poly_degree_bound_structure → R[X][Y])
    (c : σ.Γ) (k : ℕ) (u u' : R[X][Y]) :
    σ.transition_divisibility (fun c => (E c).map (mapRingHom f)) (fun t => (N t).map (mapRingHom f)) c k
        (u.map (mapRingHom f)) (u'.map (mapRingHom f)) ↔
      (E σ.base_point_of_sigma).map (mapRingHom f) ∣ (u * (N (σ.s c 0) ^ (σ.degree_param_map_ring_hom_group + 2) * σ.aux_poly E N c ^ σ.degree_param_map_ring_hom_group) ^ k -
        σ.transition_poly N c (k * σ.degree_param_map_ring_hom_group ^ 2) u' *
          (σ.cover_poly E N c * derivative (E σ.base_point_of_sigma) ^ (σ.degree_param_map_ring_hom_group - 1)) ^ k).map (mapRingHom f) := by
  simp only [hyperbolic_graph_data.transition_divisibility]
  rw [hyperbolic_graph_data.map_ring_hom_map_ring_hom_group_3, hyperbolic_graph_data.map_ring_hom_map_ring_hom_group_4, hyperbolic_graph_data.map_ring_hom_map_ring_hom_group_2, derivative_map]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

variable (hG : good_function_structure_probabilistic_independence_bounds G)
include hG

private theorem divisibility_transfer_rho_to_pi (h : kernel_vanishing_condition ν (G^[i + 10] b) π ρ) {x : σ.constraint_type_map_ring_hom_group → R} {P E : family_of_polynomials σ.constraint_type_map_ring_hom_group}
    (hP : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds P) (hE : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds E) (hm : (P R x).Monic) (hPs : ν.half_module.size (P R x) ≤ G^[i] b)
    (h_trans : ν.half_module.size (E R x) ≤ G^[i] b) (hd : P B (fun l => ρ (x l)) ∣ E B fun l => ρ (x l)) :
    P A (fun l => π (x l)) ∣ E A fun l => π (x l) := by
  rw [hP R B ρ x, hE R B ρ x] at hd
  rw [hP R A π x, hE R A π x]
  exact h.approximation_divisibility_mv_monic hG hm hPs h_trans hd

private theorem multivariate_divisibility_transfer (h : kernel_vanishing_condition ν (G^[i + 6] b) π ρ) {x : σ.constraint_type_map_ring_hom_group → R} {α : Type} [DecidableEq α]
    {d : ℕ} {l : α → bounded_degree_index d → σ.constraint_type_map_ring_hom_group} {v : α → family_of_polynomials σ.constraint_type_map_ring_hom_group} (boolean_component_weight : ∀ a, commutes_with_ring_map_linear_recurrence_and_polynomial_bounds (v a))
    (hd : d ≤ G^[i] b) (hx : ∀ w, ν.size (x w) ≤ G^[i] b) (hvs : ∀ a, ν.half_module.size (v a R x) ≤ G^[i] b)
    (H : dual_basis_condition_linear_recurrence_and_polynomial_bounds (fun a q => ρ (x (l a q))) fun a => v a B fun w => ρ (x w)) :
    dual_basis_condition_linear_recurrence_and_polynomial_bounds (fun a q => π (x (l a q))) fun a => v a A fun w => π (x w) := by
  have h_rho_3 : (fun a => v a B fun w => ρ (x w)) = fun a => (v a R x).map (mapRingHom ρ) :=
    funext fun a => boolean_component_weight a R B ρ x
  have h_map_ring_hom_eq : (fun a => v a A fun w => π (x w)) = fun a => (v a R x).map (mapRingHom π) :=
    funext fun a => boolean_component_weight a R A π x
  rw [h_rho_3] at H
  rw [h_map_ring_hom_eq]
  exact h.approximation_parametrized_family hG hd (fun a q => hx (l a q)) hvs H

theorem kernel_vanishing_condition.sigma_divisibility_transfer (h : kernel_vanishing_condition ν (G^[i + 40] b) π ρ) (hσ : σ.model_bounded (G^[i] b)) {E : σ.Γ → R[X][Y]}
    {N : σ.poly_degree_bound_structure → R[X][Y]} (hm : (E σ.base_point_of_sigma).Monic) (hE : ∀ c, ν.half_module.size (E c) ≤ G^[i] b)
    (hN : ∀ t, ν.half_module.size (N t) ≤ G^[i] b) {c : σ.Γ} {k : ℕ} (hk : k ≤ G^[i] b) {u u' : R[X][Y]}
    (hu : ν.half_module.size u ≤ G^[i] b) (hu' : ν.half_module.size u' ≤ G^[i] b)
    (H : σ.transition_divisibility (fun c => (E c).map (mapRingHom ρ)) (fun t => (N t).map (mapRingHom ρ)) c k
      (u.map (mapRingHom ρ)) (u'.map (mapRingHom ρ))) :
    σ.transition_divisibility (fun c => (E c).map (mapRingHom π)) (fun t => (N t).map (mapRingHom π)) c k
      (u.map (mapRingHom π)) (u'.map (mapRingHom π)) := by
  have hp : σ.degree_param_map_ring_hom_group ≤ G^[i + 3] b := hσ.degree_param_bound hG
  have every_mv_polynomial_is_bounded : ν.half_module.size (σ.aux_poly E N c) ≤ G^[i + 14] b := hσ.size_bound_sigma_op_two hG hE hN c
  have hwr : ν.half_module.size (σ.cover_poly E N c) ≤ G^[i + 20] b := hyperbolic_graph_data.size_bound_sigma_op_three hG hE hN c
  have hA : ν.half_module.size (N (σ.s c 0) ^ (σ.degree_param_map_ring_hom_group + 2) * σ.aux_poly E N c ^ σ.degree_param_map_ring_hom_group) ≤ G^[i + 16] b :=
    ν.half_module.dual_scalar_mul_le hG
      (hG.up (ν.half_module.two_pow_q_le_C hG (hG.up (hN _) (by omega)) (hG.iterate_succ_strict_growth (hG.iterate_succ_strict_growth hp))) (by omega))
      (ν.half_module.two_pow_q_le_C hG every_mv_polynomial_is_bounded (hG.up hp (by omega)))
  have hB : ν.half_module.size (u * (N (σ.s c 0) ^ (σ.degree_param_map_ring_hom_group + 2) * σ.aux_poly E N c ^ σ.degree_param_map_ring_hom_group) ^ k) ≤
      G^[i + 18] b :=
    ν.half_module.dual_scalar_mul_le hG (hG.up hu (by omega)) (ν.half_module.two_pow_q_le_C hG hA (hG.up hk (by omega)))
  have hd : k * σ.degree_param_map_ring_hom_group ^ 2 ≤ G^[i + 5] b :=
    hG.dual_scalar_mul_le (hG.up hk (by omega)) (hG.two_pow_q_le_C hp (hG.iterate_bound_1000 (by norm_num)))
  have hC : ν.half_module.size (σ.transition_poly N c (k * σ.degree_param_map_ring_hom_group ^ 2) u') ≤ G^[i + 13] b :=
    hyperbolic_graph_data.size_bound_sigma_op_one hG (i := i + 5) (fun t => hG.up (hN t) (by omega)) c hd (hG.up hu' (by omega))
  have hD : ν.half_module.size (σ.cover_poly E N c * derivative (E σ.base_point_of_sigma) ^ (σ.degree_param_map_ring_hom_group - 1)) ≤ G^[i + 21] b :=
    ν.half_module.dual_scalar_mul_le hG hwr (hG.up (ν.half_module.two_pow_q_le_C hG (ν.poly_height_instance.derivative_size_bound hG (hE _))
      (hG.up (hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hp) (by omega))) (by omega))
  have hF : ν.half_module.size (u * (N (σ.s c 0) ^ (σ.degree_param_map_ring_hom_group + 2) * σ.aux_poly E N c ^ σ.degree_param_map_ring_hom_group) ^ k -
      σ.transition_poly N c (k * σ.degree_param_map_ring_hom_group ^ 2) u' *
        (σ.cover_poly E N c * derivative (E σ.base_point_of_sigma) ^ (σ.degree_param_map_ring_hom_group - 1)) ^ k) ≤ G^[i + 30] b :=
    hG.up (ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (hG.up hB (by omega))
      (ν.half_module.dual_scalar_mul_le hG (hG.up hC (by omega)) (ν.half_module.two_pow_q_le_C hG hD (hG.up hk (by omega))))) (by omega)
  exact (ring_hom_map_preserves_relation π E N c k u u').2
    (h.approximation_divisibility_mv_monic hG (i := i + 30) hm (hG.up (hE _) (by omega)) hF ((ring_hom_map_preserves_relation ρ E N c k u u').1 H))

section Core

variable (h : kernel_vanishing_condition ν (G^[i + 60] b) π ρ) (hσ : σ.model_bounded (G^[i] b)) {x : σ.constraint_type_map_ring_hom_group → R}
  (hx : ∀ l, ν.size (x l) ≤ G^[i] b) (H : hyperbolic_graph_data.Core fun l => ρ (x l))
include h hσ hx H

private theorem remainder_divisibility_pi (c : σ.Γ) :
    dual_basis_condition_linear_recurrence_and_polynomial_bounds (fun a q => π (x (.irred c a q))) fun a => ternary_op (hyperbolic_graph_data.eqn_poly (fun l => π (x l)) c)
      (derivative (hyperbolic_graph_data.eqn_poly (fun l => π (x l)) c)) (specific_monomial_is_polynomial A σ.degree_param_map_ring_hom_group a) %ₘ
        hyperbolic_graph_data.eqn_poly (fun l => π (x l)) c := by
  have hE : ν.half_module.size (hyperbolic_graph_data.eqn_poly x c) ≤ G^[i + 10] b := hσ.size_bound_size_bound_group_2 hG hx c
  have hp : σ.degree_param_map_ring_hom_group ≤ G^[i + 3] b := hσ.degree_param_bound hG
  refine multivariate_divisibility_transfer hG (i := i + 42) (h.val_tendsto_inf hG (by omega)) (l := fun a q => .irred c a q)
    (fun a => ((eval_at_c_is_admissible c).ternary_op (eval_at_c_is_admissible c).bounded_poly_derivative (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.specific_monomial_is_polynomial _ a)).modby_mono
      (eval_at_c_is_admissible c) fun _ _ y => hyperbolic_graph_data.poly_c_is_monic y c)
    (hG.up (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 1) (by norm_num)) hp) (by omega)) (fun w => hG.up (hx w) (by omega))
    (fun a => ?_) (H.irred c)
  exact ν.poly_height_instance.valuation_bound_poly_mod_iterated hG (i := i + 34)
    (ν.ternary_operation_size_bound hG (hG.up hE (by omega)) (ν.poly_height_instance.derivative_size_bound hG hE)
      (ν.monomial_pair_construction_size_bound hG (hG.up hp (by omega)) a))
    (hG.up hE (by omega))

private theorem derivative_power_divisibility_pi (c : σ.Γ) :
    hyperbolic_graph_data.eqn_poly (fun l => π (x l)) c ∣
      hyperbolic_graph_data.num_poly (fun l => π (x l)) c (σ.s c 0) * hyperbolic_graph_data.unit_poly_map_ring_hom_group (fun l => π (x l)) c -
      derivative (hyperbolic_graph_data.eqn_poly (fun l => π (x l)) c) ^ (4 * σ.degree_param_map_ring_hom_group + 1) := by
  have hE : ν.half_module.size (hyperbolic_graph_data.eqn_poly x c) ≤ G^[i + 10] b := hσ.size_bound_size_bound_group_2 hG hx c
  have hp : σ.degree_param_map_ring_hom_group ≤ G^[i + 3] b := hσ.degree_param_bound hG
  refine divisibility_transfer_rho_to_pi hG (i := i + 16) (h.val_tendsto_inf hG (by omega)) (eval_at_c_is_admissible c)
    (((eval_with_param_is_admissible c (σ.s c 0)).mul (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.sum_monomial_from_coefficients fun q => .unit c q)).sub_2
      ((eval_at_c_is_admissible c).bounded_poly_derivative.pow (4 * σ.degree_param_map_ring_hom_group + 1))) (hyperbolic_graph_data.poly_c_is_monic x c) (hG.up hE (by omega)) ?_
    (H.unit c)
  exact ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG
    (hG.up (ν.half_module.dual_scalar_mul_le hG (hσ.size_bound_size_bound_group_3 hG hx c _) (hσ.size_bound_size_bound_group_4 hG hx c)) (by omega))
    (ν.half_module.two_pow_q_le_C hG (hG.up (ν.poly_height_instance.derivative_size_bound hG hE) (by omega))
      (hG.up (hG.iterate_succ_strict_growth (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 1) (by norm_num)) hp)) (by omega)))

private theorem nonzero_remainder_divisibility_pi (c : σ.Γ) :
    dual_basis_condition_linear_recurrence_and_polynomial_bounds (fun (_ : Unit) q => π (x (.nonzero c q))) fun _ =>
      (hyperbolic_graph_data.num_poly_base (fun l => π (x l)) (σ.s c 0) *
          σ.aux_poly (hyperbolic_graph_data.eqn_poly (fun l => π (x l))) (hyperbolic_graph_data.num_poly_base (fun l => π (x l))) c) %ₘ
        hyperbolic_graph_data.eqn_poly_base (fun l => π (x l)) := by
  have hE : ∀ c, ν.half_module.size (hyperbolic_graph_data.eqn_poly x c) ≤ G^[i + 10] b := hσ.size_bound_size_bound_group_2 hG hx
  have hN : ∀ t, ν.half_module.size (hyperbolic_graph_data.num_poly_base x t) ≤ G^[i + 10] b := hσ.size_bound_size_bound_group_3 hG hx σ.base_point_of_sigma
  have hp : σ.degree_param_map_ring_hom_group ≤ G^[i + 3] b := hσ.degree_param_bound hG
  have every_mv_polynomial_is_bounded : ν.half_module.size (σ.aux_poly (hyperbolic_graph_data.eqn_poly x) (hyperbolic_graph_data.num_poly_base x) c) ≤ G^[i + 24] b :=
    (hσ.mono (hG.lift_iterate_monotone (by omega) le_rfl)).size_bound_sigma_op_two hG hE hN c
  refine multivariate_divisibility_transfer hG (i := i + 33) (h.val_tendsto_inf hG (by omega)) (α := Unit) (l := fun _ q => .nonzero c q)
    (fun _ => ((eval_with_param_is_admissible σ.base_point_of_sigma (σ.s c 0)).mul (combined_eval_is_admissible c)).modby_mono
      (eval_at_c_is_admissible σ.base_point_of_sigma) fun _ _ y => hyperbolic_graph_data.poly_c_is_monic y σ.base_point_of_sigma)
    (hG.up (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 2) (by norm_num)) (hG.two_pow_q_le_C hp (hG.iterate_bound_1000 (i := i + 1) (by norm_num))))
      (by omega))
    (fun w => hG.up (hx w) (by omega)) (fun _ => ?_) (H.nonzero c)
  exact ν.poly_height_instance.valuation_bound_poly_mod_iterated hG (i := i + 25)
    (ν.half_module.dual_scalar_mul_le hG (hG.up (hN _) (by omega)) every_mv_polynomial_is_bounded) (hG.up (hE _) (by omega))

private theorem divides_two_expressions :
    hyperbolic_graph_data.eqn_poly_base (fun l => π (x l)) ∣
        hyperbolic_graph_data.num_poly_base (fun l => π (x l)) (σ.s σ.base_point_of_sigma 1) -
          C X * hyperbolic_graph_data.num_poly_base (fun l => π (x l)) (σ.s σ.base_point_of_sigma 0) ∧
      hyperbolic_graph_data.eqn_poly_base (fun l => π (x l)) ∣
        hyperbolic_graph_data.num_poly_base (fun l => π (x l)) (σ.s σ.base_point_of_sigma 2) -
          Y * hyperbolic_graph_data.num_poly_base (fun l => π (x l)) (σ.s σ.base_point_of_sigma 0) := by
  have hE : ν.half_module.size (hyperbolic_graph_data.eqn_poly_base x) ≤ G^[i + 10] b := hσ.size_bound_size_bound_group_2 hG hx _
  have hN : ∀ t, ν.half_module.size (hyperbolic_graph_data.num_poly_base x t) ≤ G^[i + 10] b := hσ.size_bound_size_bound_group_3 hG hx σ.base_point_of_sigma
  constructor
  · refine divisibility_transfer_rho_to_pi hG (i := i + 12) (h.val_tendsto_inf hG (by omega)) (eval_at_c_is_admissible σ.base_point_of_sigma)
      ((eval_with_param_is_admissible _ (σ.s σ.base_point_of_sigma 1)).sub_2 (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.indeterminate_X_commutes_with_ring_map.mul (eval_with_param_is_admissible _ (σ.s σ.base_point_of_sigma 0))))
      (hyperbolic_graph_data.poly_c_is_monic x _) (hG.up hE (by omega)) ?_ H.mapped_w_divisibility
    exact ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (hG.up (hN _) (by omega))
      (ν.half_module.dual_scalar_mul_le hG (ν.poly_height_instance.constant_poly_size_bound hG (ν.indeterminate_size_bound hG (i := i + 9))) (hN _))
  · refine divisibility_transfer_rho_to_pi hG (i := i + 12) (h.val_tendsto_inf hG (by omega)) (eval_at_c_is_admissible σ.base_point_of_sigma)
      ((eval_with_param_is_admissible _ (σ.s σ.base_point_of_sigma 2)).sub_2 (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.var_Y.mul (eval_with_param_is_admissible _ (σ.s σ.base_point_of_sigma 0))))
      (hyperbolic_graph_data.poly_c_is_monic x _) (hG.up hE (by omega)) ?_ H.scale_by_five_modulus
    exact ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (hG.up (hN _) (by omega))
      (ν.half_module.dual_scalar_mul_le hG (ν.poly_height_instance.indeterminate_size_bound hG (i := i + 9)) (hN _))

private theorem divisibility_of_composed_map (c : σ.Γ) :
    hyperbolic_graph_data.eqn_poly_base (fun l => π (x l)) ∣
      σ.transition_poly (hyperbolic_graph_data.num_poly_base (fun l => π (x l))) c σ.degree_param_map_ring_hom_group (hyperbolic_graph_data.eqn_poly (fun l => π (x l)) c) := by
  have hE : ∀ c, ν.half_module.size (hyperbolic_graph_data.eqn_poly x c) ≤ G^[i + 10] b := hσ.size_bound_size_bound_group_2 hG hx
  refine divisibility_transfer_rho_to_pi hG (i := i + 18) (h.val_tendsto_inf hG (by omega)) (eval_at_c_is_admissible σ.base_point_of_sigma)
    (hyperbolic_graph_data.preserves_poly_family_map_ring_hom_group_2 (fun t => eval_with_param_is_admissible σ.base_point_of_sigma t) (eval_at_c_is_admissible c) c σ.degree_param_map_ring_hom_group)
    (hyperbolic_graph_data.poly_c_is_monic x _) (hG.up (hE _) (by omega)) ?_ (H.eqn c)
  exact hyperbolic_graph_data.size_bound_sigma_op_one hG (hσ.size_bound_size_bound_group_3 hG hx σ.base_point_of_sigma) c (hG.up (hσ.degree_param_bound hG) (by omega)) (hE c)

private theorem relation_composed (c : σ.Γ) (t : σ.poly_degree_bound_structure) :
    σ.transition_divisibility (hyperbolic_graph_data.eqn_poly (fun l => π (x l))) (hyperbolic_graph_data.num_poly_base (fun l => π (x l))) c (σ.wt t)
      (hyperbolic_graph_data.num_poly_base (fun l => π (x l)) t) (hyperbolic_graph_data.num_poly (fun l => π (x l)) c t) := by
  have h_rho_3 : hyperbolic_graph_data.eqn_poly (fun l => ρ (x l)) = fun c => (hyperbolic_graph_data.eqn_poly x c).map (mapRingHom ρ) :=
    funext fun c => hyperbolic_graph_data.poly_c_map_ring_hom ρ x c
  have h_norm_inv : hyperbolic_graph_data.num_poly_base (fun l => ρ (x l)) = fun t => (hyperbolic_graph_data.num_poly_base x t).map (mapRingHom ρ) :=
    funext fun t => hyperbolic_graph_data.poly_cs_map_ring_hom ρ x _ t
  have h_map_ring_hom_eq : hyperbolic_graph_data.eqn_poly (fun l => π (x l)) = fun c => (hyperbolic_graph_data.eqn_poly x c).map (mapRingHom π) :=
    funext fun c => hyperbolic_graph_data.poly_c_map_ring_hom π x c
  have num_poly_map_comm : hyperbolic_graph_data.num_poly_base (fun l => π (x l)) = fun t => (hyperbolic_graph_data.num_poly_base x t).map (mapRingHom π) :=
    funext fun t => hyperbolic_graph_data.poly_cs_map_ring_hom π x _ t
  have H' := H.transition c t
  rw [h_rho_3, h_norm_inv, hyperbolic_graph_data.poly_cs_map_ring_hom] at H'
  rw [h_map_ring_hom_eq, num_poly_map_comm, hyperbolic_graph_data.poly_cs_map_ring_hom]
  exact (h.val_tendsto_inf hG (i := i + 50) (by omega)).sigma_divisibility_transfer hG (i := i + 10) (hσ.mono (hG.lift_iterate_monotone (by omega) le_rfl))
    (hyperbolic_graph_data.poly_c_is_monic x _) (hσ.size_bound_size_bound_group_2 hG hx) (hσ.size_bound_size_bound_group_3 hG hx _) (hG.up (hσ.weight t) (by omega))
    (hσ.size_bound_size_bound_group_3 hG hx _ t) (hσ.size_bound_size_bound_group_3 hG hx c t) H'

private theorem power_sum_divisibility (k : Fin 2) (j : Fin 3) :
    hyperbolic_graph_data.eqn_poly_base (fun l => π (x l)) ∣
      hyperbolic_graph_data.num_poly_base (fun l => π (x l)) (σ.s (σ.base k) j) ^ (4 * σ.degree_param_map_ring_hom_group + 1) -
      ∑ k', σ.transition_poly (hyperbolic_graph_data.num_poly_base (fun l => π (x l))) (σ.base k') (3 * σ.degree_param_map_ring_hom_group + 1)
          (hyperbolic_graph_data.cover_poly_from_constraint (fun l => π (x l)) k j k') *
        (hyperbolic_graph_data.num_poly_base (fun l => π (x l)) (σ.s (σ.base k') 0) *
          σ.aux_poly (hyperbolic_graph_data.eqn_poly (fun l => π (x l))) (hyperbolic_graph_data.num_poly_base (fun l => π (x l))) (σ.base k')) := by
  have hE : ∀ c, ν.half_module.size (hyperbolic_graph_data.eqn_poly x c) ≤ G^[i + 10] b := hσ.size_bound_size_bound_group_2 hG hx
  have hN : ∀ t, ν.half_module.size (hyperbolic_graph_data.num_poly_base x t) ≤ G^[i + 10] b := hσ.size_bound_size_bound_group_3 hG hx σ.base_point_of_sigma
  have hp : σ.degree_param_map_ring_hom_group ≤ G^[i + 3] b := hσ.degree_param_bound hG
  have every_mv_polynomial_is_bounded : ∀ c, ν.half_module.size (σ.aux_poly (hyperbolic_graph_data.eqn_poly x) (hyperbolic_graph_data.num_poly_base x) c) ≤ G^[i + 24] b :=
    (hσ.mono (hG.lift_iterate_monotone (by omega) le_rfl)).size_bound_sigma_op_two hG hE hN
  have h3 : 3 * σ.degree_param_map_ring_hom_group + 1 ≤ G^[i + 10] b :=
    hG.up (hG.iterate_succ_strict_growth (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 1) (by norm_num)) hp)) (by omega)
  refine divisibility_transfer_rho_to_pi hG (i := i + 28) (h.val_tendsto_inf hG (by omega)) (eval_at_c_is_admissible σ.base_point_of_sigma)
    (((eval_with_param_is_admissible _ (σ.s (σ.base k) j)).pow (4 * σ.degree_param_map_ring_hom_group + 1)).sub_2 (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.finsum_x Finset.univ fun k' _ =>
      (hyperbolic_graph_data.preserves_poly_family_map_ring_hom_group_2 (fun t => eval_with_param_is_admissible σ.base_point_of_sigma t) (commutes_with_ring_map_linear_recurrence_and_polynomial_bounds.sum_monomial_from_coefficients fun q => .cover k j k' q)
        (σ.base k') (3 * σ.degree_param_map_ring_hom_group + 1)).mul ((eval_with_param_is_admissible _ (σ.s (σ.base k') 0)).mul (combined_eval_is_admissible (σ.base k')))))
    (hyperbolic_graph_data.poly_c_is_monic x _) (hG.up (hE _) (by omega)) ?_ (H.cover k j)
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ G^[i + 26] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.iterate_bound_1000 (by norm_num)
  refine ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (hG.up (ν.half_module.two_pow_q_le_C hG (hN _)
    (hG.up (hG.iterate_succ_strict_growth (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 1) (by norm_num)) hp)) (by omega))) (by omega))
    (ν.half_module.norm_finset_sum_le_padic_norm_bounds_and_embeddings hG hcard fun k' _ => ?_)
  exact ν.half_module.dual_scalar_mul_le hG
    (hG.up (hyperbolic_graph_data.size_bound_sigma_op_one hG hN (σ.base k') h3 (hσ.size_bound_size_bound_group_5 hG hx k j k')) (by omega))
    (ν.half_module.dual_scalar_mul_le hG (hG.up (hN _) (by omega)) (every_mv_polynomial_is_bounded _))

private theorem property_holds_linear_recurrence_and_polynomial_bounds : σ.inf_condition (hyperbolic_graph_data.eqn_poly (fun l => π (x l))) (hyperbolic_graph_data.num_poly_base (fun l => π (x l))) := by
  have hN : ∀ t, ν.half_module.size (hyperbolic_graph_data.num_poly_base x t) ≤ G^[i + 10] b := hσ.size_bound_size_bound_group_3 hG hx σ.base_point_of_sigma
  have hE : ν.half_module.size (hyperbolic_graph_data.eqn_poly_base x) ≤ G^[i + 10] b := hσ.size_bound_size_bound_group_2 hG hx _
  have hp : σ.degree_param_map_ring_hom_group ≤ G^[i + 3] b := hσ.degree_param_bound hG
  have hn : ∀ {e : ℕ}, e ≤ 1000 → e ≤ G^[i + 10] b := fun he => hG.iterate_bound_1000 (i := i + 8) he
  refine divisibility_transfer_rho_to_pi hG (i := i + 19) (h.val_tendsto_inf hG (by omega)) (eval_at_c_is_admissible σ.base_point_of_sigma)
    (((eval_with_param_is_admissible _ (σ.s (σ.base 1) 0)).pow 19).sub_2
      (((eval_with_param_is_admissible _ (σ.inf 0)).mul ((eval_with_param_is_admissible _ (σ.s σ.base_point_of_sigma 0)).pow 9)).add
        ((eval_with_param_is_admissible _ (σ.inf 1)).mul (((eval_with_param_is_admissible _ (σ.s σ.base_point_of_sigma 0)).pow 8).mul
          ((eval_at_c_is_admissible σ.base_point_of_sigma).bounded_poly_derivative.pow (4 * σ.degree_param_map_ring_hom_group))))))
    (hyperbolic_graph_data.poly_c_is_monic x _) (hG.up hE (by omega)) ?_ H.inf
  exact ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (hG.up (ν.half_module.two_pow_q_le_C hG (hN _) (hn (by norm_num))) (by omega))
    (hG.up (ν.half_module.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG
      (hG.up (ν.half_module.dual_scalar_mul_le hG (hG.up (hN _) (by omega)) (ν.half_module.two_pow_q_le_C hG (hN _) (hn (by norm_num))))
        (by omega))
      (ν.half_module.dual_scalar_mul_le hG (hG.up (hN _) (by omega)) (ν.half_module.dual_scalar_mul_le hG
        (hG.up (ν.half_module.two_pow_q_le_C hG (hN _) (hn (by norm_num))) (by omega))
        (ν.half_module.two_pow_q_le_C hG (ν.poly_height_instance.derivative_size_bound hG hE)
          (hG.up (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 1) (by norm_num)) hp) (by omega))))))
      (by omega))

end Core

theorem kernel_vanishing_condition.combined_construction (h : kernel_vanishing_condition ν (G^[i + 60] b) π ρ) (hσ : σ.model_bounded (G^[i] b)) {x : σ.constraint_type_map_ring_hom_group → R}
    (hx : ∀ l, ν.size (x l) ≤ G^[i] b) (H : hyperbolic_graph_data.Core fun l => ρ (x l)) : hyperbolic_graph_data.Core fun l => π (x l) :=
  ⟨remainder_divisibility_pi hG h hσ hx H, derivative_power_divisibility_pi hG h hσ hx H, nonzero_remainder_divisibility_pi hG h hσ hx H, (divides_two_expressions hG h hσ hx H).1,
    (divides_two_expressions hG h hσ hx H).2, divisibility_of_composed_map hG h hσ hx H, relation_composed hG h hσ hx H, power_sum_divisibility hG h hσ hx H,
    property_holds_linear_recurrence_and_polynomial_bounds hG h hσ hx H⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
