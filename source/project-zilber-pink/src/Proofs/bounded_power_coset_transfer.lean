import Proofs.adic_approximation_units
import Proofs.bounded_field_degree_2
import Proofs.commutator_conjugation_properties
import Proofs.unitary_subgroup_membership
import Proofs.p_adic_condition_levels
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
open Matrix data_bundle_almost_complex_lattice_automorphic K
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (parabolic_automorphism_structure)
open Lie (is_good_transform)
open frobenius_lift_framework (OpSubgroupStructure map_int_to_rat)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open E.centralizer_idempotent_matrix_embedding (compose_single mem_centralizer_iff_commute_eigenspace_valuation_conjugation)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p d M N : ℕ} {α : sq_matrix D.n ℚ} {a b k τ τ' : sq_matrix D.n (contraction_like_map p)} {q q' : primes_neq_p p} {r : ℝ}
def main_property_at_level_2_with_tower_condition : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {D _ p _} _ _ => coprime_factorization_p_adic_valuation_galois_2 D p
theorem existence_bounded_power_and_coset (matrix_block_embedding : eigenvalue_exponentiation_property) (trace_norm_lt_one_implies_x_small : finite_order_conjugacy_property) {C : D.galois_descent_data_approximation_admissibility} (g : local_data_structure_weight_decomposition_proximity D C) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds C).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds g))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun N => 0 < N ∧ ∀ (p : ℕ) (q : primes_neq_p p),
    (∀ a, is_good_transform D.L a → a ^ N ∈ polynomial_system_condition D q) ∧ ∃ cl : sq_matrix D.n (contraction_like_map p) → Fin N, ∀ a b, is_good_transform D.L a → is_good_transform D.L b → cl a = cl b → a * b⁻¹ ∈ polynomial_system_condition D q := by
  obtain ⟨σ, ⟨P, hP⟩, -, e, -⟩ := g.approximation_main_estimate
  rw [← hP] at e
  obtain ⟨N, triangular_action_conditions, h1, cl, h2⟩ := trace_norm_lt_one_implies_x_small _ _ _ σ
  refine ⟨N, triangular_action_conditions, fun p q => ?_⟩
  obtain ⟨χ, hχ⟩ := Z_F_family (D := D) q
  obtain ⟨f, hf⟩ : ∃ f : sq_matrix D.n (contraction_like_map p) →+* sq_matrix D.n ℂ, ∀ a, P.1 * f a = χ.mapMatrix a * P.1 :=
    ⟨(matrix_conjugate P.inv_mul P.mul_inv).comp χ.mapMatrix, fun a => (congrArg _ (mul_assoc _ _ _)).trans (P.mul_inv_cancel_left _)⟩
  have a1 : ∀ a, is_good_transform D.L a → is_good_transform g.H₀.L (f a) := fun a h => ⟨h.1.map f, fun x => P.isUnit.mul_left_cancel (by
    rw [← mul_assoc, hf, mul_assoc, e, ← mul_assoc, ← mul_assoc, e, mulVec_mulVec, hf, mul_assoc _ P.1, hf, ← mulVec_mulVec,
      ← mul_assoc]
    exact congrArg (· * _) (ad_intertwining_map χ h.2 _))⟩
  have a2 : ∀ a, f a ∈ algebraic_group_decomposition.G g.H₀ ⊤ ⊤ → a ∈ polynomial_system_condition D q := fun a h => let ⟨_, m, k⟩ := intertwining_unipotent_via_split_surjection P.mul_inv e (galois_group_subring_bound matrix_block_embedding σ h)
    hχ a (Set.mem_of_eq_of_mem (P.isUnit.mul_right_cancel ((hf a).symm.trans k)) m)
  refine ⟨fun a h => a2 _ (by rw [map_pow]; exact (h1 _ (a1 a h)).1), fun a => cl (f a), fun a b h h' k => a2 _ ?_⟩
  rw [map_mul, ← inv_eq_right_inv (show f b * f b⁻¹ = 1 by
    rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h'.1), map_one])]
  exact h2 _ _ (a1 a h) (a1 b h') k
variable [Fact p.Prime]
theorem eigenvalue_conjugation_relation (trace_norm_lt_one_implies_x_small : finite_order_conjugacy_property) {C : D.galois_descent_data_approximation_admissibility} (e : p_adic_data_structure D C p) (h : le_pow_base_bound α ∈ U D.L ℂ) {c : matrix_degree_bounded.refined_local_solution_data e.w C e.s M} {x y E} (on : c.is_pull_family x y E) :
    ∃ g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ), E * le_pow_base_bound α = g * E := by
  have g2 : U e.s.L ℂ ≤ algebraic_group_decomposition.G e.H ⊤ ⊤ := e.hH.2.1 ▸ unitary_subgroup_le_G trace_norm_lt_one_implies_x_small e.hH.1
  obtain ⟨f1, f2, -⟩ := (c.fr x y E on).2.1
  obtain ⟨S, s1, -⟩ := finite_selection_bound (L.M_nonsingular D.mem) (e.hH.2.1 ▸ e.hH.1.transpose_relation) f1 f2
  exact (intertwining_unipotent_via_split_surjection s1 f2 h).imp fun _ v => ⟨g2 v.1, v.2⟩
variable (h3 : 3 < p)
include h3
omit h3 in
theorem main_result_type_is_proved : property_p1_main := fun D C _ _ => ⟨3, three_pos, fun p _ e _ h3 f => by
  induction f with
  | zero =>
    intro y y' u h
    obtain ⟨γ, g, -, k⟩ := (C.one y (C.wf _ _ _ _ h).1 y' u).1 h
    exact ⟨_, unit_in_level_set h3 (gamma_construction_in_special_set g), fun M m _ => congruent_implies_prime_congruence hasDerivAt_product_scaled (k M m)⟩
  | succ f ih =>
    intro y y' u h
    obtain ⟨y₁, v, m, -⟩ := exists_transition_and_convergence e (C.wf _ _ _ _ h).1
    obtain ⟨v', m', k⟩ := C.inv _ _ _ _ m
    have t := C.mul _ _ _ _ _ _ _ m' h
    rw [show e.v.σ.symm.trans (e.v.σ ^ (f + 1)) = e.v.σ ^ f from mul_inv_eq_of_eq_mul (pow_succ _ _)] at t
    obtain ⟨a, a1, a2⟩ := ih _ _ _ t
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := exists_u_prime_in_set h3 e m
    refine ⟨a * b, modular_set_mul_closed a1 bound_iterated, fun M m c => equiv_iff_valuation.2 fun q => norm_bounded_by_p_adic_valuation_galois_2.trans ?_ ((equiv_iff_valuation.1 (a2 M m c) q).sandwich_mul_distrib
      (equiv_iff_valuation.1 (k_leq_R_bound M m c) q) (norm_nonneg _) (int_reduction_norm_bounded _) (modular_set_implies_condition bound_iterated))⟩
    have := (equiv_iff_valuation.1 (congruent_implies_prime_congruence hasDerivAt_product_scaled (L.relation_M_multiplicative (u M) (k M m))) q).symm
    rwa [mul_one, ← mul_assoc, mul_integral_extension_automorphism_2, map_preserves_multiplication_p_adic_valuation_galois_2] at this⟩
variable (ideal_map_preservation : algebraic_group_decomposition.is_bounded_matrix) (matrix_block_embedding : eigenvalue_exponentiation_property)
include ideal_map_preservation matrix_block_embedding
theorem membership_via_norm_power (h : a ∈ transfer_structure_congruence D p) {j : ℕ} (l : 1 < j * (q.1.1 - 1)) (e : norm_bounded_by_p_adic_valuation_galois_2 q (‖(q.1.1 : ℚ_[q.1.1])‖ ^ j) (a - 1)) : a ∈ polynomial_system_condition D q := by
  have n1 := Padic.norm_p_lt_one (p := q.1.1)
  refine norm_bound_implies_unitary_membership ideal_map_preservation matrix_block_embedding (L.M_nonsingular D.mem) (invertibility_preserved_under_map (ψ q) (mem_set_implies_property h3 h)) (pow_nonneg (norm_self_positive q q.1.2.pos).le j) (fun s t => ?_) fun i j => ?_
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ_[q.1.1] (PadicAlgCl q.1.1)), norm_algebraMap', ← pow_mul]
    by_cases c : q.1.1 = s + 1
    · obtain rfl := Nat.sub_eq_of_eq_add c
      exact (pow_lt_self_of_lt_one₀ (norm_self_positive q q.1.2.pos) n1 l).trans_eq (congrArg (fun m : ℕ => ‖(m : ℚ_[q.1.1])‖) c)
    · exact (pow_lt_one₀ (norm_nonneg _) n1 (mul_ne_zero (left_ne_zero_of_mul l.ne_bot)
        (Nat.succ_ne_succ_iff.1 t.ne_one))).trans_eq (p_is_nonunit t ⟨q.1, c⟩).symm
  · rw [← map_one (ψ q).mapMatrix]
    exact ((congrArg norm (map_sub (algebraMap ℚ_[q.1.1] _) _ _).symm).trans (norm_algebraMap' _ _)).trans_le (e i j)
theorem membership_at_prime_three (h : k ∈ unit_approximation_set D p 3) : k ∈ polynomial_system_condition D ⟨⟨3, Nat.prime_three⟩, h3.ne⟩ :=
  membership_via_norm_power h3 ideal_map_preservation matrix_block_embedding h.1 (j := 1) one_lt_two (by rw [pow_one]; exact equiv_iff_valuation.1 h.2.1 _)
theorem membership_transfer_adic_approximation_submonoids (h : k ∈ compatible_subring_structure D p) : k ∈ polynomial_system_condition D q := by
  obtain ⟨γ, g, e⟩ := h _ (pow_pos q.1.2.pos 2) (distance_bound_for_approximants_probabilistic_independence_bounds hasDerivAt_product_scaled q 2)
  have := mul_mem (mem_submonoid_iff_complex_unit.2 (mem_submonoid_iff_complex_unit.1 (membership_at_prime_three h3 ideal_map_preservation matrix_block_embedding (unit_in_level_set h3 (gamma_construction_in_special_set g))))) (membership_via_norm_power h3 ideal_map_preservation matrix_block_embedding (q := q) (j := 2)
    (target_set_mul_closed (alpha_construction_in_target_set (inv_integral_extension_automorphism (unit_for g))) (special_set_subset_of_target h)) (by have := q.1.2.two_le; omega) (by
      rw [← inv_det_mul_det_eq_one (unit_for g), ← mul_sub, ← norm_pow, ← Nat.cast_pow, is_unit_inverse, ← one_mul ‖_‖]
      exact (base_element_satisfies_condition _).mul (equiv_iff_valuation.1 e q).symm one_pos.le (norm_nonneg _)))
  rwa [← mul_assoc, det_mul_inv_eq_one (unit_for g), one_mul] at this
theorem membership_at_three_transfer (h : k ∈ unit_approximation_set D p 3) : k ∈ polynomial_system_condition D q := by
  have := membership_at_prime_three h3 ideal_map_preservation matrix_block_embedding h
  obtain ⟨_, α, k, -, rfl, h2⟩ := h.1
  exact mul_mem (mem_submonoid_iff_complex_unit.2 (mem_submonoid_iff_complex_unit.1 (submonoid_right_div_cancel (membership_transfer_adic_approximation_submonoids h3 ideal_map_preservation matrix_block_embedding h2) this))) (membership_transfer_adic_approximation_submonoids h3 ideal_map_preservation matrix_block_embedding h2)
theorem eigenvalue_set_characterization (trace_norm_lt_one_implies_x_small : finite_order_conjugacy_property) (implies_E : E.is_constructible_curve D) {C : D.galois_descent_data_approximation_admissibility} (e : p_adic_data_structure D C p) (q : primes_neq_p p) : a ∈ e.good_p_adic_elements ↔ a ∈ transfer_structure_congruence D p ∧ a ∈ polynomial_system_condition D q := by
  have hk : (transpose_relation e.s.L ℚ).det ≠ 0 := e.hH.2.1 ▸ e.hH.1.transpose_relation
  have g1 : algebraic_group_decomposition.G e.H ⊤ ⊤ ≤ U e.s.L ℂ := e.hH.2.1 ▸ galois_group_subring_bound matrix_block_embedding e.hH.1
  constructor
  · rintro ⟨d, α, k, matrix_right_inverse, a1, rfl, h⟩
    refine ⟨target_set_mul_closed (alpha_construction_in_target_set a1) matrix_right_inverse.1, mul_mem (mem_submonoid_iff_complex_unit.2 ?_) (membership_at_three_transfer h3 ideal_map_preservation matrix_block_embedding matrix_right_inverse)⟩
    obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := e.M_of.gamma_component_divisibility.2
    obtain ⟨c, m, x, E, on⟩ := e.full_system_cond.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
    obtain ⟨g, m', eg⟩ := h c m x _ E on
    obtain ⟨f1, f2, l_fixes_vector_c, -⟩ := (c.fr x _ E on).2.1
    obtain ⟨S, s1, s2, cancellation_mod_three⟩ := finite_selection_bound (L.M_nonsingular D.mem) hk f1 f2
    have existence_bound_nat_param : ∀ x, S * ad e.s.L ℂ x = ad D.L ℂ (S *ᵥ x) * S := fun x => by rw [cancellation_mod_three, Matrix.mul_assoc, s1, Matrix.mul_one]
    obtain ⟨v, v1, v2⟩ := intertwining_unipotent_transfer (W := S) (fun x ⟨k, z⟩ => ⟨⟨k + 1, by
      rw [pow_succ, congrArg (_ * ·) (cancellation_mod_three x), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← intertwining_matrix_power (existence_bound_nat_param x), z, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]⟩, existence_bound_nat_param x⟩) (g1 m')
    have c1 : S * E ∈ compose_single D.L ℂ := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun x => by rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc]
    have z : E * (1 - S * E) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact integral_scaling_membership implies_E (h_complexity_nn := 1 - S * E) (fun x => (l_fixes_vector_c _).1 (by rw [mulVec_mulVec, z, zero_mulVec])) ⟨sub_mem (one_mem _) c1, by
      rw [sub_mul, one_mul, Matrix.mul_assoc, z, Matrix.mul_zero, sub_zero], v, v1, by
      rw [sub_sub_cancel, central_idempotent_commutes_with_unit c1 v1, Matrix.mul_assoc, eg, ← Matrix.mul_assoc, v2, Matrix.mul_assoc]⟩
  · rintro ⟨⟨d, α, k, a1, rfl, matrix_right_inverse⟩, h⟩
    exact ⟨d, α, k, unit_in_level_set h3 matrix_right_inverse, a1, rfl, fun _ _ _ _ _ => eigenvalue_conjugation_relation trace_norm_lt_one_implies_x_small e (mem_submonoid_iff_complex_unit.1 (submonoid_right_div_cancel (membership_transfer_adic_approximation_submonoids h3 ideal_map_preservation matrix_block_embedding matrix_right_inverse) h))⟩
omit h3
theorem main_property_at_level_7 (trace_norm_lt_one_implies_x_small : finite_order_conjugacy_property) : tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 7)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {D _ p _} e _ => ∀ d α, multiplier_structure D D d α → semiconj_map p α ∈ unit_approximation_set D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.is_pull_family x y E →
    ∃ g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ), E * le_pow_base_bound α = g * E := fun _ _ _ _ =>
  ⟨3, three_pos, fun _ _ e _ h3 _ _ _ m _ _ _ _ _ => eigenvalue_conjugation_relation trace_norm_lt_one_implies_x_small e (mem_submonoid_iff_complex_unit.1 (membership_at_prime_three h3 ideal_map_preservation matrix_block_embedding m))⟩
theorem henselian_generic_fiber_existence (trace_norm_lt_one_implies_x_small : finite_order_conjugacy_property) (approximation_main_estimate : auxiliary_field_reduction) : condition_level_10_p_adic_valuation_galois_2 := fun D _ g s => by
  obtain ⟨N, triangular_action_conditions, h⟩ := existence_bounded_power_and_coset matrix_block_embedding trace_norm_lt_one_implies_x_small g
  refine ⟨N * 3, by positivity, fun p _ e _ l => ?_⟩
  have h3 : 3 < p := by omega
  have k := fun q a => eigenvalue_set_characterization (a := a) h3 ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small (approximation_main_estimate D _ s g.tower_one_lower_bound).1 e q
  exact ⟨fun a m q => ((k q a).1 m).2, fun a m => ⟨mem_set_implies_property h3 m, (k (reduction_type_nonempty p).some _).2 ⟨mem_set_pow_closed m _, by
    rw [pow_mul]; exact pow_mem ((h p _).1 a (mem_set_implies_property h3 m)) 3⟩⟩⟩
theorem unit_group_and_sato_tate_property_adic_approximation_submonoids (trace_norm_lt_one_implies_x_small : finite_order_conjugacy_property) (approximation_main_estimate : auxiliary_field_reduction) (map_preserves_matrix : E.nilpotent_exp_approximation) (main_result_assembly_adic_approximation_submonoids : main_property_at_level_2_with_tower_condition) : unit_group_and_sato_tate_property_p_adic_valuation_galois_2 := fun D C g s => by
  obtain ⟨c, c0, hc⟩ := matrix_block_embedding _ D.L (L.M_nonsingular D.mem)
  obtain ⟨c', -, main_result_assembly_adic_approximation_submonoids⟩ := main_result_assembly_adic_approximation_submonoids D C g s
  have implies_E := (approximation_main_estimate D _ s g.tower_one_lower_bound).1
  refine ⟨(c' + 3) * c, by positivity, fun p _ e eg l => ?_⟩
  replace l := (Nat.le_mul_of_pos_right _ c0).trans_lt l
  have h3 : 3 < p := by omega
  have gi := fun q a => eigenvalue_set_characterization (a := a) h3 ideal_map_preservation matrix_block_embedding trace_norm_lt_one_implies_x_small implies_E e q
  obtain ⟨q⟩ := reduction_type_nonempty p
  refine ⟨?_, fun a m => ((gi q a).1 m).1, fun a m => ⟨?_, ?_⟩, fun _ _ _ => exists_u_prime_in_set h3 e, fun q h z => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨M, rfl⟩)
    · exact ⟨special_set_subset_of_target zero_set_in_family, fun a m => ⟨(mem_set_implies_property h3 m).1, (inverse_in_units_set h3 m).2, fun _ => target_set_mul_closed m⟩⟩
    · simp only [gi q]
      exact ⟨⟨special_set_subset_of_target zero_set_in_family, one_mem _⟩, fun a m => ⟨(mem_set_implies_property h3 m.1).1, ⟨(inverse_in_units_set h3 m.1).2, submonoid_right_div_cancel m.2 (by
        rw [left_inverse_in_units_set h3 m.1]; exact one_mem _)⟩, fun _ m' => ⟨target_set_mul_closed m.1 m'.1, mul_mem m.2 m'.2⟩⟩⟩
    · exact ⟨one_in_modular_set, fun a m => ⟨(mem_set_implies_property h3 m.1).1, inverse_in_level_set h3 m, fun _ => modular_set_mul_closed m⟩⟩
  · have u := (mem_set_implies_property h3 m).1
    obtain ⟨d, α, k, a1, rfl, matrix_right_inverse⟩ := m
    refine ⟨d, a1.1, u, (membership_char_q_scaled a1.1).2 fun q => ?_, (membership_char_q_scaled a1.1).2 fun q => ?_⟩
    · simpa only [mul_one] using (det_is_unit_in_completion a1).mul (special_set_implies_condition matrix_right_inverse) (by positivity) one_pos.le
    · rw [Matrix.mul_inv_rev, det_inv_eq_inv_det a1]
      simpa only [one_mul] using (integral_iff_unit_everywhere.1 (unit_in_level_set h3 matrix_right_inverse).2.2 q).mul (det_is_unit_in_completion (inv_integral_extension_automorphism a1)) one_pos.le (by positivity)
  · obtain ⟨d, α, a1, a2, a3⟩ := product_sum_eval h3 (main_result_assembly_adic_approximation_submonoids p e eg (by omega)) m
    exact ⟨d, _, a1, inv_integral_extension_automorphism a2, by rwa [inv_eq_left_inv (det_mul_inv_eq_one a2)]⟩
  · obtain ⟨u, u1, double_submodule_via_product⟩ := hc _ h ((q.1.1 : ℚ_[q.1.1]) ^ (c' + 3)) (pow_ne_zero _ (Nat.cast_ne_zero.2 q.1.2.ne_zero)) z
    obtain ⟨τ, t1, rfl, t2⟩ := exists_tau_in_set_satisfying_relation h3 map_preserves_matrix implies_E u1
    exact ⟨τ, (gi q τ).2 ⟨t1, unipotent_map_ring_hom_adic_approximation_submonoids_3 (algebraMap _ _) u1⟩, t2, fun x i k => by
      rw [double_submodule_via_product x i k, ← _root_.zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, mul_assoc]⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
