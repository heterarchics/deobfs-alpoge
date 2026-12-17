import Proofs.galois_stability_bound_framework
import Proofs.number_field_covering_bounds
import Proofs.sieve_transfer_base_change
import Proofs.galois_descent_vanishing_transfer

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_stability_and_bound_framework.iterate_growth_properties
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic MvPolynomial fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex analytic_homogeneous_polynomial_framework analytic_homogeneous_polynomial_framework.number_field_extensions_and_covering
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix)
section
variable {B κ μ : Type} {X V : Set B} {θ : B → κ → ℂ}
theorem gcd_in_span_bound [Fintype κ] (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) {K : Subfield ℂ} {δ : ℕ} (n : Countable K) (c : definable_set_via_polynomials X θ Set.univ δ V)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ V, ∃ y' ∈ V, valid_params_probabilistic_independence_bounds (σ ∘ θ y) (θ y')) : definable_set_via_polynomials X θ K δ V := by
  have d := dq B κ V θ K n fun σ s y m => (h σ s y m).imp fun _ u => ⟨m, u.1, u.2⟩
  obtain ⟨𝒢, g, e⟩ := c
  refine ⟨{Q | complex_structure_matrix K δ Q ∧ ∀ y ∈ V, eval (θ y) Q = 0}, fun _ q => q.1, Set.ext fun y =>
    ⟨fun m => ⟨(e.le m).1, fun Q q => q.2 y m⟩, fun m => e.ge ⟨m.1, fun P p => ?_⟩⟩⟩
  obtain ⟨⟨k, l, v⟩, -⟩ := g P p
  refine Submodule.span_induction (p := fun Q _ => eval (θ y) Q = 0) (fun Q q => m.2 Q ⟨⟨⟨k, l, q.1⟩, q.2.1⟩, q.2.2⟩) (map_zero _)
    (fun _ _ _ _ a b => ?_) (fun _ _ _ a => ?_) (d k P v fun x u => (e.le u).2 P p)
  · rw [map_add, a, b, add_zero]
  · rw [smul_eval, a, mul_zero]
theorem relation_implies_dependence {p : B → μ → ℂ} (h : structure_involution_properties X θ p) {x y : B} (u : x ∈ X) (v : y ∈ X) {τ : ℂ} (e : p x = τ • p y) : valid_params_probabilistic_independence_bounds (θ x) (θ y) := by
  obtain ⟨-, t, n, P, p1, p2, two_pow_le_ack_three⟩ := h x u
  have a := (two_pow_le_ack_three x u).2 p2
  have b := (two_pow_le_ack_three x u).1
  simp only [e, fun i => theta_series_lie_algebra.hom_preserves_smul (p1 i) τ (p y)] at p2 b
  refine ⟨θ y t / θ x t, div_ne_zero ((two_pow_le_ack_three y v).2 (right_ne_zero_of_mul p2)) a, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a]
  exact mul_right_cancel₀ p2 (by linear_combination τ ^ n * θ x t * (two_pow_le_ack_three y v).1 i - θ y t * b i)
theorem ev_invariant_under_A (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : ∀ m, σ (P.coeff m) = P.coeff m) (x : κ → ℂ) : eval (σ ∘ x) P = σ (eval x P) := by
  have := map_eval σ.toRingHom x P
  rw [show map σ.toRingHom P = P from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans (h n)] at this
  exact this.symm
end
theorem intermediate_field_countable {d : ℕ} {K : IntermediateField ℚ ℂ} (h : graded_finite_generation d K) : Countable K.toSubfield := by
  obtain ⟨m, t, L, -, h1, -, rfl⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
    (IntermediateField.adjoin ℚ (Set.range t)) L).trans (max_le ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact this
theorem galois_image_membership {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} {r k l : ℕ} {θ : vec_2 D.n ℝ → κ → ℂ} {θ' : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {Θ a} (ch : chart_data_structure D θ θ' Θ k l a)
    {σ : ℂ ≃+* ℂ} (s : ∀ m i, σ ((a m).coeff i) = (a m).coeff i) {x y y'} (u : x ∈ D.X) (v : y ∈ D.X) (v' : y' ∈ D.X)
    (p : valid_params_probabilistic_independence_bounds (σ ∘ θ y) (θ x)) (e : (σ ∘ ·) '' span_membership_set D.L D.y₀ θ' {y} = span_membership_set D.L D.y₀ θ' {y'}) : valid_params_probabilistic_independence_bounds (σ ∘ θ y) (θ y') := by
  rw [ch.cone y v, ch.cone y' v'] at e
  obtain ⟨_, rfl, t, -, e : σ ∘ Θ y = _⟩ := e.le ⟨Θ y, ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩, rfl⟩
  obtain ⟨⟨c, c0, p⟩, ⟨s₁, -, e₁⟩, s₂, s0, e₂⟩ := And.intro p (And.intro (ch.par y v) (ch.par x u))
  obtain ⟨j, z : Θ x j ≠ 0⟩ := Function.ne_iff.1 (ch.inv x u).1
  obtain ⟨c', c1, p'⟩ := relation_implies_dependence ch.inv u v' (τ := c ^ k * (σ s₁ * σ (Θ y j) ^ l) / (s₂ * Θ x j ^ l) * t) (by
    rw [mul_smul, ← e]
    refine funext fun i => ?_
    have a1 : eval (θ y) (a (i, j)) = s₁ * (Θ y i * Θ y j ^ l) := congrFun e₁ (i, j)
    have a2 : eval (θ x) (a (i, j)) = s₂ * (Θ x i * Θ x j ^ l) := congrFun e₂ (i, j)
    rw [p, theta_series_lie_algebra.hom_preserves_smul (ch.hom.2 _), ev_invariant_under_A σ (s _), a1, map_mul, map_mul, map_pow] at a2
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero s0 (pow_ne_zero l z)), Function.comp_apply]
    linear_combination -a2)
  exact ⟨c' * c, mul_ne_zero c1 c0, by rw [p', p, smul_smul]⟩

theorem trace_divisibility_bound (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (embed_to_r_vector : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv) (zero_set_degree_bound_degree_bounds_and_linear_dependence : schmidt_subspace_theorem_analytic_homogeneous_polynomial_framework) (dim : rank_transfer_property) : step_two_vanishing_transfer :=
    fun D M κ _ θ 𝒯 _ _ B r θ' Θ k l a ζ b C infinite_place_coefficient_data ch bound_iterated k_leq_R_bound card_le_two_pow_T block_matrix_assembly al co matrix_conjugate h Λ u g V δ d e K e0 f ⟨T, t1, t2⟩ st => by
  obtain ⟨-, h⟩ := h Λ u g V ⟨T, fun f m => (t1 f m).imp fun _ => And.right, t2⟩
  have commutation_with_action : V ⊆ D.X := fun y m => (t2.le m).1
  obtain ⟨d0, K', f', z', ceil_t_pow, rk⟩ := field_extension_degree_bound_number_field_extensions_and_covering f al
  have matrix_compatibility_under_map : ∀ m i, (a m).coeff i ∈ K' := fun m i => IntermediateField.adjoin_simple_le_iff.2 z' (co m i)
  have index_three : 0 < b := by omega
  obtain ⟨proper_subgroup_existence, ω, o, n, h⟩ := h δ _ (b * e) K' (Nat.mul_pos index_three e0) f' z' (gcd_in_span_bound dq (K := K'.toSubfield) (intermediate_field_countable f') (F.sieve_transfer_to_X lv fr ho embed_to_r_vector B
    ⟨T, fun f m => (t1 f m).imp fun _ z => ⟨z.1, z.2.1, z.2.2, fun γ i => z.2.3 γ (u i), z.2.4⟩, t2⟩) fun σ s y m =>
      let ⟨y', m', q⟩ := st σ (fun z i => s z (ceil_t_pow i)) y m
      let ⟨_, max_bound_bounded_arithmetic_instances_3_2, p⟩ := matrix_conjugate σ (s ζ z') y (commutation_with_action m)
      ⟨y', m', galois_image_membership ch (fun j i => s _ (matrix_compatibility_under_map j i)) max_bound_bounded_arithmetic_instances_3_2 (commutation_with_action m) (commutation_with_action m') p q⟩)
  have o' := rational_num_bound (c' := iterated_power_tower_bounded_height_finiteness 3 b * (C δ (b * e) + C δ 1 + 1) ^ b) d0 index_three e0 o (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b))
  refine ⟨proper_subgroup_existence, (Nat.cast_le.2 (n.trans ((ω.le_succ.trans (Nat.le_self_pow index_three.ne' _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))).trans o', fun W m => ?_⟩
  obtain ⟨⟨w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩, S, s, A, s1, s2⟩ := h W m
  choose P p0 p1 p2 using fun c : Fin (w + 2) → Fin r => zero_set_degree_bound_degree_bounds_and_linear_dependence _ κ (Fin r) θ K K' w ω k b W (fun j i => a (c i, j)) ceil_t_pow rk k_leq_R_bound
    ((Fintype.card_fin r).trans_le card_le_two_pow_T) (w_of_EE_identity.trans k_leq_R_bound) block_matrix_assembly bound_iterated W_cubed_zero fun j i => ⟨ch.hom.2 _, matrix_compatibility_under_map _⟩
  refine ⟨⟨_, delta_le_omega_implies_covering ch ⟨Set.range fun c => rename c (P c), Set.forall_mem_range.2 fun c => F.rename_preserves_polynomial_condition (K := K.toSubfield) (p1 c) c, rfl⟩ o',
    W_Ex_zero_if_EE_eigen _ (fun y m => ⟨w_of_WEx_identity m, Set.forall_mem_range.2 fun c => (eval_rename _ _ _).trans
      ((p1 c).1.elim fun n v => (abs_le_one_cases ch (w_of_WEx_identity m) c v.2).1 (p2 c y m))⟩) fun Y one_le_y_x y2 => dim D κ r θ θ' Θ k l a ch Y w _ y2 fun c =>
        ⟨P c, p0 c, ⟨(p1 c).1, fun _ => trivial⟩, fun y m => (eval_rename _ _ _).symm.trans ((one_le_y_x m).2 _ ⟨c, rfl⟩)⟩⟩,
    S, s, A, fun x m i => (s1 x m i).trans ?_, s2⟩
  have : C δ 1 * (d * b) ≤ iterated_power_tower_bounded_height_finiteness 3 b * (C δ (b * 1) + C δ 1 + 1) ^ b * d := by
    rw [mul_comm d, ← mul_assoc, mul_comm _ b]
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (binomial_inequality_two_three b))
      (le_trans (by omega) (Nat.le_self_pow index_three.ne' _)))
  exact_mod_cast Nat.pow_le_pow_left this infinite_place_coefficient_data

end fast_growing_bounds_algebraic.galois_stability_and_bound_framework.iterate_growth_properties
