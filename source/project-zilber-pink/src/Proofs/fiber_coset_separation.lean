import Proofs.bounded_field_degree
import Proofs.ackermann_growth_bounds
import Proofs.invertible_pair_descends

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework.integral_dependence_proof
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.algebraic_group_decomposition almost_complex_lattice_automorphic.L
open almost_complex_lattice_automorphic.Lie (is_good_transform)

theorem zmod_char_group_homomorphism (trace_norm_lt_one_implies_x_small : finite_class_number_property) {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} (σ : Std H) : ∃ f : sq_matrix n ℂ → Fin n → Fin n,
    ∀ g g', is_good_transform H.L g → is_good_transform H.L g' → f g = f g' → g * g'⁻¹ ∈ G H ⊤ ⊤ := by
  obtain ⟨_, -, nb, -⟩ := trace_norm_lt_one_implies_x_small n l H σ
  obtain ⟨c1, -, h1⟩ := σ.parameterized_level_map
  obtain ⟨c2, h2⟩ := factorial_invertibility_implies_unit_weights (H := H)
  have u : ∀ c : ℕ, IsUnit (c.factorial : ℂ) := fun c => (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨γ, δ⟩ := h1 c1 le_rfl ℂ (u _)
  have a : ∀ g : sq_matrix n ℂ, ∃ f : Fin n → Fin n, is_good_transform H.L g → ∃ (w : differential_order.integer_vector_equiv l) (s s' : sq_matrix n ℂ), (∀ b, H.wt (f b) = w (H.wt b)) ∧
      sub_equiv_inductive H w s s' ∧ s' * g ∈ G H ⊤ ⊤ := fun g => by
    refine (em (is_good_transform H.L g)).elim (fun h => ?_) fun h => ⟨id, fun a => (h a).elim⟩
    obtain ⟨g', e⟩ := h.1.exists_right_inv
    obtain ⟨w, w_of_EE_identity, s, s', s1, s2⟩ := γ.unit_action_on_F δ (h2 c2 le_rfl ℂ (u _)) h.2 e
    choose f hf using w_of_EE_identity.1
    exact ⟨f, fun _ => ⟨w, s, s', hf, s1, s2⟩⟩
  choose f hf using a
  refine ⟨f, fun g g' h h' e => ?_⟩
  obtain ⟨w, s, s', p, q, r⟩ := hf g h
  obtain ⟨v, t, t', p', q', r'⟩ := hf g' h'
  obtain rfl : w = v := σ.weight_function_extensionality_algebraic_group_decomposition fun b => (p b).symm.trans (e ▸ p' b)
  obtain ⟨rfl, rfl⟩ := sub_equiv_inductive.is_lift_unique δ (fun b => ⟨_, p b⟩) q q'
  obtain ⟨k, bound_iterated, k_leq_R_bound, -⟩ := γ.G_has_inverses r'
  have := (nb s ⟨IsUnit.of_mul_eq_one _ q.inv, q.hm⟩).2 _ (mul_mem r bound_iterated)
  rwa [inv_eq_right_inv q.inv, ← mul_assoc, ← mul_assoc, q.inv, one_mul, mul_assoc,
    ← inv_eq_right_inv (show g' * (k * s') = 1 by rw [← mul_assoc, mul_eq_one_comm, ← mul_assoc, k_leq_R_bound])] at this
theorem main_result_span_approximation_and_modular_liftability (trace_norm_lt_one_implies_x_small : finite_class_number_property) : bounded_approximation_for_triple := fun n l H σ R b s => by
  obtain ⟨f, hf⟩ := zmod_char_group_homomorphism trace_norm_lt_one_implies_x_small σ
  obtain ⟨_, -, nb, -⟩ := trace_norm_lt_one_implies_x_small n l H σ
  refine ⟨(n ^ n).factorial, gl_scaling_invariance.up (gl_scaling_invariance.A_factorial_bound b (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 0) b s.1 s.1)), Nat.factorial_pos _, fun g h => ⟨?_, (nb g h).2⟩,
    fun g => (finFunctionFinEquiv (f g)).castLE (Nat.self_le_factorial _), fun g g' h h' e =>
      hf g g' h h' (finFunctionFinEquiv.injective (Fin.castLE_injective _ e))⟩
  have nat_poly_bound_growth_bound_predicates : ∀ i, is_good_transform H.L (g ^ i) := fun i => ⟨h.1.pow i, i.rec ((pow_zero g).symm ▸ one_in_subgroup) fun i a => (pow_succ g i).symm ▸ parabolic_automorphism_structure.mul a h.2⟩
  have k : ∀ i j, i < j → j ≤ n ^ n → f (g ^ j) = f (g ^ i) → g ^ (n ^ n).factorial ∈ G H ⊤ ⊤ := fun i j lt le e => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
    have := hf _ _ (nat_poly_bound_growth_bound_predicates _) (nat_poly_bound_growth_bound_predicates _) e
    rw [pow_add, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (nat_poly_bound_growth_bound_predicates i).1)] at this
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (m := d) (n := n ^ n) (by omega) (by omega)
    rw [hc, pow_mul]
    exact pow_mem this c
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n ^ n + 1) => f (g ^ i.1)) (by simp)
  exact ne.lt_or_gt.elim (fun a => k i j a j.is_le e.symm) fun a => k j i a i.is_le e

end fast_growing_bounds_algebraic.bounded_field_degree_framework.integral_dependence_proof
