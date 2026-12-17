module
public import Proofs.energy_bound_monotone
public import Proofs.exponential_sum_bounds

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation}

theorem fibonacci_sum_shift_bound (b : subspace_embedding M T) (G : growth_data_exponential_sum_lattice_energy M) {P : ℕ} (hP : P.Prime) (h_extra_24 : T.scalar_map_padic_val_property P) {K : ℕ}
    (hK : 1 ≤ K) {x : T.Sub Unit} (hx : x ∈ T.L Unit) {φ : ℝ} (hxb : T.main_estimates_and_descent x φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), T.limit_under_at_top_def (b.conjugate_tau (G.fib (v₀ + P * j))) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), T.limit_under_at_top_def (b.conjugate_tau (G.fib (v₁ + P * j))) x +
        2 ^ (K - 1) * (4 * (K + 1) * G.dg) := by
  classical
  have hE : (0 : ℝ) ≤ 2 ^ (K + 1) := by positivity
  have h_degree_bound_36 : T.o ∈ T.L Unit := by
    have := T.o_in_C_unit Unit
    rwa [ring_like_structure_on_relation.sub_pow_unit_eq_id] at this
  have h_valuation_eq : T.o ∈ T.C Unit := T.pointwise_bound Unit h_degree_bound_36
  have hxC : x ∈ T.C Unit := T.pointwise_bound Unit hx
  have scaled_bound_lower : T.nat_poly_bound_growth_bound_predicates (-φ) x ∈ T.L Unit := ring_like_structure_on_relation.eval_of_le_member_in_le _ hx
  have hon : T.o ≤ T.nat_poly_bound_growth_bound_predicates (-φ) x := by
    have h1 : T.nat_poly_bound_growth_bound_predicates (-φ) (T.nat_poly_bound_growth_bound_predicates φ T.o) ≤ T.nat_poly_bound_growth_bound_predicates (-φ) x :=
      (ring_like_structure_on_relation.strict_mono_iff (-φ) (T.power_in_span _ _ h_valuation_eq) hxC).2 hxb.1
    rwa [← ring_like_structure_on_relation.add_apply_2 _ _ h_valuation_eq, neg_add_cancel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq] at h1
  have n_le_e : T.nat_poly_bound_growth_bound_predicates (-φ) x ≤ T.nat_poly_bound_growth_bound_predicates (-(2 ^ (K + 1))) T.o := by
    have h2 : T.nat_poly_bound_growth_bound_predicates (-φ) x ≤ T.nat_poly_bound_growth_bound_predicates (-φ) (T.nat_poly_bound_growth_bound_predicates (-φ) T.o) :=
      (ring_like_structure_on_relation.strict_mono_iff (-φ) hxC (T.power_in_span _ _ h_valuation_eq)).2 hxb.2
    rw [← ring_like_structure_on_relation.add_apply_2 _ _ h_valuation_eq] at h2
    exact h2.trans (ring_like_structure_on_relation.antitone_in_time (by linarith) h_valuation_eq)
  have h_support_finite_7 : T.o ≤ T.nat_poly_bound_growth_bound_predicates (-(2 ^ (K + 1))) T.o := by
    have h3 := ring_like_structure_on_relation.antitone_in_time (show -(2 : ℝ) ^ (K + 1) ≤ 0 by linarith) h_valuation_eq
    rwa [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq] at h3
  have key : ∀ j : ℕ, T.limit_under_at_top_def (b.conjugate_tau (G.fib (v₀ + P * j))) x ≤
      T.limit_under_at_top_def (b.conjugate_tau (G.fib (v₁ + P * j))) x +
        delta_i b (T.nat_poly_bound_growth_bound_predicates (-φ) x) (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₀ + P * j) (2 ^ (K + 1)) +
        delta_i b T.o (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₁ + P * j) (2 ^ (K + 1)) := by
    intro j
    have s₀ := (sandwich_eq_four_smul b hE scaled_bound_lower hon n_le_e G (2 ^ (K - 1)) (v₀ + P * j)).2
    have s₁ := (sandwich_eq_four_smul b hE scaled_bound_lower hon n_le_e G (2 ^ (K - 1)) (v₁ + P * j)).1
    have p₀ := ring_like_structure_on_relation.height_shift_by_scaling (b.pure (G.fib (v₀ + P * j))).1 hx φ
    have p₁ := ring_like_structure_on_relation.height_shift_by_scaling (b.pure (G.fib (v₁ + P * j))).1 hx φ
    have r₀ := (b.pure (G.fib (v₀ + P * j))).2
    have r₁ := (b.pure (G.fib (v₁ + P * j))).2
    rw [G.norm_of_eq_step_size] at r₀ r₁
    rw [r₀] at p₀
    rw [r₁] at p₁
    linarith
  have a₀ := exponential_sum_geometric_bound b hP h_extra_24 hE scaled_bound_lower hon n_le_e G v₀ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have a₁ := exponential_sum_geometric_bound b hP h_extra_24 hE h_degree_bound_36 le_rfl h_support_finite_7 G v₁ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 ^ (K - 1))) => key j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hsplit : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * G.dg) =
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) + 2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by ring
  linarith

end additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
