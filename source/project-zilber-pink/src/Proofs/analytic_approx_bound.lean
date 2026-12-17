import Proofs.analytic_coefficient_bounds
import Proofs.ackermann_tower_properties
import Proofs.tower_exp_growth_bounds
import Proofs.polynomial_analytic_bounds
import Proofs.idempotent_existence
import Proofs.analytic_jacobian_determinant

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace fast_growing_bounds_algebraic.Z.analytic_approximation_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.Z.weight_diagonal_matrix almost_complex_lattice_automorphic.H Matrix Filter Topology Metric
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)

theorem bounded_denominators_over_number_field {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯 M} (b : D.Base M θ 𝒯) {c : group_action_analytic_solution.chart_data_structure D} {v₀ v₁ : algebraic_element c.N} (h₀ : v₀ ∈ c.Ω)
    (h : v₁ ∈ c.Ω) {ε a : ℝ} {e i m n q : ℕ} (ε0 : 0 < ε) (a0 : 0 < a) (symplectic_block_from_XZ : six_condition_conjunction_structure i c.N n)
    (norm_determinant_invariance_under_action : ∀ t r, uniformly_expressible_family D t → r = ε * product_norm_ratio_sum D θ 𝒯 (t *ᵥ c.pt v₀) ^ e → ∃ i₀, ∃ I : Fin c.N → _, r ≤ 1 ∧ (∀ i, ‖proportional_entries_from θ i₀ (t *ᵥ c.pt v₀) i‖ ≤ 1) ∧
      AnalyticOnNhd ℂ (fun v => proportional_entries_from θ i₀ (t *ᵥ c.pt v) ∘ I) (ball v₀ r) ∧ (∀ v ∈ ball v₀ r, ‖proportional_entries_from θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      r ≤ ‖(fderiv ℂ (fun v => proportional_entries_from θ i₀ (t *ᵥ c.pt v) ∘ I) v₀).det‖)
    (dep : ∀ y ∈ D.X, ∃ α, character_span_and_polynomial_separation D q α ∧ a * product_norm_ratio_sum D θ 𝒯 y ≤ product_norm_ratio_sum D θ 𝒯 (map_submodule_by_linear D α y) ^ (e * (n * (n * m)))) : ∃ B : ℝ, ∀ t, uniformly_expressible_family D t →
    ∃ (α : sq_matrix D.n ℚ) (i₀ : _), character_span_and_polynomial_separation D q α ∧ (∀ j, ‖proportional_entries_from θ i₀ (map_submodule_by_linear D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
      ∀ s (A : algebraic_element s → Fin s → algebraic_element s) (v : algebraic_element s → algebraic_element c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
        (∀ j, iterated_derivative_norm_bound A i (fun w' => proportional_entries_from θ i₀ (map_submodule_by_linear D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
          (∀ j, iterated_derivative_norm_bound A i (fun w' => v w' j - v₁ j) w x') ∧ product_norm_ratio_sum D θ 𝒯 (t *ᵥ c.pt v₁) * x' ^ m ≤ B * x ^ (n * (n * m)) := by
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed, -⟩ := almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter.mid D ⊤ _ ⟨(c.bij.1 _ h).1, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩ _ ⟨(c.bij.1 _ h₀).1, L.mem_real_span_top⟩
  have k : ∀ u ∈ c.Ω, g *ᵥ c.pt (c.cd (g *ᵥ c.pt u)) = c.pt u := fun u m => by
    rw [(c.bij.2 _ (g1.2 _ (c.bij.1 _ m).1)).2.1, mulVec_mulVec, g2, one_mulVec]
  obtain rfl : c.cd (g *ᵥ c.pt v₁) = v₀ := by rw [eta2_over_eta3_cubed, (c.bij.1 _ h₀).2]
  obtain ⟨ρ, product_triple_homomorphism, hρ⟩ := eventually_nhds_iff_ball.1 (((almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter.analytic_det_one_holds D c g g1 _ h₀).1.continuousAt.eventually (closedBall_mem_nhds _ one_pos)).and
    (c.op.1.mem_nhds h₀))
  simp only [k _ h, (c.bij.1 _ h).2] at hρ
  obtain ⟨r, height_zero_real, r1, r2⟩ : ∃ r, 0 < r ∧ r ≤ 1 ∧ r ≤ ρ := ⟨_, lt_min one_pos product_triple_homomorphism, min_le_left _ _, min_le_right _ _⟩
  refine ⟨a⁻¹ * (2 / r * (2 * 3 / ε) ^ n) ^ (n * m), fun t ht => ?_⟩
  have y := ht.2 _ (c.bij.1 _ h).1
  obtain ⟨α, d, l⟩ := dep _ y
  have submonoid_element_is_nonsingular : uniformly_expressible_family D (α.map (Rat.cast : ℚ → ℝ)) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.equiv_implies_bijective_and_image_containment d.1).1.1),
    L.hom_equivariance_of_ad d.1.2.2⟩, d.1.2.2.2⟩
  obtain ⟨i₀, I, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := norm_determinant_invariance_under_action _ _ (ultraproduct_germs_and_hyperfilter.positive_component_mul (ultraproduct_germs_and_hyperfilter.positive_component_mul submonoid_element_is_nonsingular ht) g1) rfl
  have E := height_positive_multivariate_polynomial_analytic_bounds b (submonoid_element_is_nonsingular.2 _ y)
  simp only [← mulVec_mulVec, k _ h] at p1 p2 two_pow_le_ack_three pow_four_le_two_pow ad_H_is_diagonalizable
  refine ⟨α, i₀, d, p2, fun s A v w x hA boolean_component_weight e0 x1 hj => ?_⟩
  subst e0
  have o := boolean_component_weight.continuousAt.eventually (c.op.1.mem_nhds h)
  have hz := (almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter.analytic_det_one_holds D c g g1 _ h).1.comp boolean_component_weight
  have c0_prime_bound : 1 ≤ (2 * 3 * x / _) ^ n := one_le_pow₀ ((one_le_div (mul_pos ε0 (pow_pos E e))).2 (by linarith))
  refine ⟨_, one_le_pow₀ ((one_le_div height_zero_real).2 (by linarith)), fun j => analyticNormBound_congr (o.mono fun u m => by
    simp only [Function.comp_apply, k _ m, (c.bij.1 _ m).2]) ((symplectic_block_from_XZ s A w _ r 1 _ hA hz height_zero_real r1 le_rfl c0_prime_bound).1
      (fun u => c.cd (g *ᵥ c.pt u) j - v w j) (fun u m => (analyticAt_pi_iff.1 (almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter.analytic_det_one_holds D c g g1 _ (hρ u (ball_subset_ball r2 m)).2).1 j).sub
        analyticAt_const) (fun u m => (norm_le_pi_norm (_ - v w) j).trans (mem_closedBall_iff_norm.1 (hρ u (ball_subset_ball r2 m)).1))
      ((symplectic_block_from_XZ s A w _ _ 3 x hA hz (by positivity) p1 (by norm_num) x1).2 _ two_pow_le_ack_three (fun u z => (pi_norm_le_iff_of_nonneg (by norm_num)).2
        fun j => (pow_four_le_two_pow u z).trans' (norm_le_pi_norm _ (I j))) ad_H_is_diagonalizable fun j => analyticNormBound_congr (o.mono fun u m => by
          simp only [Function.comp_apply, k _ m, map_submodule_by_linear]) (hj (I j)))),
    (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ a0).2 l) (by positivity)).trans_eq ?_⟩
  rw [← pow_mul, pow_mul _ e, pow_mul _ n (n * m), pow_mul x, mul_assoc, mul_assoc a⁻¹, ← mul_pow, ← mul_pow, map_submodule_by_linear]
  congr 2
  simp only [div_pow, mul_pow]
  field_simp
theorem bounded_index_satisfying_opaque_structure_exists {i N y : ℕ} (a : N ≤ y) (b : i < y) (t : 3 ≤ y) : ∃ n ≤ A 2 y, six_condition_conjunction_structure i N n := by
  have k : ∀ w, ∃ u, (w + 2) * (w + 2) ≤ u ∧ w.factorial ≤ u ∧ (u + 2) * (u + 2) ≤ tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[2] w := fun w =>
    ⟨_, tower_exp_and_integral_bounds.sq_le_pow_three w, tower_exp_and_integral_bounds.factorial_le_tower_exp w, tower_exp_and_integral_bounds.sq_le_pow_three _⟩
  refine ⟨_, (tuple_x (p := tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[2]) (fun w => ?_) (fun w => ?_) a b).trans ?_, symplectic_block_from_XZ i N⟩
  iterate 2
    obtain ⟨u, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := k w
    exact le_trans (by nlinarith) unit_shift_lemma
  rw [← Function.iterate_mul, tower_law_A]
  exact (tower_exp_and_integral_bounds.iterate_finrank_span_bound_by_ackermann _ _).trans (ack_le_ack (by omega) (trace_nilpotency_bound (by nlinarith [Nat.mul_le_mul_right (y * y) t])))
theorem iterated_bound_property_holds_analytic_approximation_bounds : iterated_bound_property_independence_tower := fun D C c F R g I v₁ h i m => by
  have b : 65536 ≤ R := I.sz.1
  have n1 : c.N ≤ D.n := by simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
  have shift_two := I.sz.2.1
  obtain ⟨v₀, h₀, ε, ε0, e, e1, norm_determinant_invariance_under_action⟩ := I.norm_determinant_invariance_under_action
  obtain ⟨n, degree_triple, symplectic_block_from_XZ⟩ := bounded_index_satisfying_opaque_structure_exists (i := i) (N := c.N) (y := R + i + m) (by omega) (by omega) (by omega)
  obtain ⟨q, q_bracket_bound, a, a0, q0, dep⟩ := I.dep (e * (n * (n * m)))
  obtain ⟨B, hB⟩ := bounded_denominators_over_number_field (C.base 3 three_pos dvd_rfl).1 h₀ h ε0 a0 symplectic_block_from_XZ norm_determinant_invariance_under_action dep
  refine ⟨q, _, B, q0, iterate_bound_step_independence_tower g (le_trans (trace_nilpotency_bound ?_) (ackermann_level_ordering (by omega) _)), hB⟩
  have l := bound_A_monotone 2 (R + i + m)
  have k := (nat_poly_bound_growth_bound_predicates (b := A 2 (R + i + m)) (k := 4) le_rfl (by omega)).trans ((tower_law_A 2 _).ge.trans (iterate_bound_by_F_independence_tower g (by omega) _))
  have matrix_right_inverse : n * (n * m) ≤ _ := Nat.mul_le_mul degree_triple (Nat.mul_le_mul degree_triple ((Nat.le_add_left m _).trans l))
  have matrix_left_inverse := Nat.mul_le_mul (e1.trans ((show R ≤ R + i + m by omega).trans l)) matrix_right_inverse
  generalize A 2 (R + i + m) = u at *
  have unit_shift_lemma : u + u * (u * u) + u * (u * (u * u)) ≤ (u + 3) ^ 4 := by nlinarith [Nat.zero_le (u * u), Nat.zero_le (u * (u * u))]
  have pair_four_eq_neg_2 : q ≤ F^[2] (R + i + m) := q_bracket_bound.trans (g.mono (by omega))
  have K_difference_in_span : F (R + i + m) ≤ F^[2] (R + i + m) := iterate_monotone_in_steps g one_le_two _
  generalize F^[2] (R + i + m) = w at *
  exact le_trans (show _ ≤ 2 * w by omega) (by nlinarith [Nat.zero_le (w ^ 3), Nat.zero_le (w ^ 2)])
end fast_growing_bounds_algebraic.Z.analytic_approximation_bounds
