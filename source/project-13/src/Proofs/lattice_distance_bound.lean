import Proofs.sieve_embedding_height_aliases
import Proofs.bilinear_convexity_bound
import Proofs.evaluation_lipschitz_scaling
import Proofs.shear_matrix_discriminant

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

namespace lattice_weighted_bounds
variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}
structure large_parameters_hypotheses (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n) (K : ℕ) : Prop where
  range : (K + 2) * L.ρ ≤ L.S.quadratic_fourier_condition ∧ 2 * (K + 2) < L.S.pmin ∧ ((K + 2 : ℕ) : ℝ) ≤
      Real.exp L.x ∧ 4 ≤ L.ρ
  normalized_squared_norm : 2 * L.N * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π
  height : 0 ≤ L.h ∧ L.U * L.h ≤ L.top / 2 ∧
      (((K + 2 : ℕ) : ℝ) + 1) * error_term_polynomial L.S.c₀ (K + 2) L.ρ (K + 2) ≤ L.h ∧
    (2 + K / 2) * L.top + error_term_bound_sieve_bilinear_intersection_axioms L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top
  sieve_constant : 4 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η + 2 * (K + 2 : ℕ) *
      (2 * L.J) ≤ L.μ₁ ∧
    ((K + 2 : ℕ) : ℝ) + 1 ≤ L.J ∧ (L.U + 1) * L.μ₁ < L.S.card ∧ 0 ≤ L.μ₁
  valuation_subring_triple_property : 0 < L.ε ∧ √(4 * ((K + 2 : ℕ) * L.ρ) * L.S.η) ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * L.S.κ) ≤
      (2 + K / 2) * (L.ε / 2)
  power_param : ∀ r e : ℝ, 0 ≤ r → 0 ≤ e → e ≤ L.U * L.ε → L.S.κ ≤ r ^ 2 → r ^ 2 ≤
      n * L.S.κ * (L.U : ℝ) ^ 2 →
    (0 : ℝ) < L.S.lam ∧ L.S.lam / 2 ≤ r ∧ 2 * e ≤ r ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) ≤ (L.S.lam : ℝ) ^ 2 / 2 ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) + (e + L.ε / 2) * L.S.lam ≤ L.κ₁

end lattice_weighted_bounds

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

namespace lattice_weighted_bounds
variable {A : masking_structure} {n : ℕ} {S : algebraic_cocycle_data A n} {P : A.pair_type_of_A_F} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  {w : 𝒜 → A.computable_with_exp_bound} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.computable_with_exp_bound} {E : zmod_equidistribution_main A n P (𝒜 ⊕ 𝒜)}
  {u y : Fin (K + 2) → (A.project_x P).M.F} {x : (A.project_x P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (bool_generator : uniform_random_variable fun ω α => E α ω) (frame : polynomial_vanishes_on_weight_matrix P (half_module w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1))
  (unit : ∀ v, IsUnit (P.2 s - (N v : witt_vector_over_Zp P.1)))
  (hd : ∀ v, dist (y v) (S.scaled_y0 (half_module w (N v)) (indicator_pair_function j) P E) ≤ e)
  (hu : ∀ v, dist (u v) (weight_nnratio v • y v) ≤ 2)
  (hx : dist x (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point (P.2 s))) ≤ 1)
include hP bool_generator frame inj unit hd hu hx

theorem distance_bound_lattice_weighted_bounds : dist x ((∑ v : Fin (K + 2), weight_nnratio v) • S.scaled_y0 (half_module w s)
    (indicator_pair_function j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N weight_nnratio (P.2 s) bool_generator frame inj unit (if_pos (by simp))
      (if_pos (by simp))
    fun v => by unfold weight_nnratio; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← matrix_shift_decomposition] at exact
  have realized_L_lipschitz := (dist_and_weight_bound (A.project_x P).mass P.1 (N := fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1))
      (shear_update_and_product_bounds.zmod_to_algebraic_closure_injective.comp inj) u
    (fun v => weight_nnratio v • S.scaled_y0 (half_module w (N v)) (indicator_pair_function j) P E) (constant_term_to_one_point (P.2 s))).1
  have sum : ∑ v, dist (u v) (weight_nnratio v • S.scaled_y0 (half_module w (N v)) (indicator_pair_function j) P E) ≤
      (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (weight_nnratio v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have triangular_map := dist_triangle (u v) (weight_nnratio v • y v)
          (weight_nnratio v • S.scaled_y0 (half_module w (N v)) (indicator_pair_function j) P E)
      rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure] at triangular_map
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (weight_nnratio v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, weight_nnratio_sum]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (realized_L_lipschitz.trans sum)) exact).trans_eq
      (by ring))

theorem norm_inequality_under_radius (sup_icIci_family : katet_midpoint_distance_bound) {r ρ : ℝ} (poly_f : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, norm_from_origin (y v) = ρ)
    (hr : ∀ t, norm_from_origin (S.scaled_y0 (half_module w t) (indicator_pair_function j) P E) = r ∧
        (S.scaled_y0 (half_module w t) (indicator_pair_function j) P E).step_mean = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ norm_from_origin x.shift_by_neg_mean * r := by
  have hm : entropy_decomposition_determinant.top_val ((A.project_x P).M.Sub Unit) = 1 := (A.project_x P).mass
  have def_X := (S.cont P hP).def_X E _ (indicator_pair_function j) (fun _ : Unit => false) (fun _ => true)
      (K + 2) N u (P.2 s) bool_generator frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => complement_indicator_relation j) inj unit
  simp only [← map_intCast P.2, ← matrix_shift_decomposition, sub_rank_eq_card, Finset.univ_unique,
      Finset.sum_singleton] at def_X
  have sum_bound_2 : ∑ v, r * (r - dist (u v) (S.scaled_y0 (half_module w (N v)) (indicator_pair_function j) P E)) - S.κ ≤
      inner_product_form (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point (P.2 s)))
                          (S.scaled_y0 (half_module w s) (indicator_pair_function j) P E) :=
    (hr 0).1 ▸ def_X
  have pair_from_finset := metric_sum_lower_bound_lattice_weighted_bounds_3 sup_icIci_family poly_f he (fun v => (hr (N v)).1) hy hd hu
  have of_target := bregman_one_sided_lipschitz (S.scaled_y0 (half_module w s) (indicator_pair_function j) P E)
    (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point (P.2 s))) x
  have cs := (abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_2 x.shift_by_neg_mean (S.scaled_y0 (half_module w s) (indicator_pair_function j) P E).shift_by_neg_mean)).2
  have c₂ := mul_le_mul_of_nonneg_left ((step_function_structure_entropy_decomposition_determinant.projective_height_bound hm _).trans_eq (hr s).1) (norm_nonneg_normed_cone_structure_2 x.shift_by_neg_mean)
  rw [step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction hm, (hr s).2, mul_zero, sub_zero, dist_symm_normed_cone_structure] at cs
  rw [(hr s).1, dist_comm, dist_symm_normed_cone_structure] at of_target
  linarith [mul_le_mul_of_nonneg_left hx poly_f.le]
end lattice_weighted_bounds
open lattice_weighted_bounds

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end
