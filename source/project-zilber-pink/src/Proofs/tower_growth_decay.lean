import Proofs.monotone_in_bound
import Proofs.exponential_decay_growth
import Proofs.norm_ratio_exp_decay_bounds
import Proofs.bounded_function_subalgebra

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.analytic_approximation_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z Matrix
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up)
open H (map_submodule_by_linear)
variable {F : ℕ → ℕ} {S : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {R a b c d e k : ℕ} {x y : vec_2 D.n ℝ}

def good_tuple_structure_polynomial_representation_and_determinant_solvers (a b : ℕ) : Prop := 9 ≤ a ∧ 4 * a + 4 ≤ b ∧ a * (a * a) ≤ b ∧ (a * (1 + a)) ^ a ≤ b ∧ a * a ^ a ≤ b
theorem ad_mul_stays_in_subspace (h : 9 ≤ a) : good_tuple_structure_polynomial_representation_and_determinant_solvers a (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[2] a) := by
  have l1 : tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates a ≤ tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[2] a := tower_exp_and_integral_bounds.power_ge_self _
  have choice_q_H_pi_bound := tower_exp_and_integral_bounds.sq_le_pow_three a
  refine ⟨h, le_trans (le_trans (by nlinarith only) choice_q_H_pi_bound) l1, le_trans ((pow_three a).ge.trans (tower_exp_and_integral_bounds.two_pow_q_leq_C (Nat.le_add_right _ _)
    (Nat.add_le_add_right (le_trans (by decide) h) 2))) l1, tower_exp_and_integral_bounds.two_pow_q_leq_C (x := tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates a) (le_trans (le_trans (by nlinarith only) choice_q_H_pi_bound)
      (Nat.le_add_right _ _)) ((tower_exp_and_integral_bounds.power_ge_self a).trans (Nat.le_add_right _ _)), le_trans ((pow_succ' a a).ge.trans
        (tower_exp_and_integral_bounds.two_pow_q_leq_C (Nat.le_add_right _ _) (Nat.le_succ _))) l1⟩
theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.up (h : good_tuple_structure_polynomial_representation_and_determinant_solvers a b) (l : b ≤ c) : good_tuple_structure_polynomial_representation_and_determinant_solvers a c := ⟨h.1, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.trans l⟩
theorem approx_star (g : fast_growing_structure F) (s : bounded_integral_element_bounded_integrality D R) (j : ℕ) : good_tuple_structure_polynomial_representation_and_determinant_solvers (F^[j] R) (F^[j + 1] R) :=
  have B := (iterate_preserves_domain g s j).1
  (ad_mul_stays_in_subspace (le_trans (by decide) B)).up ((tower_exp_and_integral_bounds.iterated_map_bound_bounded_k B).trans (A_9i_le_iterated_F g R))
theorem construct_lattice_data (g : fast_growing_structure F) (gamma_existence_2 : fast_growing_bounds_algebraic.self_referential_property F) (wronskian_growth_bound : prop_holds_diophantine_approximation_and_covering_7 F) : automorphic_form_factorization (iterate_99 F) := fun D R b s l y m =>
  let ⟨γ, p, q⟩ := (gamma_existence_2 D R s).1 y m; ⟨γ, p, wronskian_growth_bound D _ b (iterate_preserves_domain g s 1) (iterate_bound_by_threshold (j := 2) g l) _ q⟩
theorem norm_controlled_by_flow_from_sequence_property (g : fast_growing_structure F) (wronskian_growth_bound : prop_holds_diophantine_approximation_and_covering_7 F) (cn : galois_descent_framework F) : prop_holds_diophantine_approximation_and_covering_8 (iterate_99 F) := fun D R b s l y m γ p => by
  obtain ⟨a, q, r⟩ := wronskian_growth_bound D R _ s le_rfl y m
  have := (cn D _ b (iterate_preserves_domain g s 1) (iterate_bound_by_threshold (j := 2) g l) a q).sys _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset p (covering_condition_weight_decomposition_proximity.set_membership_in_X r)) γ⁻¹
    (covering_condition_weight_decomposition_proximity.gamma_in_level3_implies_L_property (M := 1) (inv_mem (Subgroup.subset_closure ⟨p, fun _ _ => by simp⟩)))
  rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, inv_mul_cancel, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one] at this
  exact this r
theorem tower_growth_implies_exponential_decay_bound (h : good_tuple_structure_polynomial_representation_and_determinant_solvers a b) (up : weight_exponential_decay a C) : exp_decay_bound_diophantine_approximation_and_covering b C := fun y m Y covering_property_fast_growing_bounds_algebraic e => by
  obtain ⟨γ, p, -, -, -, q⟩ := up y m
  have a1 : (9 : ℝ) ≤ a := by exact_mod_cast h.1
  have := (e.trans q).trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp] at this
  refine ⟨γ, p, ((div_le_iff₀' (by positivity)).1 (show _ / (a : ℝ) ≤ a + Y by linarith)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2.2.1) (by positivity)))⟩
  push_cast
  rw [mul_assoc]
  have : (1 : ℝ) ≤ a * a := by nlinarith
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
theorem weight_div_mul_left (g : fast_growing_structure F) (up : ultrafilter_limit_structure_probabilistic_independence_bounds_3 F S) : trivial_function_construction (iterate_99 F) S := fun D R _ s l => tower_growth_implies_exponential_decay_bound ((approx_star g s 1).up (iterate_bound_by_threshold g l)) (up D R _ s le_rfl)
theorem weight_comparison_from_chain_of_growth_conditions (integral_matrix_structure : R ≤ a) (h1 : good_tuple_structure_polynomial_representation_and_determinant_solvers a c) (h2 : good_tuple_structure_polynomial_representation_and_determinant_solvers d e) (ad : a ≤ d) (h3 : good_tuple_structure_polynomial_representation_and_determinant_solvers e k) (h4 : good_tuple_structure_polynomial_representation_and_determinant_solvers k b) (up : weight_exponential_decay a C) (lo : weight_exponential_lower_bound a C) (cn : implies_good_cover D c d) :
    weight_comparison_diophantine_approximation_and_covering R b C := by
  obtain ⟨a1, a2, a3, -⟩ := h1
  obtain ⟨-, d1, -, -, d2⟩ := h2
  obtain ⟨-, e1, e2, -⟩ := h3
  obtain ⟨kappa_injective, matrix_right_inverse, -, -, matrix_left_inverse⟩ := h4
  refine ⟨d.factorial, (d.factorial_le_pow.trans (Nat.le_mul_of_pos_left _ (by omega))).trans (d2.trans (by omega)), d.factorial_pos,
    fun m l y hy => ?_⟩
  obtain ⟨γ, p, u, q, r, t⟩ := up y hy
  obtain ⟨α, i, w⟩ := (cn u (weight_space_monotone q (by omega))).is_rat_of
  refine ⟨α * int_vec_to_rat γ, ultraproduct_germs_and_hyperfilter.integrality_preserved_under_embedding ⟨i.1, fun j j' => let ⟨_, z, _, z', h_inductive_2⟩ := i.2 j j'; Nat.dvd_factorial (α j j').den_pos (K.dependence_transfer.den z z' h_inductive_2)⟩
    (covering_condition_weight_decomposition_proximity.gamma_in_level3_implies_L_property p), t.trans ?_⟩
  rw [ultraproduct_germs_and_hyperfilter.of_scalar_gamma]
  have bound_composed : a * Real.exp k ≤ b := by
    rw [← Real.exp_one_pow]
    exact (mul_le_mul (Nat.cast_le.2 (show a ≤ k by omega)) (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans
      (le_trans (by norm_num) (Nat.cast_le.2 kappa_injective))) k) (by positivity) k.cast_nonneg).trans (by exact_mod_cast matrix_left_inverse)
  refine le_trans ?_ (mul_le_mul bound_composed (pow_le_pow_left₀ (Real.exp_pos _).le (lo _ (i.1.2.2.2 _ (covering_condition_weight_decomposition_proximity.set_membership_in_X r))) m) (by positivity) b.cast_nonneg)
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) a.cast_nonneg
  have v1 := mul_le_mul_of_nonneg_left (w _ r) (by positivity : (0 : ℝ) ≤ m * a)
  have v2 : (m : ℝ) * (a * (1 + d)) ≤ k := by
    exact_mod_cast (Nat.mul_le_mul (show m ≤ e by omega) (Nat.mul_le_mul (show a ≤ e by omega) (show 1 + d ≤ e by omega))).trans e2
  have v3 : (m : ℝ) * a * (‖multiplicative_action_instance γ y‖ / c) ≤ ‖multiplicative_action_instance γ y‖ / a := by
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega)), mul_right_comm, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mul_le_mul_right _ (l.trans integral_matrix_structure)).trans a3) (norm_nonneg _)
  change _ ≤ k + m * -(a * (1 + ‖map_submodule_by_linear D α (multiplicative_action_instance γ y)‖))
  linarith
theorem exp_lower_bound_H (g : fast_growing_structure F) (up : ultrafilter_limit_structure_probabilistic_independence_bounds_3 F S) (lo : shifted_family F S) (cn : galois_descent_framework F) : iterative_auxiliary_existence (iterate_99 F) S := fun D R _ s l =>
  weight_comparison_from_chain_of_growth_conditions (J.iterated_ack5_le_ack6 g zero_le_one R) (approx_star g s 1) (approx_star g s 3) (J.iterated_ack5_le_ack6 g (by omega) R) (approx_star g s 4) ((approx_star g s 5).up (iterate_bound_by_threshold g l)) (up D R _ s le_rfl)
    (lo D R _ s le_rfl) (cn.at g s 2 3)
variable (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property)
include cn
theorem norm_le_l1_bound (m : y ∈ D.X) : ‖C.θ 3 y‖ ^ 2 * inner_product_of_Z_up D y ^ k ≤ ‖C.θ 3 y‖ ^ 2 :=
  let ⟨_, _, g, _⟩ := (cn D).2.2.2.2; mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (g y m).1.le (g y m).2.1)
theorem norm_power_invariance (f : ∀ i, D.symplectic_change_of_basis 3 k (C.θ 3 · i)) {γ : gl_int D.n} (p : γ ∈ D.tag_of 3) (m : y ∈ D.X) :
    ‖C.θ 3 (multiplicative_action_instance γ y)‖ ^ 2 * inner_product_of_Z_up D (multiplicative_action_instance γ y) ^ k = ‖C.θ 3 y‖ ^ 2 * inner_product_of_Z_up D y ^ k := by
  rw [show C.θ 3 (multiplicative_action_instance γ y) = D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) y ^ k • C.θ 3 y from funext fun i => (f i).2 γ p y m, ← (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn (covering_condition_weight_decomposition_proximity.gamma_in_level3_implies_L_property p) m).2.2,
    norm_smul, norm_pow]
  ring
theorem weighted_product_bound_from_chain_of_growth_conditions (integral_matrix_structure : R ≤ a) (h1 : good_tuple_structure_polynomial_representation_and_determinant_solvers a c) (h2 : good_tuple_structure_polynomial_representation_and_determinant_solvers c d) (h3 : good_tuple_structure_polynomial_representation_and_determinant_solvers d b) (up : weight_exponential_decay a C) (nu : coordinate_norm_bounds a C) : weighted_product_bound_diophantine_approximation_and_covering R b C := fun k f y m => by
  obtain ⟨γ, p, -, -, -, q⟩ := up y m
  obtain ⟨a1, a2, a3, -⟩ := h1
  obtain ⟨-, c2, abs_le_one_cases, -⟩ := h2
  have m' := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (covering_condition_weight_decomposition_proximity.gamma_in_level3_implies_L_property p) m
  refine ⟨γ, p, ?_⟩
  rw [← norm_power_invariance cn f p m]
  have g_at_base : 0 ≤ inner_product_of_Z_up D (multiplicative_action_instance γ y) := norm_nonneg _
  have v1 := (norm_le_l1_bound (C := C) (k := k) cn m').trans ((pow_le_pow_left₀ (norm_nonneg _) (nu _ m').1 2).trans ((sq _).trans_le (tower_mul_le_tower le_rfl)))
  generalize multiplicative_action_instance γ y = z at *
  have v2 : (1 + ‖z‖) * (1 + ‖C.θ 3 z‖ ^ 2 * inner_product_of_Z_up D z ^ k) ≤ filter_add_step (2 + (a + a)) z := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (tower_lower_bound_linear one_le_two) tower_positive_diophantine_approximation_and_covering.le).trans (tower_mul_le_tower le_rfl))
    rw [mul_comm (_ : ℝ) (1 + ‖z‖), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by push_cast; linarith [opaque_function_lower_bound_diophantine_approximation_and_covering (b := a + a) (y := z)]) (by positivity)
  have a0 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 (by omega)
  have c0 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 (by omega)
  have v3 : 1 + ‖z‖ ≤ a * c * Real.exp (‖z‖ / (a * c)) := le_trans (by rw [mul_add, mul_div_cancel₀ _ (by positivity)]; nlinarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  refine (mul_le_mul q ((pow_le_pow_left₀ (by positivity) v2 R).trans ((tower_pow_le_tower (b := c) (le_trans (by nlinarith) a3)).trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left v3 c.cast_nonneg) c))) (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc (c : ℝ), mul_pow, ← Real.exp_nat_mul, mul_mul_mul_comm, ← Real.exp_add,
    show -(‖z‖ / a) + c * (‖z‖ / (a * c)) = 0 by field_simp; ring, Real.exp_zero, mul_one]
  exact_mod_cast (Nat.mul_le_mul (show a ≤ d by omega) ((Nat.pow_le_pow_left ((Nat.mul_le_mul_left c (Nat.mul_le_mul_right c
    (show a ≤ c by omega))).trans abs_le_one_cases) c).trans (Nat.pow_le_pow_right (by omega) (show c ≤ d by omega)))).trans h3.2.2.2.2
theorem opaque_theorem_norm_estimates_and_exponential_decay (g : fast_growing_structure F) (up : ultrafilter_limit_structure_probabilistic_independence_bounds_3 F S) (nu : frame_determinant_bounded F S) : polynomial_growth_in_theta (iterate_99 F) S := fun D R _ s l =>
  weighted_product_bound_from_chain_of_growth_conditions cn (J.iterated_ack5_le_ack6 g zero_le_one R) (approx_star g s 1) (approx_star g s 2) ((approx_star g s 3).up (iterate_bound_by_threshold g l)) (up D R _ s le_rfl) (nu D R _ s le_rfl)
omit cn in
theorem tower_bound_main (bs : galois_descent_framework.cartan_matrix_condition 3 k (C.θ 3)) (preserves_mem : k ≤ a) (h1 : good_tuple_structure_polynomial_representation_and_determinant_solvers a c) (h2 : good_tuple_structure_polynomial_representation_and_determinant_solvers c d) (h3 : good_tuple_structure_polynomial_representation_and_determinant_solvers d e) (property_embedding_monotone_in_R : perturbation_function_bound D a c) (hk : weighted_norm_inequality c d C)
    (co : bounded_inner_product_and_group D c) (m : x ∈ closed_ball_in_X D a) (n : y ∈ D.X) : ‖C.θ 3 y‖ ^ 2 ≤ e * (‖C.θ 3 x‖ ^ 2 * inner_product_of_Z_up D x ^ k) * filter_add_step c y ^ 2 := by
  obtain ⟨a1, a2, -⟩ := h1
  obtain ⟨-, c2, -, abs_le_one_cases, -⟩ := h2
  have g_at_base : ∀ x, 0 ≤ inner_product_of_Z_up D x := fun _ => norm_nonneg _
  have w : 0 ≤ ‖C.θ 3 x‖ ^ 2 * inner_product_of_Z_up D x ^ k := mul_nonneg (sq_nonneg _) (pow_nonneg (g_at_base x) k)
  rw [← Real.sq_sqrt (mul_nonneg e.cast_nonneg w), ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) tower_positive_diophantine_approximation_and_covering.le)).2 fun i =>
    property_embedding_monotone_in_R k preserves_mem _ _ (bs.2.2.1 i) x m (fun α p q => (norm_le_pi_norm _ i).trans (Real.le_sqrt_of_sq_le ?_)) y n) 2
  have v1 := hk α p k (by omega) bs x m.1
  have v2 := (co.1 _ (p.1.2.2.2 x m.1)).2.1
  have v3 : ‖map_submodule_by_linear D α x‖ ≤ c := (norm_le_insert' _ x).trans ((add_le_add m.2 (q.trans (div_le_one_of_le₀ (Nat.one_le_cast.2 (by omega))
    a.cast_nonneg))).trans (by exact_mod_cast (show a + 1 ≤ c by omega)))
  have bound_g_by_beta_J := one_le_pow₀ (n := k) (v2.trans (mul_le_mul_of_nonneg_right (tower_bounded_by_base_diophantine_approximation_and_covering v3 abs_le_one_cases) (g_at_base _)))
  refine (le_mul_of_one_le_right (sq_nonneg _) bound_g_by_beta_J).trans ?_
  rw [mul_pow, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left v1 (by positivity)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right ?_ w))
  exact_mod_cast (mul_comm _ _).trans_le ((Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (show k ≤ d by omega))).trans h3.2.2.2.2)
theorem sequence_property_transfer_tower_growth_exponential_bounds {r : ℕ → ℕ} (h : ∀ j, good_tuple_structure_polynomial_representation_and_determinant_solvers (r j) (r (j + 1))) (l : r 10 ≤ b) (nm : seminorm_structure C 3 (r 1)) (hk : ∀ j, weighted_norm_inequality (r j) (r (j + 1)) C)
    (property_embedding_monotone_in_R : perturbation_function_bound D (r 5) (r 6)) (wronskian_growth_bound : flow_image_covered D (r 1)) (c1 : ∀ j, implies_good_cover D (r j) (r (j + 1))) (co : bounded_inner_product_and_group D (r 6)) (y0_in_domain_X : ‖D.y₀‖ ≤ r 5) :
    coordinate_norm_bounds b C := fun y m => by
  obtain ⟨k, matrix_right_inverse, bs⟩ := nm.bs
  have o : ∀ j, 4 * r j + 4 ≤ r (j + 1) := fun j => (h j).2.1
  have one_le_I_one : 4 * r 1 + 4 ≤ r 2 := o 1
  have one_le_two_pow_nat : 4 * r 2 + 4 ≤ r 3 := o 2
  have positive_definite_preserved_by : 4 * r 3 + 4 ≤ r 4 := o 3
  have k_times_Co_le : 4 * r 4 + 4 ≤ r 5 := o 4
  have n0_mul_pow_three_le_no : 4 * r 5 + 4 ≤ r 6 := o 5
  have no_divides_two_pow_l_plus_one : 4 * r 6 + 4 ≤ r 7 := o 6
  have K_mul_no_le_two_pow : 4 * r 7 + 4 ≤ r 8 := o 7
  have K_Co_no_mul_le_D_one : 4 * r 8 + 4 ≤ r 9 := o 8
  have one_le_gamma_one : 4 * r 9 + 4 ≤ r 10 := o 9
  have s : ∀ x ∈ closed_ball_in_X D (r 5), ∀ y ∈ D.X, _ ≤ (r 8 : ℝ) * _ * _ := fun x p y q => tower_bound_main bs (by omega) (h 5) (h 6) (h 7) property_embedding_monotone_in_R (hk 6) co p q
  have w : ∀ x, 0 ≤ ‖C.θ 3 x‖ ^ 2 * inner_product_of_Z_up D x ^ k := fun x => mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) k)
  have ind : ∀ j : ℕ, ∀ y ∈ D.X, ‖y‖ ≤ 2 ^ j * r 5 → 1 ≤ r 9 * (r 5 ^ j * (‖C.θ 3 y‖ ^ 2 * inner_product_of_Z_up D y ^ k)) := fun j => by
    induction j with
    | zero =>
      intro y m q
      have := s y ⟨m, by simpa using q⟩ _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
      rw [nm.sc, one_pow, mul_right_comm] at this
      rw [pow_zero, one_mul]
      refine this.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tower_positive_diophantine_approximation_and_covering.le (tower_bounded_by_base_diophantine_approximation_and_covering (b := r 8)
        (y0_in_domain_X.trans (Nat.cast_le.2 (show r 5 ≤ r 6 by omega))) ((h 6).2.2.2.1.trans (show r 7 ≤ r 8 by omega))) 2) (Nat.cast_nonneg _)).trans ?_) (w y))
      rw [sq]
      exact_mod_cast (h 8).2.2.1
    | succ j ih =>
      intro y m q
      obtain ⟨γ, p, u, t, v⟩ := wronskian_growth_bound y m
      obtain ⟨α, i, z⟩ := (c1 3 u (weight_space_monotone t (by omega))).is_rat_of
      have v1 : ‖multiplicative_action_instance γ y‖ / r 3 ≤ (1 + ‖y‖) / 4 := by
        rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) four_pos]
        refine (mul_le_mul_of_nonneg_right ((c1 1 u t).sys y m γ (covering_condition_weight_decomposition_proximity.gamma_in_level3_implies_L_property p) v) zero_le_four).trans ?_
        rw [mul_right_comm, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show r 2 * 4 ≤ r 3 by omega)) (by positivity)
      have v2 : (4 : ℝ) * r 4 + 4 ≤ 2 ^ j * r 5 := le_trans (by exact_mod_cast k_times_Co_le) (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))
      have v3 : ‖map_submodule_by_linear D α (multiplicative_action_instance γ y)‖ ≤ r 4 + _ := z _ v
      have bound_g_by_beta_J : (0 : ℝ) ≤ r 4 := Nat.cast_nonneg _
      rw [pow_succ, mul_right_comm] at q
      refine (ih (map_submodule_by_linear D α (multiplicative_action_instance γ y)) (i.1.2.2.2 _ (covering_condition_weight_decomposition_proximity.set_membership_in_X v)) (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [pow_succ _ j, mul_assoc, ← norm_power_invariance cn bs.2.2.1 p m]
      exact mul_le_mul_of_nonneg_left (hk 4 α i k (by omega) bs _ (covering_condition_weight_decomposition_proximity.set_membership_in_X v)) (pow_nonneg (Nat.cast_nonneg _) j)
  refine ⟨le_trans (le_of_sq_le_sq ((s _ ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, y0_in_domain_X⟩ y m).trans ?_) (mul_pos tower_positive_diophantine_approximation_and_covering tower_positive_diophantine_approximation_and_covering).le) (tower_mul_le_tower (a := r 8) (a' := r 6) (by omega)), ?_⟩
  · rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) ((norm_le_l1_bound cn matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V).trans_eq (by rw [nm.sc, one_pow]))).trans
      ((tower_lower_bound_base (by omega)).trans (le_self_pow₀ opaque_function_lower_bound_diophantine_approximation_and_covering two_ne_zero))) (sq_nonneg _)
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ := exists_nat_pow_near (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.lam_ge_1 y) one_lt_two
  have v1 : (r 5 : ℝ) ^ j ≤ filter_add_step (r 5) y := (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (r 5).lt_two_pow_self.le) j).trans
    ((pow_right_comm 2 (r 5) j).trans_le (pow_le_pow_left₀ (by positivity) (delta_x_expansion_sum.trans (le_mul_of_one_le_left (zero_le_one.trans (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.lam_ge_1 y))
      (Nat.one_le_cast.2 (by omega)))) _))
  have v2 := (ind j y m ((le_add_of_nonneg_left zero_le_one).trans (delta_eq_difference.le.trans ((pow_succ _ _).trans_le (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show 2 ≤ r 5 by omega)) (by positivity)))))).trans (mul_le_mul (tower_lower_bound_base (y := y) (by omega))
      (mul_le_mul v1 (norm_le_l1_bound cn m) (w y) tower_positive_diophantine_approximation_and_covering.le) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) j) (w y)) tower_positive_diophantine_approximation_and_covering.le)
  refine le_of_sq_le_sq ((one_pow 2).trans_le (v2.trans ?_)) (mul_nonneg tower_positive_diophantine_approximation_and_covering.le (norm_nonneg _))
  rw [← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right ((tower_mul_le_tower (by omega)).trans (le_self_pow₀ opaque_function_lower_bound_diophantine_approximation_and_covering two_ne_zero)) (sq_nonneg _)
theorem nonunit_iff_valuation_lt_one (g : fast_growing_structure F) (nm : uniform_filtration_lift_structure F S) (hk : tensor_extension_with_matrix_compatibility F S) (property_embedding_monotone_in_R : vanishing_on_orbit_implies_zero F) (wronskian_growth_bound : automorphic_form_factorization F) (c1 : galois_descent_framework F) (co : image_density_property F) (sz : prop_holds_diophantine_approximation_and_covering_5 F) : frame_determinant_bounded (iterate_99 F) S :=
  fun D R _ s l => sequence_property_transfer_tower_growth_exponential_bounds cn (r := fun j => F^[j] R) (approx_star g s) (iterate_bound_by_threshold g l) (nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩)
    (fun j => uniform_property_wrapper.at hk g s j (j + 1)) (property_embedding_monotone_in_R.at g s 5 6) (wronskian_growth_bound D R _ s le_rfl) (fun j => c1.at g s j (j + 1)) (co.at g s 0 6) (sz.at g s 0 5).2.1
end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.analytic_approximation_bounds
