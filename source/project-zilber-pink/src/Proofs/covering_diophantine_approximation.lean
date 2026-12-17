import Proofs.equivariant_matrix_embedding
import Proofs.growth_bound_predicates_2
import Proofs.diophantine_approx_transfer_2
import Proofs.centralizer_involution
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.V
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open W (over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by section_data multiplicative_submultiplicative symplectic_structure p_adic_norm_formula height_growth_structure compatible_subring_structure lipschitz_bound_statement convergence_rate_prop)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up image_density_property uniformly_expressible_family)
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {γ : gl_int D.n} {l : sq_matrix D.n ℚ} {x y z : vec_2 D.n ℝ} {B T k k₀ Y : ℕ} {f g u : vec_2 D.n ℝ → ℂ}
def covering_property_covering_diophantine_approximation : Prop := generic_parametric_bound_scheme (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 40)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D X => ∀ (Z k : ℕ) (s : Finset (vec_2 D.n ℝ)), (∀ y ∈ s, section_data D Z y) → (X + Z + 2) ^ c ≤ k → ∃ u,
  poly_degree_bound_structure D (D.tag_of 3) 1 k u ∧ (∀ x ∈ D.X, p_adic_norm_formula D k u x ≤ 1) ∧ ∀ y ∈ s, 1 ≤ ((s.card + 2) ^ c : ℕ) * p_adic_norm_formula D k u y
theorem covering_property_covering_diophantine_approximation.exists_witness_bounded_search_witness : covering_property_covering_diophantine_approximation  → homogeneous_polynomial_vanishing_lie_adjugation_intertwining  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance covering_property_covering_diophantine_approximation.coe : Coe (covering_property_covering_diophantine_approximation ) (homogeneous_polynomial_vanishing_lie_adjugation_intertwining ) := ⟨covering_property_covering_diophantine_approximation.exists_witness_bounded_search_witness⟩
theorem base_hypothesis_implies_covering_property (conditional_select : hypothesis_complex_holomorphic_approximation) : covering_property_covering_diophantine_approximation := fun n => by
  obtain ⟨c, hc⟩ := conditional_select n
  obtain ⟨a, ha⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => 4 * (W * (W * c) + 1) := .of_exists_and_bound <| show rho_structure _ from by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨c + a + 1, fun D X hn s hX Z k S hS hk => ?_⟩
  have matrix_left_inverse : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ X + Z + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans hk)
  have : ∀ y : S, ∃ u, poly_degree_bound_structure D (D.tag_of 3) 1 k u ∧ (∀ x ∈ D.X, p_adic_norm_formula D k u x ≤ c) ∧ 2 * (1 / 4) ≤ p_adic_norm_formula D k u y := fun y => by
    obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := hc D X hn s hX Z k y 1 0 (hS _ y.2) ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
      norm_one.le fun v => by simp
    refine ⟨u, equivariant_function_characterization_filtered_ring_approximation.2 u1, double_submodule_via_product, ?_⟩
    have p := triple_product_of_t_minus_one_is_zero y (reflexive_distance_bound (hS _ y.2).1)
    have q := norm_sub_norm_le 1 (u y * D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.proj_second_component D y) y ^ k / (√(inner_product_of_Z_up D y ^ k) : ℝ))
    have r : (1 : ℝ) / k ^ 3 ≤ 1 / 2 ^ 3 := by gcongr
    rw [_root_.zero_apply, sub_zero, norm_sub_rev] at p
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, norm_one,
      show ‖D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.proj_second_component D y) y‖ = inner_product_of_Z_up D y from rfl, Real.div_sqrt] at q
    unfold p_adic_norm_formula
    linarith
  choose u u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero using this
  obtain ⟨b, hb⟩ := one_point_case_split_teichmuller_lift_aggregation (fun q p : S => u q p * (√(inner_product_of_Z_up D p ^ k) : ℝ)) fun p => (triple_product_of_t_minus_one_is_zero p).trans_eq (eq_norm_x _).symm
  have e : ∀ x, p_adic_norm_formula D k (∑ q, ((b q : ℕ) : ℂ) • u q) x = ‖∑ q, ((b q : ℕ) : ℂ) * (u q x * (√(inner_product_of_Z_up D x ^ k) : ℝ))‖ := fun x => by
    rw [← eq_norm_x, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have C0 : (0 : ℝ) < S.card * (S.card * c) + 1 := by positivity
  refine ⟨_, scalar_multiple_preserves_condition_covering_diophantine_approximation (Finset.sum_induction (fun q => ((b q : ℕ) : ℂ) • u q) (poly_degree_bound_structure D (D.tag_of 3) 1 k) (fun _ _ => automorphic_sum_closed)
    zero_automorphic (s := Finset.univ) fun q _ => scalar_multiple_preserves_condition_covering_diophantine_approximation (u1 q) _) (((S.card * (S.card * c) + 1 : ℝ)⁻¹ : ℝ) : ℂ),
    fun x m => ?_, fun y m => ?_⟩
  · rw [evaluation_scaling_by_inverse C0, div_le_one C0, e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (S.card * c : ℝ) fun q _ => ?_).trans (by simp))
    rw [norm_mul, eq_norm_x, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.2 (by simpa using (b q).is_le)) (double_submodule_via_product q x m) (kernel_nonneg_descent_approximation_framework _ _ _ _) (Nat.cast_nonneg _)
  · rw [evaluation_scaling_by_inverse C0, ← mul_div_assoc, one_le_div C0, e]
    have p : 4 * (S.card * (S.card * c) + 1) ≤ (S.card + 2) ^ (c + a + 1) :=
      le_trans (by dsimp only; gcongr <;> omega) ((ha (S.card + 2) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    refine le_trans ?_ (mul_le_mul (Nat.cast_le.2 p) (hb ⟨y, m⟩) (by norm_num) (Nat.cast_nonneg _))
    push_cast
    linarith
def diophantine_approximation_property_covering_diophantine_approximation : Prop := generic_parametric_bound_scheme (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 48)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D X => ∀ Γ Y k v, filtration_pair D Γ Y → nondegenerate_shift D Γ k v → ∃ y, section_data D ((X + Y + k + 2) ^ c) y ∧ ∀ x x',
  compatible_subring_structure D (1 / ((X + Y + k + 2) ^ c : ℕ)) x y → compatible_subring_structure D (1 / ((X + Y + k + 2) ^ c : ℕ)) x' x → v x' ≠ 0
theorem diophantine_approximation_property_covering_diophantine_approximation.exists_witness_bounded_search_witness : diophantine_approximation_property_covering_diophantine_approximation  → chain_nonvanishing_existence_property  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance diophantine_approximation_property_covering_diophantine_approximation.coe : Coe (diophantine_approximation_property_covering_diophantine_approximation ) (chain_nonvanishing_existence_property ) := ⟨diophantine_approximation_property_covering_diophantine_approximation.exists_witness_bounded_search_witness⟩
theorem diophantine_approximation_from_hypotheses_covering_diophantine_approximation (cn : image_density_property) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (proj_second_component : domain_regular_axiom) (nm : metric_dominations_property) (decomposition_implies_height_bound : hypothesis_c_matrix_determinant_diophantine_approximation) (finsupp_of_tuple : hypothesis_finite_set_eigenvalue_approximation) (dec : hypothesis_involution_fourier_decay) (minimizer_stability : convergence_rate_prop) (conditional_select : hypothesis_complex_holomorphic_approximation) : diophantine_approximation_property_covering_diophantine_approximation := fun n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩, c₄, h4⟩ := decomposition_implies_height_bound n, base_hypothesis_implies_covering_property conditional_select n, dec n, minimizer_stability n
  obtain ⟨c, hc⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => (W + 2 + (W + (W + 1) ^ c₁) ^ c₂) ^ c₃ + 4 * (c₄ * ((W + (W + 1) ^ c₁) ^ c₂ + W)) := .of_exists_and_bound <| show rho_structure _ from by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨c, fun D X hn s hX Γ Y k v L ⟨v1, y, m, v2⟩ => ?_⟩
  obtain ⟨y₁, -, t, -⟩ := h1 D X hn s hX 1 1 _ (domain_trivial_automorphic D) rational_one_satisfies_predicate (mem_ball_iff_mem_X.2 zero_mem_V)
  have hT := hc (X + Y + k + 2) (by omega)
  obtain ⟨k₀, e⟩ : ∃ k₀, k₀ = (X + Y + k + 2 + (X + Y + k + 2 + 1) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have p := Nat.pow_le_pow_left (show X + 1 + 2 ≤ X + Y + k + 2 + 1 by omega) c₁
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := h2 D X hn s hX _ k₀ {y₁} (by simpa using t) ((Nat.pow_le_pow_left (by omega) _).trans e.ge)
  have kappa_injective : 0 < k₀ := by rw [e]; positivity
  have spec_condition_a : 0 < (X + Y + k + 2) ^ c := by positivity
  simp only [← e] at hT
  generalize (X + Y + k + 2) ^ c = T at *
  obtain ⟨C, hC⟩ := extract_witness_from_existential_bounded_field_degree_framework cn proj_second_component nm decomposition_implies_height_bound finsupp_of_tuple dec s L (domain_trivial_automorphic D) rational_one_satisfies_predicate v1 kappa_injective u1 double_submodule_via_product
  obtain ⟨C, hC⟩ := Real.exists_isLUB ((Set.nonempty_of_mem (mem_ball_iff_mem_X.2 m)).image (p_adic_norm_formula D (k₀ + k) (u * v)))
    ⟨C, Set.forall_mem_image.2 hC⟩
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have C0 : 0 < C := lt_of_not_ge fun n => (divisor_x_is_variable le_H_plus_one_times_pi D u v u1.1.1 v1.1.1 fun x q => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left
    ((hC.1 ⟨x, mem_ball_iff_mem_X.2 q, rfl⟩).trans n) (Real.sqrt_pos.2 (pow_pos (G x q).1 _)))).elim
      (fun z => theta_nonzero_on_X (triple_product_of_t_minus_one_is_zero _ (Finset.mem_singleton_self _)) (z _ t.1)) fun z => v2 (z y m)
  obtain ⟨g1, z, integer_matrix_one, total_scale⟩ := lub_scaled_evaluation_bounds hC C0
  have g := scalar_multiple_preserves_condition_covering_diophantine_approximation (product_of_bounded_functions_bounded_type_annihilators L.1 u1 v1) ((C⁻¹ : ℝ) : ℂ)
  have coefficient_true_branch := of_not_not fun n => ((h3 D X hn s hX Γ Y 1 1 _ 1 _ L (domain_trivial_automorphic D) (mul_one 1) rational_one_satisfies_predicate (by omega) g g1 z integer_matrix_one
    n).trans unit_factor_two).not_gt total_scale
  refine ⟨z, monotone_T_centralizer_extension_2 coefficient_true_branch ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hT)), fun x x' a b o => ?_⟩
  have w := fun x y a (b : y ∈ D.X) => abs_le.1 (h4 D hn _ _ _ (1 / T) (submonoid_element_is_nonsingular (domain_trivial_automorphic D)) (preserves_involution (mul_one 1)) g.1.1 (by omega)
    (by positivity) g1 x (mem_ball_iff_mem_X.2 (And.left a)) y (mem_ball_iff_mem_X.2 b) a)
  have r : (c₄ : ℝ) * (k₀ + k : ℕ) * (1 / T) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast le_trans (by gcongr; omega) ((Nat.le_add_left _ _).trans hT)
  have o' : p_adic_norm_formula D (k₀ + k) (((C⁻¹ : ℝ) : ℂ) • (u * v)) x' = 0 := by simp [p_adic_norm_formula, o]
  linarith [(w x z a integer_matrix_one.1).1, (w x' x b a.1).1]
theorem approximation_yields_vanishing_exponent_56_top (top_level_sigma_equals_base : diophantine_approximation_property_covering_diophantine_approximation) (trace_norm_lt_one_implies_x_small : hypothesis_eigenvalue_fixed_point) : conjecture_vanishing_exponent_56_top_matrix_determinant_diophantine_approximation := fun n => by
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := top_level_sigma_equals_base n, trace_norm_lt_one_implies_x_small n
  obtain ⟨c, hc⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => (W + W ^ c₁) ^ c₂ := .of_exists_and_bound <| show rho_structure _ from by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨c, fun D X hn s hX Γ Y k f L h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, t, p⟩ := h1 D X hn s hX Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨x', q_bracket_bound, pm_identity, -⟩ := h2 D X hn s hX _ (fun _ => 1) x (by positivity) (fun _ => ⟨domain_trivial_automorphic D,
    denominator_bound_monotone rational_one_satisfies_predicate (Nat.one_le_pow _ _ (by omega)), (mem_ball_iff_mem_X.2 t.1).2⟩) t
  exact p x x' (reflexive_distance_bound t.1) pm_identity (z _ (approximation_level_monotone q_bracket_bound ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))))
def dual_approximation_property : Prop := iterative_approximation_simplified (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 48)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D X y₀ _ => ∀ (T : ℕ) y, 0 < T → section_data D T y → ∃ α, admissible_automorphism D ((X + T + 2) ^ c) α ∧ compatible_subring_structure D (1 / T) (integrality_conditions_main α y₀) y
theorem dual_approximation_property.exists_witness_bounded_search_witness : dual_approximation_property  → fixed_field_is_algebraic  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance dual_approximation_property.coe : Coe (dual_approximation_property ) (fixed_field_is_algebraic ) := ⟨dual_approximation_property.exists_witness_bounded_search_witness⟩
theorem dual_approximation_from_group_action (gp : gl_n_over_l) (nm : metric_dominations_property) (seminorm_group_action_bound : hypothesis_lattice_point_approximation) : dual_approximation_property := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, _, -, h1⟩, c₂, c0, h2⟩ := seminorm_group_action_bound D₀ y₀ t₀ C n, nm n
  obtain ⟨c, hc⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => (W + c₂ * W ^ 2) ^ c₁ := .of_exists_and_bound <| show rho_structure _ from by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E T y spec_condition_a coefficient_true_branch => ?_⟩
  have m := b.2.2.2.1 _ C.exists_decomposition.2.2.2
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ m).2.2.1 y coefficient_true_branch.1
  obtain ⟨α, a, p⟩ := h1 D ι X t s hn b E (c₂ * T ^ 2) _ ((gp D).2.1 v) (e ▸ monotone_T_centralizer_extension_2 coefficient_true_branch (by nlinarith))
  have q := (p _).trans (h2 D hn _ m _ m).2.2.2.2.2.2.1
  have r := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (show T ≤ X + T + 2 by omega) 2)
  rw [sub_mulVec, ← e] at q
  refine ⟨α, ⟨a.1, a.2.1, denominator_bound_monotone a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, a.1.2.2.2 _ m, ?_⟩
  rw [_root_.one_div_pow, le_div_iff₀' (by positivity)]
  push_cast at q
  exact le_of_mul_le_mul_left (((mul_assoc _ _ _).symm.trans_le q).trans_eq (mul_one _).symm) (Nat.cast_pos.2 c0)
theorem both_approximations_yield_result (top_level_sigma_equals_base : diophantine_approximation_property_covering_diophantine_approximation) (fiber_norm_scaling : dual_approximation_property) : def_descent_approximation_framework_7 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, c₂, _, -, h2⟩ := top_level_sigma_equals_base n, fiber_norm_scaling D₀ y₀ t₀ C n
  obtain ⟨c, hc⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => (W + W ^ c₁) ^ c₂ := .of_exists_and_bound <| show rho_structure _ from by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k v L h => ?_⟩
  obtain ⟨x, coefficient_true_branch, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k v L h
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) coefficient_true_branch
  exact ⟨α, ⟨a.1, a.2.1, denominator_bound_monotone a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, p x _ (reflexive_distance_bound coefficient_true_branch.1) q⟩
theorem both_approximations_yield_vanishing_exponent_56 (top_level_sigma_equals_base : diophantine_approximation_property_covering_diophantine_approximation) (fiber_norm_scaling : dual_approximation_property) (trace_norm_lt_one_implies_x_small : hypothesis_eigenvalue_fixed_point) (involution_irreducible_submodule_result : def_descent_approximation_framework_2) : conjecture_vanishing_exponent_56 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, _, -, h2⟩, ⟨c₃, h3⟩, ⟨c₄, _, -, h4⟩, h_witness_32, h5⟩ := top_level_sigma_equals_base n, fiber_norm_scaling D₀ y₀ t₀ C n, trace_norm_lt_one_implies_x_small n, involution_irreducible_submodule_result D₀ y₀ t₀ C n, involution_polynomial_base_case n
  obtain ⟨c, hc⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => (W + W ^ c₁) ^ c₂ +
    (W + (W ^ c₁ + (W + (W + W ^ c₁) ^ c₂) ^ c₄ + (W + (W + W ^ c₁) ^ c₂ + W ^ c₄) ^ h_witness_32)) ^ c₃ := .of_exists_and_bound <| show rho_structure _ from by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k B f L hB h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, coefficient_true_branch, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) coefficient_true_branch
  obtain ⟨-, kappa_injective, -, matrix_right_inverse⟩ := h4 D ι X t s hn b E
  obtain ⟨-, -, matrix_right_inverse, -, matrix_left_inverse⟩ := matrix_right_inverse 0
  replace hB := (hc _ (by omega)).trans hB
  dsimp only at hB
  have span_of_pair : X + 2 ≤ X + Y + k + 2 := by omega
  have spec_condition_a : 0 < (X + Y + k + 2) ^ c₁ := by positivity
  generalize X + Y + k + 2 = W at *
  generalize W ^ c₁ = T at *
  have a' := denominator_bound_monotone a.2.2 (Nat.pow_le_pow_left (show X + T + 2 ≤ W + T by omega) c₂)
  generalize (W + T) ^ c₂ = B₁ at *
  have e : α * t 0 * α⁻¹ * α = α * t 0 := by rw [mul_assoc, mul_eq_one_comm.1 (mul_inv_cancel_2 a.1), mul_one]
  obtain ⟨i_two_ge_one, -, inv_gamma_mul_eq_one⟩ := matrix_left_inverse B₁ _ ⟨α, ⟨a.1, a.2.1, a'⟩, e⟩
  have r1 := Nat.pow_le_pow_left (show X + B₁ + 2 ≤ W + B₁ by omega) c₄
  have r2 := Nat.pow_le_pow_left (show X + B₁ + W ^ c₄ + 2 ≤ W + B₁ + W ^ c₄ by omega) h_witness_32
  obtain ⟨x', q_bracket_bound, pm_identity, ev_negation_identity⟩ := h3 D X hn s b.2.2.2.2.1 (T + (W + B₁) ^ c₄ + (W + B₁ + W ^ c₄) ^ h_witness_32) (fun _ => α * t 0 * α⁻¹)
    (integrality_conditions_main α (integrality_conditions_main ι y₀)) (by omega) (fun _ => ⟨i_two_ge_one, denominator_bound_monotone inv_gamma_mul_eq_one (by omega), by rw [← matrix_product_composition_filtered_ring_approximation _ α, e, matrix_product_composition_filtered_ring_approximation, matrix_right_inverse]⟩)
    (monotone_T_centralizer_extension_2 ((h5 D X hn s b.2.2.2.2.1 B₁ α _ (W ^ c₄) a.1 a').2.2.2.1 (monotone_T_centralizer_extension_2 kappa_injective (Nat.pow_le_pow_left span_of_pair _))) (by omega))
  exact p _ x' q (mulSet_mono pm_identity spec_condition_a (by omega)) (z _ _ ⟨α, ⟨a.1, a.2.1, denominator_bound_monotone a' (by omega)⟩, e⟩ (ev_negation_identity 0)
    (approximation_level_monotone q_bracket_bound ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans hB))))
section
variable (cn : image_density_property) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (proj_second_component : domain_regular_axiom) (nm : metric_dominations_property) (decomposition_implies_height_bound : hypothesis_c_matrix_determinant_diophantine_approximation) (finsupp_of_tuple : hypothesis_finite_set_eigenvalue_approximation) (dec : hypothesis_involution_fourier_decay) (minimizer_stability : convergence_rate_prop) (conditional_select : hypothesis_complex_holomorphic_approximation)
include cn le_H_plus_one_times_pi proj_second_component nm decomposition_implies_height_bound finsupp_of_tuple dec minimizer_stability conditional_select
theorem group_action_yields_nonvanishing_evaluation (gp : gl_n_over_l) (seminorm_group_action_bound : hypothesis_lattice_point_approximation) : def_descent_approximation_framework_7 := both_approximations_yield_result (diophantine_approximation_from_hypotheses_covering_diophantine_approximation cn le_H_plus_one_times_pi proj_second_component nm decomposition_implies_height_bound finsupp_of_tuple dec minimizer_stability conditional_select) (dual_approximation_from_group_action gp nm seminorm_group_action_bound)
theorem group_action_full_yields_vanishing_exponent_56 (gp : gl_n_over_l) (seminorm_group_action_bound : hypothesis_lattice_point_approximation) (trace_norm_lt_one_implies_x_small : hypothesis_eigenvalue_fixed_point) (involution_irreducible_submodule_result : def_descent_approximation_framework_2) : conjecture_vanishing_exponent_56 := both_approximations_yield_vanishing_exponent_56 (diophantine_approximation_from_hypotheses_covering_diophantine_approximation cn le_H_plus_one_times_pi proj_second_component nm decomposition_implies_height_bound finsupp_of_tuple dec minimizer_stability conditional_select) (dual_approximation_from_group_action gp nm seminorm_group_action_bound) trace_norm_lt_one_implies_x_small involution_irreducible_submodule_result
end
end almost_complex_lattice_automorphic.descent_approximation_framework.V
