import Mathlib
import Proofs.holomorphic_domain_equivalence
import Proofs.smooth_deriv_bounds
import Proofs.galois_analytic_approximation
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex Filter Topology
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component image_density_property)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (action_composition_group_action_height_bounds_2 group_action_preserves_subset vector_x int_matrix_mul_compat_complex evaluation_map_well_defined zero_mem_V lam_ge_1 gl_rep_one)
open Z.covering_condition_weight_decomposition_proximity (gamma_in_level3_implies_L_property)

section section_name_2
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y z : vec_2 D.n ℝ} {c k : ℕ} {γ : gl_int D.n} {ι : Type}

def balanced_pair_condition (c : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) : Prop := ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < t_pow_r_eq D x y ∧ t_pow_r_eq D x y * (1 + coercion_difference D y x / c) ≤ 1 ∧
  1 ≤ t_pow_r_eq D x y * (1 + coercion_difference D y x) ^ c ∧ coercion_difference D y x = coercion_difference D x y ∧ ∀ v, evaluation_norm_bound D x v ≤ (1 + √(coercion_difference D y x)) ^ c * evaluation_norm_bound D y v
def packing_sum_bound_condition (c : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) : Prop := ∀ (ι : Type) (q : ι → vec_2 D.n ℝ) (δ R : ℝ) (k : ℕ) (s : Finset ι), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 →
  0 ≤ R → c ≤ k → (∀ i, q i ∈ D.X ∧ ∀ j, i ≠ j → δ ≤ coercion_difference D (q i) (q j)) → (∀ i ∈ s, R ≤ coercion_difference D x (q i)) →
    ∑ i ∈ s, √(t_pow_r_eq D x (q i) ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem distance_self_zero_matrix_determinant_diophantine_approximation : coercion_difference D x x = 0 := by simp [coercion_difference, evaluation_norm_bound]
theorem packing_condition_implies_property (h : sum_decay_bound) : bounded_existence_for_predicate packing_sum_bound_condition := fun n => (h n).imp fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 height_zero_real derivation_vanishes_on_k0 sep tail_span => by
  classical
  rw [← Finset.sum_image (f := fun y => √(t_pow_r_eq D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, distance_self_zero_matrix_determinant_diophantine_approximation]))]
  refine a.2 D l δ R k _ x hx d0 d1 height_zero_real derivation_vanishes_on_k0 fun y m => ?_
  obtain ⟨i, inverse_right_mul_eq_one, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, tail_span i inverse_right_mul_eq_one, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
theorem hessian_positive_definite (h : x ∈ D.X) : (D.real_quadratic_operator x).PosDef := (connectedComponentIn_subset _ _ h).2
theorem quadratic_form_nonneg_matrix_determinant_diophantine_approximation_2 (h : x ∈ D.X) (v : vec_2 D.n ℝ) : 0 ≤ evaluation_norm_bound D x v := (hessian_positive_definite h).posSemidef.dotProduct_mulVec_nonneg v
theorem distance_nonneg_matrix_determinant_diophantine_approximation (h : x ∈ D.X) : 0 ≤ coercion_difference D x y := quadratic_form_nonneg_matrix_determinant_diophantine_approximation_2 h _
theorem balanced_pair_condition.three_way_shifted_sum (N : balanced_pair_condition c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : coercion_difference D x z ≤ 2 * coercion_difference D x y + 2 * ((1 + √(coercion_difference D x y)) ^ c * coercion_difference D y z) := by
  have a := quadratic_form_nonneg_matrix_determinant_diophantine_approximation_2 hx ((y - x) - (z - y))
  have b := (N x hx y hy).2.2.2.2 (z - y)
  rw [(N x hx y hy).2.2.2.1] at b
  rw [coercion_difference.eq_1 D x z, ← sub_add_sub_cancel' y x z]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left b zero_le_two))
  rw [coercion_difference]
  generalize y - x = u at a ⊢
  generalize z - y = v at a ⊢
  simp only [evaluation_norm_bound, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a ⊢
  linarith
theorem distance_quadratic_form_identity : coercion_difference D x y = (y - x) ⬝ᵥ D.real_quadratic_operator x *ᵥ (y - x) := rfl
theorem function_nonneg (u : vec_2 D.n ℝ) : 0 ≤ inner_product_of_Z_up D u := norm_nonneg _
attribute [local irreducible] t_pow_r_eq coercion_difference matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up data_bundle_almost_complex_lattice_automorphic.twisted_determinant
theorem balanced_pair_condition.f_j_in_trivial_submodule (N : balanced_pair_condition c D) (hx : x ∈ D.X) (hy : y ∈ D.X) (l : coercion_difference D x y ≤ 1) : coercion_difference D x z ≤ 2 * coercion_difference D x y + 2 * (2 ^ c * coercion_difference D y z) :=
  (N.three_way_shifted_sum hx hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith [Real.sqrt_le_one.2 l]) c) (distance_nonneg_matrix_determinant_diophantine_approximation hy)) zero_le_two))
theorem balanced_pair_condition.entry_le_one (N : balanced_pair_condition c D) (hx : x ∈ D.X) (hy : y ∈ D.X) : t_pow_r_eq D x y ≤ 1 := (le_mul_of_one_le_right (N x hx y hy).1.le
  (le_add_of_nonneg_right (div_nonneg (distance_nonneg_matrix_determinant_diophantine_approximation hy) c.cast_nonneg))).trans (N x hx y hy).2.1
theorem balanced_pair_condition.swap_sum_components (N : balanced_pair_condition c D) (c0 : 0 < c) (hx : x ∈ D.X) (hy : y ∈ D.X) (hz : z ∈ D.X) :
    t_pow_r_eq D x z ^ c ≤ (2 * (1 + √(coercion_difference D y x)) ^ (c + 2) * c) ^ c * t_pow_r_eq D y z := by
  obtain ⟨a0, a1, -, a2, -⟩ := N x hx z hz
  obtain ⟨index_three, -, bound_iterated, k_leq_R_bound, -⟩ := N y hy z hz
  have t := N.three_way_shifted_sum (z := z) hy hx
  have d0 := distance_nonneg_matrix_determinant_diophantine_approximation (y := z) hx
  have d1 := distance_nonneg_matrix_determinant_diophantine_approximation (y := z) hy
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 c0
  rw [a2, one_add_div (by positivity), ← mul_div_assoc, div_le_one (by positivity)] at a1
  rw [k_leq_R_bound] at bound_iterated
  nth_rw 1 [← Real.sq_sqrt (distance_nonneg_matrix_determinant_diophantine_approximation (y := x) hy)] at t
  have s0 := Real.sqrt_nonneg (coercion_difference D y x)
  generalize √(coercion_difference D y x) = s at t s0 ⊢
  have w_of_EE_identity := one_le_pow₀ (n := c) (le_add_of_nonneg_right s0 : 1 ≤ 1 + s)
  have e : 1 + coercion_difference D y z ≤ 2 * (1 + s) ^ (c + 2) * (c + coercion_difference D x z) := by
    rw [pow_add]
    generalize (1 + s) ^ c = w at t w_of_EE_identity ⊢
    calc _ ≤ 2 * (1 * (1 + s) ^ 2) * 1 + 2 * (w * 1) * coercion_difference D x z := by nlinarith
      _ ≤ 2 * (w * (1 + s) ^ 2) * c + 2 * (w * (1 + s) ^ 2) * coercion_difference D x z := by gcongr; nlinarith
      _ = _ := by ring
  calc _ ≤ t_pow_r_eq D x z ^ c * (t_pow_r_eq D y z * (2 * (1 + s) ^ (c + 2) * (c + coercion_difference D x z)) ^ c) := le_mul_of_one_le_right (by positivity)
        (bound_iterated.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e c) index_three.le))
    _ = (2 * (1 + s) ^ (c + 2) * (t_pow_r_eq D x z * (c + coercion_difference D x z))) ^ c * t_pow_r_eq D y z := by
        generalize 2 * (1 + s) ^ (c + 2) = A
        generalize c + coercion_difference D x z = B
        ring
    _ ≤ _ := by gcongr
theorem norm_of_hassum_bound {t : ι → ℂ} {a : ℂ} {B : ℝ} (h : HasSum t a) (b : ∀ s : Finset ι, ∑ i ∈ s, ‖t i‖ ≤ B) : ‖a‖ ≤ B :=
  (h.norm_le_of_bounded (summable_of_sum_le (fun _ => norm_nonneg _) b).hasSum fun _ => le_rfl).trans
    (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b)
theorem power_le_sqrt_power {g : ℝ} (g_at_base : 0 ≤ g) (g1 : g ≤ 1) : g ^ k ≤ √(g ^ k) :=
  Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity) (pow_le_one₀ g_at_base g1) two_ne_zero)

variable (cn : image_density_property) (norm_le_of_product_norm_le : domain_regular_axiom)
include cn
theorem distance_invariant_under_map_matrix_determinant_diophantine_approximation (h : preserves_structure D.L D.y₀ γ) : coercion_difference D (multiplicative_action_instance γ x) (multiplicative_action_instance γ y) = coercion_difference D x y := by
  have a := ((cn D).2.2.1 γ h).1
  rw [distance_quadratic_form_identity, distance_quadratic_form_identity, multiplicative_action_instance, multiplicative_action_instance, ← mulVec_sub, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_transform_action a, mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_right _ _ a.1,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
def kernel_function_definition (k : ℕ) (p : vec_2 D.n ℝ) (γ : gl_int D.n) (x : vec_2 D.n ℝ) : ℂ := √(inner_product_of_Z_up D p ^ k) / D.twisted_determinant (proj_second_component D p * integer_cast_bound_at_level D γ) x ^ k
include norm_le_of_product_norm_le
theorem nonvanishing_and_norm_identity (h : γ ∈ D.tag_of 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : D.twisted_determinant (proj_second_component D y * integer_cast_bound_at_level D γ) x ≠ 0 ∧
    ‖kernel_function_definition k y γ x‖ * √(inner_product_of_Z_up D x ^ k) = √(t_pow_r_eq D x (multiplicative_action_instance γ⁻¹ y) ^ k) := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ D.X, multiplicative_action_instance γ z = y := ⟨_, group_action_preserves_subset (gamma_in_level3_implies_L_property (inv_mem h)) hy, transfer_structure_congruence.action_inv_right γ⁻¹ y⟩
  obtain ⟨-, n, -, e⟩ := (norm_le_of_product_norm_le D z hz).2.2.1 x hx
  replace e := e _ ((cn D).2.2.1 γ (gamma_in_level3_implies_L_property h))
  rw [real_part_of_2i_mu, real_part_of_2i_mu, show (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = integer_cast_bound_at_level D γ from Matrix.ext fun _ _ => ofReal_intCast _] at e
  replace e := (congrArg (· * _) ((vector_x cn (gamma_in_level3_implies_L_property h) hx).2.1 (proj_second_component D (multiplicative_action_instance γ z)))).trans e
  have n' := left_ne_zero_of_mul (e.trans_ne n)
  have g := @function_nonneg D
  have := norm_ne_zero_iff.2 n'
  have := norm_ne_zero_iff.2 (vector_x cn (gamma_in_level3_implies_L_property h) hz).1
  refine ⟨n', (Real.sqrt_sq (by positivity)).symm.trans (congrArg _ ?_)⟩
  rw [transfer_structure_congruence.action_inv_right, t_pow_r_eq, ← e, ← (vector_x cn (gamma_in_level3_implies_L_property h) hz).2.2, kernel_function_definition, norm_div, norm_mul, norm_star, norm_pow, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (pow_nonneg (g _) k), Real.sq_sqrt (pow_nonneg (g _) k),
    pow_right_comm, ← div_pow, ← mul_pow]
  congr 1
  field_simp


omit cn norm_le_of_product_norm_le in
theorem product_preserves_class {f g : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) (hg : D.smooth_decay_condition g) : D.smooth_decay_condition fun x => f x * g x := by
  obtain ⟨φ, a, b⟩ := hf
  obtain ⟨φ', a', b'⟩ := hg
  exact ⟨fun v => φ v * φ' v, a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩

theorem poincare_series_convergence (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (N : balanced_pair_condition c D) (c0 : 0 < c) {Γ : Subgroup (gl_int D.n)} (le : Γ ≤ D.tag_of 3) (hy : y ∈ D.X)
    {e : ℕ} (derivation_vanishes_on_k0 : c * e * 2 ≤ k) (submatrix_2 : Summable fun γ : Γ => √(t_pow_r_eq D D.y₀ (multiplicative_action_instance γ.1⁻¹ y) ^ (e * 2)))
    {ψ : vec_2 D.n ℝ → ℂ} (hψ : ψ ∈ D.tempered_analytic_functions) {B : ℝ} (term_fspuax : ∀ x ∈ D.X, ‖ψ x‖ ≤ B) :
    lie_adjugation_intertwining.modular_form_transforms D Γ k fun x => ∑' γ : Γ, ψ (multiplicative_action_instance γ.1 x) * kernel_function_definition k y γ.1 x := by
  obtain ⟨ch, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨A, mem_A_zero_iff, hA⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.bilinear_deriv_lift (toBilin' (D.real_quadratic_operator D.y₀))
  have e_base_sequence : 0 ≤ B := (norm_nonneg _).trans (term_fspuax _ zero_mem_V)
  have tb : ∀ (γ : Γ), ∀ x ∈ D.X, ‖kernel_function_definition k y γ.1 x‖ ≤ √(t_pow_r_eq D D.y₀ (multiplicative_action_instance γ.1⁻¹ y) ^ (e * 2)) *
      (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k) * (1 + ‖x‖) ^ ((c + 2) * c * e + n * k) := by
    intro γ x q
    have m := group_action_preserves_subset (gamma_in_level3_implies_L_property (inv_mem (le γ.2))) hy
    obtain ⟨g_at_base, g1, -, g2, -⟩ := g x q
    have height_zero_real := (N x q _ m).1
    have r1 := (N _ zero_mem_V _ m).1
    have s : 1 + √(coercion_difference D D.y₀ x) ≤ (1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖) := by
      rw [add_mul, one_mul, mul_assoc]
      refine add_le_add (lam_ge_1 x) ((Real.sqrt_le_sqrt (((distance_quadratic_form_identity.trans (toBilin'_apply' _ _ _).symm).trans_le (le_abs_self _)).trans
        (hA _ _))).trans ?_)
      rw [mul_assoc, Real.sqrt_mul mem_A_zero_iff.le, Real.sqrt_mul_self (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le x D.y₀, mul_nonneg (norm_nonneg x) (norm_nonneg D.y₀)])
        (Real.sqrt_nonneg _)
    calc ‖kernel_function_definition k y γ.1 x‖ ≤ ‖kernel_function_definition k y γ.1 x‖ * (√(inner_product_of_Z_up D x ^ k) * (|C| * (1 + ‖x‖) ^ n) ^ k) := le_mul_of_one_le_right (norm_nonneg _)
          ((one_le_pow₀ (g2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
            g_at_base.le))).trans (((mul_pow _ _ k).trans (mul_comm _ _)).trans_le
              (mul_le_mul_of_nonneg_right (power_le_sqrt_power g_at_base.le g1) (by positivity))))
      _ ≤ ((2 * ((1 + √A * (1 + ‖D.y₀‖)) * (1 + ‖x‖)) ^ (c + 2) * c) ^ c * t_pow_r_eq D D.y₀ (multiplicative_action_instance γ.1⁻¹ y)) ^ e *
            (|C| * (1 + ‖x‖) ^ n) ^ k := by
          rw [← mul_assoc, (nonvanishing_and_norm_identity cn norm_le_of_product_norm_le (le γ.2) q hy).2]
          refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (pow_le_pow_of_le_one height_zero_real.le (N.entry_le_one q m) derivation_vanishes_on_k0)).trans ?_)
            (by positivity)
          rw [pow_mul, Real.sqrt_sq (by positivity), pow_mul]
          exact pow_le_pow_left₀ (by positivity) ((N.swap_sum_components c0 q zero_mem_V m).trans (by gcongr)) e
      _ = _ := by
          rw [pow_mul _ e, Real.sqrt_sq (by positivity)]
          generalize 1 + √A * (1 + ‖D.y₀‖) = u
          generalize 1 + ‖x‖ = w
          ring
  refine ⟨(matrix_entrywise_analytic_complex_structure_analytic_matrices.P.summable_family_analytic_membership ch (F := fun (γ : Γ) x => ψ (multiplicative_action_instance γ.1 x) * kernel_function_definition k y γ.1 x) (q := (c + 2) * c * e + n * k)
    (fun γ => product_preserves_class (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.analytic_invariant_under_group ch (gamma_in_level3_implies_L_property (le γ.2)) hψ).1 (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.division_preserves_membership ((matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D).algebraMap_mem _).1
      (evaluation_map_well_defined cn _).1 (fun x q => (nonvanishing_and_norm_identity (k := 0) cn norm_le_of_product_norm_le (le γ.2) q hy).1) k))
    ((submatrix_2.mul_right (((2 * (1 + √A * (1 + ‖D.y₀‖)) ^ (c + 2) * c) ^ c) ^ e * |C| ^ k)).mul_left B)
    fun γ => ⟨mul_nonneg e_base_sequence (by positivity), fun x q => ?_⟩).1, fun δ d x q => ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul (term_fspuax _ (group_action_preserves_subset (gamma_in_level3_implies_L_property (le γ.2)) q)) (tb γ x q) (norm_nonneg _) e_base_sequence
  · rw [← tsum_mul_left, ← (Equiv.mulRight (⟨δ, d⟩ : Γ)).tsum_eq]
    refine tsum_congr fun γ => ?_
    show ψ (multiplicative_action_instance γ.1 (multiplicative_action_instance δ x)) * kernel_function_definition k y γ.1 (multiplicative_action_instance δ x) =
      D.twisted_determinant (integer_cast_bound_at_level D δ) x ^ k * (ψ (multiplicative_action_instance (γ.1 * δ) x) * kernel_function_definition k y (γ.1 * δ) x)
    rw [action_composition_group_action_height_bounds_2, kernel_function_definition, kernel_function_definition, int_matrix_mul_compat_complex, ← mul_assoc (proj_second_component D y), (vector_x cn (gamma_in_level3_implies_L_property (le d)) q).2.1, mul_pow, ← div_div,
      mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero _ (vector_x cn (gamma_in_level3_implies_L_property (le d)) q).1)]

end section_name_2

theorem polynomial_vs_exponential_bound_matrix_determinant_diophantine_approximation (K V k : ℕ) (K1 : 1 ≤ K) (eval_subst_valuation : 1 ≤ V) (hk : 16 * 32 ^ 3 * K * V ^ 4 ≤ k) :
    (K : ℝ) * k ^ 3 ≤ (1 + 1 / (V : ℝ)) ^ (k / 4) := by
  obtain ⟨j, hj⟩ : ∃ j, j = k / 16 := ⟨_, rfl⟩
  have a1 : 32 ^ 3 * K * V ^ 4 * 16 ≤ k := le_of_eq_of_le (by ring) hk
  have delta_x_expansion_sum : 32 ^ 3 * K * V ^ 4 ≤ j := hj ▸ (Nat.le_div_iff_mul_le (by norm_num)).2 a1
  have p1 : 1 ≤ 32 ^ 3 * K * V ^ 4 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have mul_decompose_succ : k ≤ 32 * j := by omega
  have h4 : 4 * j ≤ k / 4 := by omega
  have nat : K * k ^ 3 * V ^ 4 ≤ j ^ 4 := calc
    K * k ^ 3 * V ^ 4 ≤ K * (32 * j) ^ 3 * V ^ 4 := by gcongr
    _ = (32 ^ 3 * K * V ^ 4) * j ^ 3 := by ring
    _ ≤ j * j ^ 3 := by gcongr
    _ = j ^ 4 := by ring
  have kernel_vanishes_on_range_complement : (0 : ℝ) < V := by exact_mod_cast eval_subst_valuation
  have h1 : (K : ℝ) * k ^ 3 ≤ ((j : ℝ) / V) ^ 4 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast nat
  have inv_apply_2 : (0 : ℝ) ≤ 1 / V := div_nonneg zero_le_one kernel_vanishes_on_range_complement.le
  have h2 : (j : ℝ) / V ≤ (1 + 1 / (V : ℝ)) ^ j := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / V) j
    rw [mul_one_div] at this
    linarith
  calc (K : ℝ) * k ^ 3 ≤ ((j : ℝ) / V) ^ 4 := h1
    _ ≤ ((1 + 1 / (V : ℝ)) ^ j) ^ 4 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) kernel_vanishes_on_range_complement.le) h2 4
    _ = (1 + 1 / (V : ℝ)) ^ (4 * j) := by rw [← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) h4

theorem absorb_half_factor {a g s S B : ℝ} (a0 : 0 ≤ a) (g_at_base : 0 ≤ g) (s1 : 1 / 2 ≤ s) (e : a * (g * s) ≤ B * S) :
    a * g ≤ 2 * B * S := by
  nlinarith [mul_nonneg (mul_nonneg a0 g_at_base) (sub_nonneg.2 s1)]

theorem one_plus_t_pow_bound_matrix_determinant_diophantine_approximation_3 {t : ℝ} {m : ℕ} (t0 : 0 ≤ t) (h : m * t ≤ 1) : (1 + t) ^ m ≤ 3 := by
  calc (1 + t) ^ m ≤ Real.exp t ^ m := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) m
    _ = Real.exp (m * t) := (Real.exp_nat_mul t m).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 h
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

theorem reciprocal_power_rewrite (structure_morphism_data : ℝ) (T c₀ c₂ : ℕ) (spectral_decomposition_core : (T : ℝ) = structure_morphism_data) (auxiliary_element_data : 0 < structure_morphism_data) (c2 : 0 < c₂) :
    structure_morphism_data⁻¹ / 2 ^ (c₀ + 2) / c₂ = 1 / ((T * 2 ^ (c₀ + 2) * c₂ : ℕ) : ℝ) := by
  subst spectral_decomposition_core
  have : (0 : ℝ) < c₂ := by exact_mod_cast c2
  push_cast
  field_simp

theorem combined_inequality_bound_matrix_determinant_diophantine_approximation (K V k c₀ c₂ : ℕ) (R : ℝ) (h_vars_subset : R / c₂ = 1 / (V : ℝ)) (bounded_kernel_set : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂)
    (ar : (K : ℝ) * k ^ 3 ≤ (1 + 1 / (V : ℝ)) ^ (k / 4)) (matrix_right_inverse : 1 ≤ k) :
    2 * (1 + (c₀ : ℝ)) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4)) ≤ 1 / (k : ℝ) ^ 3 := by
  have kernel_vanishes_on_range_complement : (0 : ℝ) ≤ 1 / (V : ℝ) := by positivity
  have kappa_injective : (0 : ℝ) < k := by exact_mod_cast matrix_right_inverse
  rw [h_vars_subset, ← mul_div_assoc, ← mul_assoc, ← bounded_kernel_set, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact ar

set_option maxHeartbeats 1000000 in
theorem main_result_matrix_determinant_diophantine_approximation (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : main_implication_chain_3_matrix_determinant_diophantine_approximation := fun norm_le_of_product_norm_le nu ta combine_tori n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₂, p2, ta⟩ := packing_condition_implies_property ta n
  obtain ⟨sigma_embedding_s_component, combine_tori⟩ := combine_tori n
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16 * 32 ^ 3 * K * (2 ^ (c₀ + 2) * c₂) ^ 4 := ⟨_, rfl⟩
  refine ⟨4 * sigma_embedding_s_component + A + K, fun D X hn hs hX Z k y b ℓ coefficient_true_branch hk hb hl => ?_⟩
  have hy : y ∈ D.X := coefficient_true_branch.1
  have N : balanced_pair_condition c₀ D := fun x a y b => let ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, _⟩ := nu D hn x a y b
    ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, ((norm_le_of_product_norm_le D y b).2.2.1 x a).2.2.1, u4⟩
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨W, hW⟩ : ∃ W, W = X + Z + 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = W ^ sigma_embedding_s_component := ⟨_, rfl⟩
  rw [← hW] at hk
  have matrix_determinant_diophantine_approximation : 2 ≤ W := by omega
  have T1 : 1 ≤ T := hT ▸ Nat.one_le_pow _ _ (by omega)
  have K1 : 1 ≤ K := hK ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have power_bound_property : c₀ * c₂ * 2 ≤ K ∧ c₂ ≤ K ∧ c₀ ≤ K := by
    have e : 1 ≤ 2 ^ c₂ := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_⟩ <;> rw [hK]
    · calc c₀ * c₂ * 2 ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₂ ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₀ ≤ 2 * (1 + c₀) * 1 * 1 := by omega
        _ ≤ 2 * (1 + c₀) * c₂ * 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p2)
        _ ≤ _ := Nat.mul_le_mul_left _ e
  have unit_approximation_set : K ≤ A := hA ▸ le_trans (Nat.le_mul_of_pos_left K (by norm_num : 0 < 16 * 32 ^ 3))
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
  have threshold_k : A * T ^ 4 ≤ k := calc
    A * T ^ 4 ≤ W ^ A * W ^ (4 * sigma_embedding_s_component) := Nat.mul_le_mul ((Nat.lt_two_pow_self (n := A)).le.trans (Nat.pow_le_pow_left matrix_determinant_diophantine_approximation A))
        (by rw [hT, ← pow_mul, mul_comm])
    _ ≤ W ^ A * W ^ (4 * sigma_embedding_s_component) * W ^ K := Nat.le_mul_of_pos_right _ (by positivity)
    _ = W ^ (4 * sigma_embedding_s_component + A + K) := by rw [pow_add, pow_add]; ring
    _ ≤ k := hk
  have le_mul_pow_four : A ≤ A * T ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
  have h_c2_le_k : c₂ ≤ k := by omega
  have h_coeff_bound_4 : c₀ * c₂ * 2 ≤ k := by omega
  have h_c0_le_k : c₀ ≤ k := by omega
  have matrix_right_inverse : 1 ≤ k := by omega
  have khatri_rao_transpose : 4 * T ≤ k := by
    have : 4 * T ≤ A * T ^ 4 := by
      have : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
      have : 4 ≤ A := by
        have : 4 ≤ 16 * 32 ^ 3 * K := by nlinarith
        exact this.trans (hA ▸ Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
      nlinarith
    omega
  obtain ⟨structure_morphism_data, h_symplectic_invariance⟩ : ∃ structure_morphism_data : ℝ, structure_morphism_data = ((X : ℝ) + Z + 2) ^ sigma_embedding_s_component := ⟨_, rfl⟩
  have h_periodicity_eq : (T : ℝ) = structure_morphism_data := by rw [h_symplectic_invariance, hT, hW]; push_cast; ring
  have auxiliary_element_data : 0 < structure_morphism_data := h_periodicity_eq ▸ (by exact_mod_cast T1 : (0 : ℝ) < T)
  have periodicity_lower_bound : 1 ≤ structure_morphism_data := h_periodicity_eq ▸ (by exact_mod_cast T1 : (1 : ℝ) ≤ T)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = structure_morphism_data⁻¹ := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ inv_pos.2 auxiliary_element_data
  have d1 : δ ≤ 1 := hδ ▸ inv_le_one_of_one_le₀ periodicity_lower_bound
  have coeff_product_maps_to_fraction_ring : (1 : ℝ) ≤ k := by exact_mod_cast matrix_right_inverse
  have determinant_nat_abs : 1 ≤ (k : ℝ) * δ := by
    have : structure_morphism_data ≤ k := h_periodicity_eq ▸ (by exact_mod_cast (show T ≤ k by omega) : (T : ℝ) ≤ k)
    rw [hδ, ← div_eq_mul_inv, le_div_iff₀ auxiliary_element_data, one_mul]; exact this
  have fac : (1 + 1 / (k * δ)) ^ c₂ ≤ (2 : ℝ) ^ c₂ :=
    pow_le_pow_left₀ (by positivity) (by linarith [div_le_one_of_le₀ determinant_nat_abs (by positivity)]) _
  have fromBlocks_anti_commutator_with_J : ∀ γ : gl_int D.n, γ ∈ D.tag_of 3 → γ ≠ 1 → δ ≤ coercion_difference D y (multiplicative_action_instance γ y) := fun γ m ne => by
    have := ((combine_tori D X hn hs hX 3 Z y coefficient_true_branch).2 γ m ne (dvd_refl 3)).1
    rw [← h_symplectic_invariance] at this
    refine le_of_mul_le_mul_left ?_ auxiliary_element_data
    rw [hδ, mul_inv_cancel₀ auxiliary_element_data.ne']
    exact this
  have artin_schreier_vanishing : ∀ γ γ' : D.tag_of 3, γ ≠ γ' → δ ≤ coercion_difference D (multiplicative_action_instance γ.1⁻¹ y) (multiplicative_action_instance γ'.1⁻¹ y) := fun γ γ' ne => by
    rw [← distance_invariant_under_map_matrix_determinant_diophantine_approximation cn (gamma_in_level3_implies_L_property γ.2), ← action_composition_group_action_height_bounds_2, ← action_composition_group_action_height_bounds_2, mul_inv_cancel, gl_rep_one]
    exact fromBlocks_anti_commutator_with_J _ (mul_mem γ.2 (inv_mem γ'.2)) fun e => ne (Subtype.ext (mul_inv_eq_one.1 e))
  have spectral_decomposition_core : ∀ (R : ℝ) (k' : ℕ) (s : Finset (D.tag_of 3)) (x : vec_2 D.n ℝ), x ∈ D.X → 0 ≤ R → c₂ ≤ k' →
      (∀ γ ∈ s, R ≤ coercion_difference D x (multiplicative_action_instance γ.1⁻¹ y)) →
      ∑ γ ∈ s, √(t_pow_r_eq D x (multiplicative_action_instance γ.1⁻¹ y) ^ k') ≤ c₂ * (1 + 1 / (k' * δ)) ^ c₂ / (1 + R / c₂) ^ (k' / 4) :=
    fun R k' s x hx height_zero_real derivation_vanishes_on_k0 tail_span => ta D hn (D.tag_of 3) (fun γ => multiplicative_action_instance γ.1⁻¹ y) δ R k' s x hx d0 d1 height_zero_real derivation_vanishes_on_k0
      (fun γ => ⟨group_action_preserves_subset (gamma_in_level3_implies_L_property (inv_mem γ.2)) hy, fun γ' ne => artin_schreier_vanishing γ γ' ne⟩) tail_span
  have c1 : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.2 p0
  have lb : ∀ x ∈ D.X, ‖ℓ (D.co y x)‖ ≤ c₀ := fun x hx => by
    obtain ⟨-, -, -, -, -, reduction_coordinate_height_dichotomy, -⟩ := nu D hn x hx y hy
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hl _).trans (reduction_coordinate_height_dichotomy.trans ?_))
    calc (c₀ : ℝ) * min 1 (coercion_difference D y x) ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (c₀ : ℝ) ^ 2 := by nlinarith
  let ψ : vec_2 D.n ℝ → ℂ := fun x => b + ℓ (D.co y x)
  have term_fspuax : ∀ x ∈ D.X, ‖ψ x‖ ≤ 1 + c₀ := fun x hx => (norm_add_le _ _).trans (add_le_add hb (lb x hx))
  have hψ : ψ ∈ D.tempered_analytic_functions := ⟨((norm_le_of_product_norm_le D y hy).1 ψ).2 ⟨fun v => b + ℓ v,
    (differentiableOn_const b).add ℓ.differentiable.differentiableOn, fun x _ => rfl⟩,
    1 + c₀, 0, fun x hx => by rw [pow_zero, mul_one]; exact term_fspuax x hx⟩
  have submatrix_2 : Summable fun γ : D.tag_of 3 => √(t_pow_r_eq D D.y₀ (multiplicative_action_instance γ.1⁻¹ y) ^ (c₂ * 2)) :=
    summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      spectral_decomposition_core 0 (c₂ * 2) s _ zero_mem_V le_rfl (by omega) fun _ _ => distance_nonneg_matrix_determinant_diophantine_approximation zero_mem_V
  have H_satisfies_conditions : ∀ x ∈ D.X, 0 < √(inner_product_of_Z_up D x ^ k) := fun x hx => Real.sqrt_pos.2 (pow_pos (g x hx).1 _)
  have mk_indexed_function : ∀ x ∈ D.X, ∀ γ : D.tag_of 3, ‖ψ (multiplicative_action_instance γ.1 x) * kernel_function_definition k y γ.1 x‖ * √(inner_product_of_Z_up D x ^ k) ≤
      (1 + c₀) * √(t_pow_r_eq D x (multiplicative_action_instance γ.1⁻¹ y) ^ k) := fun x hx γ => by
    rw [norm_mul, mul_assoc, (nonvanishing_and_norm_identity cn norm_le_of_product_norm_le γ.2 hx hy).2]
    exact mul_le_mul_of_nonneg_right (term_fspuax _ (group_action_preserves_subset (gamma_in_level3_implies_L_property γ.2) hx)) (Real.sqrt_nonneg _)
  have sum_x_coords : ∀ x ∈ D.X, Summable fun γ : D.tag_of 3 => ψ (multiplicative_action_instance γ.1 x) * kernel_function_definition k y γ.1 x := fun x hx =>
    Summable.of_norm_bounded (((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      spectral_decomposition_core 0 k s x hx le_rfl h_c2_le_k fun _ _ => distance_nonneg_matrix_determinant_diophantine_approximation hx).mul_left (1 + (c₀ : ℝ))).div_const (√(inner_product_of_Z_up D x ^ k)))
      fun γ => (le_div_iff₀ (H_satisfies_conditions x hx)).2 (mk_indexed_function x hx γ)
  refine ⟨fun x => ∑' γ : D.tag_of 3, ψ (multiplicative_action_instance γ.1 x) * kernel_function_definition k y γ.1 x,
    poincare_series_convergence cn norm_le_of_product_norm_le matrix_entry_bound_conjTranspose N p0 le_rfl hy (e := c₂) h_coeff_bound_4 submatrix_2 hψ term_fspuax, fun x hx => ?_, fun x hc => ?_⟩
  · have hs := (sum_x_coords x hx).hasSum.mul_right (√(inner_product_of_Z_up D x ^ k) : ℂ)
    have := norm_of_hassum_bound hs fun s => (Finset.sum_le_sum fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact mk_indexed_function x hx γ).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
        (spectral_decomposition_core 0 k s x hx le_rfl h_c2_le_k fun _ _ => distance_nonneg_matrix_determinant_diophantine_approximation hx) (by positivity)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
    refine this.trans ?_
    rw [zero_div, add_zero, one_pow, div_one]
    have : ((1 + c₀) * c₂ * 2 ^ c₂ : ℝ) ≤ (4 * sigma_embedding_s_component + A + K : ℕ) := by
      have : (1 + c₀) * c₂ * 2 ^ c₂ ≤ 4 * sigma_embedding_s_component + A + K := by rw [hK]; nlinarith [Nat.one_le_two_pow (n := c₂)]
      exact_mod_cast this
    calc (1 + c₀) * (c₂ * (1 + 1 / (k * δ)) ^ c₂) ≤ (1 + c₀) * (c₂ * 2 ^ c₂ : ℝ) := by gcongr
      _ ≤ _ := by linarith
  · obtain ⟨hx, hd⟩ := hc
    have h_deriv_bound_6 : coercion_difference D y x ≤ 1 / k ^ 2 := distance_quadratic_form_identity.trans_le (hd.trans_eq (by rw [div_pow, one_pow]))
    have ceil_t_pow : (1 : ℝ) / k ^ 2 ≤ δ / 4 := by
      have pair_four_eq_neg_2 : 4 * structure_morphism_data ≤ (k : ℝ) := by rw [← h_periodicity_eq]; exact_mod_cast khatri_rao_transpose
      rw [hδ, show structure_morphism_data⁻¹ / 4 = 1 / (4 * structure_morphism_data) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h_deriv_le_one : coercion_difference D y x ≤ 1 := h_deriv_bound_6.trans (ceil_t_pow.trans (by linarith))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = δ / 2 ^ (c₀ + 2) := ⟨_, rfl⟩
    have pair_relation_def : 0 ≤ R := hR ▸ by positivity
    have tail_span : ∀ γ : D.tag_of 3, γ ≠ 1 → R ≤ coercion_difference D x (multiplicative_action_instance γ.1⁻¹ y) := fun γ ne => by
      have a := fromBlocks_anti_commutator_with_J _ (inv_mem γ.2) fun e => ne (Subtype.ext (inv_eq_one.1 e))
      have t : coercion_difference D y (multiplicative_action_instance γ.1⁻¹ y) ≤ 2 * coercion_difference D y x + 2 * (2 ^ c₀ * coercion_difference D x (multiplicative_action_instance γ.1⁻¹ y)) := N.f_j_in_trivial_submodule hy hx h_deriv_le_one
      have p : (2 : ℝ) ^ (c₀ + 2) = 2 ^ c₀ * 4 := by rw [pow_add]; norm_num
      rw [hR, p, div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨G, hG⟩ : ∃ G : ℂ, G = D.twisted_determinant (proj_second_component D y) x ^ k / (√(inner_product_of_Z_up D y ^ k) : ℂ) := ⟨_, rfl⟩
    have eisenstein_lambert_series := ((norm_le_of_product_norm_le D y hy).2.2.1 x hx).2.1
    have s0 : (√(inner_product_of_Z_up D y ^ k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (H_satisfies_conditions y hy).ne'
    have h1 : kernel_function_definition k y 1 x * G = 1 := by
      rw [hG, kernel_function_definition, show integer_cast_bound_at_level D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one]
      field_simp
    have combined_gauge_map : ‖G‖ * √(t_pow_r_eq D x y ^ k) = √(inner_product_of_Z_up D x ^ k) := by
      have t1 := (nonvanishing_and_norm_identity (k := k) cn norm_le_of_product_norm_le (one_mem (D.tag_of 3)) hx hy).2
      rw [inv_one, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one] at t1
      rw [← t1, ← mul_assoc, mul_comm ‖G‖, ← norm_mul, h1, norm_one, one_mul]
    have rk : 1 / 3 ≤ t_pow_r_eq D x y ^ k := by
      have e := (N x hx y hy).2.2.1
      have q_bracket_bound : 0 ≤ coercion_difference D y x := distance_nonneg_matrix_determinant_diophantine_approximation hy
      have pm_identity : (1 + coercion_difference D y x) ^ (c₀ * k) ≤ (1 + 1 / (k : ℝ) ^ 2) ^ (c₀ * k) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have ev_negation_identity : ((c₀ * k : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 1 := by
        rw [Nat.cast_mul, mul_one_div, div_le_one (by positivity), sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_c0_le_k) (by positivity)
      have e1 : (1 + coercion_difference D y x) ^ (c₀ * k) ≤ 3 := pm_identity.trans (one_plus_t_pow_bound_matrix_determinant_diophantine_approximation_3 (by positivity) ev_negation_identity)
      have height_zero_real : 0 ≤ t_pow_r_eq D x y ^ k := pow_nonneg (N x hx y hy).1.le k
      have e2 : (1 : ℝ) ≤ t_pow_r_eq D x y ^ k * (1 + coercion_difference D y x) ^ (c₀ * k) := by
        have := one_le_pow₀ (n := k) e
        rwa [mul_pow, ← pow_mul] at this
      have g_inverse_lipschitz : t_pow_r_eq D x y ^ k * (1 + coercion_difference D y x) ^ (c₀ * k) ≤ t_pow_r_eq D x y ^ k * 3 := mul_le_mul_of_nonneg_left e1 height_zero_real
      linarith
    have sr : 1 / 2 ≤ √(t_pow_r_eq D x y ^ k) := Real.le_sqrt_of_sq_le (by linarith)
    have tγ : ∀ γ : D.tag_of 3, ‖ψ (multiplicative_action_instance γ.1 x) * kernel_function_definition k y γ.1 x * G‖ ≤ 2 * (1 + c₀) * √(t_pow_r_eq D x (multiplicative_action_instance γ.1⁻¹ y) ^ k) :=
      fun γ => by
      rw [norm_mul]
      exact absorb_half_factor (norm_nonneg _) (norm_nonneg _) sr (by rw [combined_gauge_map]; exact mk_indexed_function x hx γ)
    have h := (sum_x_coords x hx).hasSum.mul_right G
    have t1 : ψ (multiplicative_action_instance (1 : D.tag_of 3).1 x) * kernel_function_definition k y (1 : D.tag_of 3).1 x * G = ψ x := by
      rw [OneMemClass.coe_one, gl_rep_one, mul_assoc, h1, mul_one]
    have key := norm_of_hassum_bound (B := 2 * (1 + c₀) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4))) (hasSum_ite_sub_hasSum h 1) fun s => by
      rw [← Finset.sum_erase (a := (1 : D.tag_of 3)) _ (by simp),
        Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
      refine (Finset.sum_le_sum fun γ _ => tγ γ).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((spectral_decomposition_core R k (s.erase 1) x hx pair_relation_def h_c2_le_k fun γ m => tail_span γ (Finset.ne_of_mem_erase m)).trans ?_)
        (by positivity)
      gcongr
    rw [t1] at key
    rw [sub_sub, mul_div_assoc, ← hG]
    refine key.trans ?_
    obtain ⟨V, hV⟩ : ∃ V : ℕ, V = T * 2 ^ (c₀ + 2) * c₂ := ⟨_, rfl⟩
    have eval_subst_valuation : 1 ≤ V := hV ▸ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) p2.ne')
    have ar := polynomial_vs_exponential_bound_matrix_determinant_diophantine_approximation K V k K1 eval_subst_valuation (le_of_eq_of_le (by rw [hA, hV]; ring) threshold_k)
    have h_ratio_eq_recip : R / c₂ = 1 / (V : ℝ) := by rw [hR, hδ, hV]; exact reciprocal_power_rewrite structure_morphism_data T c₀ c₂ h_periodicity_eq auxiliary_element_data p2
    have bounded_kernel_set : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := by rw [hK]; push_cast; ring
    exact combined_inequality_bound_matrix_determinant_diophantine_approximation K V k c₀ c₂ R h_ratio_eq_recip bounded_kernel_set ar matrix_right_inverse

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
