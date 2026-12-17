import Proofs.eigenspace_column_vectors
import Proofs.analytic_transform_jacobian
import Proofs.commutator_height_bound
import Proofs.norm_equivalence_nullstellensatz
import Proofs.scalar_mul_congruence

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property fiber_set_bounded_dependence_structure inner_product_of_Z_up)
open almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)
open W (irreducibility_and_nonzero symplectic_structure over_morphism_component_properties)
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem equivariant_function_characterization_filtered_ring_approximation {Γ : Subgroup (gl_int D.n)} {k : ℕ} {f : vec_2 D.n ℝ → ℂ} : poly_degree_bound_structure D Γ 1 k f ↔ f ∈ D.tempered_analytic_functions ∧
    ∀ γ ∈ Γ, ∀ y ∈ D.X, f (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * f y := by
  have : symplectic_structure D (over_morphism_component_properties 1) = D.X := Set.sep_eq_self_iff_mem_true.2 fun y _ => (congrArg (· *ᵥ y) L.coe_matrix_one).trans (one_mulVec y)
  simp only [poly_degree_bound_structure, cell_lifting_data, this, mul_one, one_mul, forall_const]
  rfl
theorem growth_bound_eventually (cn : image_density_property) (a : D.cone_data_approximation_admissibility) {ψ : vec_2 D.n ℝ → ℂ} {k : ℕ} {S : ℝ} (h : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) →
    ‖val ψ k x (a.cone_vector fun j => I * t j)‖ ≤ S) : ∀ᶠ n : ℕ in atTop, ∀ y ∈ D.X, ∀ γ, preserves_structure D.L D.y₀ γ → multiplicative_action_instance γ y ∈ a.set →
      ‖ψ (multiplicative_action_instance γ y)‖ ≤ n * (1 + ‖y‖) ^ n := by
  obtain ⟨B, b, e_base_sequence, hB⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.e2_norm_polynomial_bound a cn
  obtain ⟨C₁, C1, h1⟩ := Z.covering_condition_weight_decomposition_proximity.swap_limit a
  obtain ⟨C₂, h2⟩ := Z.ultraproduct_germs_and_hyperfilter.filtration_matroid cn D a
  filter_upwards [eventually_ge_atTop (b * k), tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (S * (B * (1 + C₁ + C₁ * |C₂|) ^ b) ^ k)] with n n1 shift_two y hy γ g m
  have l := (h2 y hy γ g m).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
  obtain ⟨t, t0, x, hx, tr⟩ := m
  have a1 := matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.e2_is_unit L.eventual_algebraicity_holds a fun j => I * t j
  have v := h x hx t t0
  have S0 := (norm_nonneg _).trans v
  rw [val, matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.trace_via_single_entries L.eventual_algebraicity_holds (a.annihilator_is_zero.2 hx) a1 tr, norm_div, norm_pow,
    div_le_iff₀ (pow_pos (norm_pos_iff.2 ((cn D).1 _ a1 x (a.annihilator_is_zero.2 hx) _ tr).1) k)] at v
  have z : ‖fun j => I * t j‖ ≤ ‖t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => by
    rw [norm_mul, norm_I, one_mul, norm_real]; exact norm_le_pi_norm t j
  have z' : 1 + ‖fun j => I * t j‖ ≤ (1 + C₁ + C₁ * |C₂|) * (1 + ‖y‖) := by
    linarith [(h1 t t0 x hx _ tr).1, mul_le_mul_of_nonneg_left l C1.le, norm_nonneg y, mul_nonneg C1.le (norm_nonneg y)]
  refine (v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hB _ x (a.annihilator_is_zero.2 hx)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) z' b) e_base_sequence)) k) S0)).trans ?_
  rw [mul_pow _ (1 + ‖y‖), ← mul_assoc, mul_pow _ (_ ^ b), ← pow_mul, ← mul_assoc]
  exact mul_le_mul shift_two (pow_le_pow_right₀ (lam_ge_1 y) n1) (by positivity) n.cast_nonneg

theorem hypothesis_assembly_result (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (reduction_and_square_imply_opaque_property : H.finite_covering_exists) : divisibility_of_factors_in_function_ring_matrix_determinant_diophantine_approximation := fun D Γ Y k k' f g φ s b lv hf hg n0 hφ e => by
  rw [equivariant_function_characterization_filtered_ring_approximation] at hf hg ⊢
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  have h_algebra_closure_prop := (chart_existence_implies_algebra_closure cn matrix_entry_bound_conjTranspose L.field_property_instance D).2.2
  have property_N : ∀ {γ}, γ ∈ Γ → preserves_structure D.L D.y₀ γ := fun h => membership_implies_condition (lv.1 h)
  have twisted_eval_hom : ∀ {γ}, preserves_structure D.L D.y₀ γ → ∀ y ∈ D.X, fiber_set_bounded_dependence_structure D γ (k + k') f y = fiber_set_bounded_dependence_structure D γ k φ y * fiber_set_bounded_dependence_structure D γ k' g y := fun a y hy => by
    rw [fiber_set_bounded_dependence_structure, fiber_set_bounded_dependence_structure, fiber_set_bounded_dependence_structure, e _ (group_action_preserves_subset a hy), pow_add, mul_div_mul_comm]
  have l : ∀ γ ∈ Γ, ∀ y ∈ D.X, φ (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * φ y := fun γ m y hy => (transform_fixed_point_equivalence cn (property_N m) hy).1
    (minimal_primes_degree_bound c (transform_preserves_class cn c (property_N m) hφ) hφ hg.1.1 (fun y hy => by
      rw [← e y hy, ← (transform_fixed_point_equivalence cn (property_N m) hy).2 (hf.2 γ m y hy), twisted_eval_hom (property_N m) y hy, (transform_fixed_point_equivalence cn (property_N m) hy).2 (hg.2 γ m y hy)]) n0 y hy)
  refine ⟨⟨hφ, ?_⟩, l⟩
  have nat_poly_bound_growth_bound_predicates : ∀ u w, (∀ γ ∈ Γ, ∀ y ∈ D.X, u (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ w * u y) → ∀ δ ∈ D.tag_of 3, product_dimension_structure (fiber_set_bounded_dependence_structure D δ w u) w Y.factorial :=
    fun u w h δ d γ m y hy => by
      have p := (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd lv.2.1.ne' (mul_mem (mul_mem d m) (inv_mem d)) fun m m0 m1 =>
        Nat.dvd_factorial m0 (m1.trans lv.2.2)).1
      rw [update_eval_commute cn (membership_implies_condition (pow_mem m _)) hy, ← so3_basis cn (property_N p) (membership_implies_condition d) (h _ p) hy, conj_pow, inv_mul_cancel_right]
  obtain ⟨𝒞, fin, to_onnf_abbrev, block_to_move_alt⟩ := reduction_and_square_imply_opaque_property D
  have : Finite (D.tag_of 3 ⧸ Γ.subgroupOf (D.tag_of 3)) := Nat.finite_of_card_ne_zero lv.2.1.ne'
  obtain ⟨n, hn⟩ := (eventually_all.2 fun q : D.tag_of 3 ⧸ Γ.subgroupOf (D.tag_of 3) => (eventually_all_finite fin).2 fun a ha => by
    have d := (q.out⁻¹).2
    have t := membership_implies_condition d
    obtain ⟨S, hS⟩ := uniform_bound_product_norm a cn c Y.factorial_pos (transform_preserves_class cn c t hφ) ((h_algebra_closure_prop _ _ f t).1 hf.1) ((h_algebra_closure_prop _ _ g t).1 hg.1) (nat_poly_bound_growth_bound_predicates φ k l _ d)
      (nat_poly_bound_growth_bound_predicates f _ hf.2 _ d) (nat_poly_bound_growth_bound_predicates g _ hg.2 _ d) (twisted_eval_hom t) (by
        obtain ⟨y, hy, n⟩ := n0
        obtain ⟨x, hx, rfl⟩ := t.2.ge hy
        exact ⟨x, hx, div_ne_zero n (pow_ne_zero _ (vector_x cn t hx).1)⟩) s b (to_onnf_abbrev a ha)
    exact growth_bound_eventually cn a hS : ∀ᶠ n : ℕ in atTop, ∀ q : D.tag_of 3 ⧸ Γ.subgroupOf (D.tag_of 3), ∀ a ∈ 𝒞, ∀ y ∈ D.X, ∀ γ, preserves_structure D.L D.y₀ γ →
      multiplicative_action_instance γ y ∈ a.set → ‖fiber_set_bounded_dependence_structure D (q.out⁻¹ : D.tag_of 3) k φ (multiplicative_action_instance γ y)‖ ≤ n * (1 + ‖y‖) ^ n).exists
  obtain ⟨C, r, C0, hC⟩ := jacobian_polynomial_lower_bound (D := D) cn
  refine ⟨C ^ k * n, r * k + n, fun y hy => ?_⟩
  obtain ⟨γ, m, a, ha, p⟩ := block_to_move_alt y hy
  obtain ⟨h, paired_weight_bracket_h_e_o⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf (D.tag_of 3)) ⟨γ, m⟩
  have v := hn (QuotientGroup.mk ⟨γ, m⟩) a ha y hy γ (membership_implies_condition m) p
  have hi : (((⟨γ, m⟩ * h.1)⁻¹ : D.tag_of 3) : gl_int D.n) * γ ∈ Γ := by
    rw [Subgroup.coe_inv, Subgroup.coe_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem h.2
  rw [paired_weight_bracket_h_e_o, update_eval_commute cn (membership_implies_condition m) hy, (transform_fixed_point_equivalence cn (property_N hi) hy).2 (l _ hi y hy), norm_mul, norm_pow] at v
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := k) (hC γ (membership_implies_condition m) y hy))).trans ?_
  rw [mul_pow, mul_assoc, pow_add, mul_mul_mul_comm, pow_mul, ← mul_pow C]
  exact mul_le_mul_of_nonneg_left v (by positivity)

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
