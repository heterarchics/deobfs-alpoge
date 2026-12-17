import Proofs.integer_approximation_bound
import Proofs.growth_bound_predicates_2
import Proofs.polynomial_bound_reduction
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix almost_complex_lattice_automorphic.L
open W (over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure compatible_subring_structure multiplicative_submultiplicative irreducibility_and_nonzero)
open N.A (quasi_parallelogram_law cartan_involution_structure filtration_structure_filtration_weight_decomposition Dual analytic_continuation_data spectral_gap_data to_onnf_abbrev filtered_submodule_membership_filtration_weight_decomposition filtered_submodule_minimal filtered_submodule_antitone basis_element_in_filtered_submodule quadratic_form_scalar_homogeneity_filtration_weight_decomposition)
open N.special_point_condition (iterate_f_bound witt_vector_twist witt_index_inl matrix_entrywise_differentiable_analytic_growth_bounds_2 twisted_bilinear_form_eval ad_kernel_isotropic_subspace)
open scoped N.special_point_condition
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {x u : vec_2 D.n ℝ} {P : gl_int D.n} {T : ℝ}
theorem inductive_existence_step (z : bounded_integer_orthogonality_property) (n : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 9) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ (D : data_bundle_almost_complex_lattice_automorphic) x P (T : ℝ) (ι : Type) (A : ι → vec_2 D.n ℝ →ₗ[ℝ] vec_2 D.n ℝ), D.n ≤ n → bounded_quadratic_form_condition_main_reduction_assembly D x P T →
    (∀ a i, A a (fin2_to_int_embedding P i) ∈ int_lattice_subgroup D.n ∧ 𝐐[D, x] (A a (fin2_to_int_embedding P i)) (A a (fin2_to_int_embedding P i)) ≤ T) → ∃ v, bounded_kernel_set D x (T ^ c) A v := by
  choose c h_eq_10 z using fun m => (z m).ex
  obtain ⟨c', hc⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_on c n
  refine ⟨n + n + (3 * c' + 3 * c' + 1), fun D x P T ι A l s h => ?_⟩
  have t := s.2.1
  have C := matrix_entry_bound_conjTranspose s.1
  have b : (⌈T⌉₊ + 2 : ℝ) ^ c D.n ≤ T ^ (3 * c') := (pow_le_pow_left₀ (by positivity) (show _ ≤ T ^ 3 by
    nlinarith [Nat.ceil_lt_add_one (show 0 ≤ T by linarith), pow_le_pow_left₀ zero_le_two t 2]) _).trans
      ((pow_mul T 3 _).ge.trans (computable_pred_nat_le_computable_function_closure_5 t (Nat.mul_le_mul_left _ (hc ⟨_, l, rfl⟩))))
  choose r hr using fun a i j => bilinear_form_on_lattice_is_integer (basis_vector_in_lattice (P := P) i) (h a j).1
  choose K hK using fun i j => bilinear_form_on_lattice_is_integer (basis_vector_in_lattice (P := P) i) (basis_vector_in_lattice (P := P) j)
  have kappa_injective : ∀ c, (∀ q ∈ Set.range (Function.uncurry r), int_to_real_matrix_map q ⬝ᵥ c = 0) ↔ ∀ a, A a (gl_int_to_matrix_R ℝ P *ᵥ c) = 0 := fun c => by
    rw [Set.forall_mem_range, Prod.forall]
    refine forall_congr' fun a => ?_
    simp only [Function.uncurry_apply_pair, fun i => row (F := iterate_f_bound D (fin2_to_int_embedding P i) ∘ₗ A a) (hr a i) c, LinearMap.comp_apply]
    exact ⟨fun k => C.Q_to_B (LinearMap.congr_fun ((fin2_to_int_embedding P).ext (f₁ := (iterate_f_bound D).flip _) (f₂ := 0) k)), fun k i => by rw [k, map_zero]⟩
  have matrix_right_inverse : ∀ c, (∀ q ∈ Set.range (Function.uncurry r), q ⬝ᵥ c = 0) ↔ ∀ a, A a (gl_int_to_matrix_R ℝ P *ᵥ int_to_real_matrix_map c) = 0 := fun c => by
    simp only [← kappa_injective, ← int_dot_prod_cast_to_real, Int.cast_eq_zero]
  have matrix_left_inverse : ∀ a b, a ⬝ᵥ of K *ᵥ b = 0 ↔ iterate_f_bound D (gl_int_to_matrix_R ℝ P *ᵥ int_to_real_matrix_map a) (gl_int_to_matrix_R ℝ P *ᵥ int_to_real_matrix_map b) = 0 := fun a b => by
    rw [← Int.cast_eq_zero (α := ℝ), dotProduct_comm, int_dot_prod_cast_to_real, row (P := P) (r := of K *ᵥ b) (F := (iterate_f_bound D).flip (gl_int_to_matrix_R ℝ P *ᵥ int_to_real_matrix_map b)) fun i =>
      (row (hK i) _).symm.trans (int_dot_prod_cast_to_real _ _).symm, LinearMap.flip_apply]
  have e : ∀ u, gl_int_to_matrix_R ℝ P *ᵥ gl_int_to_matrix_R ℝ P⁻¹ *ᵥ u = u := fun u => by rw [mulVec_mulVec, (gl_int_to_matrix_R_inv P).1, one_mulVec]
  have e' : ∀ u, gl_int_to_matrix_R ℝ P⁻¹ *ᵥ gl_int_to_matrix_R ℝ P *ᵥ u = u := fun u => by rw [mulVec_mulVec, (gl_int_to_matrix_R_inv P).2, one_mulVec]
  obtain ⟨v, v1, v2, v3⟩ := z D.n ⌈T⌉₊ (Set.range (Function.uncurry r)) (Set.forall_mem_range.2 fun p j =>
    s.bound_composed (h p.1 j).2 p.2 (hr p.1 p.2 j))
  have sp : ∀ u, (∀ a, A a u = 0) → u ∈ Submodule.span ℝ (Set.range fun j => gl_int_to_matrix_R ℝ P *ᵥ int_to_real_matrix_map (v j)) := fun u k => by
    obtain ⟨t, q⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (v2 (gl_int_to_matrix_R ℝ P⁻¹ *ᵥ u) ((kappa_injective _).2 (by rwa [e])))
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨t, by simpa only [e, mulVec_sum, mulVec_smul] using congrArg (gl_int_to_matrix_R ℝ P *ᵥ ·) q⟩
  have or : ∀ w, (∀ j, w ⬝ᵥ of K *ᵥ v j = 0) → ∀ u, (∀ a, A a u = 0) → iterate_f_bound D (gl_int_to_matrix_R ℝ P *ᵥ int_to_real_matrix_map w) u = 0 := fun w q u k =>
    (Submodule.span_le (p := LinearMap.ker (iterate_f_bound D _))).2 (Set.range_subset_iff.2 fun j => (matrix_left_inverse _ _).1 (q j)) (sp u k)
  refine ⟨_, fun j => ⟨int_matrix_maps_lattice_into_lattice _ (int_cast_mem_lattice _), (Q_leq_hom_subgroup s.1 (P := P) fun i => product_le_pow_sum t ?_ (s.one_2 i) (C.twisted_form_nonneg _)).trans
    (product_le_pow_sum t (square_power_bound t (Nat.cast_nonneg _) (nat_le_pow_main_reduction_assembly l t)) le_rfl (by positivity)), (matrix_right_inverse _).1 (v1 j).2⟩, sp, fun nd => ?_⟩
  · rw [lattice_basis_repr_eq_inv_mulVec, e', coe_vec_apply_eq, ← sq_abs]
    exact square_power_bound t (abs_nonneg _) (le_trans (by exact_mod_cast (v1 j).1 i) b)
  obtain ⟨N, n0, n1, q⟩ := v3 (of K) (fun i j => s.bound_composed (s.2.2 j) i (hK i j)) (Matrix.ext fun i j => Int.cast_injective (α := ℝ)
    ((hK j i).symm.trans ((C.symm _ _).trans (hK i j)))) fun w a o => int_cast_injective_main_reduction_assembly (by
      rw [← e' (int_to_real_matrix_map w), nd _ ((matrix_right_inverse w).1 a) (or w o _ ((matrix_right_inverse w).1 a)), mulVec_zero]
      exact (map_zero (int_to_real_addMonoidHom _)).symm)
  refine ⟨N, n0, le_trans (by exact_mod_cast n1) (b.trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))), fun a => ?_⟩
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := q (P⁻¹.1 *ᵥ a)
  refine ⟨P.1 *ᵥ b, by simpa only [matrix_mul_cast_commutes] using (matrix_right_inverse b).1 bound_iterated, fun u k => ?_⟩
  have := or _ k_leq_R_bound u k
  rwa [show int_to_real_matrix_map (N • P⁻¹.1 *ᵥ a - b) = (N : ℝ) • int_to_real_matrix_map (P⁻¹.1 *ᵥ a) - int_to_real_matrix_map b from funext fun i => by simp, mulVec_sub, mulVec_smul,
    matrix_mul_cast_commutes, e, ← matrix_mul_cast_commutes] at this
theorem inductive_step_power_bound (z : bounded_integer_orthogonality_property) (n j : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds j)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 10) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ (D : data_bundle_almost_complex_lattice_automorphic) x P (T : ℝ) (ι : Type) (A : ι → vec_2 D.n ℝ →ₗ[ℝ] vec_2 D.n ℝ), D.n ≤ n → bounded_quadratic_form_condition_main_reduction_assembly D x P T →
    (∀ a i, A a (fin2_to_int_embedding P i) ∈ int_lattice_subgroup D.n ∧ 𝐐[D, x] (A a (fin2_to_int_embedding P i)) (A a (fin2_to_int_embedding P i)) ≤ T ^ (j + 1)) → ∃ v, bounded_kernel_set D x (T ^ c) A v :=
  let (.intro (b := _) c h) := inductive_existence_step z n
  ⟨(j + 1) * c, fun D x P T ι A l s k => pow_mul T _ c ▸ h D x P _ ι A l
    (s.mono (le_self_pow₀ (by linarith [s.2.1]) j.succ_ne_zero)) k⟩
theorem polynomial_bound_orthogonality_kernel_implies_hypothesis (w : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) (z : bounded_integer_orthogonality_property) (Z : adjoint_kernel_decomposition_property_matrix_determinant_diophantine_approximation) : hypothesis_eigenvalue_fixed_point := fun n => by
  obtain ⟨c, w⟩ := polynomial_bound_existence_main_reduction_assembly w n
  obtain ⟨ζ, -, Z⟩ := Z n
  obtain ⟨c1, integer_matrix_one⟩ := inductive_step_power_bound z n 4
  obtain ⟨c2, total_scale⟩ := inductive_step_power_bound z n (2 + (ζ + (n + n + c1)) + (2 + (ζ + (n + n + c1))) + n + 1 + 1)
  obtain ⟨abs_le_one_cases, power_p_minus_one_in_closure⟩ := inductive_step_power_bound z n c2
  refine ⟨c * (n + 4 + abs_le_one_cases), fun D X l s d B α x e_base_sequence h k => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  obtain ⟨P, S⟩ := w B x k
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have bound_iterated : (1 : ℝ) ≤ B := Nat.one_le_cast.2 e_base_sequence
  have tb : (B : ℝ) ≤ ((X + B + 2) ^ c) ^ 1 := by
    linarith [pow_one ((X + B + 2 : ℝ) ^ c), le_self_pow₀ (show (1 : ℝ) ≤ X + B + 2 by linarith) c0.ne']
  have fin : ((X + B + 2 : ℝ) ^ c) ^ (n + 4 + abs_le_one_cases) = ((X + B + 2) ^ (c * (n + 4 + abs_le_one_cases)) : ℕ) := by rw [← pow_mul]; norm_cast
  generalize (X + B + 2 : ℝ) ^ c = T at S tb fin
  have t := S.2.1
  have C := matrix_entry_bound_conjTranspose S.1
  choose q q0 q_bracket_bound bounded_of_succ using fun i => (h i).2.1
  have r := fun i => rational_point_implies_lattice_condition (h i).1
  have e : ∀ i, over_morphism_component_properties (α i) *ᵥ x = x := fun i => (h i).2.2
  have fx : ∀ i u, ((q i : ℝ) • ((over_morphism_component_properties (α i)).mulVecLin - LinearMap.id) : vec_2 D.n ℝ →ₗ[ℝ] vec_2 D.n ℝ) u = 0 ↔ over_morphism_component_properties (α i) *ᵥ u = u := fun i u => by
    show (q i : ℝ) • (over_morphism_component_properties (α i) *ᵥ u - u) = 0 ↔ _
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.2 (q0 i).ne'), sub_eq_zero]
  obtain ⟨v, v1, v2, -⟩ := integer_matrix_one D x P T _ (fun i => (q i : ℝ) • ((over_morphism_component_properties (α i)).mulVecLin - LinearMap.id)) l S fun i j => by
    show (q i : ℝ) • (over_morphism_component_properties (α i) *ᵥ fin2_to_int_embedding P j - fin2_to_int_embedding P j) ∈ _ ∧ 𝐐[D, x] ((q i : ℝ) • (over_morphism_component_properties (α i) *ᵥ fin2_to_int_embedding P j - fin2_to_int_embedding P j)) ((q i : ℝ) • _) ≤ _
    have := quadratic_form_invariance_under_group (r i).1 x (fin2_to_int_embedding P j) (fin2_to_int_embedding P j)
    have a := sum_le_pow_succ t (S.one_2 j) (S.one_2 j)
    rw [e] at this
    exact ⟨smul_sub (q i : ℝ) _ (fin2_to_int_embedding P j) ▸ sub_mem (scaled_rational_matrix_maps_lattice_into_lattice (bounded_of_succ i) (basis_vector_in_lattice j)) (int_scalar_maps_lattice_into_lattice ⟨q i, rfl⟩ (basis_vector_in_lattice j)), (quadratic_form_scalar_homogeneity_filtration_weight_decomposition _ _).trans_le
      ((product_le_pow_sum t (square_power_bound t (q i).cast_nonneg ((Nat.cast_le.2 (q_bracket_bound i)).trans tb)) ((C.f_subadditivity_property _ _).trans
        (by linarith [sum_le_pow_succ t a a] : _ ≤ T ^ (1 + 1 + 1))) (C.twisted_form_nonneg _)).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))⟩
  simp only [fx] at v1 v2
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 + (ζ + (n + n + c1)) := ⟨_, rfl⟩
  rw [← hρ] at total_scale
  obtain ⟨μ, a1⟩ := bounded_height_from_chain S.1 (fun j => (v1 j).2.1) (Submodule.smul_mem _ (T ^ ρ) (v2 x e))
  have w_of_EE_identity : ∑ j, (μ j : ℝ) • v j ∈ int_lattice_subgroup D.n := sum_mem fun j _ => int_scalar_maps_lattice_into_lattice ⟨_, rfl⟩ (v1 j).1
  have w_of_WEx_identity : ∀ i, over_morphism_component_properties (α i) *ᵥ ∑ j, (μ j : ℝ) • v j = ∑ j, (μ j : ℝ) • v j := fun i => by
    simp only [mulVec_sum, mulVec_smul, fun j => (v1 j).2.2 i]
  generalize ∑ j, (μ j : ℝ) • v j = u at a1 w_of_EE_identity w_of_WEx_identity
  have p : 0 < T ^ ρ := pow_pos (by linarith) _
  have off_diag_param := (quadratic_form_bound_on_lattice (X_mem_domain_of_L S.1)).trans (nat_le_pow_main_reduction_assembly l t)
  rw [Fintype.card_fin] at a1
  replace a1 := a1.trans (product_le_pow_sum t (square_power_bound t (Nat.cast_nonneg _) (nat_le_pow_main_reduction_assembly l t)) le_rfl (by positivity))
  have a2 : ζ * coercion_difference D x ((T ^ ρ)⁻¹ • u) ≤ (1 / B) ^ 2 := by
    rw [coercion_difference, quadratic_form_equals_bilinear, show (T ^ ρ)⁻¹ • u - x = (T ^ ρ)⁻¹ • (u - T ^ ρ • x) by rw [smul_sub, inv_smul_smul₀ p.ne'], quadratic_form_scalar_homogeneity_filtration_weight_decomposition, one_div,
      inv_pow, inv_pow, mul_left_comm, inv_mul_le_iff₀ (pow_pos p 2), le_mul_inv_iff₀ (by positivity), mul_comm, ← pow_mul]
    exact (product_le_pow_sum t (square_power_bound t B.cast_nonneg tb) (product_le_pow_sum t (nat_le_pow_main_reduction_assembly le_rfl t) a1 (C.twisted_form_nonneg _)) (mul_nonneg ζ.cast_nonneg (C.twisted_form_nonneg _))).trans
      (computable_pred_nat_le_computable_function_closure_5 t (by omega))
  have a3 : (1 / B : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 bound_iterated)
  obtain ⟨x', m, d1, d2, d3⟩ := Z D l x S.1 _ (a2.trans a3)
  simp only [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero p.ne')] at d2 d3
  replace d1 := d1.trans a2
  have e0 : ⁅u, x'⁆ = 0 := (d2 x' m).2 rfl
  have a_le_t_minus_invR_times_J_with_Q : 𝐐[D, x] u u ≤ T ^ (ρ + ρ + n + 1 + 1) := by
    have := C.integral_add_strict (u - T ^ ρ • x) (T ^ ρ • x)
    have a := sum_le_pow_succ t (a1.trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))) (product_le_pow_sum t (square_power_bound t p.le le_rfl) off_diag_param (C.twisted_form_nonneg _))
    rw [sub_add_cancel, quadratic_form_scalar_homogeneity_filtration_weight_decomposition] at this
    linarith [sum_le_pow_succ t a a]
  have commutator_x : ∀ u ∈ int_lattice_subgroup D.n, ∀ j, 𝐐[D, x] u u ≤ T ^ j → ∀ i, N.A.ad u (fin2_to_int_embedding P i) ∈ int_lattice_subgroup D.n ∧
      𝐐[D, x] (N.A.ad u (fin2_to_int_embedding P i)) (N.A.ad u (fin2_to_int_embedding P i)) ≤ T ^ (j + 1) := fun u a j b i =>
    ⟨lattice_closed_under_bracket a (basis_vector_in_lattice i), (C.has_transition _ _).trans (product_le_pow_sum t b (S.one_2 i) (C.twisted_form_nonneg _))⟩
  obtain ⟨γ, g1⟩ := total_scale D x P T Unit (fun _ => N.A.ad u) l S fun _ => commutator_x u w_of_EE_identity _ a_le_t_minus_invR_times_J_with_Q
  obtain ⟨γ', g2⟩ := power_p_minus_one_in_closure D x P T _ (fun j => N.A.ad (γ j)) l S fun j => commutator_x _ (g1.1 j).1 _ (g1.1 j).2.1
  obtain ⟨s0, M, s1, s2⟩ := main_existence_with_rank m g1 g2 e0 d3
  refine ⟨x', ⟨bounded_quadratic_form_condition_main_reduction_assembly.perturbed_point (P := P) ⟨m, t.trans (le_self_pow₀ (by linarith) (by omega)), fun i => (swap_sum_components C x' _).trans
    ((product_le_pow_sum t (i := n + 3) ?_ (S.one_2 i) (C.twisted_form_nonneg _)).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))⟩ fin.le, s0, M,
      Nat.cast_le.1 (s1.trans ((computable_pred_nat_le_computable_function_closure_5 t (by omega)).trans fin.le)), s2⟩, ⟨m, d1⟩, fun i => (d2 _ ((r i).2 _ m)).1 ?_⟩
  · have := C.integral_add_strict (x' - x) x
    rw [sub_add_cancel, ← quadratic_form_equals_bilinear x (x' - x)] at this
    rw [coercion_difference] at d1
    rw [pow_add]
    nlinarith [quadratic_form_bound_on_lattice (X_mem_domain_of_L S.1), nat_le_pow_T l t, pow_le_pow_left₀ zero_le_two t 3, D.n.cast_nonneg (α := ℝ)]
  · have := group_action_preserves_bracket (r i).1 u x'
    rw [e0, w_of_WEx_identity, mulVec_zero] at this
    exact this.symm
theorem combined_hypotheses_for_key_conclusion : combined_hypotheses_for_matrix_determinant_diophantine_approximation_2 := fun _ => polynomial_bound_orthogonality_kernel_implies_hypothesis
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
