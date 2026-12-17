import Proofs.theta_approximation_bounds
import Proofs.gauss_sum_embedding_2
import Proofs.galois_descent_theta_functions
import Proofs.gauss_sum_root_of_unity
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.compatible_complex_real_algebra_structure
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series matrix_quadratic_form_bounds.poly_q theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two complex_exponential_at_rational complex_span_of_rational_lattice)
variable {g r M : ℕ}

theorem theta_transformation_formula {T : triplet_structure (g + r)} (h : T.IsSymm) (a : lie_algebra_basis_structure (g + r)) (N : ℚ) :
    (filtration_matroid T fun i => (a i : ℚ) / N) = gaussian_sum T ((N : ℂ)⁻¹ • cast_vec_int_to_rat a) := by
  rw [show (N : ℂ)⁻¹ • cast_vec_int_to_rat a = fun i => (((a i : ℚ) / N : ℚ) : ℂ) from funext fun i => by simp [int_vec_to_complex_entry, div_eq_inv_mul], filtration_matroid,
    gaussian_sum_expansion h _ (fun n j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + -(((a (.inr j) : ℚ) / N : ℚ) : ℂ))
      (fun n => funext fun i => (congrArg (· + _) (Fin.addCases_left i)).trans (sub_eq_add_neg _ _).symm)
      fun n => funext fun i => (congrArg (· + _) (Fin.addCases_right i)).trans (zero_add _)]
  refine tsum_congr fun n => congrArg ex ((sub_eq_add_neg _ _).trans (congrArg (HAdd.hAdd _) ?_))
  rw [← neg_div, ← neg_dotProduct]
  exact congrArg₂ (fun x y : Fin (g + r) → ℂ => x ⬝ᵥ y / 2) (funext fun j => neg_neg _) rfl
theorem inl_embedding_eq_sum_map_cast (i : fin_g_coproduct g) : g_inverse_lipschitz g r (.inl i) = Sum.map (Fin.castAdd r) (Fin.castAdd r) i := by cases i <;> rfl
theorem eta_applied_to_inclusion_eq_sum_elim (η : lie_algebra_basis_structure g) (x : fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) : p_is_unit η (g_inverse_lipschitz g r x) = Sum.elim η 0 x :=
  congrArg (Sum.elim η 0) ((g_inverse_lipschitz g r).symm_apply_apply x)
theorem proj_left_of_eta_extension (η : lie_algebra_basis_structure g) : restrict_first_coords (p_is_unit (r := r) η) = η := funext fun i => (congrArg (p_is_unit η) (inl_embedding_eq_sum_map_cast i).symm).trans (eta_applied_to_inclusion_eq_sum_elim η _)
theorem proj_right_of_eta_extension_is_zero (η : lie_algebra_basis_structure g) : filter_mul_step (p_is_unit (r := r) η) = 0 := funext fun j => eta_applied_to_inclusion_eq_sum_elim η (.inr (.inr j))
theorem third_proj_of_eta_extension_is_zero (η : lie_algebra_basis_structure g) : restrict_last_coords (p_is_unit (r := r) η) = 0 := funext fun j => eta_applied_to_inclusion_eq_sum_elim η (.inr (.inl j))
theorem cast_zero_is_zero {κ : Type} {a : κ → ℤ} (h : a = 0) : cast_vec_int_to_rat a = 0 := by rw [h, map_zero]
theorem symm_sum_div_restriction {T : triplet_structure (g + r)} (h : T.IsSymm) {a : lie_algebra_basis_structure (g + r)} (e : filter_mul_step a = 0) (N : ℚ) :
    (filtration_matroid T fun i => (a i : ℚ) / N) = coefficient_true_branch (delta_i T) fun i => ((restrict_first_coords a i : ℤ) : ℚ) / N := (theta_transformation_formula h a N).trans (gauss_sum_submatrix_relation T e N)

theorem base_instance : theta_function_existence_statement := by
  intro g r h h0 T hT
  have hc : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a : lie_algebra_basis_structure (g + r), (filtration_matroid T fun i => (a i : ℚ) / (2 * h)) = gaussian_sum T (((2 * h : ℕ) : ℂ)⁻¹ • cast_vec_int_to_rat a) := fun a =>
    (theta_transformation_formula hT.1 a _).trans (by push_cast; rfl)
  have h1 : ∀ m : lie_algebra_basis_structure g, restrict_first_coords (cast_vec_int_to_rat (p_is_unit (r := r) m)) = cast_vec_int_to_rat m := fun m => congrArg cast_vec_int_to_rat (proj_left_of_eta_extension m)
  have h2 : ∀ m : lie_algebra_basis_structure g, filter_mul_step (cast_vec_int_to_rat (p_is_unit (r := r) m)) = 0 := fun m => cast_zero_is_zero (proj_right_of_eta_extension_is_zero m)
  have h3 : ∀ m : lie_algebra_basis_structure g, restrict_last_coords (cast_vec_int_to_rat (p_is_unit (r := r) m)) = 0 := fun m => cast_zero_is_zero (third_proj_of_eta_extension_is_zero m)
  refine ⟨?_, fun a => ?_, fun a n => ?_, fun a j => ?_, fun a b c d y e => ?_, fun a => ?_⟩
  · simp only [symm_sum_div_restriction hT.1 (proj_right_of_eta_extension_is_zero _), proj_left_of_eta_extension]
    exact (matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.transcendence_basis_derivation_transfer_holds g h h0 _ hT.2).1
  all_goals simp only [u, unit_factor_two h0]
  · rw [map_neg, smul_neg, gaussian_sum_neg_invariant]
  · rw [map_add, int_vec_to_complex_smul, smul_add, smul_smul, show ((2 * h : ℕ) : ℂ)⁻¹ * ((2 * h : ℤ) : ℂ) = 1 by push_cast; field_simp,
      one_smul, gaussian_sum_shift_by_lattice T _ (h1 n) (h2 n), sesquilinear_form_smul_right, matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.bilinear_form_agreement_galois_descent_theta_functions, complex_exponential_at_rational]
    congr 2; push_cast; field_simp; ring
  · rw [low, gauss_sum_single_index_shift, complex_exponential_at_rational]
    congr 2; push_cast; field_simp; ring
  · simp only [map_add, smul_add]
    rw [gaussian_sum_multiplication_formula hT.2 h1 h2 h3 (y := ((2 * h : ℕ) : ℂ)⁻¹ • cast_vec_int_to_rat y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [sesquilinear_form_smul_left_torus_fourier_theta_series, matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.bilinear_form_agreement_galois_descent_theta_functions, complex_exponential_at_rational]; congr 1; push_cast; field_simp; ring
  · exact gaussian_sum_nonvanishing hT.2 h1 h2 h3 _

theorem joint_condition_transfer {T : triplet_structure (g + r)} (h : T.IsSymm) {N : ℕ} (h0 : 0 < N) {a b : lie_algebra_basis_structure (g + r)}
    (d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ a i - b i) (e : filter_mul_step a = filter_mul_step b) :
    (filtration_matroid T fun i => (a i : ℚ) / N) = filtration_matroid T fun i => (b i : ℚ) / N := by
  rw [theta_transformation_formula h, theta_transformation_formula h, Rat.cast_natCast, gauss_sum_congruence_invariance T h0 d e]
def construct_vector_from_key (k : coefficient_sum_type g r M) : lie_algebra_basis_structure (g + r) := Sum.elim (Fin.addCases (fun i => vec_to_int k.2 (.inl i)) fun _ => 0)
  (Fin.addCases (fun i => vec_to_int k.2 (.inr i)) fun j => k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -M else 0)
theorem co_gaussian_formula (h : 0 < M) (T : triplet_structure (g + r)) (k : coefficient_sum_type g r M) : theta_series_lie_algebra.co M T k = filtration_matroid T fun i => (construct_vector_from_key k i : ℚ) / M := by
  refine congrArg (filtration_matroid T) (funext fun i => ?_)
  obtain ⟨o, c⟩ := k
  rcases i with i | i <;> induction i using Fin.addCases <;> simp only [construct_vector_from_key, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left,
    Fin.addCases_right, vec_to_int, Int.cast_natCast, Int.cast_zero, zero_div]
  cases o
  · simp
  · simp only [Option.elim]
    split_ifs <;> simp [h.ne']
theorem third_proj_constructed_vector_zero (k : coefficient_sum_type g r M) : restrict_last_coords (construct_vector_from_key k) = 0 := funext fun j => by simp [construct_vector_from_key]
theorem third_proj_none_c_zero (c : separating_model_data g M) : filter_mul_step (construct_vector_from_key (r := r) (none, c)) = 0 := funext fun j => by simp [construct_vector_from_key]
theorem eq_normalized_sum_divided_by_co (L : ℕ) (c₀ : separating_model_data g M) (T : triplet_structure (g + r)) (a : lie_algebra_basis_structure (g + r)) :
    units_map_matrix L c₀ T a = (filtration_matroid T fun i => (a i : ℚ) / (4 * L : ℕ)) / theta_series_lie_algebra.co M T (none, c₀) := by rw [units_map_matrix, Nat.cast_mul, Nat.cast_ofNat]

theorem existence_of_power_relation (M0 : 0 < M) (c₀ : separating_model_data g M) {u : ℕ → matrix_over (g + r) ℤ} (hu : approx_mod_integer (2 * M) (submatrix_top_left_sum_type (u (2 * M ^ 2))) 1) :
    ∃ k : ℕ, ∀ σ T T', compatible_isomorphism_structure σ T T' u → theta_series_lie_algebra.co M T (none, c₀) ≠ 0 → (approx_mod_integer (2 * M ^ 2) (u (2 * M ^ 2)) 1 → height_bounds_and_theta_series_approximation.epsilon_M M ^ k = 1) ∧
      ∀ L N : ℕ, 0 < N → 32 * L ^ 2 ∣ N → ∀ a, σ (units_map_matrix L c₀ T a) = height_bounds_and_theta_series_approximation.epsilon_M M ^ k * units_map_matrix L c₀ T' (u N *ᵥ a) := by
  obtain ⟨n, hn⟩ := matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.matrix_action_mod_n hu (restrict_first_coords (construct_vector_from_key (r := r) (none, c₀)))
  obtain ⟨k, hk⟩ := symplectic_congruence_valuation.exp_root_of_unity M0 (-closure_transfer_across_spans n (restrict_first_coords (construct_vector_from_key (r := r) (none, c₀))))
  refine ⟨k, fun σ T T' m n0 => ?_⟩
  obtain ⟨κ, kappa_witness, hκ⟩ := m.val
  have e1 := hκ M _ (by positivity) dvd_rfl (construct_vector_from_key (none, c₀))
  rw [← co_gaussian_formula M0] at e1
  have e2 : theta_series_lie_algebra.co M T' (none, c₀) = height_bounds_and_theta_series_approximation.epsilon_M M ^ k * filtration_matroid T' fun i => ((u (2 * M ^ 2) *ᵥ construct_vector_from_key (none, c₀)) i : ℚ) / M := by
    rw [co_gaussian_formula M0, symm_sum_div_restriction m.tgt.1 (third_proj_none_c_zero _), symm_sum_div_restriction m.tgt.1 ((quadratic_form_preserved_by_diagonal_action (m.row _) _).trans (third_proj_none_c_zero _)),
      (matrix_vector_product_submatrix_compatibility (third_proj_constructed_vector_zero _) (third_proj_none_c_zero _)).trans hn, matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.theta_shift_identity_galois_descent_theta_functions _ _ _ M0, height_bounds_and_theta_series_approximation.epsilon_M, hk, ← mul_assoc, ← exp_addition_formula, Int.cast_neg, neg_div, neg_add_cancel, complex_exponential_at_zero_equals_one, one_mul]
  have z0 : height_bounds_and_theta_series_approximation.epsilon_M M ^ k ≠ 0 := pow_ne_zero _ (complex_exp_ne_zero_torus_fourier_theta_series _)
  have n1 := right_ne_zero_of_mul (e1.symm.trans_ne ((map_ne_zero σ).2 n0))
  refine ⟨fun h => ?_, fun L N triangular_action_conditions d a => ?_⟩
  · rw [co_gaussian_formula M0, joint_condition_transfer m.tgt.1 M0 (symplectic_congruence_valuation.identity_congruence_implies_divisibility h _) (quadratic_form_preserved_by_diagonal_action (m.row _) _).symm] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [eq_normalized_sum_divided_by_co, eq_normalized_sum_divided_by_co, map_div₀, hκ (4 * L) N triangular_action_conditions (by convert d using 1; ring), e1, e2]
    field_simp

theorem special_element_action_from_measurable_bounded (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (eta2_over_eta3_cubed : relation_algebraic_properties_prop) : special_element_action_statement := by
  rintro g r M ⟨⟨q, hq⟩, lw, -⟩ c₀ γ hγ main_result_step_three
  obtain ⟨c, 𝒯, G, -⟩ := lw g (.inl rfl)
  have B := graded_alg_hom_iterated g r M c 𝒯 G
  have P := ((B.mem γ).1 hγ).1
  have c2 := symplectic_congruence_valuation.congruence_mod_four_implies_congruence_mod_K ⟨32 * q, by omega⟩ main_result_step_three ((B.gamma_component_divisibility γ hγ).1.imp_right And.right)
  have abs_le_one_cases : approx_mod_integer 32 (submatrix_top_left_sum_type γ.1) 1 := rel_dvd_of_dvd ⟨4 * q, by omega⟩ c2
  have witt_trunc_lift := SymplecticGroup.mem_iff'.1 γ.2
  have row := fun j => fixed_vector_on_inl_implies_inr_action γ (P j)
  obtain ⟨k, hk⟩ := existence_of_power_relation G.compatible_structure_canonical_family.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨⟨hγ, abs_le_one_cases⟩, fun L => ⟨abs_le_one_cases, by rw [witt_trunc_lift]; exact mod_equiv_refl _ _, fun j => ⟨row j, fun i =>
    Dvd.dvd.trans ⟨4 * q, by omega⟩ ((B.gamma_component_divisibility γ hγ).2 i j)⟩⟩, k, fun T hT n0 L h_zero_smul => ?_⟩
  have m := (eta2_over_eta3_cubed g r).2 γ P main_result_step_three T hT
  obtain ⟨z, h⟩ := hk _ _ _ m n0
  have h1 : ∀ a, units_map_matrix L c₀ T a = _ := h L _ (by positivity) dvd_rfl
  refine ⟨h1, fun c => funext fun a => ?_⟩
  rw [h1, z (rel_dvd_of_dvd ⟨16 * L ^ 2, by ring⟩ c), one_mul, eq_normalized_sum_divided_by_co, eq_normalized_sum_divided_by_co,
    joint_condition_transfer m.tgt.1 (N := 4 * L) (by omega) (symplectic_congruence_valuation.identity_congruence_implies_divisibility (rel_dvd_of_dvd ⟨M ^ 2, by ring⟩ c) a) (quadratic_form_preserved_by_diagonal_action row a).symm]

theorem galois_equivariance_from_approximation_extension (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (gl_int_to_matrix_R : approximation_extension_property_theta_series_lie_algebra) (eta2_over_eta3_cubed : relation_algebraic_properties_prop) : galois_equivariance_statement_height_bounds_and_theta_series_approximation := by
  rintro g r M ⟨⟨q, hq⟩, lw, -⟩ σ c₀ T hT T' hT' h0 hz hr
  obtain ⟨c, 𝒯, G, -⟩ := lw g (.inl rfl)
  have B := graded_alg_hom_iterated g r M c 𝒯 G
  have M0 := G.compatible_structure_canonical_family.1
  have p2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨τ₁, u₀, mk, k, matrix_right_inverse, matrix_left_inverse⟩ := G.p_adic_main_theorem σ _ hT.2
  have pair_four_eq_neg_2 := ex_equality_implies_divisibility p2 (k := k) (by
    push_cast; exact matrix_left_inverse.symm.trans (show σ (matrix_quadratic_form_bounds.epsilon_M M) = matrix_quadratic_form_bounds.epsilon_M M by rw [matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.epsilon_M_exp_identity, map_pow]; exact congrArg (· ^ 4) hz))
  obtain ⟨T₁, u, m, -, u1, double_submodule_via_product⟩ := gl_int_to_matrix_R g r σ T τ₁ u₀ hT mk _ p2
  obtain ⟨s, -, hs⟩ := m.mul _ p2
  have cl := vec_single_of_vanishing (((u1 _).trans matrix_right_inverse).symm.subst (motive := (approx_mod_integer (2 * M ^ 2) · 1)) (block_diag_congruence_theta_galois_valuation_bounds pair_four_eq_neg_2)) (m.row _) double_submodule_via_product hs
  obtain ⟨κ, kappa_witness, hκ⟩ := m.val
  have n1 : ∀ c, σ (theta_series_lie_algebra.co M T c) = κ * theta_series_lie_algebra.co M T₁ c := fun c => by
    rw [co_gaussian_formula M0, co_gaussian_formula M0, hκ M _ p2 dvd_rfl, joint_condition_transfer m.tgt.1 M0 (cl.fin_enum_to_poly_ring (third_proj_constructed_vector_zero c)) (quadratic_form_preserved_by_diagonal_action (m.row _) _)]
  have integer_matrix_one : theta_series_lie_algebra.co M T₁ (none, c₀) ≠ 0 := right_ne_zero_of_mul ((n1 _).symm.trans_ne ((map_ne_zero σ).2 h0))
  have total_scale : theta_series_lie_algebra.co M T' (none, c₀) ≠ 0 := fun z => by simpa [F.proportional_entries_from, h0, z] using hr (none, c₀)
  obtain ⟨γ, hγ, rfl⟩ := B.sep T₁ m.tgt T' hT' ⟨_, div_ne_zero total_scale integer_matrix_one, funext fun c => by
    have := hr c
    rw [F.proportional_entries_from, F.proportional_entries_from, map_div₀, n1, n1, mul_div_mul_left _ _ kappa_witness] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ total_scale]⟩
  obtain ⟨ε, e0, e1, e2, eventually_property_c_at_top⟩ : ∃ ε : multiplicative_submultiplicative (g + r), fixes_low_vectors ε ∧ approx_mod_integer (2 * M) (submatrix_top_left_sum_type ε.1) 1 ∧ multiplicative_action_instance γ.1 T₁ = multiplicative_action_instance ε.1 T₁ ∧
      ∀ i j, (M : ℤ) ∣ ε.1 (g_inverse_lipschitz g r (.inl i)) (.inr (Fin.natAdd g j)) := by
    obtain a | ⟨rfl, a⟩ := (B.gamma_component_divisibility γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl, (B.gamma_component_divisibility γ hγ).2⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, neg_congruence_flip a, (action_neg_invariant _ _).symm, fun _ j => j.elim0⟩
  rw [e2]
  have double_poly_map : compatible_isomorphism_structure σ T (multiplicative_action_instance ε.1 T₁) fun N => ε.1 * u N :=
    ((eta2_over_eta3_cubed g r).1 _ _ _ _ m).2.1 _ _ _ ((eta2_over_eta3_cubed g r).2 ε e0 (rel_dvd_of_dvd ⟨32 * q, by omega⟩ e1) T₁ m.tgt)
  have c2 : approx_mod_integer (2 * M) (submatrix_top_left_sum_type (ε.1 * u (2 * M ^ 2))) 1 := mod_equiv_trans (rel_dvd_of_dvd (N' := 2 * M ^ 2) ⟨M, by ring⟩
    fun i j => cl.mul ε.1 (fin_sum_inclusion g r i) fun x => (fin_sum_inclusion_avoids_new_indices j x).1) e1
  obtain ⟨k, hk⟩ := existence_of_power_relation M0 c₀ (u := fun N => ε.1 * u N) c2
  refine ⟨_, double_poly_map, k, fun L N triangular_action_conditions hN => ⟨fun z => ?_, (hk _ _ _ double_poly_map h0).2 L N triangular_action_conditions hN⟩⟩
  have h_zero_smul := Nat.pos_of_dvd_of_pos hN triangular_action_conditions
  have x : approx_mod_integer 32 (ε.1 * u N) (ε.1 * u (2 * M ^ 2)) := mod_equiv_trans (mod_equiv_symm (double_poly_map.galois_equivariant_pair_implies_approx_sequence _ _ triangular_action_conditions ((dvd_mul_right _ _).trans hN)))
    (double_poly_map.galois_equivariant_pair_implies_approx_sequence _ _ p2 ⟨4 * q * M, by rw [hq]; ring⟩)
  obtain ⟨t, s1, s2⟩ := double_poly_map.mul _ h_zero_smul
  have y := mod_equiv_symm (double_poly_map.galois_equivariant_pair_implies_approx_sequence _ _ triangular_action_conditions hN)
  have e : complex_exponential_at_rational (2 * L) 1 = ex (1 / (32 * L ^ 2 : ℕ)) := congrArg ex (by push_cast; ring)
  rw [e] at z
  have y' : approx_mod_integer (32 * L ^ 2) (ε.1 * u N)ᵀ (ε.1 * u (32 * L ^ 2))ᵀ := fun i j => y j i
  refine ⟨mod_equiv_trans (fun i j => x (fin_sum_inclusion g r i) (fin_sum_inclusion g r j)) (rel_dvd_of_dvd ⟨4 * q, by omega⟩ c2),
    mod_equiv_trans (matrix_congruence_mul_transitivity (matrix_congruence_mul_transitivity y' (mod_equiv_refl _ _)) y) (mod_equiv_trans s2 (scalar_mul_congruence (ex_equality_implies_divisibility h_zero_smul (s1.symm.trans z)) _)),
    fun j => ⟨double_poly_map.row N j, fun i => ?_⟩⟩
  obtain ⟨a, ha⟩ := x (g_inverse_lipschitz g r (.inl i)) (.inr (Fin.natAdd g j))
  obtain ⟨b, hb⟩ := cl.mul ε.1 (g_inverse_lipschitz g r (.inl i)) (x := .inr (Fin.natAdd g j)) fun _ => Sum.inr_ne_inl
  obtain ⟨d, hd⟩ := eventually_property_c_at_top i j
  rw [Matrix.sub_apply] at ha
  have hq' : (M : ℤ) = 64 * q := by omega
  push_cast at ha hb
  exact ⟨2 * a + 8 * q * M * b + 4 * q * d, by linear_combination ha + hb + hd + (2 * M * b + d) * hq'⟩

end theta_series_lie_algebra.compatible_complex_real_algebra_structure
