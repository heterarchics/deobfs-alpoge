import Proofs.lie_subalgebra_constructions
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core compatible_family_truncated_gauge_approximation kronecker_conjugation_matrix commutator_kronecker int_to_real_matrix span_of_integer_set diophantine_approx_class conjugated_representation map_submodule_by_linear fraction_ring_embedding sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem period_domain_seminorm_axiom_bundle.diag_weight_shift (F : period_domain_seminorm_axiom_bundle) (stabilizer_axioms : stabilizer_classification_axioms) (ms : special_set_def) (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ e : ℕ, ∀ (𝔮 : Lie (g + r)) a N,
    bounded_element_condition c a → theta_series_lie_algebra.good_sequence_properties 𝔮 a → spectral_gap_data 𝔮 N → ∃ (q : ℕ) (v₀ : theta_series_lie_algebra.is_product_function g r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)), 0 < q ∧
      q ≤ (N + 2) ^ e ∧ shift_le_out ((N + 2) ^ e : ℕ) v₀ ∧ bounded_rational_submodule 𝔥.toSubmodule ((N + 2) ^ e) ∧ bounded_rational_submodule B ((N + 2) ^ e) ∧
      (∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B) ∧ (∀ A ∈ 𝔥, ∃ A' ∈ 𝔮, submatrix_top_left_sum_type A' = A) ∧ (∀ b ∈ B, ∃ S, submodule_of_sub 0 0 b S ∈ 𝔮) ∧
      ∀ T, theta_series_lie_algebra.good_sequence_properties 𝔮 T → matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (delta_i T) ∧ abs_ev T - matrix_map_K_to_C ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B := by
  obtain ⟨e, ms⟩ := ms g r c hc
  refine ⟨e, fun 𝔮 a N red ad sz => ?_⟩
  obtain ⟨q, v₀, s₀, 𝔩, q_bracket_bound, pm_identity, s1, v1, -, matrix_conjugate, w_of_EE_identity, w_of_WEx_identity, h_nonvanishing_12, p1', -⟩ := ms 𝔮 a N red (F.top_divides_y0 ad) sz
  obtain ⟨p, d, mem_A_zero_iff, spec_condition_a⟩ := F.g_at_base ((q : ℚ)⁻¹ • v₀.map Int.cast) ((s1.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have tr := fun T (h : theta_series_lie_algebra.good_sequence_properties 𝔮 T) => (((F.galois_analytic_div g r _ (F.galois_analytic_div g r _ p).1).2.2.2 _ _ (relation_symmetry_inverse d matrix_conjugate)).2.2 T h.1).2.1 h
  obtain ⟨three_way_shifted_sum, le, eq, -⟩ := (stabilizer_axioms g r a ad.1).2.2.1 𝔩 (tr a ad).2.1 w_of_EE_identity
  have mem : ∀ A ∈ zeta_eval_pair 𝔩, ∀ v ∈ poly_q_is 𝔩, _ ∈ 𝔮 := fun A hA v boolean_component_weight => mem_A_zero_iff A v 0 (three_way_shifted_sum.1 A hA) ▸
    (matrix_conjugate _).1 (le ((((F.m1 g r).2.2.2 false _ _ _ three_way_shifted_sum).1 _).2 ⟨0, fun _ => rfl, A, hA, v, boolean_component_weight, 0, zero_mem _, rfl⟩))
  refine ⟨q, v₀, _, _, q_bracket_bound, pm_identity, matrix_bounded_iff_entrywise.2 (by exact_mod_cast v1), h_nonvanishing_12, p1', three_way_shifted_sum.2.2.1,
    fun A hA => ⟨_, mem A hA 0 (zero_mem _), F.of_eq_b _ _ _ _⟩, fun b hb => ?_, fun T h => ?_⟩
  · have := mem 0 (zero_mem _) b hb
    rw [Matrix.zero_mul, sub_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨t1, -, sum_bounded_by_next_growth, opaque_implication_3⟩ := spec_condition_a T h.1
    have := ((stabilizer_axioms g r _ t1).2.1 _ _ _ three_way_shifted_sum).1.1 ((congrArg (theta_series_lie_algebra.good_sequence_properties · _) (eq (w_of_WEx_identity ad))).mp (tr T h))
    rw [sum_bounded_by_next_growth, opaque_implication_3] at this
    exact ⟨this.1, this.2.1⟩

theorem separating_extension {T : triplet_structure (g + r)} {𝔥 𝔨 : Lie g} {B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)} {ε : matrix_over g ℚ} {e : matrix_over g ℤ}
    {v₀ : theta_series_lie_algebra.is_product_function g r ℤ} {q q₁ K : ℕ} (q0 : 0 < q) (q_bracket_bound : 0 < q₁) (K0 : 0 < K) (be : shift_le_out K e) (bv : shift_le_out K v₀)
    (he : omega_is_good e = (q₁ : ℚ) • ε) (s1 : bounded_rational_submodule 𝔥.toSubmodule K) (s2 : bounded_rational_submodule B K) (e1 : ε * ε = ε)
    (e2 : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε) (g_inverse_lipschitz : ∀ A ∈ 𝔥, A * ε = ε * A) (hb : ∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B)
    (hk : 𝔨.toSubmodule = 𝔥.toSubmodule.map (left_mul_end ε)) (sk : anti_commuting_with_J 𝔨) (main_result_diagonalization_polynomial_relations : ∀ b ∈ B, submodule_of_sub 0 0 (ε * b) 0 ∈ combined_lie_algebra (symmetric_submodule r) T)
    (over_matrix_identity : matrix_map_K_to_C ℝ ε * cast_to_complex (delta_i T) ∈ real_span_lie 𝔨) (boolean_component_weight : abs_ev T - matrix_map_K_to_C ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B)
    (w_of_EE_identity : matrix_quadratic_form_bounds.shifted_set 𝔨 (delta_i T) ⊆ matrix_quadratic_form_bounds.shifted_set (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) (delta_i T)) (w_of_WEx_identity : ∃ τ' ∈ matrix_quadratic_form_bounds.shifted_set 𝔨 (delta_i T), τ' ≠ delta_i T) :
    involutive_structure (q₁ * q * ((Fintype.card (fin_g_coproduct g) + 1) * (K * K))) T := by
  have matrix_right_inverse : Fintype.card (fin_g_coproduct g) * (K * K) ≤ (Fintype.card (fin_g_coproduct g) + 1) * (K * K) := by gcongr; omega
  have matrix_left_inverse : K ≤ (Fintype.card (fin_g_coproduct g) + 1) * (K * K) := by nlinarith [Nat.le_mul_self K]
  generalize (Fintype.card (fin_g_coproduct g) + 1) * (K * K) = Q at *
  have Q_nonneg_diagonal : 0 < Q := by omega
  have unit_shift_lemma : Q ≤ q₁ * q * Q := Nat.le_mul_of_pos_left _ (by positivity)
  have pair_four_eq_neg_2 : q * Q ≤ q₁ * q * Q := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ q_bracket_bound
  have bs : ∀ {m n : Type} (c L : ℕ) (x : Matrix m n ℤ), shift_le_out L x → c ≤ q₁ * q * Q → L ≤ q₁ * q * Q →
      shift_le_out (((q₁ * q * Q : ℕ) : ℝ) ^ 2) ((c : ℤ) • x) := fun c L x h a b i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Int.norm_natCast, pow_two]
    exact mul_le_mul (by exact_mod_cast a) ((h i j).trans (by exact_mod_cast b)) (norm_nonneg _) (by positivity)
  have mp : ∀ {m n : Type} (c : ℕ) (x : Matrix m n ℤ), ((c : ℤ) • x).map (Int.cast : ℤ → ℚ) = (c : ℚ) • x.map Int.cast :=
    fun c x => by ext; simp
  have hE : omega_is_good (((q * Q : ℕ) : ℤ) • e) = ((q₁ * q * Q : ℕ) : ℚ) • ε := by
    rw [omega_is_good, mp, show e.map _ = _ from he, smul_smul]; congr 1; push_cast; ring
  have hV : (((Q : ℕ) : ℤ) • (e * v₀)).map (Int.cast : ℤ → ℚ) =
      ((q₁ * q * Q : ℕ) : ℚ) • (ε * ((q : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) : theta_series_lie_algebra.is_product_function g r ℚ) : theta_series_lie_algebra.is_product_function g r ℚ) := by
    rw [mp, show (e * v₀).map (Int.cast : ℤ → ℚ) = omega_is_good e * v₀.map (Int.cast : ℤ → ℚ) from Matrix.map_mul (f := Int.castRingHom ℚ),
      he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1; push_cast; field_simp
  have bound_iterated := bs (q * Q) K e be pair_four_eq_neg_2 (matrix_left_inverse.trans unit_shift_lemma)
  have k_leq_R_bound := bs Q Q (e * v₀) (bound_mono_real (mul_closed_in be bv) (by exact_mod_cast matrix_right_inverse)) unit_shift_lemma unit_shift_lemma
  have t1 := matrix_submodule_rank_preservation q_bracket_bound he be s1 (matrix_right_inverse.trans unit_shift_lemma)
  have t2 := matrix_submodule_rank_preservation q_bracket_bound he be s2 (matrix_right_inverse.trans unit_shift_lemma)
  have triangular_action_conditions : 0 < q₁ * q * Q := by positivity
  generalize ((q * Q : ℕ) : ℤ) • e = E at *
  generalize ((Q : ℕ) : ℤ) • (e * v₀) = V at *
  generalize q₁ * q * Q = N at *
  have inj : Function.Injective (omega_is_good (g := g)) := Matrix.map_injective Int.cast_injective
  have left_kernel_of_one_minus_eps : omega_is_good (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [omega_is_good, J, one_apply]
  have hR : toR (omega_is_good E) = (N : ℝ) • matrix_map_K_to_C ℝ ε := by rw [hE]; exact (map_smul_matrix _ _).trans (by rw [Rat.cast_natCast])
  refine ⟨E, 𝔨, B.map (left_mul_end ε), V, triangular_action_conditions, inj ?_, inj ?_, bound_iterated, k_leq_R_bound, sk, hk ▸ t1, t2, fun A hA => ?_, ?_, ?_, ?_, w_of_EE_identity, w_of_WEx_identity⟩
  · rw [number_theoretic_transfer.G.int_to_rat_mul, ← Nat.cast_smul_eq_nsmul ℤ, show omega_is_good ((N : ℤ) • E) = (N : ℚ) • omega_is_good E from mp N E, hE,
      smul_mul_assoc, mul_smul_comm, e1]
  · rw [number_theoretic_transfer.G.int_to_rat_mul, number_theoretic_transfer.G.int_to_rat_mul, show omega_is_good Eᵀ = (omega_is_good E)ᵀ from rfl, hE, left_kernel_of_one_minus_eps, transpose_smul, smul_mul_assoc,
      mul_smul_comm, e2]
  · obtain ⟨A, hA', rfl⟩ := hk.le hA
    refine ⟨?_, ?_⟩
    · change _ * (ε * A) = N • (ε * A)
      rw [hE, smul_mul_assoc, ← mul_assoc, e1, Nat.cast_smul_eq_nsmul]
    · rintro _ ⟨b, h, rfl⟩
      refine ⟨_, hb A hA' b h, ?_⟩
      change ε * (A * b) = ε * A * (ε * b)
      rw [← Matrix.mul_assoc (ε * A), mul_assoc ε, g_inverse_lipschitz A hA', ← mul_assoc, e1, Matrix.mul_assoc]
  · rintro _ ⟨b, h, rfl⟩
    refine ⟨?_, main_result_diagonalization_polynomial_relations b h⟩
    change omega_is_good E * (ε * b) = N • (ε * b)
    rw [hE, Matrix.smul_mul, ← Matrix.mul_assoc, e1, Nat.cast_smul_eq_nsmul]
  · rw [hR, smul_mul_assoc]; exact Submodule.smul_mem _ _ over_matrix_identity
  · rw [hR, show V.map (Int.cast : ℤ → ℝ) = matrix_map_K_to_C ℝ (V.map Int.cast) by ext; simp, hV, map_smul_matrix, matrix_cast_mul, Rat.cast_natCast,
      Matrix.smul_mul, ← smul_sub, ← Matrix.mul_sub]
    refine Submodule.smul_mem _ _ (linear_map_preserves_extension (left_mul_end (matrix_map_K_to_C ℝ ε)) _ (fun b h => ?_) _ boolean_component_weight)
    change matrix_map_K_to_C ℝ ε * matrix_map_K_to_C ℝ b ∈ _
    rw [← matrix_cast_mul]; exact map_mem_extension ⟨b, h, rfl⟩
theorem divisibility_monotone_lie_subalgebra_constructions_and_rational_maps {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : bounded_rational_submodule U N) (hN : N ≤ N') : bounded_rational_submodule U N' :=
  h.trans (Submodule.span_mono fun _ ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (by exact_mod_cast hN), z⟩)
theorem pow_le_pow_bound (N a b : ℕ) : ((N + 2) ^ a + 2) ^ b ≤ (N + 2) ^ ((a + 2) * b) := by
  rw [pow_mul, pow_add]
  have : 1 ≤ (N + 2) ^ a := Nat.one_le_pow _ _ (by omega)
  have h : 2 ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem group_representation_bounded_existence (F : period_domain_seminorm_axiom_bundle) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (stabilizer_axioms : stabilizer_classification_axioms) (ms : special_set_def) (auxiliary_integral_basis_result : integral_basis_statement) (bounded_integer_linear_systems_result : bounded_integer_linear_systems) (g r : ℕ) {c₀ : ℝ}
    (hc : 0 < c₀) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* multiplicative_submultiplicative (g + r)) π 𝒯 (R : G) (N : ℕ), triangular_structure ρ π 𝒯 →
    (coord_is_special ℚ (ρ true R) - 1) * (coord_is_special ℚ (ρ true R) - 1) = 0 → anti_commutes_with_J (coord_is_special ℚ (ρ true R) - 1) → submatrix_top_left_sum_type (coord_is_special ℚ (ρ true R) - 1) ≠ 0 →
    ∀ a ∈ 𝒯, (∀ j, bounded_element_condition c₀ (a j)) → spectral_gap_data (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) N → (∀ T ∈ 𝒯, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ (base_three_property_automorphism_valuation_transfer a)) (base_three_property_automorphism_valuation_transfer T)) → ∀ s ∈ 𝒯,
    (∀ γ, coord_is_special ℚ (ρ true (γ * R * γ⁻¹)) - 1 ∈ lie_subalgebra_construction (symmetric_submodule r) (s true)) → ∃ N' ≤ (N + 2) ^ c, involutive_structure N' (s true) := by
  obtain ⟨c₁, existence_of_commuting_projection⟩ := F.existence_of_commuting_projection auxiliary_integral_basis_result g r hc
  obtain ⟨c₂, diag_weight_shift⟩ := F.diag_weight_shift stabilizer_axioms ms g r hc
  obtain ⟨c₃, integer_scaling⟩ := existence_of_integer_scaling_for_idempotent F.l1 bounded_integer_linear_systems_result g
  obtain ⟨c₄, p_is_nonunit⟩ := exists_power_bound (Fintype.card (fin_g_coproduct g) + 1) (((c₁ + 2) * c₂ + 2) * (c₃ + 1) * 4)
  refine ⟨c₄, fun G _ ρ π 𝒯 R N D r1 r2 minimum_exponential_sum_implies_zero_derivative a ha red sz ad s hs nu => ?_⟩
  have m := D.mem
  obtain ⟨𝔮, integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave⟩ := existence_of_commuting_projection a N red sz
  have val_in_ring_of_int : ∀ T ∈ 𝒯, theta_series_lie_algebra.good_sequence_properties 𝔮 (T true) := fun T h =>
    ⟨m T h _, fun A hA => (membership_in_ideal_characterization.1 (power_p_minus_one_in_closure hA)).2, span_le_iff total_scale (four_vector_interleave T (m T h) (ad T h))⟩
  obtain ⟨q, v₀, 𝔥, B, q0, q_bracket_bound, bv, s1, s2, hb, h1, h2, h3⟩ := diag_weight_shift 𝔮 _ _ (red true) (val_in_ring_of_int a ha) integer_matrix_one
  have analytic : ∀ γ δ, conjugate_by_gamma_group_action_analytic_solution ℚ (ρ true γ) (coord_is_special ℚ (ρ true δ) - 1) = coord_is_special ℚ (ρ true (γ * δ * γ⁻¹)) - 1 := fun γ δ => by
    rw [group_rep_minus_one_conjugation, map_mul, map_mul, map_inv]
  have sum_of_coefficients : ∀ δ, submatrix_top_left_sum_type (coord_is_special ℚ (ρ true δ) - 1) = coord_is_special ℚ (π true δ) - 1 := fun δ => by
    rw [sub_lie_subalgebra_constructions_and_rational_maps, truncation_preserves_one, coord_is_special, coord_is_special, (D.h_fixes_low_vectors true δ).2]; rfl
  have conditional_select : ∀ γ, good_data 0 (coord_is_special ℚ (ρ true (γ * R * γ⁻¹)) - 1) := fun γ => analytic γ R ▸ good_data.local_data_structure_p_adic_valuation_galois_2
    ⟨r2, by rw [sub_mul, unit_mul_R (D.h_fixes_low_vectors true R).1]; simp⟩ (D.h_fixes_low_vectors true γ).1
  have c0_prime_bound : ∀ γ, (coord_is_special ℚ (π true (γ * R * γ⁻¹)) - 1) * (coord_is_special ℚ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← sum_of_coefficients, ← map_mul_of_scalar (conditional_select γ) (conditional_select γ), ← analytic, ← group_action_mul_linear, r1, conjugation_map_zero]; rfl
  have gamma_nilpotent_sq : ∀ γ, (coord_is_special ℝ (π true (γ * R * γ⁻¹)) - 1) * (coord_is_special ℝ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← rational_to_field_rep_compatibility, ← matrix_cast_mul, c0_prime_bound, map_zero_matrix]
  have xs : ∀ γ, anti_commutes_with_J (coord_is_special ℚ (π true (γ * R * γ⁻¹)) - 1) := fun γ => by
    obtain ⟨_, _, h, -⟩ := F.decomposition_of_scalar_element (conditional_select γ)
    rwa [sum_of_coefficients] at h
  obtain ⟨𝒰, u1, double_submodule_via_product⟩ := lie_subalgebra_existence_nilpotent D.pure R c0_prime_bound xs
  have ideal_map_preservation : ∀ T ∈ 𝒯, cast_to_complex (delta_i (T true)) ∈ real_span_lie (matrix_quadratic_form_bounds.minimal_sub_object (delta_i (a true))) := fun T h =>
    real_part_in_generated_subalgebra (span_le_iff (le_sup_left.trans (F.operator_inequality_bound choice_cp_log_q_bound (m a ha _) bottom_is_subalgebra)) (four_vector_interleave T (m T h) (ad T h))) (F.projection_of_cartan_image (m T h _))
  have ja : ∀ δ, conjugate_by_gamma_group_action_analytic_solution ℝ (π true δ) (cast_to_complex (delta_i (a true))) ∈ real_span_lie (matrix_quadratic_form_bounds.minimal_sub_object (delta_i (a true))) := fun δ => by
    have := ideal_map_preservation _ (D.lift_matrix_invariance δ a ha)
    rwa [F.tau_projection_commutes_with_action (m a ha _) (D.h_fixes_low_vectors true δ).1 (D.h_fixes_low_vectors true δ).2, (equivariance_of_embedding F.choice_q_H_pi_bound _ (τ := delta_i _) (m a ha _).2).2] at this
  have le_add_dup : matrix_quadratic_form_bounds.compatible_tau_lie 𝒰 (delta_i (a true)) := double_submodule_via_product _ ⟨a, ha, rfl⟩
  have subgroup_finiteness_property_base : matrix_quadratic_form_bounds.compatible_tau_lie 𝒰 (delta_i (s true)) := double_submodule_via_product _ ⟨s, hs, rfl⟩
  obtain ⟨ε, 𝔨, E, matrix_right_inverse, matrix_left_inverse, g_inverse_lipschitz, eventually_property_c_at_top, hk, sk, over_matrix_identity, w_of_EE_identity⟩ := lie_algebra_extension_with_centralizing_element F.l1 choice_cp_log_q_bound le_H_plus_one_times_pi galois_gl_finite_fiber_3 u1 (by rintro _ ⟨γ, rfl⟩; exact c0_prime_bound γ) le_add_dup subgroup_finiteness_property_base
    (by rintro _ ⟨γ, rfl⟩
        refine p_adic_norm_formula choice_cp_log_q_bound le_add_dup.1 (product_in_ideal_level_two ?_)
        rw [rational_to_field_rep_compatibility, (unit_factor_two (gamma_nilpotent_sq γ) _).1, ← map_inv]; exact sub_mem (ja _) (ja _))
    (by rintro _ ⟨γ, rfl⟩; have := F.image_under_map_in_normalizer choice_cp_log_q_bound (m s hs _) sub_object_satisfies_condition (nu γ); rwa [sum_of_coefficients] at this) (ideal_map_preservation s hs) (h3 _ (val_in_ring_of_int a ha)).1
    fun A hA => by obtain ⟨A', x, rfl⟩ := h1 A hA; exact F.image_under_map_in_normalizer choice_cp_log_q_bound (m a ha _) bottom_is_subalgebra (power_p_minus_one_in_closure x)
  obtain ⟨q₁, e, p0, p1, be, he⟩ := integer_scaling 𝔥 _ _ ε (h3 _ (val_in_ring_of_int a ha)).1 (divisibility_monotone_lie_subalgebra_constructions_and_rational_maps s1 (pow_le_pow_bound N c₁ c₂)) E.idem E.adj g_inverse_lipschitz eventually_property_c_at_top
  have K1 := pow_le_pow_bound N ((c₁ + 2) * c₂) (c₃ + 1)
  have K2 := (Nat.pow_le_pow_right (n := (N + 2) ^ ((c₁ + 2) * c₂) + 2) (by omega) (Nat.le_succ c₃)).trans K1
  have base_case_prop := (pow_le_pow_bound N c₁ c₂).trans ((Nat.le_add_right _ 2).trans ((Nat.le_self_pow (Nat.succ_ne_zero c₃) _).trans K1))
  have residue_ring_homomorphism := p_is_nonunit N
  rw [pow_mul] at residue_ring_homomorphism
  have K0 : 0 < (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) := by positivity
  generalize (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) = K at K1 K2 base_case_prop residue_ring_homomorphism K0
  refine ⟨_, le_trans ?_ residue_ring_homomorphism, separating_extension q0 p0 K0 (bound_mono_real be (Nat.cast_le.2 K2)) (bound_mono_real bv (Nat.cast_le.2 base_case_prop)) he
    (divisibility_monotone_lie_subalgebra_constructions_and_rational_maps s1 base_case_prop) (divisibility_monotone_lie_subalgebra_constructions_and_rational_maps s2 base_case_prop) E.idem E.adj g_inverse_lipschitz hb hk sk (fun b h => ?_) over_matrix_identity (h3 _ (val_in_ring_of_int s hs)).2 w_of_EE_identity ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (p1.trans K2) (q_bracket_bound.trans base_case_prop))).trans_eq (by ring)
  · obtain ⟨b₁, one_le_y_x, y2⟩ := c_vertex_element F.l1 le_add_dup (fun x hx => hb x (matrix_right_inverse hx))
      (fun w hw => span_mul_closure (U := 𝔥.toSubmodule) hb _ (h3 _ (val_in_ring_of_int a ha)).1.2.2 _ (map_mem_extension hw)) b h
    have h_zero_set_cover := E.kill _ (matrix_map_K_to_C ℝ (b - b₁)) fun x hx => by rw [← matrix_cast_mul, y2 x hx, map_zero_matrix]
    have def_delta_weighted_term : matrix_map_K_to_C ℝ ε * matrix_map_K_to_C ℝ b₁ - matrix_map_K_to_C ℝ b₁ = 0 := linear_map_span_extension_lie_subalgebra_constructions_and_rational_maps (left_mul_end (matrix_map_K_to_C ℝ ε) - LinearMap.id) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change matrix_map_K_to_C ℝ ε * matrix_map_K_to_C ℝ (x * w) - matrix_map_K_to_C ℝ (x * w) = 0
      rw [matrix_cast_mul, ← Matrix.mul_assoc, E.unit (matrix_map_K_to_C ℝ x) (toR_maps_lie_into_integral_form hx), sub_self]) b₁ one_le_y_x
    rw [map_sub_matrix_lie_subalgebra_constructions_and_rational_maps, Matrix.mul_sub, sub_eq_zero.1 def_delta_weighted_term, ← matrix_cast_mul, sub_eq_zero] at h_zero_set_cover
    rw [map_injective_matrix h_zero_set_cover]
    have z0 : submodule_of_sub 0 0 (0 : theta_series_lie_algebra.is_product_function g r ℚ) 0 = 0 := by simpa using (F.additive_linearity (-1) 0 0 (0 : theta_series_lie_algebra.is_product_function g r ℚ) 0 0 0).symm
    let f : theta_series_lie_algebra.is_product_function g r ℚ →ₗ[ℚ] matrix_over (g + r) ℚ := ⟨⟨fun v => submodule_of_sub 0 0 v 0, fun v v' => by
      simpa using (F.additive_linearity 1 0 0 v v' 0 0).symm⟩, fun t v => by simpa [z0] using (F.additive_linearity t 0 0 0 v 0 0).symm⟩
    refine (Submodule.span_le (p := (combined_lie_algebra (symmetric_submodule r) (s true)).toSubmodule.comap f)).2 ?_ one_le_y_x
    rintro _ ⟨x, hx, w, hw, rfl⟩
    refine (Submodule.span_le (p := (combined_lie_algebra (symmetric_submodule r) (s true)).toSubmodule.comap (f ∘ₗ right_mul_end w))).2 ?_ (u1.le hx)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨S, t1⟩ := h2 w hw
    obtain ⟨S', t2⟩ := F.membership_transfer_to_second_set (m a ha _) (power_p_minus_one_in_closure t1)
    have implies_E := sub_module_action_property F D sub_object_satisfies_condition hs a ha
    have sum_bounded_by_next_growth := neg_mem (normalizer_iff_bracket_in_subalgebra.1 (sup_le ((F.predicate_iff implies_E.1 implies_E.2.1).1 implies_E) (bot_le_lie_ideal _) t2) _ fun δ => by
      rw [analytic δ (γ * R * γ⁻¹), show δ * (γ * R * γ⁻¹) * δ⁻¹ = δ * γ * R * (δ * γ)⁻¹ by group]; exact nu _) 1
    obtain ⟨v, S'', -, -, opaque_implication_3⟩ := F.decomposition_of_scalar_element (conditional_select γ)
    rw [map_one, mul_right_one, neg_sub, opaque_implication_3, sum_of_coefficients, F.bracket_formula _ _ _ _ _ _ (xs γ) zero_is_central] at sum_bounded_by_next_growth
    simp only [mul_zero, zero_mul, sub_zero, Matrix.zero_mul, zero_smul, add_zero, neg_zero] at sum_bounded_by_next_growth
    obtain ⟨_, implies_four_properties⟩ := F.membership_transfer_to_second_set (m s hs _) sum_bounded_by_next_growth
    exact F.zero_parameter_membership (m s hs _) implies_four_properties
  · obtain ⟨one_le_y_x, y2⟩ := equivariance_of_embedding F.choice_q_H_pi_bound (π true (1 * R * 1⁻¹)) subgroup_finiteness_property_base.1
    have h_zero_set_cover : coord_is_special ℝ (π true (1 * R * 1⁻¹)) - 1 ∈ real_span_lie 𝒰 := rational_to_field_rep_compatibility (K := ℝ) _ ▸ toR_maps_lie_into_integral_form (u1.ge (Submodule.subset_span ⟨1, rfl⟩))
    have def_delta_weighted_term := neg_mem (ad_L_bracket_in_submodule subgroup_finiteness_property_base.2.2 _ h_zero_set_cover)
    rw [neg_sub] at def_delta_weighted_term
    refine ⟨_, ⟨one_le_y_x, integral_form_monotone matrix_left_inverse (product_in_ideal_level_two ?_)⟩, fun h => minimum_exponential_sum_implies_zero_derivative ?_⟩
    · rw [y2, (unit_factor_two (gamma_nilpotent_sq 1) _).2]
      exact add_mem (nsmul_mem def_delta_weighted_term 2) (lie_bracket_span_closure (fun _ a _ b => ad_real_span_closure a b) _ h_zero_set_cover _ def_delta_weighted_term)
    · rw [h, conjugate_by_gamma_group_action_analytic_solution] at y2
      have h_self_of_nhds_2 := (trace_inequality_for_commuting_element F.l1 subgroup_finiteness_property_base.1 (z := coord_is_special ℝ (π true (1 * R * 1⁻¹)) - 1) (by
        have i := gamma_matrix_norm_inverse_left (R := ℝ) (π true (1 * R * 1⁻¹))
        generalize coord_is_special ℝ (π true (1 * R * 1⁻¹))⁻¹ = t' at y2 i
        generalize coord_is_special ℝ (π true (1 * R * 1⁻¹)) = t at y2 i
        linear_combination (norm := noncomm_ring) -(y2 * t) - t * cast_to_complex (delta_i (s true)) * i)).2 (by
          rw [eq_neg_of_add_eq_zero_left (element_is_positive choice_cp_log_q_bound subgroup_finiteness_property_base.2.1 h_zero_set_cover), neg_mul, mul_assoc (J (Fin g) ℝ), gamma_nilpotent_sq]; simp)
      rw [← rational_to_field_rep_compatibility, ← map_zero_matrix] at h_self_of_nhds_2
      rw [sum_of_coefficients]; simpa using map_injective_matrix h_self_of_nhds_2

theorem main_reduction_theorem_lie_subalgebra_constructions_and_rational_maps (F : period_domain_seminorm_axiom_bundle) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (red : self_referential_property) (stabilizer_axioms : stabilizer_classification_axioms) (ms : special_set_def) (auxiliary_integral_basis_result : integral_basis_statement) (bounded_integer_linear_systems_result : bounded_integer_linear_systems) : unipotent_element_bound_proposition :=
  fun g r => by
  obtain ⟨c₀, hc, red⟩ := red g
  obtain ⟨c, e0⟩ := group_representation_bounded_existence F choice_cp_log_q_bound le_H_plus_one_times_pi galois_gl_finite_fiber_3 stabilizer_axioms ms auxiliary_integral_basis_result bounded_integer_linear_systems_result g r hc
  refine ⟨c, fun G _ ρ π 𝒯 R N D r1 r2 minimum_exponential_sum_implies_zero_derivative a ha sz ad s hs nu => ?_⟩
  choose α hα hr using fun j => (F.ad_J_is_idempotent_cubed g r).2.2.2.2.2.2 c₀ red (a j) (D.mem a ha j)
  obtain ⟨π', D'⟩ := F.factorization_lift_existence D hα
  obtain ⟨δ, d1, -, -, D4_vec_mul_injective⟩ := F.bound_two_a hα
  have c := F.galois_action_on_larger_subalgebra (𝔲 := ⊥) (F.prod_additive (D.mem a ha)).1 d1
  rw [D4_vec_mul_injective a (D.mem a ha)] at c
  have e : ∀ x : multiplicative_submultiplicative (g + r), omega_is_good (x.1 - 1) = coord_is_special ℚ x - 1 := fun x => by
    have := map_sub (Int.castRingHom ℚ).mapMatrix x.1 1
    rw [map_one] at this; exact this
  have conditional_select : good_data 0 (coord_is_special ℚ (ρ true R) - 1) := ⟨by
    have h := congrArg (Int.castRingHom ℚ).mapMatrix r2
    rw [map_add, map_mul, map_mul, map_zero, show (Int.castRingHom ℚ).mapMatrix (J _ ℤ) = J _ ℚ by
      ext (i | i) (j | j) <;> simp [J, one_apply]] at h
    rw [← e]; exact h, by rw [sub_mul, unit_mul_R (D.h_fixes_low_vectors true R).1]; simp⟩
  obtain ⟨N', n1, shift_two⟩ := e0 G _ π' _ R N D' (by
      rw [conjugation_formula_group_action_estimates, ← group_rep_minus_one_conjugation, ← group_action_mul_linear, ← e, ← number_theoretic_transfer.G.int_to_rat_mul, r1, show omega_is_good 0 = 0 from Matrix.map_zero _ Int.cast_zero,
        conjugation_map_zero]) (by rw [conjugation_formula_group_action_estimates, ← group_rep_minus_one_conjugation]; exact action_preserves_isotropic _ _ conditional_select.1) (fun h => minimum_exponential_sum_implies_zero_derivative (by
      obtain ⟨α₀, e0⟩ := F.exists_preimage_under_projection_cartan_decomposition_and_conjugation_properties (hα true)
      rw [conjugation_formula_group_action_estimates, ← group_rep_minus_one_conjugation, map_compatible_with_action conditional_select (hα true) e0] at h
      have := congrArg (conjugate_by_gamma_group_action_analytic_solution ℚ α₀⁻¹) h
      rw [group_action_inv_right, conjugation_map_zero, ← e] at this
      rw [← sub_eq_zero, ← truncation_preserves_one (r := r)]
      ext i j
      exact Int.cast_eq_zero.1 (congrFun (congrFun this i) j))) _ ⟨a, ha, rfl⟩ hr ((F.transpose_2 d1 c).1 _ sz)
    (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (theta_series_lie_algebra.good_sequence_properties _) (D4_vec_mul_injective P (D.mem P hP))).mp (((F.transpose_2 d1 c).2 _).2 (ad P hP)))
    _ ⟨s, hs, rfl⟩ fun γ => by
      rw [conjugation_formula_group_action_estimates, ← group_rep_minus_one_conjugation]
      refine (mem_lie_iff_algebra_map (F.galois_action_on_larger_subalgebra (D.mem s hs true) (hα true)) _).1 (F.normalizer_implies_membership (D.mem s hs true) sub_object_satisfies_condition
        (iff_decomposition.2 ⟨0, ?_⟩) (e _ ▸ nu γ))
      rw [map_mul, map_mul, map_inv, ← group_rep_minus_one_conjugation]; exact conditional_select.local_data_structure_p_adic_valuation_galois_2 (D.h_fixes_low_vectors true γ).1
  exact ⟨α true, N', hα true, by exact_mod_cast n1, shift_two⟩

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
