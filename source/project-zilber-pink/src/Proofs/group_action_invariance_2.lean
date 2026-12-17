import Proofs.bounded_representation_torus
import Proofs.scalar_mul_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds inverse_representative_determinant_product toR_jacobian_eq up equiv_mod_iff_map_eq)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y v : vec_2 D.n ℝ} {γ : gl_int D.n}

theorem bounded_mul_F (δ δ' : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) {σ : triplet_structure g} (h : σ ∈ symm_implies g) : matrix_quadratic_form_bounds.multiplicative_action_instance (δ * δ').1 σ = matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (matrix_quadratic_form_bounds.multiplicative_action_instance δ'.1 σ) := by
  obtain ⟨l1, choice_q_H_pi_bound, -, choice_cp_log_q_bound⟩ := helper_lemma g
  rw [l1, l1, l1, ← ((choice_cp_log_q_bound _ (choice_q_H_pi_bound δ').1).2 σ h).2.2 _ (choice_q_H_pi_bound δ).1, ← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.int_to_rat_mul, Submonoid.coe_mul]
theorem one_weight_support_and_adic_conditions (σ : triplet_structure g) : matrix_quadratic_form_bounds.multiplicative_action_instance (1 : matrix_quadratic_form_bounds.multiplicative_submultiplicative g).1 σ = σ := by
  rw [(helper_lemma g).1, Submonoid.coe_one, matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.ring_hom_one_matrix_quadratic_form_bounds_2, ((helper_lemma g).2.2.1 σ).1]
theorem big_o_mul_of_big_o (γ γ' : gl_int D.n) (y : vec_2 D.n ℝ) : multiplicative_action_instance (γ * γ') y = multiplicative_action_instance γ (multiplicative_action_instance γ' y) :=
  (congrArg (· *ᵥ y) (gl_int_to_matrix_R_mul γ γ')).trans (mulVec_mulVec _ _ _).symm
theorem one_mem_class (y : vec_2 D.n ℝ) : multiplicative_action_instance 1 y = y := (congrArg (· *ᵥ y) gl_int_to_matrix_R_one).trans (one_mulVec y)
theorem gamma_in_level3_implies_L_property (a : γ ∈ D.tag_of 3) : preserves_structure D.L D.y₀ γ := (((field_property_instance D 3).1 γ).1 a).1
theorem distance_invariant_under_action_diophantine_bounded_representation (a : γ ∈ D.tag_of 3) (y v : vec_2 D.n ℝ) : evaluation_norm_bound D (multiplicative_action_instance γ y) (multiplicative_action_instance γ v) = evaluation_norm_bound D y v :=
  A.Is.evaluation_norm_bound (m := D.mem) (m' := D.mem) ⟨(gl_int_to_matrix_R_inv γ).1, ad_int_equivariance (gamma_in_level3_implies_L_property a)⟩ y v
theorem action_preserves_lattice_coset_diophantine_bounded_representation (a : γ ∈ D.tag_of 3) (c : map_int_to_rat γ * l = l * map_int_to_rat γ) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) : multiplicative_action_instance γ y ∈ symplectic_structure D (over_morphism_component_properties l) := by
  refine ⟨(gamma_in_level3_implies_L_property a).2.le ⟨y, hy.1, rfl⟩, ?_⟩
  have := congrArg map_to_real_x c
  rw [rat_det_mul, rat_det_mul, show map_to_real_x (map_int_to_rat γ) = gl_int_to_matrix_R ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at this
  rw [multiplicative_action_instance, mulVec_mulVec, show over_morphism_component_properties l * _ = _ from this.symm, ← mulVec_mulVec, show map_to_real_x l *ᵥ y = y from hy.2]
theorem action_preserves_height_bound (a : γ ∈ D.tag_of 3) {Z : ℕ} (h : section_data D Z y) : section_data D Z (multiplicative_action_instance γ y) := ⟨(gamma_in_level3_implies_L_property a).2.le ⟨y, h.1, rfl⟩, fun u u0 => by
  have e : γ.1 *ᵥ γ⁻¹.1 *ᵥ u = u := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have := h.2 (γ⁻¹.1 *ᵥ u) fun z => u0 (by rw [← e, z, mulVec_zero])
  change 1 ≤ Z * evaluation_norm_bound D _ (int_to_real_matrix_map _) at this ⊢
  rwa [← distance_invariant_under_action_diophantine_bounded_representation a, multiplicative_action_instance, multiplicative_action_instance, ← matrix_mul_cast_commutes, e] at this⟩
def e7_structure (h : transfer_structure_embedding_tower_proportionality D l r τ B q) (N : ℕ) : Subgroup (gl_int D.n × matrix_quadratic_form_bounds.multiplicative_submultiplicative g) where
  carrier := {a | a.1 ∈ D.tag_of 3 ∧ matrix_quadratic_form_bounds.approx_mod_integer N a.2.1 1 ∧ map_int_to_rat a.1 * l = l * map_int_to_rat a.1 ∧ ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), τ (multiplicative_action_instance a.1 y) = matrix_quadratic_form_bounds.multiplicative_action_instance a.2.1 (τ y)}
  one_mem' := ⟨one_mem _, equiv_mod_iff_map_eq.2 rfl, show gl_int_to_matrix_R ℚ 1 * l = l * gl_int_to_matrix_R ℚ 1 by rw [gl_int_to_matrix_R_one, one_mul, mul_one],
    fun y _ => (congrArg τ (one_mem_class y)).trans (one_weight_support_and_adic_conditions _).symm⟩
  mul_mem' := fun {a b} ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ => ⟨mul_mem a1 bound_iterated, equiv_mod_iff_map_eq.2 ((map_mul _ a.2.1 b.2.1).trans (by
    rw [equiv_mod_iff_map_eq.1 a2, equiv_mod_iff_map_eq.1 k_leq_R_bound, ← map_mul, one_mul])), show gl_int_to_matrix_R ℚ (a.1 * b.1) * l = l * gl_int_to_matrix_R ℚ (a.1 * b.1) from
      (gl_int_to_matrix_R_mul (R := ℚ) a.1 b.1).symm ▸ Commute.mul_left a3 card_le_two_pow_T, fun y hy => by
        rw [Prod.fst_mul, Prod.snd_mul, big_o_mul_of_big_o, a_le_t_minus_invR_times_J_with_Q _ (action_preserves_lattice_coset_diophantine_bounded_representation bound_iterated card_le_two_pow_T hy), block_matrix_assembly y hy, bounded_mul_F _ _ (reindexed_product_function h hy)]⟩
  inv_mem' := fun {a} ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ => by
    have c : map_int_to_rat a.1⁻¹ * l = l * map_int_to_rat a.1⁻¹ := by
      obtain ⟨e1, e2⟩ : map_int_to_rat a.1 * map_int_to_rat a.1⁻¹ = 1 ∧ map_int_to_rat a.1⁻¹ * map_int_to_rat a.1 = 1 := gl_int_to_matrix_R_inv a.1
      linear_combination (norm := noncomm_ring) e2 * l * map_int_to_rat a.1⁻¹ - map_int_to_rat a.1⁻¹ * a3 * map_int_to_rat a.1⁻¹ - map_int_to_rat a.1⁻¹ * l * e1
    refine ⟨inv_mem a1, equiv_mod_iff_map_eq.2 ?_, c, fun y hy => ?_⟩
    · rw [← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv a.2, map_mul, equiv_mod_iff_map_eq.1 a2, map_one, mul_one, Prod.snd_inv]
    · have f := action_preserves_lattice_coset_diophantine_bounded_representation (inv_mem a1) c hy
      have := a_le_t_minus_invR_times_J_with_Q _ f
      rw [← big_o_mul_of_big_o, mul_inv_cancel, one_mem_class] at this
      rw [Prod.fst_inv, Prod.snd_inv, this, ← bounded_mul_F _ _ (reindexed_product_function h f), inv_mul_cancel, one_weight_support_and_adic_conditions]

theorem property_R_monotone_with_params {G ι : Type} [Group G] [Fintype ι] (H K : Subgroup G) (P : ℕ) (d : K → ι → ℤ) (b : ∀ a i, |(d a i : ℝ)| ≤ P)
    (k : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ H) : 0 < H.relIndex K ∧ H.relIndex K ≤ (2 * P + 1) ^ Fintype.card ι := by
  obtain ⟨S, s1, s2⟩ := matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.floor_log_theta_inverse_over_f P (fun e (p : K ⧸ H.subgroupOf K) => ∃ a : K, a = p ∧ e = d a⁻¹) (by
    rintro _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, e⟩
    have := k a⁻¹ b⁻¹ e
    rw [Subgroup.coe_inv _ b, inv_inv] at this
    exact QuotientGroup.eq.2 this)
  let _ : Fintype (K ⧸ H.subgroupOf K) := ⟨S, fun p => s2 _ p (b _) ⟨_, p.out_eq, rfl⟩⟩
  exact ⟨Nat.card_pos, Nat.card_eq_fintype_card.trans_le s1⟩
theorem rational_num_bound (B N c c₁ : ℕ) {k m : ℕ} (l : k ≤ m) : (2 * (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N) + 1) ^ k ≤
    (B + N + 2) ^ (((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * m) := by
  rw [pow_mul (B + N + 2)]
  refine (Nat.pow_le_pow_left (Nat.cast_le (α := ℝ).1 ?_) _).trans (Nat.pow_le_pow_right (by positivity) l)
  have e_base_sequence : (0 : ℝ) ≤ B := B.cast_nonneg
  have height_bound_implications : (0 : ℝ) ≤ N := N.cast_nonneg
  push_cast
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + N + 2 := ⟨_, rfl⟩
  have c0_prime_bound : 2 ≤ x := by linarith
  have x1 : ∀ k, x ≤ x ^ (k + 1) := fun k => le_self_pow₀ (by linarith) k.add_one_ne_zero
  have one_le_y_x : ((B : ℝ) + B + 2) ^ c₁ ≤ x ^ (2 * c₁ + 1) := (pow_le_pow_left₀ (by positivity) (by nlinarith) c₁).trans
    ((pow_mul x 2 c₁).ge.trans (computable_pred_nat_le_computable_function_closure_5 c0_prime_bound (Nat.le_succ _)))
  have y2 : (((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 ≤ x ^ ((2 * c₁ + 1 + 1) * c * 3 + 1) := by
    refine le_trans ?_ (computable_pred_nat_le_computable_function_closure_5 c0_prime_bound (Nat.le_succ _))
    rw [pow_mul, pow_mul]
    gcongr
    linarith [p_ne_two_jet_integral_uniqueness c0_prime_bound (2 * c₁ + 1), x1 (2 * c₁)]
  rw [← hx]
  generalize (2 * c₁ + 1 + 1) * c * 3 = k at y2
  linarith [p_ne_two_jet_integral_uniqueness c0_prime_bound (k + 1), p_ne_two_jet_integral_uniqueness c0_prime_bound (k + 1 + 1), p_ne_two_jet_integral_uniqueness c0_prime_bound (k + 1 + 1 + 1), x1 k]
theorem group_action_theta_compatibility_for_rank_one (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (combine_tori : spectral_and_orbit_bound) (coefficient_true_branch : h_evaluation_property) : group_action_theta_compatibility := fun n g q => by
  obtain ⟨c, real_commutation_property⟩ := real_commutation_property gamma_existence_2 combine_tori n g q
  obtain ⟨c₁, coefficient_true_branch⟩ := coefficient_true_branch n
  refine ⟨((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * ((n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))),
    fun D l r τ B n1 s1 matrix_right_inverse h l1 N triangular_action_conditions => ?_⟩
  have fx : ∀ v, over_morphism_component_properties l *ᵥ v = v := fun v => by rw [l1, show over_morphism_component_properties 1 = 1 from coe_matrix_one, one_mulVec]
  have cm : ∀ γ, map_int_to_rat γ * l = l * map_int_to_rat γ := fun γ => by rw [l1, one_mul, mul_one]
  obtain ⟨y, hy, one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := coefficient_true_branch D B n1 s1 matrix_right_inverse B l D.y₀ h.inv.1 h.inv.2.2.1 ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, fx _⟩
  obtain ⟨m, V, R, z, real_commutation_property⟩ := real_commutation_property D l r τ B n1 s1 matrix_right_inverse h
  obtain ⟨⟨t, -, t2, -, opaque_implication_3⟩, real_commutation_property⟩ := real_commutation_property ((B + B + 2) ^ c₁)
  obtain ⟨P, -, hP, -⟩ := real_commutation_property y hy one_point_weighted_sum_probabilistic_independence_bounds
  choose _ δ hδ using fun a : D.tag_of 3 => real_commutation_property _ (action_preserves_lattice_coset_diophantine_bounded_representation a.2 (cm _) hy) (action_preserves_height_bound a.2 one_point_weighted_sum_probabilistic_independence_bounds)
  obtain ⟨ζ, Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := h.exists_commute
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' Z)
  choose W w_of_EE_identity w_of_WEx_identity using f1
  have hs := (Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' Z)).finrank_le
  have zc : ∀ k, ζ * int_matrix_to_real_matrix_quadratic_form_bounds (W k) = int_matrix_to_real_matrix_quadratic_form_bounds (W k) * ζ := fun k => (Commute.span_left (by
    rintro _ ⟨A', a', rfl⟩
    exact (determinant_mul_lie_lattice_entry_bounds _ _).symm.trans ((congrArg int_matrix_to_real_matrix_quadratic_form_bounds ((total_scale A' a').2.2.1 _ (w_of_EE_identity k))).trans (determinant_mul_lie_lattice_entry_bounds _ _))) ζ integer_matrix_one).eq
  rw [← f2, ← funext w_of_WEx_identity] at integer_matrix_one
  clear w_of_WEx_identity f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' Z)) = s at hs W w_of_EE_identity integer_matrix_one zc
  let d : D.tag_of 3 → Option (Fin D.n ⊕ Fin s) → matrix_over g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * u.elim (fun i => matrix_int_to_zmod R (a.1.1 *ᵥ P.1ᵀ i)) W * (δ a)⁻¹.1
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (gl_int D.n), ∀ γ, γ ∈ Γ ↔ ∃ δ, (γ, δ) ∈ e7_structure h N := ⟨(e7_structure h N).map (MonoidHom.fst _ _), fun γ =>
    ⟨by rintro ⟨a, m, rfl⟩; exact ⟨a.2, m⟩, fun ⟨δ, m⟩ => ⟨_, m, rfl⟩⟩⟩
  have key : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ Γ := fun a b e => by
    let φ : D.tag_of 3 → matrix_over g ℝ →ₗ[ℝ] matrix_over g ℝ := fun a => LinearMap.mulRight ℝ (int_matrix_to_real_matrix_quadratic_form_bounds (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (int_matrix_to_real_matrix_quadratic_form_bounds (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (int_matrix_to_real_matrix_quadratic_form_bounds (u.elim (fun i => matrix_int_to_zmod R (a.1.1 *ᵥ P.1ᵀ i)) W)) =
        φ b (int_matrix_to_real_matrix_quadratic_form_bounds (u.elim (fun i => matrix_int_to_zmod R (b.1.1 *ᵥ P.1ᵀ i)) W)) := fun u => by
      have := congrArg int_matrix_to_real_matrix_quadratic_form_bounds (congrFun e (some u))
      simp only [d, Option.elim, determinant_mul_lie_lattice_entry_bounds] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) integer_matrix_one
    have g_inverse_lipschitz : ∀ x, φ a (continuous_linear_map_pi_proj r (multiplicative_action_instance a x)) = φ b (continuous_linear_map_pi_proj r (multiplicative_action_instance b x)) := fun x => by
      obtain ⟨c, rfl⟩ := vector_decomposition_by_partition P x
      simp only [multiplicative_action_instance, mulVec_sum, mulVec_smul, map_sum, map_smul, ← matrix_mul_cast_commutes]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') ?_)
      simpa only [Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine (hΓ _).2 ⟨(δ a)⁻¹ * δ b, mul_mem a.2 (inv_mem b.2), equiv_mod_iff_map_eq.2 ?_, cm _, fun x hx => ?_⟩
    · rw [← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv (δ a), Submonoid.coe_mul, map_mul, map_mul, equiv_mod_iff_map_eq.1 (show matrix_quadratic_form_bounds.approx_mod_integer N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    have f := action_preserves_lattice_coset_diophantine_bounded_representation a.2 (cm _) (action_preserves_lattice_coset_diophantine_bounded_representation (inv_mem b.2) (cm _) hx)
    have := g_inverse_lipschitz (multiplicative_action_instance b.1⁻¹ x)
    rw [← big_o_mul_of_big_o b.1, mul_inv_cancel, one_mem_class] at this
    rw [bounded_mul_F _ _ (reindexed_product_function h hx), ← (period_domain_axiom_holds_matrix_quadratic_form_bounds g).2.1 (matrix_quadratic_form_bounds.torus_fourier_theta_series.integral_conj_preserves_set_and_commutation helper_lemma (δ a) (reindexed_product_function h f)).1 (matrix_quadratic_form_bounds.torus_fourier_theta_series.integral_conj_preserves_set_and_commutation helper_lemma (δ b) (reindexed_product_function h hx)).1 (by
      rw [matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.equivariance_of_embedding helper_lemma _ (reindexed_product_function h f), matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.equivariance_of_embedding helper_lemma _ (reindexed_product_function h hx), (power_p_minus_one_in_closure _ f).2, (power_p_minus_one_in_closure _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, rho_linear_map_apply, rho_linear_map_apply, this]), ← bounded_mul_F _ _ (reindexed_product_function h f), inv_mul_cancel, one_weight_support_and_adic_conditions, big_o_mul_of_big_o]
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := property_R_monotone_with_params (ι := Option (Fin D.n ⊕ Fin s) × fin_g_coproduct g × fin_g_coproduct g) _ _ (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N)
    (fun a i => d a i.1 i.2.1 i.2.2) (fun a => by
    have f := action_preserves_lattice_coset_diophantine_bounded_representation a.2 (cm _) hy
    push_cast at t t2 opaque_implication_3 hP hδ ⊢
    generalize ((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c = T at t t2 opaque_implication_3 hP hδ
    rintro ⟨_ | u, i, j⟩
    · exact le_add_of_nonneg_of_le (by positivity) (by
        exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ (by omega))).trans_le (Int.emod_lt_of_pos _ (by omega)).le)
    have k : ∀ A, anti_commutes_with_J (int_matrix_to_real_matrix_quadratic_form_bounds A) → trace_JAJA (cast_to_complex (τ (multiplicative_action_instance a y))) (int_matrix_to_real_matrix_quadratic_form_bounds A) ≤ T ^ 5 → |(((δ a).1 * A * (δ a)⁻¹.1) i j : ℝ)| ≤ T ^ 3 + N :=
      fun A s k => le_add_of_le_of_nonneg (abs_bound_from_square t (by
        have := (hδ a).hA _ s i j
        rw [← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds] at this
        exact this.trans ((mul_le_mul_of_nonneg_left k (by positivity)).trans_eq (by ring)))) N.cast_nonneg
    obtain i | i := u
    · obtain ⟨bound_iterated, k_leq_R_bound⟩ := z.trace_JAJA h f (fx (int_to_real_matrix_map (a.1.1 *ᵥ P.1ᵀ i)))
      rw [show evaluation_norm_bound D (multiplicative_action_instance a y) (int_to_real_matrix_map (a.1.1 *ᵥ P.1ᵀ i)) = evaluation_norm_bound D y (int_to_real_matrix_map (P.1ᵀ i)) by rw [matrix_mul_cast_commutes]; exact distance_invariant_under_action_diophantine_bounded_representation a.2 y _] at k_leq_R_bound
      exact k _ bound_iterated (k_leq_R_bound.trans ((product_bound_by_power_diophantine_bounded_representation t (opaque_implication_3.trans_eq (pow_one T).symm) (product_bound_by_power_diophantine_bounded_representation t (pow_le_pow_left₀ (Nat.cast_nonneg _) t2 2)
        ((hP i).trans_eq (pow_one T).symm) (bounded_pairwise_distance hy.1 _)) (mul_nonneg (sq_nonneg _) (bounded_pairwise_distance hy.1 _))).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))))
    · have bound_iterated := integrality_iff_after_embedding.2 (total_scale _ (w_of_EE_identity i)).2.1
      refine k _ bound_iterated ((trace_JAJA_eq_integer (reindexed_product_function h f) bound_iterated ?_).trans_le (le_trans (by exact_mod_cast (total_scale _ (w_of_EE_identity i)).1)
        (le_trans (a := (B : ℝ)) (by linarith) (le_self_pow₀ (one_le_two.trans t) (by omega)))))
      rw [(power_p_minus_one_in_closure _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (total_scale _ (w_of_EE_identity i)).2.2.2 _ f.2, zc])
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (o, i, j))
  replace inv_gamma_mul_eq_one := inv_gamma_mul_eq_one.trans (rational_num_bound B N c c₁ (m := (n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))) (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    exact Nat.mul_le_mul_right _ (by omega)))
  generalize (B + N + 2) ^ _ = Y at inv_gamma_mul_eq_one ⊢
  exact ⟨Γ, ⟨fun γ m => ((hΓ γ).1 m).elim fun _ k => k.1, i_two_ge_one, inv_gamma_mul_eq_one⟩, fun γ m => ((hΓ γ).1 m).imp fun _ k =>
    ⟨k.2.1, fun y hy => k.2.2.2 y ⟨hy, fx y⟩⟩⟩

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
