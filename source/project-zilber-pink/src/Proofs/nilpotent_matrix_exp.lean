import Proofs.padic_congruence_norm

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module almost_complex_lattice_automorphic.transfer_structure_congruence IsUltrametricDist Filter Topology
open almost_complex_lattice_automorphic.E.p_adic_complete_regular hiding map_ad_map ring_hom_map_matVec_mul
open scoped almost_complex_lattice_automorphic.E.p_adic_complete_regular Nat
open W (theta_functoriality integrality_conditions_main irreducibility_and_nonzero)
open frobenius_lift_framework (is_clearable_by_scaling)
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {g g' A : sq_matrix n ℚ_[l]} {η : ℝ}
theorem norm_mul_close_to_one (e : η ≤ 1) (a : ‖g - 1‖ < η) (b : ‖g' - 1‖ < η) : ‖g * g' - 1‖ < η := by
  rw [show g * g' - 1 = g * (g' - 1) + (g - 1) by noncomm_ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt ((coordinate_cell (unit_near_one_has_bounded_inverse (a.trans_le e)).choose_spec.2.1 _).trans_lt b) a)
theorem K_analytic_inv (e : η ≤ 1) (a : ‖g - 1‖ < η) : ∃ g', g * g' = 1 ∧ ‖g‖ ≤ 1 ∧ ‖g'‖ ≤ 1 ∧ ‖g' - 1‖ < η := by
  obtain ⟨g', i, b, c⟩ := unit_near_one_has_bounded_inverse (a.trans_le e)
  refine ⟨g', i, b, c, ?_⟩
  rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
  exact (fiber_norm_scaling c _).trans_lt a
theorem matrix_inverse_via_lattice_product {β : sq_matrix n ℚ} (d : β.det ≠ 0) (i : le_pow_base_bound ℚ_[l] β * g = 1) : le_pow_base_bound ℚ_[l] β⁻¹ = g := by
  rw [← mul_one (le_pow_base_bound _ β⁻¹), ← i, ← mul_assoc, ← map_mul, nonsing_inv_mul _ d.isUnit, map_one, one_mul]
theorem norm_power_bound_e7_padic_matrix_and_dense_action {R : ℝ} (h : ‖g‖ ≤ R) (k : ℕ) : ‖g ^ k‖ ≤ R ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact sum_cubic_bound
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih h (norm_nonneg _) ((norm_nonneg _).trans ih))
abbrev root_system_parameters (A : sq_matrix n ℚ_[l]) (s : ℚ_[l]) : sq_matrix n ℚ_[l] := IsNilpotent.exp (s • A)
theorem exp_addition_formula (h : IsNilpotent A) (s t : ℚ_[l]) : root_system_parameters A s * root_system_parameters A t = root_system_parameters A (s + t) := by
  rw [root_system_parameters, root_system_parameters, root_system_parameters, add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t) (h.smul s) (h.smul t)]
theorem complex_exponential_at_zero_equals_one : root_system_parameters A 0 = 1 := by rw [root_system_parameters, zero_smul, IsNilpotent.exp_zero]
theorem nilpotent_exp_properties (h : IsNilpotent A) : (∀ s v, A *ᵥ v = 0 → root_system_parameters A s *ᵥ v = v) ∧ ∃ c : ℕ,
    (∀ s, ‖s‖ ≤ ‖(l : ℚ_[l])‖ ^ c → ‖root_system_parameters A s - 1‖ < 1) ∧ ∀ (B : ℕ) s, ‖s‖ ≤ l ^ B → ‖root_system_parameters A s‖ ≤ l ^ (c * (B + 1)) := by
  obtain ⟨N, z⟩ := h
  have e : ∀ s, root_system_parameters A s = ∑ i ∈ Finset.range (N + 1), s ^ i • (i ! : ℚ)⁻¹ • A ^ i := fun s => by
    rw [root_system_parameters, IsNilpotent.exp_eq_sum (k := N + 1) (by rw [smul_pow, pow_succ A, z, zero_mul, smul_zero])]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_pow, smul_comm]
  have matrix_entry_bound_conjTranspose : Continuous (root_system_parameters A) := by
    rw [show root_system_parameters A = _ from funext e]
    exact continuous_finset_sum _ fun i _ => (continuous_pow i).smul continuous_const
  obtain ⟨r, rho_preserves_integral_subring, b⟩ := Metric.continuousAt_iff.1 (matrix_entry_bound_conjTranspose.continuousAt (x := 0)) 1 one_pos
  obtain ⟨c, hc⟩ := eventually_atTop.1 (reversed_projection (l := l) 1 rho_preserves_integral_subring)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ i ∈ Finset.range (N + 1), ‖(i ! : ℚ)⁻¹ • A ^ i‖) (adic_norm_subgroup_structure.height_one_inv_le_two (l := l))
  have l1 := (adic_norm_subgroup_structure.height_one_inv_le_two (l := l)).le
  refine ⟨fun s v q => ?_, c + k + N, fun s q => ?_, fun B s q => ?_⟩
  · rw [e, Finset.sum_range_succ', add_mulVec, sum_mulVec, Finset.sum_eq_zero fun i _ => by
      rw [pow_succ A, ← smul_mul_assoc, ← smul_mul_assoc, ← mulVec_mulVec, q, mulVec_zero]]
    simp
  · rw [← complex_exponential_at_zero_equals_one (A := A), ← dist_eq_norm]
    exact b ((dist_zero_right s).trans_lt (q.trans_lt ((mul_one _).symm.trans_lt (hc _ (by omega)))))
  · rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i u => (norm_smul_le _ _).trans ((mul_le_mul
      ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) q i)) ((Finset.single_le_sum (f := fun i => ‖(i ! : ℚ)⁻¹ • A ^ i‖)
        (fun _ _ => norm_nonneg _) u).trans hk.le) (norm_nonneg _) (by positivity)).trans ?_)
    rw [← pow_mul, ← pow_add]
    have := Finset.mem_range.1 u
    exact pow_le_pow_right₀ l1 (by nlinarith [Nat.mul_le_mul_left B (Nat.le_of_lt_succ this)])
theorem scaled_product_sum (B c : ℕ) {s : ℚ_[l]} (h : ‖s‖ ≤ l ^ B) : ∃ i ∈ Finset.range (l ^ (B + c)), ‖(i : ℚ_[l]) / l ^ B - s‖ ≤ ‖(l : ℚ_[l])‖ ^ c := by
  have p := pow_pos (height_zero_real (l := l)) B
  let x : ℤ_[l] := ⟨l ^ B * s, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]; exact inv_mul_le_one_of_le₀ h (by positivity)⟩
  refine ⟨x.appr (B + c), Finset.mem_range.2 (PadicInt.appr_lt x _), ?_⟩
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (PadicInt.appr_spec (B + c) x)
  rw [t_pow_r_eq, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast, pow_add, norm_sub_rev] at this
  rw [div_sub' (pow_ne_zero B p_adic_prime_nonzero), norm_div, norm_pow, div_le_iff₀' p]
  exact this
variable {D₀ D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ} {ε : sq_matrix D.n ℚ_[l]}
theorem closure_membership_forward {g} (h : g ∈ (pair_well_formed l D M).topologicalClosure) {O : Set (sq_matrix D.n ℚ_[l])} (o : O ∈ 𝓝 g) : ∃ α ∈ submodule_extension_structure D l M, le_pow_base_bound ℚ_[l] α ∈ O :=
  let ⟨_, a, α, b, c⟩ := mem_closure_iff_nhds.1 h O o
  ⟨α, b, c ▸ a⟩
theorem tendsto_pow_zero_of_eps {g} (h : ∀ η > 0, ∃ α ∈ submodule_extension_structure D l M, approx_pair_polynomial_approximation_bounds_2 η (theta_linear_map α) g) : g ∈ (pair_well_formed l D M).topologicalClosure :=
  Metric.mem_closure_iff.2 fun η e => let ⟨α, m, d⟩ := h η e
    ⟨_, ⟨α, m, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact (matrix_norm_lt_iff_entries_lt e).2 d⟩
theorem eigenvalue_existence_e7_padic_matrix_and_dense_action (extract_witness_from_existential_bounded_field_degree_framework : galois_descent_framework.special_submodule_idempotent.orbit_boundedness) (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (implies_E : is_constructible_curve D) (M0 : 0 < M) (c : M.Coprime l) {h : vec_2 D.n ℚ_[l]}
    (t : of_lb_and D.L h = ⊤) : ∃ lam ∈ (pair_well_formed l D M).topologicalClosure, ∃ h_poly_witness e, 0 < e ∧ lam * h_poly_witness = 1 ∧
      ∀ i, ∀ v ∈ wt D.L h i, lam *ᵥ v = ((l : ℚ_[l]) ^ e) ^ i • v := by
  obtain ⟨η, e, H⟩ := mod_three_cancellation_stabilizer.cocycle_ray_open D l (D.tag_of (3 * M)) (p_adic_complete_regular.set_antitone_in_M (dvd_mul_right 3 M)) (ad_in_span_of_level_set_differences extract_witness_from_existential_bounded_field_degree_framework implies_E (by positivity) (dvd_mul_right 3 M))
  have e' := lt_min e one_pos
  have n1 : ∀ g, Lie.is_good_transform D.L g → ‖g - 1‖ < min η 1 → g ∈ (pair_well_formed l D M).topologicalClosure := fun g a d => tendsto_pow_zero_of_eps fun η' p =>
    let ⟨γ, m, d'⟩ := H g a ((matrix_norm_lt_iff_entries_lt e).1 (d.trans_le (min_le_left _ _))) η' p
    ⟨_, integral_matrix_maps_to_congruence_group adic_norm_subgroup_structure.one_le_pow_2 (p_adic_complete_regular.set_antitone_in_M (dvd_mul_left M 3) m), d'⟩
  have shift_two : ∀ g, Lie.is_good_transform D.L g → approx_pair_polynomial_approximation_bounds_2 (min η 1) g 1 → ∃ g' ∈ (pair_well_formed l D M).topologicalClosure, g * g' = 1 := fun g a d =>
    let ⟨g', i, _, _, d'⟩ := K_analytic_inv (min_le_right _ _) ((matrix_norm_lt_iff_entries_lt e').2 d)
    ⟨g', n1 g' ⟨.of_mul_eq_one _ (mul_eq_one_comm.1 i), parabolic_automorphism_structure.action_preserves_membership a.2 i⟩ d', i⟩
  obtain ⟨a, sp, ha⟩ := at_4 (K := ℚ_[l]) D.mem h
  obtain ⟨s, as, hs⟩ := exists_diagonalizing_element_for_lie_element t (p_adic_prime_nonzero (l := l))
  obtain ⟨s', -, hs'⟩ := exists_diagonalizing_element_for_lie_element t (inv_ne_zero (p_adic_prime_nonzero (l := l)))
  have i : s * s' = 1 := matrix_equal_on_full_eigenspace_decomposition t fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ p_adic_prime_nonzero, _root_.one_zpow, one_smul,
      one_mulVec]
  obtain ⟨τ, m, j, v, w, ring_int_embedding, -, volume_bound_measure, alpha_mul_w_zero, dvd_map, downward_map, e1, -⟩ := main_approximation_holds gamma_existence_2 choice_q_H_pi_bound D l M s a M0 c ⟨.of_mul_eq_one _ i, as⟩ sp (fun b hb =>
    ⟨by obtain ⟨k, hk⟩ := (ha b hb).1; rw [hs 0 b (kernel_chain_stabilizes_at_zero t k hk), zpow_zero, one_smul], (ha b hb).2⟩) _ e'
  obtain ⟨v', h_exists_32, inv_apply_2⟩ := shift_two v volume_bound_measure dvd_map
  obtain ⟨w', h_remainder_12, semiconj_submodule⟩ := shift_two w alpha_mul_w_zero downward_map
  have := mul_mem h_exists_32 (mul_mem (mul_mem (show theta_linear_map τ ∈ (pair_well_formed l D M).topologicalClosure from subset_closure ⟨τ, m, rfl⟩)
    (n1 v volume_bound_measure ((matrix_norm_lt_iff_entries_lt e').2 dvd_map))) h_remainder_12)
  rw [e1, mul_assoc _ w, semiconj_submodule, mul_one, ← mul_assoc, mul_eq_one_comm.1 inv_apply_2, one_mul] at this
  refine ⟨_, this, s' ^ j, j, ring_int_embedding, pow_mul_pow_eq_one j i, fun k w m => ?_⟩
  clear this e1 ring_int_embedding
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mulVec_mulVec, hs k w m, mulVec_smul, ih, smul_smul, pow_succ', _root_.mul_zpow]
set_option maxHeartbeats 800000 in
theorem sig (property_B_monotone_in_R : E.nilpotent_exp_approximation) (implies_E : is_constructible_curve D) (o : adic_norm_subgroup_structure.base_change_data D M ε) (M0 : 0 < M) (ad_J_is_idempotent_cubed : 3 ∣ M * l) {Z : vec_2 D.n ℚ_[l]} {lam h_poly_witness}
    (cl : lam ∈ (pair_well_formed l D M).topologicalClosure) (i : lam * h_poly_witness = 1) (f : ∀ v, ε *ᵥ v = 0 → lam *ᵥ v = v ∧ ad D.L _ Z *ᵥ v = 0)
    (nil : IsNilpotent (ad D.L _ Z)) : ∃ c : ℕ, ∀ B : ℕ, ∀ η > 0, η ≤ 1 → ∃ α₀ ∈ unitary_set_from_matrix D M ε, ∃ A : Finset (sq_matrix D.n ℚ),
      A.card ≤ l ^ (c * (B + 1)) ∧ (∀ β ∈ A, β ∈ submodule_extension_structure D l M ∧ is_clearable_by_scaling (l ^ (c * (B + 1))) β ∧ ∃ s κ, ‖s‖ ≤ l ^ B ∧ ‖κ - 1‖ < η ∧
        le_pow_base_bound _ β = κ * (root_system_parameters (ad D.L _ Z) s * lam ^ (2 * D.n * B)) ∧ ∀ v, ε *ᵥ v = 0 → le_pow_base_bound _ β *ᵥ v = κ *ᵥ v) ∧
      ∀ s : ℚ_[l], ∀ α ∈ submodule_extension_structure D l M, ‖s‖ ≤ l ^ B → approx_pair_polynomial_approximation_bounds_2 1 (theta_linear_map α * root_system_parameters (ad D.L _ Z) s) 1 → ∃ γ ∈ D.tag_of 3, ∃ β ∈ A, α * α₀ = frobenius_lift_framework.map_int_to_rat γ.1 * β := by
  classical
  obtain ⟨e1, c, e2, g_inverse_lipschitz⟩ := nilpotent_exp_properties nil
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max ‖lam‖ ‖h_poly_witness‖) (adic_norm_subgroup_structure.height_one_inv_le_two (l := l))
  refine ⟨c + k * (2 * D.n) + 1, fun B η p p1 => ?_⟩
  have block_index_injection : ∀ s, root_system_parameters (ad D.L _ Z) s * root_system_parameters (ad D.L _ Z) (-s) = 1 := fun s => by rw [exp_addition_formula nil, add_neg_cancel, complex_exponential_at_zero_equals_one]
  have ei' := fun s => mul_eq_one_comm.1 (block_index_injection s)
  have h_card_sum_bound := pow_mem cl (2 * D.n * B)
  have h_pow_mul_eq_one := pow_mul_pow_eq_one (2 * D.n * B) i
  have h_lambda_nonzero := fun v u => fixed_vector_pow_mulVec (f v u).1 (2 * D.n * B)
  have fin_basis := norm_power_bound_e7_padic_matrix_and_dense_action (max_lt_iff.1 hk).1.le (2 * D.n * B)
  have h_norm_power_bound := norm_power_bound_e7_padic_matrix_and_dense_action (max_lt_iff.1 hk).2.le (2 * D.n * B)
  generalize lam ^ (2 * D.n * B) = Λ at h_card_sum_bound h_pow_mul_eq_one h_lambda_nonzero fin_basis
  generalize h_poly_witness ^ (2 * D.n * B) = Λ' at h_pow_mul_eq_one h_norm_power_bound
  have lie_subalgebra_construction : ∀ a g b : sq_matrix D.n ℚ_[l], a * g * b = 1 → {x | ‖a * x * b - 1‖ < η} ∈ 𝓝 g := fun a g b e =>
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (show ‖a * g * b - 1‖ < η by rwa [e, sub_self, norm_zero])
  obtain ⟨α₀, a1, a2⟩ := closure_membership_forward h_card_sum_bound ((biInter_finset_mem (Finset.range (l ^ (B + c)))).2 fun (j : ℕ) _ => lie_subalgebra_construction (root_system_parameters (ad D.L _ Z) (-(j / l ^ B))) Λ
    (Λ' * root_system_parameters (ad D.L _ Z) (j / l ^ B)) (by rw [mul_assoc, ← mul_assoc Λ, h_pow_mul_eq_one, one_mul, ei']))
  replace a2 := Set.mem_iInter₂.1 a2
  choose β bound_iterated k_leq_R_bound using fun s => closure_membership_forward (tendsto_pow_zero_of_eps (ad_smul_linear_bilinear_symplectic_bounds (L := D.L) (-s) Z ▸ property_B_monotone_in_R D l M (-s • Z) implies_E M0 o.distance_bound_for_approximants_probabilistic_independence_bounds (ad_smul_linear_bilinear_symplectic_bounds (L := D.L) (-s) Z ▸
    nil.smul _))) (lie_subalgebra_construction 1 _ (root_system_parameters (ad D.L _ Z) s) (by rw [one_mul, ei']))
  simp only [Set.mem_setOf_eq, one_mul] at a2 k_leq_R_bound
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ x y : sq_matrix D.n ℚ_[l], ‖x‖ ≤ l ^ (c * (B + 1)) → ‖y‖ ≤ (l ^ k) ^ (2 * D.n * B) →
      ‖x‖ * ‖y‖ ≤ l ^ ((c + k * (2 * D.n) + 1) * (B + 1)) := fun x y u v => (mul_le_mul u v (norm_nonneg _) (by positivity)).trans (by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (adic_norm_subgroup_structure.height_one_inv_le_two (l := l)).le (by nlinarith [Nat.zero_le (k * D.n)]))
  refine ⟨α₀, ?_, (Finset.range (l ^ (B + c))).image fun j : ℕ => β (j / l ^ B) * α₀, Finset.card_image_le.trans
    ((Finset.card_range _).trans_le (Nat.pow_le_pow_right adic_norm_subgroup_structure.one_le_pow_2 (by nlinarith [Nat.zero_le (k * D.n), Nat.zero_le (k * D.n * B)]))),
    fun _ u => ?_, fun s α u v w => ?_⟩
  · have := a2 0 (Finset.mem_range.2 (one_le_pow_2 _))
    rw [Nat.cast_zero, zero_div, neg_zero, complex_exponential_at_zero_equals_one, one_mul, mul_one] at this
    obtain ⟨κ', j, q, q', -⟩ := K_analytic_inv p1 this
    have f1 : Λ * (1 - ε) = 1 - ε := ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans (h_lambda_nonzero _ (by
      rw [mulVec_mulVec, mul_sub, mul_one, o.pl.1.1, sub_self, zero_mulVec]))
    have e : le_pow_base_bound _ α₀ * Λ' * (1 - ε) = (1 - ε) * le_pow_base_bound _ α₀ := by
      rw [o.mapped_G_satisfies_condition a1, mul_assoc]
      exact congrArg _ ((congrArg _ f1).symm.trans (by rw [← mul_assoc, mul_eq_one_comm.1 h_pow_mul_eq_one, one_mul]))
    have e' : κ' * _ * le_pow_base_bound ℚ_[l] α₀⁻¹ = κ' * _ * le_pow_base_bound ℚ_[l] α₀⁻¹ := congrArg (κ' * · * le_pow_base_bound ℚ_[l] α₀⁻¹) e
    rw [← mul_assoc κ', mul_eq_one_comm.1 j, one_mul, mul_assoc κ', mul_assoc (1 - ε), ← map_mul,
      mul_nonsing_inv _ a1.2.1.choose_spec.2.1.isUnit, map_one, mul_one] at e'
    exact (adic_norm_subgroup_structure.membership_iff_norm_conditions o.pl).2 ⟨a1, (congrArg norm e).ge.trans (norm_mul_le_one q (adic_norm_subgroup_structure.fin_castAdd_ne_natAdd o.pl)), (congrArg norm e').trans_le (norm_mul_le_one q' (adic_norm_subgroup_structure.fin_castAdd_ne_natAdd o.pl))⟩
  · obtain ⟨j, u', rfl⟩ := Finset.mem_image.1 u
    clear u
    have block_extract_lower_right : ‖(j : ℚ_[l]) / l ^ B‖ ≤ l ^ B := by
      rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (norm_natCast_le_one _ j)
    have noetherian_implies_factorization_opaque := norm_mul_close_to_one p1 (k_leq_R_bound (j / l ^ B)) (a2 j u')
    have m := adic_norm_subgroup_structure.product_closed_in (bound_iterated (j / l ^ B)) a1
    generalize (j : ℚ_[l]) / l ^ B = s at block_extract_lower_right noetherian_implies_factorization_opaque m
    obtain ⟨κ', pair_element, q, q', -⟩ := K_analytic_inv p1 noetherian_implies_factorization_opaque
    have e : le_pow_base_bound _ (β s * α₀) = le_pow_base_bound _ (β s) * root_system_parameters (ad D.L ℚ_[l] Z) s * (root_system_parameters (ad D.L ℚ_[l] Z) (-s) * le_pow_base_bound _ α₀ * (Λ' * root_system_parameters (ad D.L _ Z) s)) * (root_system_parameters (ad D.L ℚ_[l] Z) (-s) * Λ) := by
      simp only [map_mul, mul_assoc, ← mul_assoc (root_system_parameters (ad D.L ℚ_[l] Z) s), block_index_injection, one_mul, mul_eq_one_comm.1 h_pow_mul_eq_one, mul_one]
    refine ⟨m, (adic_norm_subgroup_structure.membership_char_q_scaled m).2 ⟨?_, ?_⟩, -s, _, (norm_neg s).trans_le block_extract_lower_right, noetherian_implies_factorization_opaque, e, fun v z => by
      rw [e, ← mulVec_mulVec, ← mulVec_mulVec v, h_lambda_nonzero v z, e1 _ v (f v z).2]⟩
    · exact e ▸ (coordinate_cell q _).trans ((norm_mul_le _ _).trans (extract_witness_from_existential_bounded_field_degree_framework _ _ (g_inverse_lipschitz B _ ((norm_neg s).trans_le block_extract_lower_right)) fin_basis))
    · rw [matrix_inverse_via_lattice_product (g := Λ' * root_system_parameters (ad D.L _ Z) s * κ') m.2.1.choose_spec.2.1 (by
        rw [e, mul_assoc, mul_assoc _ Λ, mul_assoc Λ', ← mul_assoc Λ, h_pow_mul_eq_one, one_mul, ← mul_assoc (root_system_parameters (ad D.L ℚ_[l] Z) (-s)) _ κ', ei', one_mul, pair_element])]
      exact (fiber_norm_scaling q' _).trans ((norm_mul_le _ _).trans ((mul_comm _ _).trans_le (extract_witness_from_existential_bounded_field_degree_framework _ _ (g_inverse_lipschitz B _ block_extract_lower_right) h_norm_power_bound)))
  · obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ := scaled_product_sum B c v
    obtain ⟨κ', pair_element, -, -, q⟩ := K_analytic_inv le_rfl ((k_leq_R_bound (j / l ^ B)).trans_le p1)
    have d := (bound_iterated (j / l ^ B)).2.1.choose_spec.2.1
    have := norm_mul_close_to_one le_rfl (norm_mul_close_to_one le_rfl ((matrix_norm_lt_iff_entries_lt one_pos).2 w) (e2 _ delta_eq_difference)) q
    rw [mul_assoc (theta_linear_map α), exp_addition_formula nil, add_sub_cancel, mul_assoc, ← matrix_inverse_via_lattice_product d ((mul_assoc _ _ _).symm.trans pair_element)] at this
    obtain ⟨γ, g1, g2⟩ := (adic_norm_subgroup_structure.norm_embedding_approx_iff_existence (a := 1) o.distance_bound_for_approximants_probabilistic_independence_bounds (adic_norm_subgroup_structure.product_closed_in u (adic_norm_subgroup_structure.inverse_closed_in (bound_iterated (j / l ^ B))))).1 ((nat_le_pow_T (by positivity)).2 fun a b => by
      rw [pow_one, ← _root_.zpow_neg_one (l : ℝ), Padic.norm_le_pow_iff_norm_lt_pow_add_one, neg_add_cancel, zpow_zero, map_mul]
      exact (matrix_norm_lt_iff_entries_lt one_pos).1 this a b)
    refine ⟨γ, p_adic_complete_regular.set_antitone_in_M (by rwa [pow_one]) g1, _, Finset.mem_image_of_mem _ delta_x_expansion_sum, ?_⟩
    rw [show frobenius_lift_framework.map_int_to_rat γ.1 = _ from g2, mul_assoc, ← mul_assoc _ _ α₀, nonsing_inv_mul _ d.isUnit, one_mul]
end almost_complex_lattice_automorphic.E7
