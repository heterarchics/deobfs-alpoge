import Proofs.big_o_matrix_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.B
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {S : zeta_measure_structure}
theorem square_root_field_closure_result {D : data_bundle_almost_complex_lattice_automorphic} {U₀} (h : Top.good_subspace_with_prime_rank D U₀) : Top.is_zero_or_monomial D := let ⟨E, p, a, _⟩ := h.2; ⟨E, p, a⟩
theorem factorial_divisibility_implies_bound {p c r : ℕ} (v : rule_entry p) (h : ¬ p ∣ r) (d : c.factorial ∣ r) : c < p :=
  not_le.1 fun a => h ((v.hp.1.dvd_factorial.2 a).trans d)
theorem main_result_B (is_evaluation_lift_propagation : arc_relation_property → bounded_conjugate_existence) (galois_discriminant_cond : galois_discriminant_condition) (dvd_map : bounded_index_subgroup_existence) (ne : spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining) (twisted_coeval_term : gaussian_lipschitz_bound) (log : p_adic_log_spectrum_bound) (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) (existence_of_l_adic_element_result : existence_of_l_adic_element) (x : Ext S) : height_comparison_inequality_valuation_integrality_spectral S := by
  intro D U₀ s y hy k η R i σ hi hh top l _ v ε τ e hτ
  obtain ⟨r₀, _, r2, tower_one_lower_bound⟩ := x.span_of_algebra_map_image.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, span_of_algebra_map_image⟩ := x.span_of_algebra_map_image.2.1 D (square_root_field_closure_result s) r₀ r2
  obtain ⟨_, h_mu_property⟩ := x.ar.2.2.2.1 D
  obtain ⟨r, height_zero_real, -, h_mu_property⟩ := h_mu_property y k η hi hh
  obtain ⟨_, st⟩ := approximate_function dvd_map ne twisted_coeval_term log centralizer_idempotent_decomp D l
  obtain ⟨_, pl⟩ := valuation_subring_from_prime_ideal_valuation_galois_descent (is_evaluation_lift_propagation x.ar.2.1) galois_discriminant_cond
  have := hi.2.1
  have p_adic_prime_nonzero := (Fact.out : l.Prime).pos
  have o : growth_bound_structure (K R (l ^ 2 * (9 * r₀)) ⊓ (bounded_chart_structure (IntermediateField.adjoin ℚ {ζ})).subgroupOf (bounded_chart_structure k)) := (K_R_satisfies_property R (by positivity)).good_map_inter
    ⟨_, IntermediateField.adjoin.finiteDimensional az.isIntegral, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2, j, a3, -, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := st R v.κ _ _ 1 (one_mem _) (inf_le_left.trans (lower_monotone_in_level (dvd_mul_right _ _))) le_rfl
    (fun g a b c => mul_mem (mul_mem a c) (inv_mem a)) (o.property_R_monotone_with_params galois_discriminant_cond)
  obtain ⟨k', _, o'⟩ := (o.good_map_inter (K_R_satisfies_property R (pow_pos p_adic_prime_nonzero j))).mono a_le_t_minus_invR_times_J_with_Q
  obtain ⟨r', r1, u⟩ := exists_positive_level_congruence galois_discriminant_cond (k ⊔ k')
  replace u := congruence_subgroup_div_mono u (dvd_mul_right r' (r * (c' + l + 3).factorial))
  obtain ⟨p, w, g, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, -⟩ := pl k N g₁ _ (a3 g₁ a1) (by positivity) ⟨k', inferInstance, o'⟩
    (fun q O σ a b c d => decomposition_group_antitone le_sup_left (u q O σ a b c d)) fun q O σ a b c d => o' σ (decomposition_group_antitone le_sup_right (u q O σ a b c d))
  have two_pow_le_ack_three := factorial_divisibility_implies_bound w card_le_two_pow_T ((dvd_mul_left _ _).mul_left _)
  obtain ⟨m1, double_poly_map⟩ := mul_mem a1 (a2 bound_iterated)
  obtain ⟨γ, mk⟩ := R.ex (g₁ * g)
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, span_of_algebra_map_image, -⟩ := span_of_algebra_map_image p w y γ k_leq_R_bound (tower_one_lower_bound y hi.1 hy) ((K_R_membership_criterion (by omega) mk).1 (lower_monotone_in_level ((dvd_mul_left _ _).mul_left _) m1))
    (by omega) (block_matrix_assembly ▸ fixing_subgroup_membership.1 double_poly_map _ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
    (h_mu_property p w (mt (fun d => (d.mul_right _).mul_left _) card_le_two_pow_T) (block_matrix_assembly ▸ fixing_subgroup_membership.1 (g₁ * g).2)) (block_matrix_assembly ▸ mk)
  have t := existence_of_l_adic_element_result D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk span_of_algebra_map_image
  obtain ⟨W, -, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, -⟩ := t l (by omega)
  obtain ⟨W', -, W_Ex_zero_if_EE_eigen, h_val_eq_max, extended_weight_root_height_bounds_3, -⟩ := t 3 (by omega)
  refine (ackermann_bound_by_A g bound_iterated ε e τ hτ).trans ?_
  rw [one_mul, ← rho_power_invariance v.κ twisted_coeval_term log (lower_monotone_in_level (dvd_mul_right _ _) m1) e (mul_pos (mul_pos c0 span_of_algebra_map_image.frob.1) one_pos), rho_power_evaluation_formula _ centralizer_idempotent_decomp w_of_EE_identity w_of_WEx_identity W_cubed_zero e,
    ← rho_power_evaluation_formula i centralizer_idempotent_decomp W_Ex_zero_if_EE_eigen h_val_eq_max extended_weight_root_height_bounds_3 e]
  exact top.2 ε e _ (pow_mem (lower_monotone_in_level (R := R) ((dvd_mul_right _ _).mul_left _) m1) _)
theorem sc_implies (x : existence_of_c_n S) {D : data_bundle_almost_complex_lattice_automorphic} (s : Top.is_zero_or_monomial D) : ∃ c : ℕ, ∀ {y k η} (R : galois_representation_structure_valuation_integrality_spectral (S.C D) k y) (N : ℕ) (X : ℝ), (S.C D).monotone_predicate_le k y →
    (S.C D).bounded_growth_embeddings k y η → 0 < N → finrank ℚ k + η + 2 ≤ X → N ≤ X ^ 4 → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ X ^ c ∧
      ∀ j, compatible_lift_data r (K R (N ^ j)) := by
  obtain ⟨c, n, h⟩ := x D s
  refine ⟨c + 4 * (n ^ 2 + 1) + 1, fun {y k η} R N X a b triangular_action_conditions p q => ?_⟩
  obtain ⟨r, height_zero_real, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (card_matrix_zmod n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos height_zero_real o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (K_R_membership_criterion (pow_pos triangular_action_conditions j) m).2 (h _ q O σ γ (pow_pos triangular_action_conditions j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, triangular_action_conditions.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (fixing_subgroup_membership.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine big_O_add (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (big_O_pow q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd triangular_action_conditions N.prod_primeFactors_dvd) _)
theorem rational_num_bound (a a' n n' b b' c : ℕ) : ∃ e : ℕ, ∀ X I d N s t t' : ℝ, 2 ≤ X → 0 ≤ I → 0 ≤ d → 0 ≤ N → 0 ≤ s + (t + t') → d ≤ X ^ 1 → N ≤ X ^ 4 →
    s ≤ X ^ 1 → t ≤ X ^ b → t' ≤ X ^ b' → I ≤ a' * (a * (N ^ n * N ^ n')) → (I * d + (s + (t + t')) + 2) ^ c ≤ X ^ e :=
  ⟨_, fun _ _ _ _ _ _ _ x _ _ _ _ d N s t t' I => big_O_pow (big_O_add x (big_O_add x (big_O_mul x (I.trans (big_O_mul x (nat_cast_le_X_pow x a') (big_O_mul x (nat_cast_le_X_pow x a)
    (big_O_mul x (big_O_pow N n) (big_O_pow N n'))))) d) (big_O_add x s (big_O_add x t t'))) (x.trans_eq (pow_one _).symm)) c⟩
theorem auxiliary_result_B (is_evaluation_lift_propagation : arc_relation_property → bounded_conjugate_existence) (galois_discriminant_cond : galois_discriminant_condition) (dvd_map : bounded_index_subgroup_existence) (ne : spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining) (twisted_coeval_term : gaussian_lipschitz_bound) (log : p_adic_log_spectrum_bound) (centralizer_idempotent_decomp : centralizer_and_idempotent_decomposition) : ext_implies_uniform_bounded_prime_existence S := fun x D D' s s' => by
  obtain ⟨a, st⟩ := approximate_function dvd_map ne twisted_coeval_term log centralizer_idempotent_decomp D 3
  obtain ⟨a', st'⟩ := approximate_function dvd_map ne twisted_coeval_term log centralizer_idempotent_decomp D' 3
  obtain ⟨b, multiplicative_theta_operator_algebra⟩ := sc_implies x.span_of_algebra_map_image.2.2.2.2.2 s
  obtain ⟨b', field_transfer_result⟩ := sc_implies x.span_of_algebra_map_image.2.2.2.2.2 s'
  obtain ⟨c, pl⟩ := valuation_subring_from_prime_ideal_valuation_galois_descent (is_evaluation_lift_propagation x.ar.2.1) galois_discriminant_cond
  refine (rational_num_bound a a' (D.n ^ 2) (D'.n ^ 2) b b' c).imp fun e h y y' k η R R' i N r g₀ h1 h2 h3 h4 triangular_action_conditions height_zero_real u m m' => ?_
  have := h1.2.1
  have eta_pos := h2.1
  have p_adic_prime_nonzero := Real.log_natCast_nonneg r
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast triangular_action_conditions
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have M0 : 0 < 3 ^ 2 * N := by positivity
  generalize hX : finrank ℚ k + η + N + Real.log r + 2 = X
  have n0_times_c0_cubed_bound : 3 ≤ X := by linarith
  have square_cubic_bound : ((3 ^ 2 * N : ℕ) : ℝ) ≤ X ^ 4 := by
    push_cast; exact big_O_mul (e := 2) (f := 2) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨t, t0, t1, t2⟩ := multiplicative_theta_operator_algebra R _ X h1 h2 M0 (by linarith) square_cubic_bound
  obtain ⟨t', sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties⟩ := field_transfer_result R' _ X h3 h4 M0 (by linarith) square_cubic_bound
  have le : K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) ≤ K R (3 ^ 2) ⊓ K R' (3 ^ 2) := inf_le_inf (lower_monotone_in_level (dvd_mul_right _ _)) (lower_monotone_in_level (dvd_mul_right _ _))
  have op := fun j => (K_R_satisfies_property R (pow_pos M0 j)).good_map_inter (K_R_satisfies_property R' (pow_pos M0 j))
  have indicator_vec : ∀ j j', j ≤ j' → 3 ^ j ∣ (3 ^ 2 * N) ^ j' := fun j j' f => pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right N) f
  obtain ⟨g₁, a1, A, a2, j, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := st R i _ _ g₀ (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) inf_le_left le
    (fun g _ x b => Subgroup.Normal.conj_mem inferInstance x b g) (Subgroup.index_inf_ne_zero (K_R_index_bound R M0).1 (K_R_index_bound R' M0).1)
  have s1 : ∀ j', K R ((3 ^ 2 * N) ^ (j + j' + 1)) ⊓ K R' ((3 ^ 2 * N) ^ (j + j' + 1)) ≤ A := fun j' => le_trans (le_inf (inf_le_inf
    (lower_monotone_in_level (dvd_pow_self _ (by omega))) (lower_monotone_in_level (dvd_pow_self _ (by omega)))) (inf_le_left.trans (lower_monotone_in_level (indicator_vec _ _ (by omega))))) ackermann_bound_by_A
  have m1 := mul_mem (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) (le a1)
  obtain ⟨g₂, bound_iterated, B, k_leq_R_bound, j', card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩ := st' R' i _ A _ m1 inf_le_right (a2.trans le) a3 (((op _).mono (s1 0)).property_R_monotone_with_params galois_discriminant_cond)
  have s2 := (le_inf (s1 j') (inf_le_right.trans (lower_monotone_in_level (indicator_vec j' _ (by omega))))).trans le_two_pow_T
  obtain ⟨p, v, g, c1, c2, abs_le_one_cases, main_result_step_three, linear_bound_coefficient⟩ := pl k B (g₀ * g₁ * g₂) (r * (t * t')) (card_le_two_pow_T _ (mul_mem m1 (le (a2 bound_iterated)))) (by positivity)
    ((op _).mono s2) (congruence_subgroup_div_mono u (dvd_mul_right _ _)) fun q O σ a b c d => s2 ⟨t2 _ q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d,
      implies_four_properties _ q O σ a (mt (fun f => (f.mul_left _).mul_left _) b) c d⟩
  have double_poly_map := mul_mem bound_iterated (k_leq_R_bound c1)
  have ad_J_is_idempotent_cubed := mul_mem m1 (le (a2 double_poly_map))
  have galois_division_valuation : g₀⁻¹ * (g₀ * g₁ * g₂ * g) ∈ K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) := by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem a1 (a2 double_poly_map)
  rw [← mul_assoc] at ad_J_is_idempotent_cubed
  refine ⟨p, v, _, c2, main_result_step_three, mt (·.mul_right _) abs_le_one_cases, ⟨ad_J_is_idempotent_cubed.1, mul_assoc _ g₂ g ▸ iterate_ack_four_le_ack_six _ double_poly_map⟩, ⟨ad_J_is_idempotent_cubed.2, poly_struct_invariance g c1⟩,
    congruence_iff_in_kernel.2 (lower_monotone_in_level (dvd_mul_left _ _) galois_division_valuation.1), congruence_iff_in_kernel.2 (lower_monotone_in_level (dvd_mul_left _ _) galois_division_valuation.2), linear_bound_coefficient.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine h X _ _ _ _ _ _ (by linarith) (by positivity) d0 (by positivity) (by positivity) (by linarith) square_cubic_bound (by linarith) t1 opaque_implication_3 ?_
  exact_mod_cast block_matrix_assembly.trans (Nat.mul_le_mul_left _ (a_le_t_minus_invR_times_J_with_Q.trans (Nat.mul_le_mul_left _
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (K_R_index_bound R M0).2 (K_R_index_bound R' M0).2)))))
end almost_complex_lattice_automorphic.valuation_integrality_spectral.B
