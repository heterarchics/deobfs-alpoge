import Proofs.adjoint_annihilation_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.galois_sum_bound_prop
open Matrix NumberField Module L weight_decomposition_proximity.padic_centralizer_bound B Filter Topology
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure matrix_reduction_relation)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map transfer_relation_at_N discriminant_log_bound_frobenius_height_conjectures hypotheses_implies_contradiction)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open lie_adjugation_intertwining.R (condition_k_monotone_in_k abs_le_mul_height_one triangle_inequality_gsm span_le_iff map_le_map_mulVecLin bracket_span_closure set_Q_membership rational_matrix_complexification_compat col_mulVec_multiplicative rational_matrix_fixed_by_sigma)
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness p_adic_val)
open almost_complex_lattice_automorphic.LT (rational_to_complex_matrix_embedding ad_rational_lift ad_product_commutes_with_embedding)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open scoped IntermediateField
section
section
variable {k k' : vector_field_and_frame_conditions} {r r' : ℕ}
theorem divisibility_mul_sup (a : ramification_controlled_set r (bounded_chart_structure k)) (b : ramification_controlled_set r' (bounded_chart_structure k')) : ramification_controlled_set (r * r') (bounded_chart_structure (k ⊔ k')) := fun q O σ p n v i =>
  fixing_subgroup_membership.2 (sup_le (a := k) (b := k') (c := (RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ)).toIntermediateField (map_ratCast σ))
    (fixing_subgroup_membership.1 (congruence_subgroup_div_mono a (dvd_mul_right _ _) q O σ p n v i)) (fixing_subgroup_membership.1 (congruence_subgroup_div_mono b (dvd_mul_left _ _) q O σ p n v i)))
theorem count_ones_le_card {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {y} {R : galois_representation_structure_valuation_integrality_spectral C k y} {σ τ} (h : R.differential_matrix_data r σ τ) (d : r' ∣ r) : R.differential_matrix_data r' σ τ := congruence_iff_in_kernel.2 (lower_monotone_in_level d (congruence_iff_in_kernel.1 h))
theorem c0_prime_bound (k : vector_field_and_frame_conditions) {η : ℝ} (h : 0 ≤ η) : 2 ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by positivity)
end
variable {S : zeta_measure_structure} (auxiliary_complex_matrix_G_result : discriminant_log_bound_frobenius_height_conjectures S) (galois_discriminant_cond : galois_discriminant_condition)
include auxiliary_complex_matrix_G_result galois_discriminant_cond
theorem lift_to_extended_index (D : data_bundle_almost_complex_lattice_automorphic) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) : ∃ c : ℕ, ∀ {y k η}, (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η →
    ∃ (k₀ : vector_field_and_frame_conditions) (r : ℕ), k₀ ≤ k ⊔ ℚ⟮ζ⟯ ∧ ζ ∈ k₀ ∧ (S.C D).monotone_predicate_le k₀ y ∧ (S.C D).bounded_growth_embeddings k₀ y (finrank ℚ k * η) ∧ 0 < r ∧ ramification_controlled_set r (bounded_chart_structure k₀) ∧
      Real.log r ≤ (finrank ℚ k + η + 2) ^ c := by
  obtain ⟨c, h⟩ := auxiliary_complex_matrix_G_result D
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  obtain ⟨r, height_zero_real, u⟩ := exists_positive_level_congruence galois_discriminant_cond ℚ⟮ζ⟯
  refine ⟨c + r + 1, fun {y k η} i o => ?_⟩
  obtain ⟨k₀, _, l, i', o', b⟩ := h y k η i o
  have d0 := Int.natAbs_pos.2 (discr_ne_zero k₀)
  exact ⟨k₀ ⊔ ℚ⟮ζ⟯, _, sup_le_sup_right l _, le_sup_right (a := k₀) (IntermediateField.mem_adjoin_simple_self ℚ ζ),
    condition_k_monotone_in_k i' le_sup_left inferInstance, abs_le_mul_height_one o' le_sup_left le_rfl, mul_pos d0 height_zero_real, divisibility_mul_sup (galois_discriminant_cond k₀).2 u,
    limit_commutator_implies_centralization (c0_prime_bound k o.1) d0 height_zero_real (by rwa [Nat.cast_natAbs, Int.cast_abs]) (log_le_power (c0_prime_bound k o.1) r)⟩
variable (mk : galois_representation_existence) (one_point_to_k : weight_decomposition_proximity.uniform_bounded_prime_existence)
include mk one_point_to_k
theorem analytic_composition_step (auxiliary_result_B : uniform_bounded_prime_existence S) (hypothesis_extension_implies_conclusion : bounded_conductor_existence S) {D U₀ D' h_u0_property} (s : Top.good_subspace_with_prime_rank D U₀) (s' : Top.good_subspace_with_prime_rank D' h_u0_property) (a : ℕ) {n₀ : ℕ} (n0 : 0 < n₀) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ n₀ ∣ N₀ ∧ ∃ c : ℕ, ∀ y ∈ real_span_lie U₀, ∀ y' ∈ real_span_lie h_u0_property, ∀ k η (k₁ : vector_field_and_frame_conditions) (r₁ : ℕ), (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η →
    (S.C D').monotone_predicate_le k y' → (S.C D').bounded_growth_embeddings k y' η → FiniteDimensional ℚ k₁ → ramification_controlled_set r₁ (bounded_chart_structure k₁) →
    ∃ (k' : vector_field_and_frame_conditions) (R : galois_representation_structure_valuation_integrality_spectral (S.C D) k' y) (R' : galois_representation_structure_valuation_integrality_spectral (S.C D') k' y'), k₁ ≤ k' ∧ (S.C D).monotone_predicate_le k' y ∧ ∀ (N r : ℕ) (Y : ℝ),
      ∀ τ ∈ K R N₀ ⊓ K R' N₀, 0 < N → 0 < r → r₁ ∣ r → finrank ℚ k + η + 2 ≤ Y → finrank ℚ ↥(k ⊔ k₁) ≤ Y ^ a → N ≤ Y →
      Real.log r ≤ Y ^ a → ∃ (p : ℕ) (v : rule_entry p) (d d' : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, diophantine_valuation_approximation.has_relatively_compact_range v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.differential_matrix_data N σ τ ∧
        R.equidistribution_structure σ p d ∧ R'.equidistribution_structure σ p d' ∧ (p + (d + d') : ℝ) ≤ Y ^ c := by
  obtain ⟨c₁, N₁, ζ, n1, az, h₁⟩ := hypothesis_extension_implies_conclusion D U₀ s
  obtain ⟨c₂, N₂, ζ', shift_two, h_az_mem_union, h₂⟩ := hypothesis_extension_implies_conclusion D' h_u0_property s'
  obtain ⟨b₁, g₁⟩ := lift_to_extended_index auxiliary_complex_matrix_G_result galois_discriminant_cond D az
  obtain ⟨b₂, g₂⟩ := lift_to_extended_index auxiliary_complex_matrix_G_result galois_discriminant_cond D' h_az_mem_union
  obtain ⟨c, h⟩ := auxiliary_result_B D D' (square_root_field_closure_result s) (square_root_field_closure_result s')
  obtain ⟨w⟩ := (one_point_to_k 3).1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  have := IntermediateField.adjoin.finiteDimensional h_az_mem_union.isIntegral
  refine ⟨9 * n₀ * (N₁ * N₂), by positivity, (dvd_mul_left _ _).mul_right _, ?_⟩
  constructor
  intro y hy y' hy' k η k₁ r₁ i o i' o' f u
  obtain ⟨k₀, t, l, z, j, q, t0, tau_scales_unit_v, monomial_eval_polynomial_representation_degree⟩ := g₁ i o
  obtain ⟨k₀', t', l', z', j', q', h_t_nonneg, h_eqn, bt'⟩ := g₂ i' o'
  obtain ⟨_, _, _⟩ := And.intro i.2.1 (And.intro j.2.1 j'.2.1)
  have m : k₀ ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_left.trans le_sup_left
  have m' : k₀' ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_right.trans le_sup_left
  replace j := condition_k_monotone_in_k j m inferInstance
  replace j' := condition_k_monotone_in_k j' m' inferInstance
  replace q := abs_le_mul_height_one q m le_rfl
  replace q' := abs_le_mul_height_one q' m' le_rfl
  obtain ⟨R⟩ := mk _ _ _ _ j
  obtain ⟨R'⟩ := mk _ _ _ _ j'
  obtain ⟨r₂, height_zero_real, commutator_x, n⟩ := h₁ y hy _ _ R j q (m z)
  obtain ⟨r₂', rho_preserves_integral_subring, br', n'⟩ := h₂ y' hy' _ _ R' j' q' (m' z')
  refine ⟨_, R, R', le_sup_right, j, fun N r Y τ g triangular_action_conditions r1 dvd_map x derive_transcendence_axioms_from_chain bN left_right_mul => ?_⟩
  obtain ⟨p, v, σ, cp, e, p_is_nonunit, top_level_sigma_equals_base, tp', cn, h_char_coeff, bp⟩ := h y y' _ _ R R' w.κ (N * (9 * n₀ * (N₁ * N₂))) (t * t' * r * (r₂ * r₂')) τ j q j' q'
    (by positivity) (by positivity) (congruence_subgroup_div_mono (divisibility_mul_sup (divisibility_mul_sup tau_scales_unit_v h_eqn) u) ((mul_dvd_mul_left _ dvd_map).mul_right _))
    (lower_monotone_in_level ((dvd_mul_right _ _).mul_right _) g.1) (lower_monotone_in_level ((dvd_mul_right _ _).mul_right _) g.2)
  have G := congruence_trans (count_ones_le_card cn (dvd_mul_left _ _)) g.1
  have G' := congruence_trans (count_ones_le_card h_char_coeff (dvd_mul_left _ _)) g.2
  obtain ⟨d, extract_witness_from_existential_bounded_field_degree_framework, upper_triangular_forces_zero_column⟩ := n p v σ _ cp e (fun a => p_is_nonunit ((a.mul_right _).mul_left _)) (count_ones_le_card G ((dvd_mul_right _ _).mul_left _)) top_level_sigma_equals_base
  obtain ⟨d', compact_uniform_bound_adjoint_nilpotent_bilinear, h_nilpotent_bound⟩ := n' p v σ _ cp e (fun a => p_is_nonunit ((a.mul_left _).mul_left _)) (count_ones_le_card G' ((dvd_mul_left _ _).mul_left _)) tp'
  refine ⟨p, v, d, d', σ, ⟨G, G'⟩, cp, e, fun a => p_is_nonunit ((a.mul_left _).mul_right _), count_ones_le_card cn (dvd_mul_right _ _), upper_triangular_forces_zero_column, h_nilpotent_bound, ?_⟩
  have eta_pos := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have homogeneous_valuation_norm_bounds := (c0_prime_bound k eta_pos).trans x
  have e1 := big_O_add homogeneous_valuation_norm_bounds (le_trans (a := (finrank ℚ ↥(k₀ ⊔ k₀' ⊔ k₁) : ℝ)) (by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (sup_le (sup_le (l.trans (sup_le_sup le_sup_left le_sup_left))
      (l'.trans (sup_le_sup le_sup_left le_sup_right))) (le_sup_right.trans le_sup_left))).trans (IntermediateField.finrank_sup_le _ _))
    (big_O_mul homogeneous_valuation_norm_bounds derive_transcendence_axioms_from_chain (nat_cast_le_X_pow homogeneous_valuation_norm_bounds (finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮ζ'⟯))))) (big_O_mul homogeneous_valuation_norm_bounds (poly_q_is (a := finrank ℚ k) (by linarith)) (poly_q_is (a := η) (by linarith)))
  have e2 := big_O_add homogeneous_valuation_norm_bounds e1 (poly_q_is homogeneous_valuation_norm_bounds)
  have g_inverse_lipschitz := bp.trans (big_O_pow (big_O_add homogeneous_valuation_norm_bounds (big_O_add homogeneous_valuation_norm_bounds (big_O_add homogeneous_valuation_norm_bounds e1 ((Nat.cast_mul _ _).trans_le (big_O_mul homogeneous_valuation_norm_bounds (poly_q_is bN) (nat_cast_le_X_pow homogeneous_valuation_norm_bounds _)))) (limit_commutator_implies_centralization homogeneous_valuation_norm_bounds (by positivity)
    (by positivity) (limit_commutator_implies_centralization homogeneous_valuation_norm_bounds (by positivity) r1 (limit_commutator_implies_centralization homogeneous_valuation_norm_bounds t0 h_t_nonneg (monomial_eval_polynomial_representation_degree.trans (big_O_pow (poly_q_is x) _)) (bt'.trans (big_O_pow (poly_q_is x) _))) left_right_mul)
      (limit_commutator_implies_centralization homogeneous_valuation_norm_bounds height_zero_real rho_preserves_integral_subring (commutator_x.trans (big_O_pow e2 _)) (br'.trans (big_O_pow e2 _))))) (poly_q_is homogeneous_valuation_norm_bounds)) c)
  exact big_O_add homogeneous_valuation_norm_bounds g_inverse_lipschitz (big_O_add homogeneous_valuation_norm_bounds (le_trans (by exact_mod_cast extract_witness_from_existential_bounded_field_degree_framework) (big_O_pow g_inverse_lipschitz c₁)) (le_trans (by exact_mod_cast compact_uniform_bound_adjoint_nilpotent_bilinear) (big_O_pow g_inverse_lipschitz c₂)))
theorem height_one_real (existence_of_commuting_projection : algebraic_structure_statement) (bounded_search_existence : refinement_existence) (log : p_adic_log_spectrum_bound) (le_H_plus_one_times_pi : F.gram_matrix_determinant) : bounded_communicator_or_core_implication S := fun ty auxiliary_result_B hypothesis_extension_implies_conclusion D U₀ s => by
  obtain ⟨N₀, -, -, c, h⟩ := analytic_composition_step auxiliary_complex_matrix_G_result galois_discriminant_cond mk one_point_to_k auxiliary_result_B hypothesis_extension_implies_conclusion s s 1 one_pos
  obtain ⟨b, index_three, pj⟩ := existence_of_commuting_projection D
  constructor
  intro y hy k η U i o e
  obtain ⟨k', R, R', -, -, f⟩ := h y hy y hy k η ⊥ 1 i o i o inferInstance fun q O σ _ _ _ _ => fixing_subgroup_membership.2 fun a u => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 u
    exact map_ratCast σ q
  have eta_pos := o.1
  have x := c0_prime_bound k eta_pos
  rw [sup_bot_eq] at f
  obtain ⟨p, v, d, d₁, σ, -, -, -, -, -, upper_triangular_forces_zero_column, -, bp⟩ := f 1 1 _ 1 (one_mem _) one_pos one_pos dvd_rfl le_rfl (poly_q_is (by linarith))
    (by push_cast; linarith) (log_le_power x 1)
  have p0 : (0 : ℝ) ≤ p := p.cast_nonneg
  obtain ⟨p', v', d', d₂, σ', -, -, -, p_is_nonunit, -, h_nilpotent_bound, -, bp'⟩ := f 1 p (finrank ℚ k + η + 2 + p) 1 (one_mem _) one_pos v.hp.1.pos (one_dvd _)
    (by linarith) (poly_q_is (by linarith)) (by push_cast; linarith) (poly_q_is ((Real.log_le_self p0).trans (by linarith)))
  have t := (bounded_search_existence D U y e.1).1
  obtain ⟨⟨N, bounded_of_succ⟩, dp, -⟩ := le_H_plus_one_times_pi D _ y t.1
  obtain ⟨P, hP⟩ := (dp N).1 bounded_of_succ
  have triangular_action_conditions : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 bounded_of_succ.1.ne'
  have key : ∀ {p d : ℕ} (d' : ℕ) {σ} (l : ℕ) [Fact l.Prime], R.equidistribution_structure σ p d → l ≠ p → lifting_condition_integrality_embedding_bounded (p_adic_val l) ‖((N : ℚ) : ℚ_[l])‖
      ((((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • map_int_to_rat P).map (Rat.castHom _)) := fun {p d} d' σ l _ upper_triangular_forces_zero_column a i j => by
    obtain ⟨w⟩ := (one_point_to_k l).1
    obtain ⟨A, hA⟩ := (log _ _ l _ ⟨_, D.mem⟩ (preserves_mem R l σ)).1
    have := pj U y _ w.toVal d N P t (ty D U y e).1 ((upper_triangular_forces_zero_column.2 l w A a hA).2 U e) (upper_triangular_forces_zero_column.2 l w A a hA).1 hP i j
    rw [← map_natCast w.κ N, w.nm, Matrix.smul_apply, map_apply, ← map_natCast w.κ, ← map_intCast w.κ, smul_eq_mul, ← map_mul, w.nm] at this
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[l] (d' ^ 2))).trans
      (this.trans_eq (by simp)))
    rw [← norm_mul]
    change ‖(((b * d ^ 2 * d' ^ 2 : ℕ) * (P i j : ℚ) : ℚ) : ℚ_[l])‖ = _
    congr 1; push_cast; ring
  obtain ⟨A, hA⟩ := (bilinear_intertwine_iff_adjoint (A := ((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • map_int_to_rat P) N triangular_action_conditions fun _ => rfl).1 fun l => by
    by_cases a : l.1 = p
    · exact mul_right_comm b (d' ^ 2) _ ▸ key d l h_nilpotent_bound fun a' => p_is_nonunit (a' ▸ a ▸ dvd_rfl)
    · exact key d' l upper_triangular_forces_zero_column a
  have := upper_triangular_forces_zero_column.1
  have := h_nilpotent_bound.1
  refine ⟨b * d ^ 2 * d' ^ 2, bounded_integer_bound (by positivity) (_ / N) (div_mul_cancel₀ _ triangular_action_conditions) fun a => ⟨_, A *ᵥ a, ?_, hP.2 a⟩, ?_⟩
  · rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ triangular_action_conditions, bounded_lattice_approximation.embedding_mul_vec, bounded_lattice_approximation.embedding_mul_vec, ← smul_mulVec, ← smul_mulVec, hA]; rfl
  have u : ∀ a b c : ℕ, (a : ℝ) ≤ a + (b + c) ∧ (b : ℝ) ≤ a + (b + c) := fun a b c => by
    exact_mod_cast (by omega : a ≤ a + (b + c) ∧ b ≤ a + (b + c))
  push_cast
  exact big_O_mul x (big_O_mul x (nat_cast_le_X_pow x b) (big_O_pow ((u ..).2.trans bp) 2)) (big_O_pow (((u ..).2.trans bp').trans (big_O_pow (big_O_add x (poly_q_is le_rfl) ((u ..).1.trans bp)) c)) 2)
end
open weight_decomposition_proximity.structure_good_function (matrix_entrywise_analytic_analytic_matrix_implicit_function approx_matrix_int_cast span_rational_lattice_le_submodule) in
theorem p_module_equiv_scalar_compat {n n' l : ℕ} [Fact l.Prime] {g : sq_matrix n ℚ_[l]} {g' : sq_matrix n' ℚ_[l]} {u u' U β} (h : matrix_entrywise_analytic_analytic_matrix_implicit_function g u) (h' : matrix_entrywise_analytic_analytic_matrix_implicit_function g' u')
    (k : transfer_structure_congruence.matrix_congruence_compatibility u u' U β β) : ∀ a ∈ U, g' *ᵥ option_elim_nat (β *ᵥ a) = mod_p_map β *ᵥ g *ᵥ option_elim_nat a := fun a m => by
  obtain ⟨d, A, B, d0, a1, a2, e⟩ := k
  have q : ∀ {A : Matrix _ _ ℤ}, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β → weight_decomposition_proximity.matrix_int_cast ℚ_[l] A = (d : ℚ_[l]) • mod_p_map β := fun e =>
    Matrix.ext fun i j => by simpa [weight_decomposition_proximity.matrix_int_cast, mod_p_map] using congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun₂ e i j)
  have : (g' * weight_decomposition_proximity.matrix_int_cast ℚ_[l] A) *ᵥ option_elim_nat a = (weight_decomposition_proximity.matrix_int_cast ℚ_[l] B * g) *ᵥ option_elim_nat a := span_rational_lattice_le_submodule (P := (mulVecLin _).eqLocus (mulVecLin _)) (fun a m => funext fun i =>
    ((h'.mul (approx_matrix_int_cast A)).fin_enum_to_poly_ring a i).eq (((approx_matrix_int_cast B).mul h).fin_enum_to_poly_ring a i) fun N p => by simpa [sub_mulVec] using e N p a m i)
      (Submodule.subset_span ⟨a, m, rfl⟩)
  rw [q a1, q a2, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact (congrArg (g' *ᵥ ·) (weight_decomposition_proximity.padic_centralizer_bound.matrix_vec_mul_map_commutes (Rat.castHom ℚ_[l]) β a)).trans
    (smul_right_injective _ (Nat.cast_ne_zero (R := ℚ_[l]).2 d0.ne') this)
theorem padic_embedding_into_complex {S : zeta_measure_structure} (auxiliary_complex_matrix_G_result : discriminant_log_bound_frobenius_height_conjectures S) (galois_discriminant_cond : galois_discriminant_condition) (mk : galois_representation_existence) (one_point_to_k : weight_decomposition_proximity.uniform_bounded_prime_existence) (combine_tori : hypotheses_implies_contradiction) : hypothesis_chain_implies_final S := by
  intro auxiliary_result_B hypothesis_extension_implies_conclusion fixed_point_transfer diophantine_property_transfer gcd_in_span_bound out f D U₀ D' h_u0_property s cr s'
  obtain ⟨a, n₀, n0, span_of_algebra_map_image⟩ := fixed_point_transfer D U₀ s cr
  obtain ⟨N₀, triangular_action_conditions, dvd_map, c, h⟩ := analytic_composition_step auxiliary_complex_matrix_G_result galois_discriminant_cond mk one_point_to_k auxiliary_result_B hypothesis_extension_implies_conclusion s s' (1 * a + (1 + 1 + 1) + 1) n0
  obtain ⟨_, st⟩ := diophantine_property_transfer D
  obtain ⟨b, col_dot_symm⟩ := gcd_in_span_bound f D
  obtain ⟨o, main_composite_vanishing_transfer⟩ := out D' D
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  obtain ⟨e₀, de⟩ := combine_tori ((1 + (g + 1) + 1) * b)
  constructor
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ iterated_power_tower_bounded_height_finiteness lo F _ r main_upper_bound_expression height_zero_real
  obtain ⟨r₁, k₁, r1, commutator_x, f1, derive_transcendence_axioms_from_chain, u, pl⟩ := span_of_algebra_map_image y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, upper_triangular_forces_zero_column⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have eta_pos := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e_base_sequence : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have choice_q_H_pi_bound : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have homogeneous_valuation_norm_bounds : 2 ≤ Y := by linarith
  have construct_submodule_family : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, local_data_structure_local_embedding_approximation_2 R U t e F N τ → ∃ (p : ℕ) (v : rule_entry p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ good_data_existence (S.C D) y U t v E x w 𝔱 δ₀ ∧ good_eta_pair D.L e (etale_and_subring e 𝔱) F ∧ R'.equidistribution_structure σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := poly_q_is (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, p_is_nonunit, cn, n1, shift_two, bp⟩ := upper_triangular_forces_zero_column N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos height_zero_real cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast derive_transcendence_axioms_from_chain) (big_O_mul Z (nat_cast_le_X_pow Z a) (poly_q_is (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (limit_commutator_implies_centralization Z r1 (mul_pos height_zero_real cl.1) (commutator_x.trans (big_O_pow X a))
          (limit_commutator_implies_centralization Z height_zero_real cl.1 (poly_q_is (by linarith)) (poly_q_is ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, conditional_select, factorial_bound_le⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) p_is_nonunit) (lower_monotone_in_level dvd_map G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => p_is_nonunit ((a.mul_right _).mul_left _), conditional_select,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => p_is_nonunit ((a.mul_left _).mul_left _)) cn conditional_select, shift_two, le_trans (by linarith)
        (hg ▸ big_O_add Z bp (factorial_bound_le.trans (big_O_pow (big_O_add Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, local_data_structure_local_embedding_approximation_2 R U t e F N τ) Y homogeneous_valuation_norm_bounds (st k' y R U t B j gp e F _ iterated_power_tower_bounded_height_finiteness.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (K_R_index_bound R triangular_action_conditions).1 (K_R_index_bound R' triangular_action_conditions).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, conditional_select, triple_y_one_one_y_inv, -, bp⟩ := construct_submodule_family N τ m cl
    obtain ⟨N', h_in_closure_2, bN⟩ := col_dot_symm k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ iterated_power_tower_bounded_height_finiteness.fac.1 main_upper_bound_expression ev conditional_select triple_y_one_one_y_inv
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have m_divisible_by_three := Real.log_natCast_nonneg N
    have choice_cp_log_q_bound := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have le_H_plus_one_times_pi : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have choice_H_plus_one_le_2_b := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, h_in_closure_2⟩, bN.trans (big_O_pow (le_trans (by linarith) (big_O_add Z (poly_q_is le_rfl)
      (choice_H_plus_one_le_2_b.trans (big_O_mul Z (nat_cast_le_X_pow Z g) (poly_q_is le_H_plus_one_times_pi) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, p_is_nonunit, conditional_select, triple_y_one_one_y_inv, shift_two, bp⟩ := construct_submodule_family N τ m cl
  have := i.2.1
  have := product_sum_eval k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((galois_discriminant_cond k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (big_O_pow (big_O_add homogeneous_valuation_norm_bounds (poly_q_is le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, p_is_nonunit, ?_, main_composite_vanishing_transfer k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex iterated_power_tower_bounded_height_finiteness ev conditional_select triple_y_one_one_y_inv shift_two m0
    fun l _ z => ?_⟩
  · push_cast
    exact big_O_add homogeneous_valuation_norm_bounds ((le_add_of_nonneg_right (by positivity)).trans bp) (big_O_pow ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact p_module_equiv_scalar_compat (abs_bound R a) (abs_bound R' a') (lo _ γ γ' (fixing_subgroup_membership.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
end almost_complex_lattice_automorphic.valuation_integrality_spectral.galois_sum_bound_prop
