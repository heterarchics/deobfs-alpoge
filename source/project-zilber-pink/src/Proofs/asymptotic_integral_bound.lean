import Proofs.p_adic_eigenvalue_bounds
import Proofs.bounded_field_degree_2
import Proofs.integral_element_bounds_2
import Proofs.p_adic_condition_levels
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
open Matrix Finset almost_complex_lattice_automorphic.L
open Real (log log_pow log_le_self log_natCast_nonneg log_nonneg)
section
variable {n c c₀ q : ℕ} [Fact q.Prime] {L : structure_alt_jac n} {h : vec_2 n ℚ_[q]} {E : ℤ → sq_matrix n ℚ_[q]} {τ τ' κ κ' : sq_matrix n ℚ_[q]}
variable (H : SolutionBundle L c h E)
include H
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p N N' : ℕ} {a b g : sq_matrix D.n (contraction_like_map p)} {𝔱 : nat_le_mul_class D.n} {π : sq_matrix D.n ℚ}
theorem asymptotic_polynomial_bound_idempotent_eigenvalue_bounds (s c₁ c₂ : ℕ) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds s).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds c₁).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds c₂))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (K : ℕ) => ∀ (Z a l : ℝ) (N p : ℕ), Le Z a 1 → Le Z l 2 → Le Z p 1 → Le Z N 1 →
    (a + (p + ((p ^ s + 1) * ((3 * N * p) ^ c₁ + 1) : ℕ) * l) + 2) ^ c₂ ≤ Z ^ K :=
  ⟨_, fun _ _ _ _ _ a l p N => (((a.add (p.add ((((p.p_is_nonunit s).le_add_dup (Le.c a.1 1)).trace_JAJA ((((((Le.c a.1 3).trace_JAJA N).trace_JAJA p).p_is_nonunit c₁).le_add_dup
    (Le.c a.1 1)))).mul l))).add (Le.c a.1 2)).pow c₂).2.2⟩
variable [Fact p.Prime]
omit [Fact p.Prime] in
theorem condition_level_15_integral_bound_idempotent_eigenvalue_bounds (grp : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) (property_downward : condition_level_10_p_adic_valuation_galois_2) (adic_cover_finite_subcover : commutator_finding_property) (rat : galois_module_property) (wr : central_element_fixed_point) (property_N : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) (f1 : bilinear_form_shift_operator.solve_linear_system) (sc_implies : matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n)
    (gcd_in_span_bound : fast_growing_bounds_algebraic.bounded_field_degree_framework.matrix_analytic_at) (ch : dedekind_zeta_nonvanishing → E.arith_frob_bound_prop) : condition_level_15_integral_bound_p_adic_valuation_galois_2 := fun vector_x D C g ite_choice => by
  obtain ⟨c₀, c0, grp⟩ := grp D C g ite_choice
  obtain ⟨c1, -, property_downward⟩ := property_downward D C g ite_choice
  obtain ⟨c2, -, adic_cover_finite_subcover⟩ := adic_cover_finite_subcover D C g ite_choice
  obtain ⟨abs_le_one_cases, -, rat⟩ := rat D C g ite_choice
  obtain ⟨c, c', integral_element_factorization_bound⟩ := integral_element_factorization_bound wr property_N f1 sc_implies gcd_in_span_bound (ch vector_x) D
  obtain ⟨K₀, hK⟩ := asymptotic_polynomial_bound_idempotent_eigenvalue_bounds (g.s.N * g.s.N) c2 c'
  refine ⟨c₀ + c1 + c2 + abs_le_one_cases + K₀ + 3 + K₀ * (c₀ * c) * 4, by omega, fun p _ e he hc P b γ θ N a 𝔱 δ N₀ j bs cN hθ θy omega_bound_hypothesis
    ⟨preserves_mem, ⟨x, mt⟩, tg⟩ i f triangular_action_conditions pair_relation_preserves_integrality bounded_of_succ => ?_⟩
  obtain ⟨h_main_conjunction, G2, ad_cubed_eq_ad, -, dvr_uniformizer_order⟩ := grp p e he (by omega)
  obtain ⟨frobenius_lift_degree_bound_result, r1, r2⟩ := rat p e he (by omega) P b γ bs
  replace property_downward := (property_downward p e he (by omega)).2
  replace adic_cover_finite_subcover := adic_cover_finite_subcover p e he (by omega) 3 N γ (semiconj_map p θ)
  subst he
  have h3 : 3 < p := by omega
  have product_sum_eval := lifting_property_sufficient_condition ad_cubed_eq_ad
  have I := (h_main_conjunction e.good_p_adic_elements (.inl (.inr rfl))).2
  obtain ⟨π, pj, integral_element_factorization_bound⟩ := integral_element_factorization_bound 𝔱 x δ N₀ j mt i f triangular_action_conditions pair_relation_preserves_integrality bounded_of_succ
  have a0 := log_natCast_nonneg N₀
  have integer_matrix_one : (p : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_left p hθ.1
  have total_scale : (N : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_right N (by omega)
  have power_p_minus_one_in_closure : (K₀ : ℝ) + 3 ≤ p := by exact_mod_cast (by omega : K₀ + 3 ≤ p)
  have four_vector_interleave := K₀.cast_nonneg (α := ℝ)
  generalize one_point_weighted_sum_probabilistic_independence_bounds : N * p + log N₀ = Z
  have flattening_exists : 2 ≤ Z := by linarith
  have eigenvalue_condition_pullback := one_le_pow₀ (n := K₀) (show 1 ≤ Z by linarith)
  obtain ⟨s, sc, hs⟩ := cone_module_from_family (fun q ⟨u, _⟩ => u.out.pos) (by omega) a0 eigenvalue_condition_pullback integral_element_factorization_bound (hK Z _ _ N p ⟨flattening_exists, a0, by linarith⟩
    ⟨flattening_exists, log_nonneg eigenvalue_condition_pullback, by
      rw [log_pow, pow_two]; exact mul_le_mul (by linarith) (log_le_self (by linarith)) (log_nonneg (by linarith)) (by linarith)⟩
    ⟨flattening_exists, by linarith, by linarith⟩ ⟨flattening_exists, N.cast_nonneg, by linarith⟩) _ le_rfl
  let ε := finProdFinEquiv.trans (equivFinOfCardEq sc).symm
  obtain ⟨Q, bounded_ideal, hQ⟩ : ∃ Q : _ × _ → primes_neq_p p, Function.Injective Q ∧ ∀ t, weight_data_structure_analytic_structural_axioms D c π (Q t).1.1 ∧ ((Q t).1.1 : ℝ) ≤ Z ^ K₀ :=
    ⟨fun t => ⟨⟨ε t, (hs _ (ε t).2).1.elim fun u _ => u.out⟩, (hs _ (ε t).2).2.1⟩,
      fun t t' u => ε.injective (Subtype.ext (congrArg (·.1.1) u)), fun t => ⟨(hs _ (ε t).2).1, (hs _ (ε t).2).2.2⟩⟩
  choose τ m t1 ta bounded_of_succ lc using fun t => delta_i h3 G2 (fun g u => (property_downward g u).1) c0 (Q t) (dvr_uniformizer_order _) preserves_mem pj (hQ t).1
  obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -, h_orthogonal_levels_3, -⟩ := id bs
  have mul_preservation_data : approximable_by_witness P (P.mul_preservation (semiconj_map p θ)) := equiv_transfer good_homomorphism_data.identity_2 (good_homomorphism_data.symm ⟨N, θ, cN, hθ, θy.symm, by
    change P.a * _ = _; rw [a1, one_mul, mul_one]⟩) (a1 ▸ K.one_in_modular_set) (pair_relation_def.identity_2 ok.1)
  have matrix_conjugate : ∀ t z, τ t * z = z * τ t → (τ t)⁻¹ * z * τ t = z := fun t z u => by
    rw [mul_assoc, ← u, ← mul_assoc, K.left_inverse_in_units_set h3 (G2 (m t)), one_mul]
  choose i₁ _ i₂ _ ne κ h_m_prime_bound h_eta_ne_one choose_property_2 h_eta_4 eta_lt_quarter using fun k => adic_cover_finite_subcover _ univ (fun _ => P) (fun i => τ (k, i)) ⟨three_pos, dvd_rfl, K.abs_le_one_cases h3⟩
    (by simp) (K.alpha_construction_in_target_set hθ) fun i _ => have u := (tg _ (m (k, i))).1.2 (ta _)
      ⟨frobenius_lift_degree_bound_result, mul_preservation_data, G2 (m _), by rw [matrix_conjugate _ _ u.1]; exact element_integrality_from_set h3 h_orthogonal_levels_3, by rw [matrix_conjugate _ _ u.2]; exact cyclotomic_integrality hθ⟩
  choose pair_element st using fun k => r2 _ (h_eta_ne_one k) (equiv_symmetric_idempotent_eigenvalue_bounds h3 (eta_lt_quarter k))
  have w := fun k => (r1 _ _ (st k)).2 (choose_property_2 k)
  have family_sets : ∀ g ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring, e.I g := fun g h => algebraic_group_decomposition.G_entries_in_A (e.iterate_R_ge_two (by omega)) h
  obtain ⟨F, hF⟩ := e.zmod_char_group_homomorphism e.s.N
  obtain ⟨k₁, k₂, noetherian_implies_factorization_opaque, eval_poly_mv_at⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => F (pair_element k)) (by simp)
  have h_three_le_two_pow := fun k => integrality_multiplicative (integrality_multiplicative (bounded_of_succ (k, i₁ k)) (element_integrality_from_set h3 (h_m_prime_bound k))) (integrality_inverse_idempotent_eigenvalue_bounds (bounded_of_succ (k, i₂ k)))
  have p_adic_val : ev (Q (k₂, i₂ k₂)) ((τ (k₂, i₁ k₂) * κ k₂ * (τ (k₂, i₂ k₂))⁻¹)⁻¹ * (τ (k₁, i₁ k₁) * κ k₁ * (τ (k₁, i₂ k₁))⁻¹)) =
      ev _ (τ (k₂, i₂ k₂)) * ev _ ((κ k₂)⁻¹ * κ k₁) := by
    have o := fun i => t1 (k₁, i) _ (bounded_ideal.ne (a₁ := (k₂, i₂ k₂)) fun u => noetherian_implies_factorization_opaque (congrArg Prod.fst u).symm)
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (K.right_inverse_in_units_set h3 (G2 (m (k₂, i₂ k₂))))]
    simp only [map_mul, (o _).1, (o _).2, (t1 (k₂, i₁ k₂) _ (bounded_ideal.ne (a₁ := (k₂, i₂ k₂)) fun u => ne k₂ (congrArg Prod.snd u).symm)).2,
      mul_one, one_mul, mul_assoc]
  have L : ∀ t, Le Z ((Q t).1.1 ^ (c₀ * c) : ℕ) (K₀ * (c₀ * c)) := fun t => Le.p_is_nonunit ⟨flattening_exists, Nat.cast_nonneg _, (hQ t).2⟩ _
  have indicator_vec := integrality_multiplicative (integrality_inverse_idempotent_eigenvalue_bounds (h_three_le_two_pow k₂)) (h_three_le_two_pow k₁)
  obtain ⟨η, hη⟩ : ∃ η : _ → sq_matrix D.n (contraction_like_map p), ∀ k, τ (k, i₁ k) * κ k * (τ (k, i₂ k))⁻¹ = η k := ⟨_, fun _ => rfl⟩
  simp only [hη] at h_eta_ne_one choose_property_2 h_eta_4 eta_lt_quarter st p_adic_val indicator_vec
  have rel_index_multiplicative_formula := K.left_inverse_in_units_set h3 (G2 (h_eta_ne_one k₂))
  have ir := K.right_inverse_in_units_set h3 (G2 (h_eta_ne_one k₂))
  have g1 := (I _ (h_eta_ne_one k₂)).2.1
  have g2 := (I _ g1).2.2 _ (h_eta_ne_one k₁)
  have cm : ∀ z, (∀ k, η k * z = z * η k) → (η k₂)⁻¹ * η k₁ * z = z * ((η k₂)⁻¹ * η k₁) := fun z u => by
    rw [mul_assoc, u, ← one_mul (z * (_ * _)), ← rel_index_multiplicative_formula, mul_assoc, ← mul_assoc (η k₂), u, mul_assoc z, ← mul_assoc (η k₂), ir, one_mul]
  have bad_reduction_condition := equiv_preserved_under_transform h3 product_sum_eval (eta_lt_quarter k₂) (G2 g2)
  rw [mul_p_adic_valuation_galois_2_5, ← mul_assoc, ir, one_mul] at bad_reduction_condition
  obtain ⟨j', s'⟩ := r2 _ g2 (equiv_transitive_idempotent_eigenvalue_bounds h3 (equiv_symmetric_idempotent_eigenvalue_bounds h3 (eta_lt_quarter k₁)) bad_reduction_condition)
  have e1 : pair_element k₂ * j' = pair_element k₁ := ((r1 _ _ ((r1 _ _ (st k₂)).1 _ _ s').1).1 _ _ (st k₁)).2.1 (by rw [← mul_assoc, ir, one_mul])
  have gi := inverse_in_group e.hH.1 (w k₂).1
  have submatrix_2 := Loc.S.mul (family_sets _ gi.1) (hF _ _ (family_sets _ (w k₁).1) (family_sets _ (w k₂).1) (w k₁).2.1 (w k₂).2.1 eval_poly_mv_at)
  rw [← e1, mul_sub, ← mul_assoc, gi.2.2, one_mul] at submatrix_2
  have t' := (tg _ g2).1.1 ⟨cm _ choose_property_2, cm _ h_eta_4⟩
  refine ⟨_, j', _, _, ⟨s', cm _ choose_property_2, fun i => ?_⟩, t', indicator_vec, ?_, lc _ _ _ (K.modular_set_mul_closed (K.inverse_in_level_set h3 (h_m_prime_bound k₂)) (h_m_prime_bound k₁)) p_adic_val t'⟩
  · rw [← pow_sub_one_mul i.pos.ne']
    exact Loc.S.mul (submatrix_2.i.pow _) submatrix_2 i
  · rw [mul_one, mul_one]
    exact (((L _).trace_JAJA (L _)).trace_JAJA ((L _).trace_JAJA (L _))).up (by omega)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
