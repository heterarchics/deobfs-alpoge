import Proofs.zero_set_complexity_lift
import Proofs.polynomial_annihilator_bound
import Proofs.valuation_rank_monotone
import Proofs.diophantine_height_bounds_4
import Proofs.integral_element_curry
import Proofs.product_multilinear_transfer
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace diophantine_approximation_bounds_7.matrix_entrywise_analytic_complex_structure_analytic_matrices
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure MvPolynomial fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.U.minimal_idempotent_structure Set galois_root_adjoin
open fast_growing_bounds_algebraic (growth_param_conditions A fast_growing_structure iterate_99 one_le_pow_2 complex_invariance pair_in_scaled_fiber_product bounded_integral_element_bounded_integrality)
open approximation_growth_bounds (Le E le_one_of_le_enum)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization)
open good_triples_height (valuation_matrix_data approximation_structure_probabilistic_independence_bounds)

theorem aeval_preserves_definable (alternating_form : bounded_equivalence_instance_one) {κ₁ κ₂ μ₁ μ₂ ν₁ ν₂ : Type} [Fintype κ₁] [Fintype κ₂] [Fintype μ₁] [Fintype μ₂] [Fintype ν₁] [Fintype ν₂] {j R : ℕ} (b : growth_param_conditions R)
    (l : j ≤ R) (c₁ : Fintype.card κ₁ ≤ R) (c₂ : Fintype.card κ₂ ≤ R) (m₁ : Fintype.card μ₁ ≤ R) (m₂ : Fintype.card μ₂ ≤ R)
    (n₁ : Fintype.card ν₁ ≤ R) (n₂ : Fintype.card ν₂ ≤ R) {C₁ : (μ₁ × μ₂ → ℂ) → Prop} {C₂ : (ν₁ × ν₂ → ℂ) → Prop}
    {G : Fin j → (ν₂ → ℂ) × (κ₂ → ℂ) → Prop} (d₁ : complex_invariance R C₁) (d₂ : complex_invariance R C₂) (g : ∀ i, complex_invariance R (G i)) (ι : κ₁ → μ₁) (π : Fin j → ν₁ → μ₁) :
    complex_invariance (A 45 R) fun p : ((Fin j → κ₁ × κ₂) → ℂ) × (ν₁ × ν₂ → ℂ) => C₂ p.2 ∧ ∃ (x : Fin j → μ₁ → ℂ) (v' : Fin j → μ₂ → ℂ) (v : Fin j → κ₂ → ℂ)
      (y : ν₂ → ℂ) (s : ℂ), ¬s = 0 ∧ (∀ i, C₁ (fun k => x i k.1 * v' i k.2) ∧ G i (y, v i)) ∧
        (∀ c, p.1 c = s * ∏ i, x i (ι (c i).1) * v i (c i).2) ∧ ∀ k, p.2 k = (∏ i, x i (π i k.1)) * y k.2 := by
  have := bounded_equivalence_extension.sc_from_ack_two alternating_form b
  have : sc_reaches_class (sc_from_ack_two b) j 0 := ⟨l⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ₁) 0 := ⟨c₁⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ₂) 0 := ⟨c₂⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card μ₁) 0 := ⟨m₁⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card μ₂) 0 := ⟨m₂⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card ν₁) 0 := ⟨n₁⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card ν₂) 0 := ⟨n₂⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) d₁).comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) d₂).comp
  have := fun i => (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) (g i)).comp
  exact bounded_equivalence_monotone (sc_from_ack_two b) 45
def congruence_entry_bound : Prop := ∀ M, 0 < M → 3 ∣ M → ∀ (D E : data_bundle_almost_complex_lattice_automorphic) j (e : Fin j × Fin D.n ≃ Fin E.n), fast_growing_bounds_algebraic.U.product_dimension_structure e → ∀ p q,
  fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e q ∈ almost_complex_lattice_automorphic.jet_universe_contains_special_set (E.tag_of M) {fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e p} → ∀ i, q i ∈ almost_complex_lattice_automorphic.jet_universe_contains_special_set (D.tag_of M) {p i}
theorem scalar_coefficient_map {g r M R : ℕ} (b : growth_param_conditions R) (l : g + r ≤ R) (m : M ≤ R) : Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M) ≤ E 1 R := le_one_of_le_enum b (by
  have r' : ∀ {j}, Le j R r := Le.le_of_le_R (by omega)
  have g' : ∀ {j}, Le j R g := Le.le_of_le_R (by omega)
  refine Le.Le_antitone (b := (r * r + 1) * M ^ (g + g)) ?_ (((r'.mul r').add Le.rational_num_bound).mul ((Le.le_of_le_R m).pow (g'.add g')))
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp))) (by simp))
variable {F : ℕ → ℕ} {S : zeta_measure_structure} {g r M R m n k : ℕ}
theorem f_preserves_bound (γ : fast_growing_structure F) (b : growth_param_conditions R) (m : ℕ) : growth_param_conditions (F^[m] R) := b.trans (iterate_F_monotone_diophantine_approximation_bounds_8 (m := 0) γ (Nat.zero_le m) R)
theorem approx_star {x : ℕ} (γ : fast_growing_structure F) (b : growth_param_conditions R) (m : ℕ) (h : Le 99 (F^[m] R) x) : x ≤ F^[m + 1] R := (le_one_of_le_enum (f_preserves_bound γ b m) h).trans (iterate_bound_step_diophantine_approximation_bounds_8 γ (f_preserves_bound γ b m) le_rfl)
theorem property_B_monotone_in_R {x : ℕ} (γ : fast_growing_structure F) (n : ℕ) (h : x ≤ F^[m] R) (l : k ≤ 9 * n := by omega) : A k x ≤ F^[n + m] R :=
  (infl_bound_via_A γ l x).trans ((γ.mono.iterate n h).trans_eq (Function.iterate_add_apply F n m R).symm)
theorem divisor_monotone_value {D : data_bundle_almost_complex_lattice_automorphic} (d : m ∣ n) : D.tag_of n ≤ D.tag_of m :=
  Subgroup.closure_mono fun _ h => And.intro h.1 fun a c => (Int.natCast_dvd_natCast.2 d).trans (h.2 a c)
theorem nine_implies_seven_good_params (h : good_triples_height.OpSubgroupStructure 9 g M) : good_triples_height.OpSubgroupStructure 7 g M := ⟨h.1, (Nat.factorial_dvd_factorial (approximation_growth_bounds.E_mono_left (by omega) _)).trans h.2⟩
theorem compatible_structure_from_base (h : good_triples_height.OpSubgroupStructure 9 g M) : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 9 _))).trans h.2
theorem main_existence_with_fiber_data (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (lm : good_params_for_seven_diophantine_approximation_bounds_8) (fa : transfer_property_matrix_determinant_diophantine_approximation F S) (h : good_triples_height.OpSubgroupStructure 9 g M) (r : ℕ) (B : augmented_filter_structure g) : lifting_condition_integrality_embedding_bounded B r M ((S.C B.D).θ M) ∧
    ∃ (𝒟 : theta_series_lie_algebra.cell_lifting_data g r M ⊥) (ε : Fin 𝒟.n ≃ theta_series_lie_algebra.coefficient_sum_type g r M) (f : pair_nb_condition S ⟨r, ⊥, 𝒟, B⟩), (∀ T i, 𝒟.θ T i = theta_series_lie_algebra.co M T (ε i)) ∧
      ∀ Q R, growth_param_conditions Q → g + r ≤ Q → M ≤ Q → E 95 Q ≤ R → basis_good_condition B R → size_bound_condition_good_triples_height ⟨r, ⊥, 𝒟, B⟩ R ∧ differential_matrix_data f.closure_transfer_across_spans (F R) := by
  have l := lm g M (nine_implies_seven_good_params h) r B _ _ _ ((S.C B.D).base M h.1 (compatible_structure_from_base h)).1
  obtain ⟨c, h_main_conditions, h_mu_property⟩ := l.tag_of.2.2.1
  obtain ⟨⟨b_element, product_height⟩, -⟩ := a.b.exists_reduction_family_2 _ r _ c h_main_conditions h_mu_property
  obtain ⟨𝒟, ε, d, q⟩ := good_triples_height.siegel_parabolic_covering.diagonalization_with_degree_one a.l.orbit_stabilizer_axioms_2 (a.b.ps_val_galois _ _ _ c h_main_conditions h_mu_property) product_height
  obtain ⟨f, k⟩ := fa g M h ⟨r, ⊥, 𝒟, B⟩
  refine ⟨l, 𝒟, ε, f, q, fun Q R b u v w s => (and_iff_left_of_imp (k R)).2 ⟨⟨⟨(approximation_growth_bounds.E_monotone 95 v).trans w, u.trans ((approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 Q).trans w)⟩,
    ((Fintype.card_fin _).symm.trans (Fintype.card_congr ε)).trans_le ((approximation_growth_bounds.up (scalar_coefficient_map b u v)).trans w), fun i => (d i).trans_le (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two s.1.1), bot_le⟩, s⟩⟩
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (fx : approximation_growth_bounds.symplectic_structure) (p1 : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.poly_q) (alternating_form : bounded_equivalence_instance_one) (witt_ideal : lie_ideal_nerette_bound) (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) (pair_action_identity : bounded_set_finiteness) (nat_poly_bound_growth_bound_predicates : fast_growing_bounds_algebraic.U.matrix_transform_vanishing) (sl : congruence_entry_bound) (bL : theta_series_lie_algebra.lie_ideal_dimension_bounds.prop_forall_lambda_zero)
  (lm : good_params_for_seven_diophantine_approximation_bounds_8) (one_point_to_k : product_schmidt_property) (iterated_power_tower_bounded_height_finiteness : product_variety_transfer_property) (x : sc_extended_class F S) (fa : transfer_property_matrix_determinant_diophantine_approximation F S) (zp : instantiated_finiteness_property F S)
include a fx p1 alternating_form witt_ideal bounded_complex_number_property_holds_root_norm_and_integrality pair_action_identity nat_poly_bound_growth_bound_predicates sl bL lm one_point_to_k iterated_power_tower_bounded_height_finiteness x fa zp
theorem pow {B : augmented_filter_structure g} (lv : good_triples_height.OpSubgroupStructure 9 g M) {Q j : ℕ} (u : g + r ≤ Q) (v : M ≤ Q) (s : basis_good_condition B Q) (l : j ≤ Q) : ∃ nullstellensatz_hyp derivation_expansion,
    product_dimension_structure (B.X r) (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M)) (is_toric_image_set M ⊥) (exists_bounded_solution_with_divisibility M ⊥) j ((g + r) ^ 2 + B.E.n) nullstellensatz_hyp derivation_expansion ∧ ∀ R ≤ Q, ∀ 𝒢, valuation_matrix_data R 𝒢 →
      finite_bounded_covering (factorization_condition_graded_factorization_step.pi_type_subset j (B.X r)) (factorization_condition_graded_factorization_step.nat_poly_bound_growth_bound_predicates (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M))) nullstellensatz_hyp (F^[30] Q)
        (approximation_structure_probabilistic_independence_bounds (factorization_condition_graded_factorization_step.pi_type_subset j (B.X r)) (factorization_condition_graded_factorization_step.nat_poly_bound_growth_bound_predicates (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M))) 𝒢 (0 : Fin 0 → ℂ)) := by
  have γ := x.to_onnf_abbrev.tofast_growing_structure
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] Q ≤ F^[n] Q := fun h => iterate_F_monotone_diophantine_approximation_bounds_8 γ h Q
  have q_bracket_bound : Q * Q + 65536 ≤ F^[1] Q := approx_star γ b 0 (((Le.le_of_le_R le_rfl).mul (Le.le_of_le_R le_rfl)).add Le.rational_num_bound)
  have pm_identity : g * j + r * j ≤ Q * Q := (add_mul _ _ _).ge.trans (Nat.mul_le_mul u l)
  obtain ⟨D', e, p, norm_estimate_quadratic_remainder⟩ := nat_poly_bound_growth_bound_predicates B.D j
  obtain ⟨B', rfl, s'⟩ := x.from_y (g * j) D' (Q * Q) (by omega) (norm_estimate_quadratic_remainder Q s.1 l)
  obtain ⟨M', d, step_function_half, v'⟩ : ∃ M', M ∣ M' ∧ good_triples_height.OpSubgroupStructure 9 (g * j) M' ∧ M' ≤ F^[3] Q := ⟨_, dvd_mul_right M _, ⟨Nat.mul_pos lv.1 (Nat.factorial_pos _),
    dvd_mul_left _ _⟩, approx_star γ b 2 ((Le.le_of_le_R (v.trans (up (m := 0) (by omega)))).mul (Le.le_of_le_R (iterate_bound_step_diophantine_approximation_bounds_8 (m := 1) γ le_add_self (by omega))).le_factorial)⟩
  obtain ⟨h, -⟩ := main_existence_with_fiber_data a lm fa lv r B
  obtain ⟨-, h_cell_lifting, ε₁, f₁, e₁, k₁⟩ := main_existence_with_fiber_data a lm fa ⟨step_function_half.1, lv.2.trans d⟩ r B
  obtain ⟨h', 𝒟, ε, f, e₂, k₂⟩ := main_existence_with_fiber_data a lm fa step_function_half (r * j) B'
  have w : E 95 (F^[3] Q) ≤ F^[4] Q := iterate_bound_step_diophantine_approximation_bounds_8 γ (f_preserves_bound γ b 3) le_rfl
  replace s' := integrality_monotone s' ((iterate_F_succ_bound (m := 1) γ (by omega)).trans (up (n := 4) (by omega)))
  replace s := integrality_monotone s (up (m := 0) (n := 4) (by omega))
  obtain ⟨t₁, -, -, -, c₁⟩ := k₁ _ _ (f_preserves_bound γ b 3) (u.trans (up (m := 0) (by omega))) v' w s
  obtain ⟨t₂, n₂, -, -, c₂⟩ := k₂ _ _ (f_preserves_bound γ b 3) ((pm_identity.trans (le_self_add.trans q_bracket_bound)).trans (up (by omega))) v' w s'
  have L : fast_growing_bounds_algebraic.OpSubgroupStructure M (F^[4] Q) := ⟨lv.1, compatible_structure_from_base lv, v.trans (up (m := 0) (by omega))⟩
  have L' : fast_growing_bounds_algebraic.OpSubgroupStructure M' (F^[4] Q) := ⟨step_function_half.1, compatible_structure_from_base step_function_half, v'.trans (up (by omega))⟩
  have choice_cubic_bound : F (F^[4] Q) = F^[5] Q := (Function.iterate_succ_apply' F 4 Q).symm
  have G := fun i => x.nm.to_onnf_abbrev _ _ (linear_map_lift e i) 0 M' M _ s'.1 s.1 L' L (fun a k => idempotent_is_integral s.1.1 (by
    simp only [linear_map_lift, Matrix.of_apply]; split_ifs <;> simp)) (fun _ => idempotent_is_integral s.1.1 (mul_zero (0 : ℝ))) (indicator_matrix_vector_property p i).1
  simp only [(indicator_matrix_vector_property p _).2] at G
  have single_dot_prod := (x.nm.nm _ M _ s.1 L).r
  have r2 := (x.nm.nm _ M' _ s.1 L').r
  have minimum_exponential_sum_implies_zero_derivative := (x.nm.nm _ M' _ s'.1 L').r
  rw [choice_cubic_bound] at c₁ c₂ n₂ G single_dot_prod r2 minimum_exponential_sum_implies_zero_derivative
  obtain ⟨π, hπ⟩ := (bL g r j M').1
  obtain ⟨ι, hι⟩ := (bL g r j M).2 M' step_function_half.1 d
  have real_inner_product_compatibility := ((scalar_coefficient_map b u v).trans (iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) γ b le_rfl)).trans (up (n := 5) (by omega))
  have eval_nonvanishing := l.trans (up (m := 0) (n := 5) (by omega))
  have A_factorial_bound : ∀ {n c}, n ≤ c → Fintype.card (Fin n) ≤ c := (Fintype.card_fin _).trans_le
  have graded_alg_hom_iterated : ∀ z ∈ factorization_condition_graded_factorization_step.pi_type_subset j (B.X r), reindex_family_via_equiv_structure_transfer_via_reindexing e z ∈ B'.X (r * j) := fun z m => ⟨(hπ _ fun i => (m i trivial).1).1, (p.2.1 _).2 fun i => (m i trivial).2⟩
  have gp : complex_invariance (F^[10] Q) (pair_in_scaled_fiber_product (factorization_condition_graded_factorization_step.pi_type_subset j (B.X r)) (factorization_condition_graded_factorization_step.nat_poly_bound_growth_bound_predicates (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M))) fun z => f.closure_transfer_across_spans.θ (reindex_family_via_equiv_structure_transfer_via_reindexing e z)) := by
    refine fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer ((congrArg (complex_invariance _) (funext fun z => propext ⟨?_, ?_⟩)).mpr (aeval_preserves_definable alternating_form (f_preserves_bound γ b 5) eval_nonvanishing real_inner_product_compatibility (A_factorial_bound single_dot_prod) (A_factorial_bound (t₁.1.2.1.trans (up (by omega))))
      (A_factorial_bound r2) (A_factorial_bound (t₂.1.2.1.trans (up (by omega)))) (A_factorial_bound minimum_exponential_sum_implies_zero_derivative) c₁ c₂ G (ε₁.symm ∘ ι) fun i => ε₁.symm ∘ π i ∘ ε)) (property_B_monotone_in_R γ 5 le_rfl)
    · rintro ⟨z, m, t, t', t0, t1, rfl⟩
      refine ⟨⟨_, graded_alg_hom_iterated z m, t', t1, rfl⟩, fun i => h_cell_lifting.θ (z i).1, fun i => (S.C B.D).θ M' (z i).2, fun i => (S.C B.D).θ M (z i).2,
        t' • (S.C B'.D).θ M' (reindex_family_via_equiv_structure_transfer_via_reindexing e z).2, t, t0, fun i => ⟨⟨z i, m i trivial, 1, one_ne_zero, (one_smul _ _).symm⟩, _, (graded_alg_hom_iterated z m).2, t', 1, t1,
          one_ne_zero, Prod.ext rfl ((congrArg _ (uncurry_curry_projection (fun i => (z i).2) i).symm).trans (one_smul _ _).symm)⟩, fun c => ?_, fun k => ?_⟩
      · simp only [e₁, Function.comp, Equiv.apply_symm_apply, ← hι]; rfl
      · simp only [e₁, Function.comp, Equiv.apply_symm_apply, ← (hπ _ fun i => (m i trivial).1).2, ← e₂]
        exact mul_left_comm _ _ _
    rintro ⟨⟨z₀, m₀, orthogonal_pair_l⟩, X, V', V, y, t, t0, o, one_le_I_one, one_le_two_pow_nat⟩
    rw [funext one_le_two_pow_nat] at orthogonal_pair_l
    obtain ⟨τ, h_intro_56, rfl⟩ := (height_one_real (a := 𝒟.θ z₀.1) (b := (S.C B'.D).θ M' z₀.2) (x := fun k => ∏ i, X i (ε₁.symm (π i (ε k)))) (y := y) orthogonal_pair_l (f.model.ne z₀ m₀)).2
    choose T m₁ o₁ using fun i => (o i).1
    choose α α0 hα using fun i => (height_one_real (a := h_cell_lifting.θ (T i).1) (b := (S.C B.D).θ M' (T i).2) (x := X i) (y := V' i) (o₁ i) (f₁.model.ne _ (m₁ i))).1
    choose Y m σ σ' h_prime_order σ1 q using fun i => (o i).2
    have off_diag_param : ∀ z ∈ B'.D.X, ∀ i, (fun a => z (e (i, a))) ∈ B.D.X := fun z m => (p.2.1 _).1 ((curry_uncurry_identity z).symm ▸ m)
    choose β h_beta_3 hβ using fun i => show valid_params_probabilistic_independence_bounds ((S.C B.D).θ M fun a => z₀.2 (e (i, a))) ((S.C B.D).θ M fun a => Y i (e (i, a))) from
      let ⟨γ, g, k⟩ := (((S.C B'.D).base M' L'.1 L'.2.1).1.sep _ m₀.2 _ (m i)).1 ⟨(σ i)⁻¹ * τ, mul_ne_zero (inv_ne_zero (h_prime_order i)) h_intro_56, by
        rw [mul_smul, eq_inv_smul_iff₀ (h_prime_order i)]; exact (congrArg Prod.fst (q i) :).symm⟩
      let ⟨δ, c, _, w, z⟩ := sl M L.1 L.2.1 _ _ j e p _ _ ⟨γ, divisor_monotone_value d g,
        _, (curry_uncurry_identity _).symm, (curry_uncurry_identity _).trans k⟩ i
      (((S.C B.D).base M L.1 L.2.1).1.sep _ (off_diag_param _ m₀.2 i) _ (off_diag_param _ (m i) i)).2 ⟨δ, c, w ▸ z⟩
    refine ⟨fun i => ((T i).1, fun a => z₀.2 (e (i, a))), fun i _ => ⟨(m₁ i).1, off_diag_param _ m₀.2 i⟩, t * ∏ i, α i * (σ' i * β i), (∏ i, α i) * τ,
      mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (α0 i) (mul_ne_zero (σ1 i) (h_beta_3 i))),
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => α0 i) h_intro_56, Prod.ext (funext fun c => (one_le_I_one c).trans ?_) (funext fun k => (one_le_two_pow_nat k).trans ?_)⟩
    · show _ = _ * ∏ i, theta_series_lie_algebra.co M (T i).1 (c i).1 * (S.C B.D).θ M (fun a => z₀.2 (e (i, a))) (c i).2
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      refine congrArg (t * ·) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hα, show V i = σ' i • (S.C B.D).θ M fun a => Y i (e (i, a)) from congrArg Prod.snd (q i), hβ, hι]
      simp only [e₁, Function.comp, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · show _ = _ * (𝒟.θ (theta_series_lie_algebra.lie_ideal_dimension_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing j fun i => (T i).1) k.1 * (S.C B'.D).θ M' (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e fun i a => z₀.2 (e (i, a))) k.2)
      rw [curry_uncurry_identity, e₂, (hπ _ fun i => (m₁ i).1).2, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hα]
      exact congrArg (α i * ·) ((e₁ _ _).trans (congrArg _ (ε₁.apply_symm_apply _)))
  have exp_decay_factor : ∀ z k, f.closure_transfer_across_spans.θ z k = slice_by_index (theta_series_lie_algebra.co M') ((S.C B'.D).θ M') z (ε k.1, k.2) := fun x i => congrArg (· * (S.C B'.D).θ M' x.2 i.2) (e₂ x.1 i.1)
  have algebraic_extension_formally_etale : theta_specialization (slice_by_index (theta_series_lie_algebra.co M') ((S.C B'.D).θ M')) = theta_specialization f.closure_transfer_across_spans.θ :=
    (theta_series_lie_algebra.lie_ideal_dimension_bounds.invariant_under_reindexing_lie_ideal_dimension_bounds (ε.prodCongr (.refl _)) exp_decay_factor _).symm
  have n₁ : Fintype.card (Fin j → theta_series_lie_algebra.coefficient_sum_type g r M × Fin ((S.C B.D).r M)) ≤ F^[6] Q := approx_star γ b 5 (by
    rw [Fintype.card_fun, Fintype.card_prod]; exact ((Le.le_of_le_R real_inner_product_compatibility).mul (Le.le_of_le_R (A_factorial_bound single_dot_prod))).pow (Le.le_of_le_R (A_factorial_bound eval_nonvanishing)))
  obtain ⟨𝒯, monomial_to_poly⟩ := h.mod
  obtain ⟨hl_bound, three_p_pow_j_pos⟩ := factorization_condition_graded_factorization_step.exists_shifted monomial_to_poly j
  obtain ⟨x1, c0_prime_bound⟩ := one_point_to_k g r j B B' e p M _ _ _ _ _ d h h'
  refine ⟨_, _, x1, fun R lR 𝒢 i => ?_⟩
  have cl := (iterated_power_tower_bounded_height_finiteness g r j B B' e p M _ _ _ _ _ d h h').1 _ (constant_factor_removal i)
  replace c0_prime_bound := fun W => c0_prime_bound _ W (constant_factor_removal i)
  obtain ⟨U, u1, double_submodule_via_product⟩ := zero_set_characterization_iterate_bounds_and_zero_sets (X := factorization_condition_graded_factorization_step.pi_type_subset j (B.X r)) (θ := factorization_condition_graded_factorization_step.nat_poly_bound_growth_bound_predicates (slice_by_index (theta_series_lie_algebra.co M) ((S.C B.D).θ M))) p1 i
    ((approx_star γ b 0 (Le.pow Le.rational_num_bound (Le.le_of_le_R lR))).trans (up (n := 10) (by omega)))
  rw [algebraic_extension_formally_etale] at cl c0_prime_bound
  have zeta_norm_bounds : ∀ {κ} (v : κ → ℂ), valid_params_probabilistic_independence_bounds v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨𝒢', c, g1, ⟨K, product_sum_eval, c', g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩, integer_null_vector_existence_result⟩ := reverse_zero_set_lift alternating_form (f_preserves_bound γ b 10) (n₁.trans (up (by omega))) (n₂.trans (up (by omega))) witt_ideal gp bounded_complex_number_property_holds_root_norm_and_integrality pair_action_identity u1 cl
    (fun w m => by
      obtain ⟨γ, a, δ, c, _, ⟨z, n, rfl⟩, o⟩ := id m
      obtain ⟨t, t0, o'⟩ := (h'.sep _ (graded_alg_hom_iterated z n.1) w (cl.elim fun _ u => (u.2.le m).1)).2 ⟨γ, a, δ, c, _, rfl, o⟩
      exact ⟨z, double_submodule_via_product ▸ n, t, t0, _root_.funext fun k => (exp_decay_factor w k).trans ((congrFun o' (ε k.1, k.2)).trans
        (congrArg (t * ·) (exp_decay_factor _ k).symm))⟩)
    fun z n => ⟨_, let ⟨γ, a, δ, c, _, w, o⟩ := (h'.sep _ (graded_alg_hom_iterated z n.1) _ (graded_alg_hom_iterated z n.1)).1 (zeta_norm_bounds _); ⟨γ, a, δ, c, _, ⟨z, double_submodule_via_product.ge n, w.symm⟩, o⟩, rfl⟩
  have h_threshold_result : A 20 (F^[10] Q) ≤ F^[13] Q := property_B_monotone_in_R γ 3 le_rfl
  obtain ⟨ω, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := zp _ M' step_function_half _ f _ (monotone_in_matrix_rank_bound t₂ ((up (n := 10) (by omega)).trans (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.bound_A_monotone 20 _))) 1
    (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two ((f_preserves_bound γ b 10).trans (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.bound_A_monotone 20 _))) 𝒢' g1 c _ _ ⟨K, product_sum_eval, c', g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩
  have h_log_bound_40 : ∀ {j}, Le j (F^[14] Q) (A 19 (F^[10] Q)) := Le.le_of_le_R (property_B_monotone_in_R γ 4 le_rfl)
  replace w_of_EE_identity : ω ≤ F^[15] Q := le_trans (by exact_mod_cast w_of_EE_identity) (approx_star γ b 14 (((h_log_bound_40.add h_log_bound_40).add (Le.rational_num_bound (a := 2))).pow (Le.le_of_le_R (iterate_F_succ_bound γ h_threshold_result))))
  rw [integer_null_vector_existence_result] at c0_prime_bound
  have block_extract_lower_right : {W | _} ⊆ bounded_of_succ e M '' {W | _} := fun W o => (c0_prime_bound W o).imp fun _ v => ⟨v.1, v.2.symm⟩
  refine ⟨(w_of_WEx_identity.image _).subset block_extract_lower_right, (((ncard_le_ncard block_extract_lower_right (w_of_WEx_identity.image _)).trans (ncard_image_le w_of_WEx_identity)).trans W_cubed_zero).trans (w_of_EE_identity.trans (up (by omega))), fun W o => ?_⟩
  obtain ⟨W', o', rfl⟩ := c0_prime_bound W o
  have N : ∀ {j}, Le j (F^[15] Q) (Fintype.card f.closure_transfer_across_spans.κ) := Le.le_of_le_R (n₂.trans (up (by omega)))
  obtain ⟨Z, integer_matrix_one, total_scale⟩ := good_triples_height.A.from_degree_bound fx f.model o'.1 ((approx_star γ b 5 ((Le.le_of_le_R n₂).add Le.rational_num_bound)).trans (up (n := 15) (by omega))) (good_triples_height.A.parametric_algebraic_dependence.mono (W_Ex_zero_if_EE_eigen W' o').1 w_of_EE_identity)
  obtain ⟨ω', dg⟩ := exists_dimension_bound fx three_p_pow_j_pos o.1
  refine good_triples_height.A.parametric_algebraic_dependence.mono (subset_zero_set_bound (V := {z ∈ factorization_condition_graded_factorization_step.pi_type_subset j (B.X r) | reindex_family_via_equiv_structure_transfer_via_reindexing e z ∈ W'}) (W := bounded_of_succ e M W') alternating_form (f_preserves_bound γ b 16) (n₂.trans (up (by omega))) (n₁.trans (up (by omega))) witt_ideal
    (fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer (chart_symmetry (f_preserves_bound γ b 10) (n₁.trans (up (by omega))) (n₂.trans (up (by omega))) gp) (property_B_monotone_in_R γ 6 le_rfl))
    ⟨Z, fun P m => degree_bound_monotone_field_reduction_and_iterate_bounds (integer_matrix_one P m) (approx_star γ b 15 ((Le.le_of_le_R le_rfl).pow ((Le.pow Le.rational_num_bound ((N.add Le.rational_num_bound).mul (N.add Le.rational_num_bound))).mul
      ((N.add Le.rational_num_bound).pow Le.rational_num_bound)))), Set.ext fun z => and_congr_right fun m => (Set.ext_iff.1 total_scale _).trans (and_iff_right (graded_alg_hom_iterated z m))⟩
    (fun z m => ⟨z, fun i => ⟨m.1 i trivial, (h.sep _ (m.1 i trivial) _ (m.1 i trivial)).1 (zeta_norm_bounds _)⟩, m.2⟩) (fun q m => ?_) dg) (property_B_monotone_in_R γ 13 (property_B_monotone_in_R γ 1 le_rfl))
  obtain ⟨z, m1, double_poly_map⟩ := id m
  exact ⟨z, ⟨fun i _ => (m1 i).1, double_poly_map⟩, fast_growing_bounds_algebraic.U.matrix_eigenvalue_lattice.theta_proportionality fun i => (h.sep _ (m1 i).1 _ ((o.2.1 m).1 i trivial)).2 (m1 i).2⟩

theorem shifted_bound_from_period_domain (y : full_theorem_hypotheses) (t : local_contractibility) (l1 : dimension_and_lattice_properties) (period_domain_implies_product_expansion : degree_growth_transfer) : shifted_bound_property (one_le_pow_2 (iterate_99 F)) S := fun g r M R B lv amf_construction s δ V base_exp_two_b_pow_b => by
  have γ := x.to_onnf_abbrev.tofast_growing_structure
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => iterate_F_monotone_diophantine_approximation_bounds_8 γ h R
  have v := (approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1
  obtain ⟨h, 𝒟, ε, f, e, k⟩ := main_existence_with_fiber_data a lm fa lv r B
  obtain ⟨-, n, -, -, c⟩ := k R _ b amf_construction.2 v (iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) γ b le_rfl) (integrality_monotone s (up (m := 0) (by omega)))
  rw [← Function.iterate_succ_apply' F] at n c
  have n' := (Fintype.card_congr (ε.prodCongr (.refl _))).ge.trans n
  obtain ⟨𝒯, monomial_to_poly⟩ := h.mod
  obtain ⟨ω, d⟩ := exists_dimension_bound fx monomial_to_poly (top a t l1 h)
  replace d := good_triples_height.A.parametric_algebraic_dependence.mono (subset_zero_set_bound alternating_form (f_preserves_bound γ b 3) (n'.trans (up (by omega))) (n'.trans (up (by omega))) witt_ideal (fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer (self alternating_form (f_preserves_bound γ b _) n' n
    (ε.prodCongr (.refl _)) (fun x i => congrArg (· * (S.C B.D).θ M x.2 i.2) (e x.1 i.1)) c) (property_B_monotone_in_R γ 1 le_rfl)) ⟨∅, fun _ => False.elim,
      Set.ext fun _ => (and_iff_left fun _ => False.elim).symm⟩ Subset.rfl
    (fun q m => ⟨q, m, 1, one_ne_zero, (one_smul _ _).symm⟩) d) (property_B_monotone_in_R γ 3 (property_B_monotone_in_R γ 1 le_rfl))
  have block_matrix_assembly := (approx_star γ b 0 (((Le.le_of_le_R amf_construction.2).pow (Le.rational_num_bound (a := 2))).add (Le.le_of_le_R s.2.2.1.2.1.1))).trans (up (n := 3 + (1 + 3)) (by omega))
  have k_leq_R_bound := n'.trans (up (n := 3 + (1 + 3)) (by omega))
  have bound_iterated := f_preserves_bound γ b (3 + (1 + 3))
  have index_three := up (m := 0) (n := 3 + (1 + 3)) (by omega)
  have le_two_pow_T : F^[3 + (1 + 3)] R ≤ F^[7] (δ + R) := γ.mono.iterate 7 le_add_self
  generalize F^[3 + (1 + 3)] R = β at *
  have c1 : Monotone fun d => F^[30] (d + R) := fun _ _ l => γ.mono.iterate 30 (Nat.add_le_add_right l R)
  have am : ∀ k, Monotone (A k) := by unfold A; exact (ack_mono_right 6).iterate
  have f_i_nonzero : ∀ x, A 1 x ≤ A 3 (F^[30] (A 3 (x + β) + R) + x + β) := fun x => (ackermann_level_ordering (by decide) x).trans (am 3 (le_add_self.trans le_self_add))
  refine monotone_in_omega (main_convergence_proved fx _ _ _ _ 𝒯 _ β _ monomial_to_poly (top a t l1 h) bound_iterated k_leq_R_bound d (fun x z l => am 3 (Nat.add_le_add_right (Nat.add_le_add (c1 (am 3
    (Nat.add_le_add_right l β))) l) β)) f_i_nonzero (period_domain_implies_product_expansion _ _ _ _ 𝒯 _ _ β _ monomial_to_poly (filter_at_zero_least_witness a t l1 h) (filter_at_bottom_least_witness a y t l1 h)
      (fun Z ⟨l, x, n, e⟩ => ⟨l, x, (((l1 g r B).2 l x).1 n).1, e⟩) bound_iterated k_leq_R_bound c1 fun R' j l => ?_) δ V base_exp_two_b_pow_b) ?_
  · obtain ⟨S', s', k, k'⟩ := pow a fx p1 alternating_form witt_ideal bounded_complex_number_property_holds_root_norm_and_integrality pair_action_identity nat_poly_bound_growth_bound_predicates sl bL lm one_point_to_k iterated_power_tower_bounded_height_finiteness x fa zp (Q := R' + R) lv (amf_construction.2.trans le_add_self) (v.trans le_add_self)
      (integrality_monotone s le_add_self) (l.trans le_self_add)
    exact ⟨S', s', ⟨k.sub, k.finsupp_of_tuple, fun Y Z p i_two_ge_one inv_gamma_mul_eq_one T iterate_three_eq_compose iterate_four_eq_compose => (k.up Y Z p i_two_ge_one inv_gamma_mul_eq_one T iterate_three_eq_compose iterate_four_eq_compose).imp fun _ v =>
      ⟨v.1, v.2.trans (add_le_add (Nat.cast_le.2 block_matrix_assembly) le_rfl)⟩, k.low⟩, k' R' le_self_add⟩
  have f1 : ∀ x, β ≤ x → A 3 (F^[30] (A 3 (x + β) + R) + x + β) ≤ F^[35] x := fun x l => by
    have pair_set_bounded_dependence_structure := bound_iterated.trans l
    have u : ∀ {j} m {z}, z ≤ x → Le j (F^[m] x) z := fun m _ h => Le.le_of_le_R (h.trans (iterate_F_monotone_diophantine_approximation_bounds_8 (m := 0) γ (Nat.zero_le m) x))
    exact property_B_monotone_in_R γ 1 (approx_star γ pair_set_bounded_dependence_structure (30 + 3) (((Le.le_of_le_R ((γ.mono.iterate 30 (approx_star γ pair_set_bounded_dependence_structure 2 ((Le.le_of_le_R (property_B_monotone_in_R γ 1 (approx_star γ pair_set_bounded_dependence_structure 0 ((u 0 le_rfl).add (u 0 l))))).add
      (u 2 (index_three.trans l))))).trans_eq (Function.iterate_add_apply F 30 3 x).symm)).add (u _ le_rfl)).add (u _ l)))
  generalize hf : (fun x => A 3 (F^[30] (A 3 (x + β) + R) + x + β)) = φ
  have f2 : ∀ n x, β ≤ x → φ^[n] x ≤ F^[35 * n] x := fun n => by
    induction n with
    | zero => exact fun _ _ => le_rfl
    | succ n ih => exact fun x l => (ih _ (hf ▸ l.trans ((fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.bound_A_monotone 1 x).trans (f_i_nonzero x)))).trans (((γ.mono.iterate _ (hf ▸ f1 x l))).trans_eq
        (Function.iterate_add_apply F (35 * n) 35 x).symm)
  have pair_set_bounded_dependence_structure : growth_param_conditions (δ + R) := b.trans le_add_self
  have integer_matrix_one := approx_star γ pair_set_bounded_dependence_structure 7 ((Le.le_of_le_R (le_self_add.trans (iterate_F_monotone_diophantine_approximation_bounds_8 (m := 0) γ (Nat.zero_le 7) _))).add (Le.le_of_le_R le_two_pow_T))
  have total_scale := (approx_star γ pair_set_bounded_dependence_structure 7 ((Le.le_of_le_R le_two_pow_T).add (Le.le_of_le_R le_two_pow_T))).trans (iterate_F_monotone_diophantine_approximation_bounds_8 (n := 99) γ (by omega) _)
  refine (f2 _ _ le_add_self).trans (((γ.mono.iterate _ integer_matrix_one).trans_eq (Function.iterate_add_apply F _ _ _).symm).trans ((iterate_F_monotone_diophantine_approximation_bounds_8 γ
    (n := 99 * F^[99] (δ + R)) (by unfold growth_param_conditions at bound_iterated; omega) _).trans_eq (congrFun (Function.iterate_mul F 99 _) _)))
omit a fx p1 alternating_form witt_ideal bounded_complex_number_property_holds_root_norm_and_integrality pair_action_identity nat_poly_bound_growth_bound_predicates sl bL lm one_point_to_k iterated_power_tower_bounded_height_finiteness x fa zp
theorem pi_single_one_degree_bound (ch : N.arc_relation_property) (cn : almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (base : divisibility_base_property) (weight_ker_subgroup : approximate_eigenvector_condition) (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (S : zeta_measure_structure) : congruence_entry_bound := fun _ m0 ad_J_is_idempotent_cubed D _ _ _ h p q =>
  ((fast_growing_bounds_algebraic.U.matrix_eigenvalue_lattice.sigma_maps_into_ball ch cn lv ad_J_is_idempotent_cubed base weight_ker_subgroup dq m0 (S.C D) h).2.2.2 p q).1
end diophantine_approximation_bounds_7.matrix_entrywise_analytic_complex_structure_analytic_matrices
