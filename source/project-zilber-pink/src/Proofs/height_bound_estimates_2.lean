import Proofs.frobenius_norm_quadratic_form
import Proofs.ramification_valuation_bound
import Proofs.height_theta_series_approximation

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma p_adic_condition.mono {k : vector_field_and_frame_conditions} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {t t' : ℝ} (h : p_adic_condition k P t) (i : ∀ O, Q O → P O)
    (le : t ≤ t') : p_adic_condition k Q t' := fun S hS =>
  (h S fun v boolean_component_weight => (hS v boolean_component_weight).imp fun O x => ⟨i O x.1, x.2⟩).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
lemma ht_eq_sum (h0 : quotient_ker_one_minus_sigma_mod_range) {κ : Type} [Fintype κ] {k k' : vector_field_and_frame_conditions} [NumberField k] [NumberField k'] {y : κ → k} {y' : κ → k'}
    (e : ∀ i, (y' i : ℂ) = y i) : ht y' = ht y := by
  have one : ∀ (k : vector_field_and_frame_conditions) [NumberField k] (x : k), minimal_height_height_bounds_and_theta_series_approximation ![(x : ℂ), 1] = Height.logHeight₁ x / Module.finrank ℚ k := fun k _ x =>
    ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
      fun i => by fin_cases i <;> simp, by
        rw [div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne', Height.logHeight₁_eq_logHeight]⟩).1
  simp only [ht, Finset.sum_div, ← one, e]
lemma ht_nonneg_height_degree_bounds_3 {κ : Type} [Fintype κ] {k : vector_field_and_frame_conditions} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
lemma ex_in_set_for_positive_M {M : ℕ} (h : 0 < M) : IsAlgebraic ℚ (height_bounds_and_theta_series_approximation.epsilon_M M) := by
  have := (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.primitive_root_exp_one_over_n (n := 8 * M ^ 2) (by positivity)).isIntegral (by positivity)
  push_cast at this
  exact this.tower_top.isAlgebraic

lemma height_bound_main_lemma (A : matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.is_good_transform) (wt : flat_instance_indexed_norm_entropy_fiber) {κ κ' : Type} [Fintype κ] [Fintype κ'] (K k k' : vector_field_and_frame_conditions) [NumberField k] [NumberField k']
    {ξ : κ → ℂ} {η : κ' → ℂ} (hk : k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ)) {n N : ℕ} (triangular_action_conditions : 0 < N)
    (galois_fixes_number_field_elements : ∀ (O : ValuationSubring ℂ) σ, O.valuation (N : ℂ) = 1 → valuation_ring_contraction O σ → ∀ a ∈ K, σ a = a)
    (h_lie_preserved : ∀ a, IsAlgebraic ℚ (η a)) (eta_natAdd_one : (compatible_data k η).ncard ≤ n) {σ₀ : ℂ ≃+* ℂ} (s0 : ∀ a ∈ K, σ₀ a = a) (ceil_t_pow : k ≤ k')
    (h_witness_69 : ∀ a, σ₀ (ξ a) ∈ k') {t : ℝ} (t0 : 0 ≤ t)
    (H : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (∀ a, σ (ξ a) = σ₀ (ξ a)) → ∀ (k₃ : vector_field_and_frame_conditions) [NumberField k₃], k ≤ k₃ →
      (∀ a, η a ∈ k₃) → (∀ a, σ (η a) ∈ k₃) → p_adic_condition k₃ (inner_derivation_mod η fun a => σ (η a)) t) :
    p_adic_condition k' (inner_derivation_mod ξ fun a => σ₀ (ξ a)) (Real.log N + n ^ 3 * t) := by
  classical
  have kappa_abs_sum : K ≤ k := hk ▸ le_sup_left
  have mk : ∀ a, ξ a ∈ k := fun a => hk ▸ eta_in_adjoin_extension K ξ a
  have fx : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (∀ a, σ (ξ a) = ξ a) → ∀ a ∈ k, σ a = a := fun σ a b => hk ▸ sigma_fixes_adjoin_if_fixes_generators a b
  have := adjoin_preserves_number_field k h_lie_preserved
  have conj_finite_bound := (conjugates_finite_bounded_by_finrank k _ (eta_in_adjoin_extension k η)).1
  refine ((wt k').1 _ (Finset.insertNone conj_finite_bound.toFinset) (fun o O => o.elim (O.valuation (N : ℂ) < 1) fun h_complexity_nn =>
    inner_derivation_mod η (fun a => σ₀ (h_complexity_nn a)) O) (fun o => o.elim (Real.log N) fun _ => (n * n : ℕ) * t) _ ?_ ?_).mono (fun _ x => x) ?_
  · rintro (_ | h_complexity_nn) h₀
    · exact (wt k').2.1 N triangular_action_conditions
    obtain ⟨ρ, hρ, rfl⟩ := (Set.Finite.mem_toFinset _).1 (Finset.some_mem_insertNone.1 h₀)
    have s1 : ∀ a ∈ K, (ρ.trans σ₀) a = a := fun a ha => by rw [RingEquiv.trans_apply, hρ a (kappa_abs_sum ha), s0 a ha]
    have h_algebraic_composition : ∀ a, IsAlgebraic ℚ (σ₀ (ρ (η a))) := fun a => matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.algebraic_preserved_under_ring_map (ρ.trans σ₀ : ℂ →+* ℂ) (h_lie_preserved a)
    have := adjoin_preserves_number_field k' h_lie_preserved
    have sub : compatible_data k' η ⊆ compatible_data k η := fun _ ⟨τ, x, e⟩ => ⟨τ, fun a ha => x a (ceil_t_pow ha), e⟩
    have d2 := adjoin_finrank_bounded_by_conjugate_count A k' h_lie_preserved ((Set.ncard_le_ncard sub conj_finite_bound).trans eta_natAdd_one)
    have double_poly_map := eta_in_adjoin_extension k' η
    have choice_q_H_pi_bound : k' ≤ k' ⊔ IntermediateField.adjoin ℚ (Set.range η) := le_sup_left
    generalize k' ⊔ IntermediateField.adjoin ℚ (Set.range η) = k₂ at this d2 double_poly_map choice_q_H_pi_bound
    have := adjoin_preserves_number_field k₂ h_algebraic_composition
    have d3 := adjoin_finrank_bounded_by_conjugate_count A k₂ h_algebraic_composition (c := n) (by
      refine (Set.ncard_le_ncard (t := (fun x a => σ₀ (x a)) '' compatible_data k η) ?_ (conj_finite_bound.image _)).trans
        ((Set.ncard_image_le conj_finite_bound).trans eta_natAdd_one)
      rintro _ ⟨τ, x, rfl⟩
      refine ⟨_, ⟨((ρ.trans σ₀).trans τ).trans σ₀.symm, fx _ (fun a ha => ?_) fun a => ?_, rfl⟩, by ext a; simp⟩
      · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, s1 a ha, x a (choice_q_H_pi_bound (ceil_t_pow (kappa_abs_sum ha))), RingEquiv.symm_apply_eq, s0 a ha]
      · simp only [RingEquiv.trans_apply]
        rw [hρ _ (mk a), x _ (choice_q_H_pi_bound (h_witness_69 a)), RingEquiv.symm_apply_apply])
    exact ((wt k').2.2.2 _ _ _ (n * n) (choice_q_H_pi_bound.trans le_sup_left)).2 (d3.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ d2))
      (H (ρ.trans σ₀) s1 (fun a => by rw [RingEquiv.trans_apply, hρ _ (mk a)]) _ (ceil_t_pow.trans (choice_q_H_pi_bound.trans le_sup_left))
        (fun a => le_sup_left (a := k₂) (double_poly_map a)) (eta_in_adjoin_extension k₂ fun a => σ₀ (ρ (η a))))
  · rintro O - ⟨σ, s1, s2⟩
    rcases ((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq with x | x
    · exact ⟨none, Finset.none_mem_insertNone, x⟩
    refine ⟨some _, Finset.some_mem_insertNone.2 ((Set.Finite.mem_toFinset _).2 ⟨σ.trans σ₀.symm,
      fx _ (fun a ha => ?_) fun a => ?_, rfl⟩), σ, s1, funext fun a => by simp⟩
    · rw [RingEquiv.trans_apply, galois_fixes_number_field_elements O σ x s1 a ha, RingEquiv.symm_apply_eq, s0 a ha]
    · rw [RingEquiv.trans_apply, ← congrFun s2 a, RingEquiv.symm_apply_apply]
  · rw [Finset.sum_insertNone]
    simp only [Option.elim, Finset.sum_const, nsmul_eq_mul]
    rw [← Set.ncard_eq_toFinset_card _ conj_finite_bound]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 eta_natAdd_one) (by positivity)).trans_eq ?_)
    push_cast; ring
lemma rational_num_bound {h L s σ δ n B C arc_relation_property sigma_embedding_s_component lam_eq W : ℝ} {c : ℕ} (h0 : 0 ≤ h) (h_zero_smul : 0 ≤ L) (n0 : 0 ≤ n) (e_base_sequence : 0 < B) (intermediate_field_witness : 1 ≤ δ) (h_lambda_nonneg_2 : 0 ≤ lam_eq)
    (vanishing_propagation : 0 ≤ W) (h_witness_18 : s ≤ δ) (hσ : σ ≤ (1 + 4 * |C|) / B) (hB : 2 * |arc_relation_property| * (n ^ 3 * (1 + 4 * |C|) + n) ≤ B)
    (e1 : L ≤ sigma_embedding_s_component * δ ^ 2 + (s * lam_eq + n ^ 3 * (h * σ + s * (W * δ ^ (2 * c)))))
    (g_inverse_lipschitz : h ≤ arc_relation_property * (L + n * (h / B + W * δ ^ (2 * c)) + δ)) :
    n * δ + h + 2 ≤ (n + 2 * |arc_relation_property| * (|sigma_embedding_s_component| + lam_eq + (n ^ 3 + n) * W + 1) + 2) * δ ^ (2 * c + 2) := by
  have δ0 : 0 ≤ δ := by linarith
  have flattening_exists : δ ^ 2 ≤ δ ^ (2 * c + 2) := pow_le_pow_right₀ intermediate_field_witness (by omega)
  have ZY : δ * (W * δ ^ (2 * c)) ≤ W * δ ^ (2 * c + 2) := by
    rw [mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ intermediate_field_witness (by omega)) vanishing_propagation
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ W * δ ^ (2 * c) := by positivity
  generalize W * δ ^ (2 * c) = Y at *
  generalize δ ^ (2 * c + 2) = Z at *
  have bounded_height_and_index : δ ≤ Z := by nlinarith
  have eventually_property_c_at_top : L + n * (h / B + Y) + δ ≤ (n ^ 3 * (1 + 4 * |C|) + n) * (h / B) + (|sigma_embedding_s_component| + lam_eq + (n ^ 3 + n) * W + 1) * Z := by
    have a1 : sigma_embedding_s_component * δ ^ 2 ≤ |sigma_embedding_s_component| * Z := mul_le_mul (le_abs_self _) flattening_exists (by positivity) (abs_nonneg _)
    have a2 : s * lam_eq ≤ Z * lam_eq := mul_le_mul_of_nonneg_right (h_witness_18.trans bounded_height_and_index) h_lambda_nonneg_2
    have a3 := mul_le_mul_of_nonneg_left hσ (show (0 : ℝ) ≤ n ^ 3 * h by positivity)
    have a_le_t_minus_invR_times_J_with_Q := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h_witness_18 covering_property_fast_growing_bounds_algebraic).trans ZY) (show (0 : ℝ) ≤ n ^ 3 by positivity)
    have ackermann_bound_by_A := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left covering_property_fast_growing_bounds_algebraic intermediate_field_witness).trans ZY) n0
    have iterate_ack_four_le_ack_six : n ^ 3 * h * ((1 + 4 * |C|) / B) = n ^ 3 * (1 + 4 * |C|) * (h / B) := by ring
    linarith
  have a1 := g_inverse_lipschitz.trans (mul_le_mul (le_abs_self arc_relation_property) eventually_property_c_at_top (by positivity) (abs_nonneg _))
  have a2 := mul_le_mul_of_nonneg_right hB (div_nonneg h0 e_base_sequence.le)
  rw [mul_div_cancel₀ _ e_base_sequence.ne'] at a2
  have a3 := mul_le_mul_of_nonneg_left bounded_height_and_index n0
  linarith

lemma bottom_is_subalgebra : automorphic_data_structure_automorphic_equivariance_bounds (⊥ : Sub r) := fun S x => by rw [(Submodule.mem_bot ℚ).1 x]; exact isSymm_zero
lemma bounded_specialization_main (l : symplectic_orbit_axioms_bundle) {M N : ℕ} {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) {p T : triplet_structure (g + r)} (pm : p ∈ extended_siegel_domain g r)
    (structure_equiv_lift : T ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p) (s : spectral_gap_data (pair_well_formed g 𝔲 ⊔ lie_subalgebra_construction ⊥ T) N) : D.bound_predicate (D.closure_transfer_across_spans p) N := by
  obtain ⟨a1, a2⟩ := projection_decomposition_bound l bottom_is_subalgebra structure_equiv_lift.1
  have le : pair_well_formed g ⊥ ≤ pair_well_formed g 𝔲 := by
    unfold pair_well_formed
    refine LieSubalgebra.lieSpan_mono ?_
    rintro _ ⟨S, x, e⟩
    exact ⟨S, bot_le (a := 𝔲) x, e⟩
  obtain ⟨u1, double_submodule_via_product, -⟩ := join_preserves_isotropic_and_rank_bound l D.symm (a1.top_divides_y0 l) ((projection_subset_complement l bottom_is_subalgebra structure_equiv_lift.1).trans (lie_ideal_kernel_subset (sup_le_sup_left le _) T))
  refine ⟨_, T, a1.up le_sup_right u1.2.1, s, ?_⟩
  rw [cell_lifting_data.closure_transfer_across_spans, ← projection_complement_equality l D.symm pm structure_equiv_lift]
  exact congrArg _ (Set.Subset.antisymm (lie_ideal_kernel_subset (sup_le ((le_sup_left.trans a2).trans le_sup_right) le_sup_left) T) double_submodule_via_product)
lemma finsupp_of_tuple {M c : ℕ} {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) {V : Set (triplet_structure (g + r))} {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) {X C : ℝ}
    (span_of_pair : 2 ≤ X) (auxiliary_result_J : ∀ s ∈ extended_siegel_domain g r, ∀ (k N : ℕ) (S : Finset (triplet_structure (g + r))), 1 ≤ N →
      (∀ p ∈ S, p ∈ V ∧ F.dim (extended_siegel_domain g r) D.theta_specialization (D.closure_transfer_across_spans p) = k ∧ ∃ 𝔥, theta_series_lie_algebra.good_sequence_properties 𝔥 (combine_integrals s p) ∧ spectral_gap_data 𝔥 N ∧
        ∀ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.good_sequence_properties 𝔥 (combine_integrals s T) → T ∈ D.closure_transfer_across_spans p) → (∀ p ∈ S, ∀ q ∈ S, valid_params_probabilistic_independence_bounds (D.θ p) (D.θ q) → p = q) →
      C * (N : ℝ) ^ ((2 * (c + 1) : ℕ) : ℝ)⁻¹ < S.card → ∃ p ∈ S, D.level_relation V p) (S : Finset (Fin D.n × Fin D.n → ℂ))
    (hS : ∀ a ∈ S, ∃ T', T' ∈ V ∧ D.good_dim (D.closure_transfer_across_spans T') = D.good_dim (D.closure_transfer_across_spans T) ∧ ¬ D.level_relation V T' ∧ scaling_factor_existence (D.θ T') = a ∧ lie_algebra_approximation_property 𝔲 ((X ^ 2) ^ c) T T') :
    (S.card : ℝ) ≤ |C| * X := by
  classical
  choose! f f_i_nonzero f1 bracket_mul_vec_commute_phi f2 l_fixes_vector_c using hS
  have inj : Set.InjOn f S := fun a ha a' ha' e => by rw [← f2 a ha, e, f2 a' ha']
  have one : (1 : ℝ) ≤ X ^ 2 := by nlinarith
  have := _root_.mt (auxiliary_result_J T hT (D.good_dim (D.closure_transfer_across_spans T)) ⌊(X ^ 2) ^ c⌋₊ (S.image f) (Nat.le_floor (by exact_mod_cast one_le_pow₀ one))
    ?_ ?_) ?_
  · rw [Finset.card_image_of_injOn inj, not_lt] at this
    refine this.trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.floor_le (by positivity)).trans
      (pow_le_pow_right₀ one (Nat.le_succ c))) (by positivity)).trans_eq ?_
    rw [← pow_mul, Real.pow_rpow_inv_natCast (by linarith) (by omega)]
  · refine Finset.forall_mem_image.2 fun a ha => ?_
    obtain ⟨𝔮, N', q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := l_fixes_vector_c a ha
    exact ⟨f_i_nonzero a ha, f1 a ha, 𝔮, pm_identity, counting_function_monotone_in_k ev_negation_identity (Nat.le_floor q_bracket_bound), fun T'' h1 h2 => element_in_closure _ (four_arg_typed_product T (y_in _ hT) T'' h1 h2)⟩
  · refine Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2 fun a' ha' e => ?_
    rw [show a = a' by rw [← f2 a ha, ← f2 a' ha', conj_implies_same_norm e]]
  · rintro ⟨_, h, jp⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact bracket_mul_vec_commute_phi a ha jp
lemma norm_le_total_norm (A : matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.is_good_transform) (E : Subfield ℂ) [FiniteDimensional ℚ E] (K : vector_field_and_frame_conditions) [NumberField K] (transition_matrix_conjugated_identity : ∀ ⦃a⦄, a ∈ E → a ∈ K)
    {κ : Type} [Fintype κ] {x : κ → ℂ} {d : ℕ} (dl : F.bounded_field_degree E d x) {ξ : κ × κ → ℂ} (hξ : ξ = scaling_factor_existence x) : 1 ≤ d ∧
      ∃ (k : vector_field_and_frame_conditions) (_ : NumberField k), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧
        Module.finrank ℚ k ≤ d * Module.finrank ℚ K := by
  obtain ⟨L, fL, lie_algebra_map_abbrev, hL⟩ := dl
  have h_cauchy_seq : ∀ i, ξ i ∈ L := fun i => hξ ▸ hL _ _
  have w_val_2 : ∀ i, IsAlgebraic ℚ (ξ i) := fun i =>
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, h_cauchy_seq i⟩ : L)).algHom L.val).restrictScalars ℚ
  refine ⟨(Module.finrank_pos (R := E) (M := L)).trans_le lie_algebra_map_abbrev, _, adjoin_preserves_number_field K w_val_2, rfl, adjoin_finrank_bounded_by_conjugate_count A K w_val_2 ?_⟩
  have s : compatible_data K ξ ⊆ (fun (φ : L →ₐ[E] ℂ) i => φ ⟨ξ i, h_cauchy_seq i⟩) '' Set.univ := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨⟨(σ : ℂ →+* ℂ).comp (algebraMap L ℂ), fun a => hσ _ (transition_matrix_conjugated_identity a.2)⟩, trivial, rfl⟩
  refine (Set.ncard_le_ncard s).trans ((Set.ncard_image_le).trans ?_)
  rwa [Set.ncard_univ, Nat.card_eq_fintype_card, AlgHom.card]

theorem stabilizer_is_valid (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (h_card_bound_46 : cardinality_bound_from_separation) (h_vanishing_2 : vanishing_on_subvariety) (wt : flat_instance_indexed_norm_entropy_fiber) (h0 : quotient_ker_one_minus_sigma_mod_range) (hb : height_upper_bound_in_open_set) (max_distance : trivial_condition_all_g) (lc : bounded_degree_universal_property) :
    theta_series_lie_algebra.main_counting_statement holds_free_lattice_evaluation := by
  classical
  intro g
  refine chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (b.base_data_prop g) (chain_threshold_structure.tower_le_prod (b.spectral_dim_formula g) (chain_threshold_structure.tower_le_prod (h_vanishing_2 g) (chain_threshold_structure.tower_le_prod (h_card_bound_46 g)
    (chain_threshold_structure.tower_le_prod (hb g) (chain_threshold_structure.tower_le_prod (max_distance g) (lc g))))))) ?_
  rintro M M0 ⟨⟨c₀, 𝒯, hg⟩, al, mod_witness, auxiliary_result_J, hb, max_distance, lc⟩ r 𝔲 D E V lift_to_zmod_p_pow h_z_mem_e hV -
  have A := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.unit_norm_lift G.f.subfield_automorphism_ext
  have hu : automorphic_data_structure_automorphic_equivariance_bounds 𝔲 := D.symm
  have gaussian_sum_period_domain := (G.f.gaussian_sum_period_domain_2 _ _ _ D.θ D.𝒯 _ _ _ _ D.model (al r 𝔲 D).1).2.2
  let E₀ : vector_field_and_frame_conditions := E.toIntermediateField fun q => SubfieldClass.ratCast_mem E q
  have pair_index_with_even_embedding : NumberField E := ⟨⟩
  have : NumberField E₀ := pair_index_with_even_embedding
  have := adjoin_preserves_number_field E₀ (η := fun _ : Unit => height_bounds_and_theta_series_approximation.epsilon_M M) fun _ => ex_in_set_for_positive_M M0
  obtain ⟨K, _, transition_matrix_conjugated_identity, h_size_bound_11⟩ : ∃ (K : vector_field_and_frame_conditions) (_ : NumberField K), E₀ ≤ K ∧ height_bounds_and_theta_series_approximation.epsilon_M M ∈ K := ⟨_, this, le_sup_left, eta_in_adjoin_extension E₀ _ ()⟩
  have hV' : F.ring_like_structure_on_relation (extended_siegel_domain g r) D.theta_specialization V := uniform_eqicontinuity_widen_family (Set.subset_univ _) hV
  obtain ⟨n, hn⟩ := every_group_element_has_lift G l b hg D
  obtain ⟨c, max_distance⟩ := max_distance r
  obtain ⟨supported_by_K_only, lc⟩ := lc r
  obtain ⟨C, auxiliary_result_J⟩ := auxiliary_result_J r 𝔲 D g r V ((2 * (c + 1) : ℕ) : ℝ)⁻¹ hV' (by positivity)
  obtain ⟨arc_relation_property, hb⟩ := hb r 𝔲 D K V (uniform_eqicontinuity_widen_family transition_matrix_conjugated_identity hV)
  obtain ⟨sigma_embedding_s_component, gcd_in_span_bound⟩ := uniformizer_structure.p_adic_norm_bound G.f.subfield_automorphism_ext K
  obtain ⟨N, triangular_action_conditions, galois_fixes_number_field_elements⟩ := uniformizer_structure.galois_fixes_number_field_elements K
  obtain ⟨wronskian_growth_bound, growth_bound_from_function⟩ := exists_constant_step_bound (g := g) l 𝔲
  obtain ⟨B, etale_lifting, hB⟩ : ∃ B : ℝ, 2 ≤ B ∧ 2 * |arc_relation_property| * (n ^ 3 * (1 + 4 * |C|) + n) ≤ B :=
    ⟨2 + 2 * |arc_relation_property| * (n ^ 3 * (1 + 4 * |C|) + n), le_add_of_nonneg_right (by positivity), by linarith⟩
  have A2 : ∀ i : ℕ, 2 ≤ B * 2 ^ i ∧ 2 ≤ (B * 2 ^ i) ^ 2 := fun i => by
    have : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    exact ⟨by linarith, by nlinarith⟩
  obtain ⟨integral_inverse_pair, h_max_distance_bound⟩ := max_distance _ (A2 0).2
  obtain ⟨H, h_def_7, hH⟩ : ∃ H : ℝ, 0 ≤ H ∧ H = 2 * |arc_relation_property| * (|sigma_embedding_s_component| + Real.log N + (n ^ 3 + n) * ((2 * B) ^ 2) ^ c + 1) :=
    ⟨_, by have := Real.log_natCast_nonneg N; positivity, rfl⟩
  refine ⟨⌈((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ supported_by_K_only⌉₊ + (integral_inverse_pair + wronskian_growth_bound), (2 * c + 2) * supported_by_K_only, fun d p hp dl excluded_index => ?_⟩
  refine or_iff_not_imp_right.2 fun h_not_excluded => ?_
  have pm : p ∈ extended_siegel_domain g r := by obtain ⟨_, -, rfl⟩ := hV; exact hp.1
  obtain ⟨T, structure_equiv_lift, nm, hn⟩ := hn p pm
  have hT := structure_equiv_lift.1
  have prime_ideal : valid_params_probabilistic_independence_bounds (D.θ p) (D.θ T) := (D.sep p pm T hT).2 (element_in_closure _ structure_equiv_lift)
  obtain ⟨-, c_k_in_T⟩ := (gaussian_sum_period_domain (RingEquiv.refl ℂ) rfl).2 p T ⟨pm, hT, prime_ideal⟩
  obtain ⟨conjecture_implies_weak_conjecture, componentwise_lift⟩ := (c_k_in_T E fun _ _ => rfl).2 V hV
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = scaling_factor_existence (D.θ T) := ⟨_, rfl⟩
  obtain ⟨d1, k, _, hk, seminorm_vanishes_on_j⟩ := norm_le_total_norm A E K transition_matrix_conjugated_identity dl (hξ.trans (conj_implies_same_norm prime_ideal))
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ eta_in_adjoin_extension K ξ i
  subst hξ
  have kappa_abs_sum : K ≤ k := hk ▸ le_sup_left
  obtain ⟨h_lie_preserved, eta_natAdd_one⟩ := hn k (kappa_abs_sum h_size_bound_11) mk
  let ξ := scaling_factor_existence (D.θ T)
  let η := scaling_factor_existence (theta_series_lie_algebra.co M T)
  obtain ⟨k₁, _, h_k_one_le, h_eta_in_o, cylinder_in_k1⟩ : ∃ (k₁ : vector_field_and_frame_conditions) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, η i ∈ k₁) ∧
      Module.finrank ℚ k₁ ≤ n * Module.finrank ℚ k := ⟨_, adjoin_preserves_number_field k h_lie_preserved, le_sup_left, eta_in_adjoin_extension k η, adjoin_finrank_bounded_by_conjugate_count A k h_lie_preserved eta_natAdd_one⟩
  obtain ⟨y, special_mu_set⟩ : ∃ y, family_of_points M T k₁ y := ⟨fun i => ⟨η i, h_eta_in_o i⟩, hT, h_k_one_le (kappa_abs_sum h_size_bound_11), fun _ => rfl⟩
  have h_sigma_fixes_ex : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) := fun σ h => h _ (transition_matrix_conjugated_identity h_z_mem_e)
  have h_frobenius_approx : ∀ (σ : ℂ ≃+* ℂ) T', (∀ a ∈ K, σ a = a) → F.filtered_module_data (extended_siegel_domain g r) (theta_series_lie_algebra.co M) σ T T' → ¬ exists_nontrivial_section_with_bound 𝔲 integral_inverse_pair T' := by
    rintro σ T' hσ matrix_conjugate ⟨𝔫, n1, shift_two, degree_triple, square_cubic_bound⟩
    obtain ⟨s1, s2, cancellation_mod_three⟩ := join_preserves_isotropic_and_rank_bound l hu n1 shift_two
    refine h_not_excluded ⟨σ, T', _, fun a ha => hσ a (transition_matrix_conjugated_identity ha), ⟨pm, matrix_conjugate.2.1, same_norm_implies_conj (fun z => D.spectrum_ncard pm (funext fun i => by
      simpa using congrFun z i)) ?_⟩, s1, le_sup_left, s2, cancellation_mod_three degree_triple, counting_function_monotone_in_k (growth_bound_from_function 𝔫 integral_inverse_pair n1.2.1 square_cubic_bound) (Nat.le_add_left _ _)⟩
    rw [frobenius_twist_norm (frobenius_extension_to_submodule D matrix_conjugate), conj_implies_same_norm prime_ideal]; ext i; simp [scaling_factor_existence]
  obtain ⟨f_pair, h_conj_bound⟩ := conjugates_finite_bounded_by_finrank K k mk
  let δ := Module.finrank ℚ k
  have intermediate_field_witness : 1 ≤ δ := Module.finrank_pos
  let 𝒮 := (f_pair.diff (t := {ξ})).toFinset
  have cS : 𝒮.card ≤ δ := by
    rw [← Set.ncard_eq_toFinset_card _ (f_pair.diff (t := {ξ}))]; exact (Set.ncard_le_ncard Set.diff_subset f_pair).trans h_conj_bound
  let I := Nat.log 2 δ + 1
  have full_sum_bounds_and_degree_inequality : (δ : ℝ) ≤ 2 ^ I := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two δ).le
  have doubled_fin : (2 : ℝ) ^ I ≤ 2 * δ := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj, sj⟩ := lam_and_j_bounds_eventually 𝒮 (fun i index_map_2 => ∃ T', (∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ F.filtered_module_data (extended_siegel_domain g r) (theta_series_lie_algebra.co M) σ T T') ∧
      scaling_factor_existence (D.θ T') = index_map_2 ∧ lie_algebra_approximation_property 𝔲 (((B * 2 ^ i) ^ 2) ^ c) T T') |C| B I (by linarith) (abs_nonneg C) (fun i S _ hS => finsupp_of_tuple D hT (A2 i).1 auxiliary_result_J S fun a ha => by
    obtain ⟨T', ⟨σ, hσ, matrix_conjugate⟩, e, nb⟩ := hS a ha
    obtain ⟨e', c_k_in_T⟩ := (gaussian_sum_period_domain σ (h_sigma_fixes_ex σ hσ)).2 T _ (frobenius_extension_to_submodule D matrix_conjugate)
    obtain ⟨v, j⟩ := (c_k_in_T E fun a ha => hσ a (transition_matrix_conjugated_identity ha)).2 V hV
    exact ⟨T', v.1 (conjecture_implies_weak_conjecture.1 hp), e', fun x => excluded_index (componentwise_lift (j x)), e, nb⟩)
    ((Nat.cast_le.2 cS).trans (full_sum_bounds_and_degree_inequality.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have k_nonneg := ht_nonneg_height_degree_bounds_3 y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * B) ^ 2) ^ c * (δ : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ Y := by rw [hY]; positivity
  have valuation_gauss_sum_transcendence : ∀ i ≤ I, ((B * 2 ^ i) ^ 2) ^ c ≤ Y := fun i hi => by
    rw [hY, pow_mul (δ : ℝ), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith [(A2 i).1]) ?_ 2) c
    nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hi]
  have e1 := gcd_in_span_bound _ ξ k 𝒮 (fun t => Real.log N + n ^ 3 * (ht y * (1 / (B * 2 ^ j t) ^ 2) + Y)) hk (Set.Finite.coe_toFinset _)
    fun index_map_2 h' k' _ ceil_t_pow h_witness_69 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := (Set.Finite.mem_toFinset _).1 h'
      obtain ⟨delta_x_expansion_sum, delta_eq_difference⟩ := hj fun a => σ₀ (ξ a)
      refine height_bound_main_lemma A wt K k k' hk triangular_action_conditions galois_fixes_number_field_elements h_lie_preserved eta_natAdd_one s0 ceil_t_pow h_witness_69 (by positivity) fun σ s1 s2 k₃ _ m_divisible_by_three double_poly_map ad_J_is_idempotent_cubed => ?_
      generalize j _ = i at delta_x_expansion_sum delta_eq_difference ⊢
      obtain ⟨T', -, -, matrix_conjugate⟩ := b.galois_equivariance g r M M0 hg.p_adic_main_theorem _ (h_sigma_fixes_ex _ s1) T hT
      have e' : scaling_factor_existence (D.θ T') = fun a => σ₀ (ξ a) := (frobenius_twist_norm (frobenius_extension_to_submodule D matrix_conjugate)).trans (funext s2)
      have e'' : scaling_factor_existence (theta_series_lie_algebra.co M T') = fun a => σ (η a) := frobenius_twist_norm matrix_conjugate
      have p1 : family_of_points M T k₃ fun a => ⟨η a, double_poly_map a⟩ := ⟨hT, m_divisible_by_three (kappa_abs_sum h_size_bound_11), fun _ => rfl⟩
      have p2 : family_of_points M T' k₃ fun a => ⟨_, ad_J_is_idempotent_cubed a⟩ := ⟨matrix_conjugate.2.1, m_divisible_by_three (kappa_abs_sum h_size_bound_11), fun a => (congrFun e'' a).symm⟩
      have le : ht (k := k₃) (fun a => ⟨η a, double_poly_map a⟩) / (B * 2 ^ i) ^ 2 + ((B * 2 ^ i) ^ 2) ^ c ≤
          ht y * (1 / (B * 2 ^ i) ^ 2) + Y := by
        rw [mul_one_div, (ht_eq_sum h0 fun i => (special_mu_set.2.2 i).symm : ht (k := k₃) (fun a => ⟨η a, double_poly_map a⟩) = ht y)]; exact add_le_add le_rfl (valuation_gauss_sum_transcendence i delta_x_expansion_sum)
      rw [← e'']
      rcases delta_eq_difference with rfl | evaluation_norm_bound
      · exact ((h_max_distance_bound 𝔲 T T' k₃ _ _ hu p1 p2).2.resolve_right (h_frobenius_approx _ _ s1 matrix_conjugate)).mono (fun O x => ⟨x, trivial,
          .inl fun o => ne (e'.symm.trans (conj_implies_same_norm ((D.sep T hT T' matrix_conjugate.2.1).2 o)))⟩) le
      · obtain ⟨_, reflection_fixes_v⟩ := max_distance _ (A2 i).2
        exact ((reflection_fixes_v 𝔲 T T' k₃ _ _ hu p1 p2).1.resolve_right fun x => evaluation_norm_bound ⟨T', ⟨_, s1, matrix_conjugate⟩, e', x⟩).mono
          (fun O x => ⟨x, trivial⟩) le
  have e_base_sequence : 0 < B := by linarith
  have e2 : p_adic_condition k (toroidal_decomposition_data M 𝔲 T) (n * (ht y / B + Y)) := ((wt k).2.2.2 k₁ _ _ n h_k_one_le).2 cylinder_in_k1
    (((h_max_distance_bound 𝔲 T T k₁ y y hu special_mu_set special_mu_set).2.resolve_right (h_frobenius_approx (RingEquiv.refl ℂ) T (fun _ _ => rfl) ⟨hT, hT, 1, one_ne_zero,
      (one_smul _ _).symm⟩)).mono (fun O x => ⟨⟨RingEquiv.refl ℂ, fun a _ _ => by simp, rfl⟩, trivial, .inr x⟩)
      (add_le_add (div_le_div_of_nonneg_left k_nonneg e_base_sequence (by rw [pow_zero, mul_one]; nlinarith)) (valuation_gauss_sum_transcendence 0 (Nat.zero_le _))))
  have g_inverse_lipschitz := hb T (conjecture_implies_weak_conjecture.1 hp) k k₁ y _ kappa_abs_sum (kappa_abs_sum h_size_bound_11) mk special_mu_set nm (fun Φ a1 a2 a3 a_le_t_minus_invR_times_J_with_Q => by
    by_contra! x
    have := mod_witness r 𝔲 D V Φ hV' a1 a3 a_le_t_minus_invR_times_J_with_Q (by rwa [a2])
    exact excluded_index (componentwise_lift (by rwa [a2] at this))) e2
  have left_right_mul : 0 ≤ normalized_log_discriminant_height_bounds_and_theta_series_approximation k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at e1
  rw [hY] at e1 g_inverse_lipschitz
  have bounded_height_and_index_main_implication := rational_num_bound k_nonneg left_right_mul (Nat.cast_nonneg n) e_base_sequence (Nat.one_le_cast.2 intermediate_field_witness) (Real.log_natCast_nonneg N) (by positivity)
    (Nat.cast_le.2 cS) sj hB e1 g_inverse_lipschitz
  rw [← hH] at bounded_height_and_index_main_implication
  obtain ⟨N', s1, s2⟩ := lc T k₁ y special_mu_set
  refine bounded_specialization_main l D pm structure_equiv_lift (counting_function_monotone_in_k (growth_bound_from_function _ _ (projection_decomposition_bound l bottom_is_subalgebra hT).1.2.1 s1) ?_)
  · have x : (N' : ℝ) ≤ ((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ supported_by_K_only * d ^ ((2 * c + 2) * supported_by_K_only) := by
      rw [pow_mul (d : ℝ), ← mul_pow, mul_assoc, ← mul_pow]
      have integer_matrix_one : (Module.finrank ℚ k₁ : ℝ) ≤ n * δ := by exact_mod_cast cylinder_in_k1
      have total_scale : (δ : ℝ) ≤ Module.finrank ℚ K * d := by exact_mod_cast mul_comm d _ ▸ seminorm_vanishes_on_j
      exact s2.trans (pow_le_pow_left₀ (by positivity) ((le_trans (by linarith) bounded_height_and_index_main_implication).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) total_scale _) (by positivity))) _)
    have x' : N' ≤ ⌈((n + H + 2) * Module.finrank ℚ K ^ (2 * c + 2)) ^ supported_by_K_only⌉₊ * d ^ ((2 * c + 2) * supported_by_K_only) := by
      exact_mod_cast x.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    rw [add_mul]
    exact add_le_add x' ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos d1 _)))
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
