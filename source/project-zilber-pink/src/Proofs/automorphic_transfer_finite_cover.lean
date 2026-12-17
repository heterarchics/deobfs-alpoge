import Proofs.coroot_subspace_invariance

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L augmented_filter_structure matrix_quadratic_form_bounds.F diophantine_approximation_structure_automorphic_transfer_framework MvPolynomial Module
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open theta_series_lie_algebra (chain_threshold_structure.mono chain_threshold_structure.tower_le_prod)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem algebraic_fixed_point {t : Set ℂ} (ht : t.Finite) (h : t ⊆ algebraic_closure_Q_in_C) : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ a ∈ t, σ a = a := by
  obtain ⟨E, e1, e2, g_inverse_lipschitz⟩ := theta_series_lie_algebra.finite_subset_in_finite_dim_subfield ht h
  obtain ⟨ζ, z⟩ := Field.exists_primitive_element ℚ E
  refine ⟨ζ, theta_series_lie_algebra.iff_is_algebraic.1 (g_inverse_lipschitz ζ.2), fun σ s a u => ?_⟩
  have : ∀ b ∈ IntermediateField.adjoin ℚ {ζ}, σ (b : E) = b := fun b hb => by
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact s
    | algebraMap q => simp
    | add _ _ _ _ a b => simp [a, b]
    | inv _ _ a => simp [a]
    | mul _ _ _ _ a b => simp [a, b]
  exact this ⟨a, e2 u⟩ (z.ge trivial)
theorem special_set_factorization_property {S S' : diophantine_approximation_structure_automorphic_transfer_framework} {R : S.A → S'.A → Prop} (cl : ∃ 𝓡 : Set (MvPolynomial (S.κ ⊕ S'.κ) ℂ), (∀ f ∈ 𝓡, theta_series_lie_algebra.Over algebraic_closure_Q_in_C f) ∧
    ∀ p ∈ S.X, ∀ p' ∈ S'.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → ((∀ f ∈ 𝓡, eval (Sum.elim (a • S.θ p) (b • S'.θ p')) f = 0) ↔ R p p')) :
    ∃ t : Set ℂ, t.Finite ∧ t ⊆ algebraic_closure_Q_in_C ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ t, σ a = a) →
    ∀ p p' p₁ p₁', R p p' → filtered_module_data S.X S.θ σ p p₁ → filtered_module_data S'.X S'.θ σ p' p₁' → R p₁ p₁' := by
  obtain ⟨𝓡, r1, r2⟩ := cl
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝓡).1 (IsNoetherian.noetherian (Ideal.span 𝓡))
  refine ⟨⋃ f ∈ s, (fun m => f.coeff m) '' f.support, s.finite_toSet.biUnion fun f _ => f.support.finite_toSet.image _, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun f u => Set.image_subset_iff.2 fun m _ => r1 f (s1 u) m
  rintro σ hσ p p' p₁ p₁' h ⟨a1, a2, c, c0, e⟩ ⟨bound_iterated, k_leq_R_bound, c', h_obtained_2, e'⟩
  refine (r2 p₁ a2 p₁' k_leq_R_bound _ _ (inv_ne_zero c0) (inv_ne_zero h_obtained_2)).1 fun f hf => ?_
  rw [e, e', inv_smul_smul₀ c0, inv_smul_smul₀ h_obtained_2]
  refine (show Submodule.span _ (s : Set _) ≤ RingHom.ker (eval _) from Submodule.span_le.2 fun f u => ?_) (s2.le (Submodule.subset_span hf))
  have := congrArg σ ((r2 p a1 p' bound_iterated 1 1 one_ne_zero one_ne_zero).2 h f (s1 u))
  rw [eval_eq, map_sum, map_zero] at this
  refine (eval_eq _ _).trans (Eq.trans (Finset.sum_congr rfl fun m v => ?_) this)
  rw [map_mul, hσ _ (Set.mem_biUnion u ⟨m, v, rfl⟩), map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rcases i with i | i <;> simp
theorem finite_transversal {G : Type} [Group G] {H K G₁ : Subgroup G} (h : K ≤ G₁) (f : (H.subgroupOf G₁).FiniteIndex) :
    ∃ T : Set G, T.Finite ∧ ∀ δ ∈ K, ∃ δ' ∈ T, δ' ∈ K ∧ δ'⁻¹ * δ ∈ H := by
  let φ : K → G₁ ⧸ H.subgroupOf G₁ := fun δ => (⟨δ.1, h δ.2⟩ : G₁)
  refine ⟨_, Set.finite_range fun q => (Function.invFun φ q).1, fun δ u => ⟨_, ⟨φ ⟨δ, u⟩, rfl⟩, Subtype.prop _, ?_⟩⟩
  exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (Function.invFun_eq (f := φ) ⟨⟨δ, u⟩, rfl⟩))
theorem matrix_kronecker_sigma {κ κ' : Type} {u u' : κ → ℂ} {v v' : κ' → ℂ} (h : valid_params_probabilistic_independence_bounds (fun i : κ × κ' => u i.1 * v i.2) fun i => u' i.1 * v' i.2)
    (a : u' ≠ 0) (b : v' ≠ 0) : valid_params_probabilistic_independence_bounds u u' ∧ valid_params_probabilistic_independence_bounds v v' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 a
  obtain ⟨j, hj⟩ := Function.ne_iff.1 b
  have e : ∀ i j, u' i * v' j = s * (u i * v j) := fun i j => congrFun e (i, j)
  have z := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((e i j).symm.trans_ne (mul_ne_zero hi hj)))
  exact ⟨⟨s * v j / v' j, div_ne_zero (mul_ne_zero s0 z.2) hj, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, e]; ring⟩,
    ⟨s * u i / u' i, div_ne_zero (mul_ne_zero s0 z.1) hi, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, e]; ring⟩⟩

variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}
def hypothesis_structure_nonzero_weights (𝔲 : theta_series_lie_algebra.Sub r) (n : ℕ) (l : B.L r) (x : B.P r) : Prop := compatible_tau_lie l x ∧ theta_series_lie_algebra.pair_well_formed g 𝔲 ≤ l.1 ∧ theta_series_lie_algebra.shifted_set l.1 x.1 ⊆ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.combined_lie_algebra 𝔲 x.1) x.1 ∧
  B.E.shifted_set l.2 (B.shifted_value x) ⊆ B.E.shifted_set (B.E.minimal_sub_object (B.shifted_value x)) (B.shifted_value x) ∧ theta_series_lie_algebra.product_height l.1 x.1 + B.E.product_height l.2 (B.shifted_value x) = n
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (trace_nonneg_from_posdef : local_contractibility)
include a x₀ trace_nonneg_from_posdef
theorem membership_transfer_between_jets {γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)} (i : theta_series_lie_algebra.fixes_low_vectors γ) {δ : gl_int B.D.n} (d : δ ∈ B.D.tag_of 3) :
    (∀ x ∈ B.X r, map_submodule_by_linear γ δ x ∈ B.X r ∧ B.E.sd (B.shifted_value (map_submodule_by_linear γ δ x)) = B.E.sd (B.shifted_value x)) ∧
    ∀ l : B.L r, ∃ l' : B.L r, (∀ N, spectral_gap_data l N → spectral_gap_data l' N) ∧ ∀ n, ∀ x ∈ B.X r, hypothesis_structure_nonzero_weights 𝔲 n l x → hypothesis_structure_nonzero_weights 𝔲 n l' (map_submodule_by_linear γ δ x) := by
  obtain ⟨η, e, -, t1, t2⟩ := (trace_nonneg_from_posdef g r B).1 γ i δ d
  refine ⟨fun x h => ⟨(t1 x h).1, by rw [(t1 x h).2]; exact sd_decreases_under_group_action x₀ e ((B.prod_card_bound.2.1 _ _).2 ⟨B.pi_single_one_degree_bound.2.2.2.2.1.1 h.1.2, h.2⟩)⟩, fun l => ?_⟩
  obtain ⟨l', c1, c2, abs_le_one_cases, main_result_step_three⟩ := t2 l
  refine ⟨l', abs_le_one_cases, fun n x h ⟨g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ => ?_⟩
  obtain ⟨-, u1, double_submodule_via_product⟩ := theta_series_lie_algebra.approx_trace_zero a.G a.l i c1
  obtain ⟨-, -, triple_product_of_t_minus_one_is_zero, u4⟩ := double_submodule_via_product _ h.1
  have h_snd_bound := ((theta_series_lie_algebra.approx_trace_zero a.G a.l i (theta_series_lie_algebra.subalgebra_action_compatibility a.G a.l i 𝔲 h.1)).2.2 _ h.1).2.2.1
  obtain ⟨-, v1, v2, v3, -⟩ := equivariance_of_subspace_constructions_under_group_action x₀ e g1.2
  have bound_g_by_beta_J := (equivariance_of_subspace_constructions_under_group_action x₀ e (strong_implies_weak_condition (projection_satisfies_relation g1.2.1))).2.1
  refine ⟨(main_result_step_three x g1).1, u1 _ g2, triple_product_of_t_minus_one_is_zero.ge.trans ((Set.image_mono eta2_over_eta3_cubed).trans h_snd_bound.le), ?_, ?_⟩
  · rw [(t1 x h).2, c2, v3, ← v1, ← bound_g_by_beta_J]; exact Set.image_mono analytic_zeta_polynomial_dependence_result
  · rw [(t1 x h).2, c2, v2, ← integer_null_vector_existence_result]; exact congrArg (· + _) u4
theorem finite_level_cover_result (gamma_existence_2 : finite_covering_property_automorphic_transfer_framework) (proper_subgroup_existence : bounded_lattice_enumeration) {𝒯} (graded_alg_hom_iterated : theta_series_lie_algebra.main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (M0 : 0 < M) (N : ℕ) : ∃ 𝒩 : Set (B.L r), 𝒩.Finite ∧
    ∀ n l, ∀ x ∈ B.X r, hypothesis_structure_nonzero_weights 𝔲 n l x → spectral_gap_data l N → ∃ l' ∈ 𝒩, ∃ z ∈ jet_universe_contains_special_set M {x}, hypothesis_structure_nonzero_weights 𝔲 n l' z := by
  obtain ⟨c, F, c0, f, hr⟩ := gamma_existence_2 g r B
  choose 𝒩 n1 shift_two using fun p : gl_int B.E.n × B.D.cone_data_approximation_admissibility => (proper_subgroup_existence g r B).2 p.1 p.2 c N c0
  obtain ⟨G, hG⟩ := graded_alg_hom_iterated.fin
  obtain ⟨T, t1, t2⟩ := finite_transversal (set_antitone_in_M x₀.lv B.D (one_dvd 3)) ((x₀.idx B.D).1 M M0).2
  choose! τ _ hτ using fun (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)) (i : theta_series_lie_algebra.fixes_low_vectors γ) δ d => (membership_transfer_between_jets (𝔲 := 𝔲) (B := B) (δ := δ) a x₀ trace_nonneg_from_posdef i d).2
  refine ⟨_, ((G.finite_toSet.prod t1).prod (f.biUnion fun p _ => n1 p)).image fun q => τ q.1.1⁻¹ q.1.2⁻¹ q.2, fun n l x h h_mu_property sz => ?_⟩
  obtain ⟨γ, i, δ, d, p, m, re⟩ := hr x h
  obtain ⟨u1, double_submodule_via_product⟩ := membership_transfer_between_jets (𝔲 := 𝔲) a x₀ trace_nonneg_from_posdef i d
  obtain ⟨l₁, s1, s2⟩ := double_submodule_via_product l
  obtain ⟨g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := s2 n x h h_mu_property
  obtain ⟨l₂, double_poly_map, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := (shift_two p _ _ re (s1 N sz)).2 g1
  obtain ⟨γ', q_bracket_bound, pm_identity, ev_negation_identity⟩ := (hG γ i).2
  obtain ⟨δ', four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness⟩ := t2 δ d
  have i' := theta_series_lie_algebra.units_inv a.l pm_identity
  refine ⟨_, ⟨((γ', δ'), l₂), ⟨⟨q_bracket_bound, four_arg_typed_product⟩, Set.mem_biUnion m double_poly_map⟩, rfl⟩, _, ⟨_, ev_negation_identity, _, pointwise_has_witness, x, rfl, (transitivity_of a i i' _ _ h).symm⟩,
    hτ _ i' _ (inv_mem field_extension_rational_function_closure) l₂ n _ (u1 x h).1 ⟨card_le_two_pow_T, le_two_pow_T _ g2, block_matrix_assembly.le.trans eta2_over_eta3_cubed, by rw [k_leq_R_bound]; exact analytic_zeta_polynomial_dependence_result, ?_⟩⟩
  rw [k_leq_R_bound, ← integer_null_vector_existence_result, le_antisymm (theta_series_lie_algebra.lie_ideal_monotone bound_iterated _) ((theta_series_lie_algebra.weight_meet_inequality a.l g1.1 card_le_two_pow_T.1 block_matrix_assembly.ge).trans (theta_series_lie_algebra.lie_ideal_monotone inf_le_right _))]

omit trace_nonneg_from_posdef in
set_option maxHeartbeats 800000 in
theorem bounded_pred_scaled (M_of : transfer_structure_congruence.step_2_commutator_property) (existence_of_commuting_projection : group_action_analytic_chart_data.algebraic_structure_statement) : theorem_main_2_statement := by
  classical
  intro matrix_conjugate trace_nonneg_from_posdef gamma_existence_2 l1 proper_subgroup_existence basis_product al mk sl S g
  refine chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (al g) (mk S g)) (chain_threshold_structure.tower_le_prod (sl S g) (chain_threshold_structure.tower_le_prod (a.b.base_data_prop g) (a.b.spectral_dim_formula g)))) ?_
  rintro M M0 ⟨⟨al, mk⟩, sl, ⟨c₀, 𝒯, hg⟩, am⟩ h3 f b
  have bs := fun D => (S.C D).base M M0 h3
  have L := (l1 g b.r b.B).2
  have ad := fun (b : separating_model_data g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_orbit_dim_eq : ∀ (b : separating_model_data g M), ∀ x ∈ b.B.X b.r, (f b).closure_transfer_across_spans.sd x + finrank ℚ b.𝔲 = product_height (combined_lie_algebra b.𝔲 x) x := fun b x hx =>
    (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1 _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  have inv : ∀ (b : separating_model_data g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ jet_universe_contains_special_set M {p}, x ∈ b.B.X b.r ∧ product_height (combined_lie_algebra b.𝔲 x) x = product_height (combined_lie_algebra b.𝔲 p) p ∧
      theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra b.𝔲 x.1) x.1 = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra b.𝔲 p.1) p.1 ∧ b.B.E.sd (b.B.shifted_value x) = b.B.E.sd (b.B.shifted_value p) ∧
      b.B.D.sd x.2 = b.B.D.sd p.2 ∧ ∀ c, b.structure_idempotent_commutation c p → b.structure_idempotent_commutation c x := by
    rintro b p hp _ ⟨γ, u, δ, v, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    have i := theta_series_lie_algebra.bounded_element_satisfies_condition a.l u
    have d := set_antitone_in_M x₀.lv _ h3 v
    have t := (membership_transfer_between_jets (𝔲 := b.𝔲) a x₀ trace_nonneg_from_posdef i d).1 p hp
    exact ⟨t.1, (transport_preserves_fiber_and_metric trace_nonneg_from_posdef l1 b.𝒟.symm i d hp).2.2, ((theta_series_lie_algebra.approx_trace_zero a.G a.l i (theta_series_lie_algebra.subalgebra_action_compatibility a.G a.l i _ hp.1)).2.2 _ hp.1).2.2.2, t.2,
      sd_decreases_under_group_action x₀ (((x₀.lv _ 3).1 δ).1 d).1 hp.2, fun c => Or.imp (valuation_preserved_under_group_action a b.𝒟.symm i) (valuation_invariant_under_group_action_automorphic_transfer_framework x₀ existence_of_commuting_projection d)⟩
  have matrix_map_subtype : ∀ (b : separating_model_data g M) (σ : ℂ ≃+* ℂ) p p₁, σ (matrix_quadratic_form_bounds.ex (1 / (2 * M ^ 2))) = matrix_quadratic_form_bounds.ex (1 / (2 * M ^ 2)) → σ ((S.C b.B.D).ζ M) = (S.C b.B.D).ζ M →
      filtered_module_data (b.B.X b.r) (b.θ S) σ p p₁ → theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra b.𝔲 p₁.1) p₁.1 = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra b.𝔲 p.1) p.1 ∧ b.B.D.sd p₁.2 = b.B.D.sd p.2 := by
    rintro b σ p p₁ integer_matrix_one total_scale ⟨h1, h2, h⟩
    obtain ⟨u, v⟩ := matrix_kronecker_sigma (u := fun i => σ (b.𝒟.θ p.1 i)) (v := fun i => σ ((S.C b.B.D).θ M p.2 i))
      (by simp only [slice_by_index, map_mul] at h; exact h) (b.𝒟.spectrum_ncard h2.1) ((bs _).1.model.ne _ h2.2)
    have e1 := (((a.G.f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ b.𝒟.model (am _ _ b.𝒟).1).2.2 σ integer_matrix_one).2 _ _ ⟨h1.1, h2.1, u⟩).1
    have e2 := theta_series_lie_algebra.cell_lifting_data.degree_plus_finrank_identity_for_torus a.l (D := b.𝒟) (am _ _ _) h1.1
    have g_inverse_lipschitz := theta_series_lie_algebra.cell_lifting_data.degree_plus_finrank_identity_for_torus a.l (D := b.𝒟) (am _ _ _) h2.1
    obtain ⟨x1, c0_prime_bound⟩ := (S.C b.B.D).ex M σ M0 h3 total_scale
    obtain ⟨y, w, m1, double_poly_map⟩ := x1 _ h1.2
    obtain ⟨-, one_le_y_x, s, s0, y2⟩ := c0_prime_bound _ _ _ m1 double_poly_map
    obtain ⟨s', h_coefficient_update, h_zero_set_cover⟩ := v
    obtain ⟨δ, d, e⟩ := ((bs _).1.sep y one_le_y_x _ h2.2).1 ⟨s' * s⁻¹, mul_ne_zero h_coefficient_update (inv_ne_zero s0), by
      rw [y2, h_zero_set_cover, mul_smul, inv_smul_smul₀ s0]⟩
    exact ⟨g_inverse_lipschitz.symm.trans ((congrArg (· + _) e1).trans e2), by rw [e, sd_decreases_under_group_action x₀ (((x₀.lv _ M).1 δ).1 d).1 one_le_y_x, (matrix_conjugate S _ σ _ _ _ m1).1]⟩
  let J := {l : b.B.L b.r × ℕ // ∃ x, hypothesis_structure_nonzero_weights b.𝔲 l.2 l.1 x}
  choose x₁ hx₁ using fun j : J => j.2
  choose 𝔮 h_lie_subalgebra theta_series_sub h_cell_lifting t E' e' h s1 s2 R cancellation_mod_three existence_bound_nat_param using fun j : J => sl h3 f b _ _ (hx₁ j).1 (hx₁ j).2.1
  let G := fun (j : J) (p : b.B.P b.r) (p' : (b.B.up (h j)).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up (h j)).X b.r ∧
    ∃ x ∈ jet_universe_contains_special_set M {p}, ∃ x' ∈ jet_universe_contains_special_set (B := b.B.up (h j)) M {p'}, bounded_by_s_class j.1.1 (h_lie_subalgebra j) (t j) x x' ∧ hypothesis_structure_nonzero_weights b.𝔲 j.1.2 j.1.1 x
  have simple_lie_algebra_embedding : ∀ (j : J), ∀ p ∈ b.B.X b.r, ∀ x ∈ jet_universe_contains_special_set M {p}, hypothesis_structure_nonzero_weights b.𝔲 j.1.2 j.1.1 x → ∃ p', G j p p' := fun j p hp x u v =>
    let ⟨x', w⟩ := (s2 j x v.1).2.2
    ⟨x', hp, ⟨w.2.1.1, w.2.2.2.1.1⟩, x, u, x', element_in_closure rfl, w, v⟩
  have g_at_base : ∀ p ∈ b.B.X b.r, hypothesis_structure_nonzero_weights b.𝔲 (finrank ℚ b.𝔲) (theta_series_lie_algebra.pair_well_formed g b.𝔲, ⊥) p := fun p hp => by
    have n := ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1
    have e := finrank_meet_eq_double_dim n.2
    have z : finrank ℝ ↥(real_span_lie (⊥ : nat_le_mul_class b.B.E.n) ⊓ b.B.E.pp (b.B.shifted_value p)) ≤ 0 :=
      (Submodule.finrank_mono inf_le_left).trans (finrank_real_span_eq_rational.trans (finrank_bot _ _)).le
    have m := (((a.l.orbit_stabilizer_axioms_2 g b.r).2.2 _ hp.1).2.2.2.2.2 _ b.𝒟.symm).2.2.1
    exact ⟨n, le_rfl, theta_series_lie_algebra.lie_ideal_kernel_subset le_sup_right _, partial_coroot_sum_monotone_in_lattice bot_le, by dsimp only at e ⊢; omega⟩
  obtain ⟨p₀, hp₀⟩ := ((f b).spec.sub _ (f b).spec.top).1.2.1
  refine ⟨J, _, R, G, fun j => j.1.2, finrank ℂ (matrix_quadratic_form_bounds.triplet_structure (g + b.r)) + finrank ℝ (vec_2 b.B.E.n ℝ),
    ⟨⟨(_, _), p₀, g_at_base p₀ hp₀⟩, fun p hp => simple_lie_algebra_embedding _ p hp p (element_in_closure rfl) (g_at_base p hp)⟩, fun j => ⟨?_, ?_, ?_, fun c => ?_⟩⟩
  · exact (hx₁ j).2.2.2.2.ge.trans (add_le_add (Submodule.finrank_le _) ((Nat.div_le_self _ _).trans (Submodule.finrank_le _)))
  · rintro p p' ⟨hp, hp', x, u, x', v, w, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, -⟩
    refine ⟨(existence_bound_nat_param j p hp p' hp').2 ⟨x, u, x', v, w⟩, ?_⟩
    obtain ⟨y0_in_domain_X, one_le_y_x, -⟩ := inv b p hp x u
    have y2 : product_height (combined_lie_algebra (theta_series_sub j) x') x' = product_height (combined_lie_algebra (theta_series_sub j) p') p' := (inv ⟨_, _, h_cell_lifting j, b.B.up (h j)⟩ p' hp' x' v).2.1
    have h_zero_set_cover : _ + finrank ℚ (theta_series_sub j) = product_height (combined_lie_algebra (theta_series_sub j) p') p' := h_orbit_dim_eq ⟨_, _, h_cell_lifting j, b.B.up (h j)⟩ p' hp'
    have def_delta_weighted_term := h_orbit_dim_eq b p hp
    have h_self_of_nhds_2 := (basis_product g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ x x' (s1 j) g2 (s2 j x g1).1 w).1
    have h_pred := (((L _ x).2 g1).2.2.2 _ ((L _ x).1 (ad b x y0_in_domain_X)).1).2.2.2.1 fun z q => ⟨eta2_over_eta3_cubed q.1, analytic_zeta_polynomial_dependence_result q.2⟩
    have h_growth_bound_9 := (s2 j x g1).2.1
    have y_le_y_pow8 := cancellation_mod_three j
    show (f ⟨_, _, h_cell_lifting j, b.B.up (h j)⟩).closure_transfer_across_spans.sd p' + (R j).lam ≤ (f b).closure_transfer_across_spans.sd p
    omega
  · obtain ⟨t₁, t1, t2, sum_bounded_by_next_growth⟩ := special_set_factorization_property (R j).cl
    obtain ⟨ζ, integer_matrix_one, total_scale⟩ := mk b.r b.𝔲 b.𝒟 h3 b.B
    obtain ⟨ξ, power_p_minus_one_in_closure, four_vector_interleave⟩ := algebraic_fixed_point ((((t1.insert ζ).insert (matrix_quadratic_form_bounds.ex (1 / (2 * M ^ 2)))).insert ((S.C b.B.D).ζ M)).insert ((S.C b.B.E).ζ M))
      (Set.insert_subset (theta_series_lie_algebra.iff_is_algebraic.2 (bs _).2) (Set.insert_subset (theta_series_lie_algebra.iff_is_algebraic.2 (bs _).2)
        (Set.insert_subset (theta_series_lie_algebra.reciprocal_even_square_is_algebraic M0) (Set.insert_subset (theta_series_lie_algebra.iff_is_algebraic.2 integer_matrix_one) t2))))
    refine ⟨ξ, power_p_minus_one_in_closure, ?_⟩
    rintro σ hσ p p' p₁ p₁' ⟨hp, hp', x, u, x', v, w, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ c1 c2
    have convexity_bound := four_vector_interleave σ hσ
    simp only [Set.forall_mem_insert] at convexity_bound
    obtain ⟨value_preservation, h_value_pres, iota_pow_eight, h_adjoin_ext, convexity_bound⟩ := convexity_bound
    obtain ⟨y, u', y', v', w'⟩ := (existence_bound_nat_param j _ c1.2.1 _ c2.2.1).1 (sum_bounded_by_next_growth σ convexity_bound _ _ _ _ ((existence_bound_nat_param j p hp p' hp').2 ⟨x, u, x', v, w⟩) c1 c2)
    refine ⟨c1.2.1, c2.2.1, y, u', y', v', w', w'.1, g2, ?_⟩
    obtain ⟨a0, -, a1, a2, -⟩ := inv b p hp x u
    obtain ⟨index_three, -, bound_iterated, k_leq_R_bound, -⟩ := inv b p₁ c1.2.1 y u'
    obtain ⟨-, -, a3 : theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra (theta_series_sub j) x'.1) x'.1 = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra (theta_series_sub j) p'.1) p'.1, -, a_le_t_minus_invR_times_J_with_Q : b.B.E.sd x'.2 = b.B.E.sd p'.2, -⟩ :=
      inv ⟨_, _, h_cell_lifting j, b.B.up (h j)⟩ p' hp' x' v
    obtain ⟨-, -, card_le_two_pow_T : theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra (theta_series_sub j) y'.1) y'.1 = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra (theta_series_sub j) p₁'.1) p₁'.1, -, block_matrix_assembly : b.B.E.sd y'.2 = b.B.E.sd p₁'.2, -⟩ :=
      inv ⟨_, _, h_cell_lifting j, b.B.up (h j)⟩ p₁' c2.2.1 y' v'
    have d1 := (matrix_map_subtype b σ _ _ iota_pow_eight h_value_pres c1).1
    obtain ⟨d2 : theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra (theta_series_sub j) p₁'.1) p₁'.1 = theta_series_lie_algebra.product_height (theta_series_lie_algebra.combined_lie_algebra (theta_series_sub j) p'.1) p'.1, d3 : b.B.E.sd p₁'.2 = b.B.E.sd p'.2⟩ :=
      matrix_map_subtype ⟨_, _, h_cell_lifting j, b.B.up (h j)⟩ σ _ _ iota_pow_eight value_preservation c2
    obtain ⟨m, hm⟩ := (total_scale σ h_adjoin_ext p hp).2 _ c1
    have D4_vec_mul_injective := (matrix_conjugate S _ σ _ _ _ hm).1
    obtain ⟨e1, e2, -⟩ := a.l.rank_exchange g b.r _ _ _ b.𝔲 _ _ _ (s1 j) g2 (s2 j x g1).1 w.2.1 w.2.2.1
    obtain ⟨g_inverse_lipschitz, eventually_property_c_at_top, -⟩ := a.l.rank_exchange g b.r _ _ _ b.𝔲 _ _ _ (s1 j) g2 (s2 j y w'.1).1 w'.2.1 w'.2.2.1
    have bounded_height_and_index_main_implication := (s2 j x g1).1.rank_formula_two_times_dim a.l (s2 j y w'.1).1
    have nonzero_weight_existence_main_implication_chains_2 := w.2.2.1.rank_formula_two_times_dim a.l w'.2.2.1
    have h_weight_2 : _ ≤ theta_series_lie_algebra.product_height (_ ⊓ theta_series_lie_algebra.combined_lie_algebra b.𝔲 x.1) x.1 := theta_series_lie_algebra.weight_meet_inequality a.l g1.1 ((ad b x a0).1.top_divides_y0 a.l) eta2_over_eta3_cubed
    have f1 := (basis_product g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ x x' (s1 j) g2 (s2 j x g1).1 w).2.1
    have f2 := (basis_product g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ y y' (s1 j) g2 (s2 j y w'.1).1 w').2.1
    have l_fixes_vector_c := dimension_bound_for_intersection x₀ g1.2 (strong_implies_weak_condition (projection_satisfies_relation g1.2.1)) analytic_zeta_polynomial_dependence_result
    have bracket_mul_vec_commute_phi := maximizer_dominates g1.2 w'.1.2.1
    have bracket_c_a_zero := maximizer_dominates w'.1.2 g1.2.1
    exact ⟨((a.l.orbit_topology g b.r _ _ w'.1.1).2.2.2.1 (theta_series_lie_algebra.combined_lie_algebra b.𝔲 y.1) ((ad b y index_three).1.top_divides_y0 a.l)).2.2.2.1.2 (by omega),
      graded_hopp_exists_for_large_factorial x₀ w'.1.2 (strong_implies_weak_condition (projection_satisfies_relation w'.1.2.1)) (by omega), by omega⟩
  · obtain ⟨N, n1, shift_two⟩ := (proper_subgroup_existence g b.r b.B).1 _ _ (hx₁ j).1
    obtain ⟨N₁, h1⟩ := lie_chain_strict_increase_exists a g b.r N c
    obtain ⟨N₂, h2⟩ := strict_increase_degree_bound_exists x₀ existence_of_commuting_projection M_of b.B.E N c
    obtain ⟨𝒩, f1, f2⟩ := finite_level_cover_result (𝔲 := b.𝔲) (B := b.B) a x₀ trace_nonneg_from_posdef gamma_existence_2 proper_subgroup_existence (a.b.ps_val_galois g b.r M c₀ 𝒯 hg) M0 (N + N₁ + N₂)
    have measurable_wrt_coord : {j : J | j.1 ∈ 𝒩 ×ˢ Set.Iic (finrank ℂ (matrix_quadratic_form_bounds.triplet_structure (g + b.r)) + finrank ℝ (vec_2 b.B.E.n ℝ))}.Finite :=
      (f1.prod (Set.finite_Iic _)).preimage Subtype.val_injective.injOn
    refine ⟨measurable_wrt_coord.toFinset, ?_⟩
    rintro p p' ⟨hp, hp', x, u, x', v, w, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ id
    obtain ⟨n, l, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ : ∃ n l, j.1.2 < n ∧ hypothesis_structure_nonzero_weights b.𝔲 n l x ∧ spectral_gap_data l (N + N₁ + N₂) := by
      rcases (inv ⟨_, _, h_cell_lifting j, b.B.up (h j)⟩ p' hp' x' v).2.2.2.2.2 c id with i | i
      · obtain ⟨𝔪, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, transfer_integral_closure⟩ := h1 _ _ _ _ _ _ _ b.𝒟.symm (h_cell_lifting j).symm (s1 j) g2 (s2 j x g1).1 g1.1 w.2.1 w.2.2.1 eta2_over_eta3_cubed n1 i
        exact ⟨_, (𝔪, j.1.1.2), by dsimp only; omega, ⟨⟨m1, g1.2⟩, double_poly_map, ad_J_is_idempotent_cubed, analytic_zeta_polynomial_dependence_result, rfl⟩, theta_series_lie_algebra.counting_function_monotone_in_k transfer_integral_closure (by omega),
          shift_two.imp fun _ q => ⟨by omega, q.2⟩⟩
      · obtain ⟨V, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := h2 _ _ _ _ g1.2 analytic_zeta_polynomial_dependence_result w.2.2.2.1 w.2.2.2.2 shift_two i
        exact ⟨_, (j.1.1.1, V), by dsimp only; omega, ⟨⟨g1.1, m1⟩, g2, eta2_over_eta3_cubed, double_poly_map, rfl⟩, theta_series_lie_algebra.counting_function_monotone_in_k n1 (by omega),
          galois_division_valuation.imp fun _ q => ⟨by omega, q.2⟩⟩
    obtain ⟨l', m1, z, double_poly_map, ad_J_is_idempotent_cubed⟩ := f2 n l x (inv b p hp x u).1 matrix_left_inverse unit_shift_lemma
    exact ⟨⟨(l', n), z, ad_J_is_idempotent_cubed⟩, measurable_wrt_coord.mem_toFinset.2 ⟨m1, ad_J_is_idempotent_cubed.2.2.2.2.ge.trans (add_le_add (Submodule.finrank_le _)
      ((Nat.div_le_self _ _).trans (Submodule.finrank_le _)))⟩, matrix_right_inverse, simple_lie_algebra_embedding ⟨(l', n), z, ad_J_is_idempotent_cubed⟩ p hp z
        (hull_idempotent_subset a (Set.singleton_subset_iff.2 hp) (orbit_map_monotone (Set.singleton_subset_iff.2 u) double_poly_map)) ad_J_is_idempotent_cubed⟩
end automorphic_transfer_framework
