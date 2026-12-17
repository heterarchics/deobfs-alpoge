import Proofs.prime_ideal_closure_transfer
import Proofs.matrix_eval_analytic
import Proofs.block_matrix_posdef
import Proofs.algebraic_closure_nullstellensatz

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.T
open MvPolynomial Filter Topology Set Function almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure automorphic_transfer_framework.T automorphic_transfer_framework.M fast_growing_bounds_algebraic.U
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
open matrix_quadratic_form_bounds.F (ring_like_structure_on_relation theta_specialization relation_structure proportional_entries_from)
open theta_series_lie_algebra (co extended_siegel_domain fixes_low_vectors main_structural_conditions_theta_series_lie_algebra)
open automorphic_transfer_framework.teichmuller_lifting_and_ramification (frac_ring_poly_relation_is_symmetric relation_trans_bounded_dependence_structure theta_ratio_equality nonzero_equivalence)

variable {g r j M M' : ℕ} {B : augmented_filter_structure g} {B' : augmented_filter_structure (g * j)} {e : Fin j × Fin B.D.n ≃ Fin B'.D.n} {κ κ' : Type} [Fintype κ] [Fintype κ']
  {θ : vec_2 B.D.n ℝ → κ → ℂ} {θ' : vec_2 B'.D.n ℝ → κ' → ℂ}
abbrev pi_type_subset (B : augmented_filter_structure g) (r j : ℕ) : Set (Fin j → B.P r) := univ.pi fun _ => B.X r
variable (M θ) in
abbrev prime_ideal (p : Fin j → B.P r) (c : Fin j → theta_series_lie_algebra.coefficient_sum_type g r M × κ) : ℂ := ∏ i, slice_by_index (co M) θ (p i) (c i)
theorem componentwise_proportional {A ι : Type} {φ : A → ι → ℂ} {p q : Fin j → A} {c : Fin j → ι} (n : ∏ i, φ (q i) (c i) ≠ 0)
    (h : valid_params_probabilistic_independence_bounds (fun c : Fin j → ι => ∏ i, φ (p i) (c i)) fun c => ∏ i, φ (q i) (c i)) (i) : valid_params_probabilistic_independence_bounds (φ (p i)) (φ (q i)) :=
  have n' := nonzero_equivalence h n
  theta_ratio_equality (Finset.prod_ne_zero_iff.1 n' i (Finset.mem_univ i)) (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i)) (funext fun t =>
    (derivative_of_product_at_update n' i t).symm.trans ((theta_series_lie_algebra.C.proportional_ratios h c _).symm.trans (derivative_of_product_at_update n i t)))
theorem embedding_continuous_embedding_tower_proportionality : Continuous (reindex_family_via_equiv_structure_transfer_via_reindexing (r := r) e) := by
  have u : Continuous fun (p : Fin j → B.P r) i => (p i).1 := continuous_pi fun i => (continuous_apply i).fst
  have v : Continuous fun p : Fin j → B.P r => fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e fun i => (p i).2 :=
    continuous_pi fun t => (continuous_apply (e.symm t).2).comp (continuous_apply (e.symm t).1).snd
  exact ((continuity_of_matrix_construction j).comp u).prodMk v
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (nat_poly_bound_growth_bound_predicates : fast_growing_bounds_algebraic.U.product_dimension_structure e) (L : lifting_condition_integrality_embedding_bounded B r M θ) (L' : lifting_condition_integrality_embedding_bounded B' (r * j) M' θ') {p q : Fin j → B.P r}
include L in
theorem extended_sum_with_sigma : ∃ 𝒯, matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting (pi_type_subset B r j) (prime_ideal M θ) 𝒯 :=
  matrix_eigenvalue_lattice.main_application_U L.mod.choose_spec (Y := pi_type_subset B r j) (π := id) (fun _ u i => u i trivial) fun p u => ⟨p, fun i _ => u i, rfl⟩
include L in
theorem proportional_iff_pointwise (u : p ∈ pi_type_subset B r j) (v : q ∈ pi_type_subset B r j) : valid_params_probabilistic_independence_bounds (prime_ideal M θ p) (prime_ideal M θ q) ↔ ∀ i, q i ∈ jet_universe_contains_special_set M {p i} := by
  refine ⟨fun h i => ?_, fun h => matrix_eigenvalue_lattice.theta_proportionality (u := fun i => slice_by_index (co M) θ (p i)) (v := fun i => slice_by_index (co M) θ (q i)) fun i =>
    (L.sep _ (u i trivial) _ (v i trivial)).2 (h i)⟩
  obtain ⟨c, n⟩ := ne_iff.1 ((extended_sum_with_sigma L).choose_spec.ne q v)
  exact (L.sep _ (u i trivial) _ (v i trivial)).1 (componentwise_proportional n h i)
include a
include nat_poly_bound_growth_bound_predicates in
theorem lift_zero_mem : MapsTo (reindex_family_via_equiv_structure_transfer_via_reindexing e) (pi_type_subset B r j) (B'.X (r * j)) :=
  fun _ u => ⟨theta_series_lie_algebra.lie_ideal_dimension_bounds.block_matrix_symm_posdef j _ fun i => (u i trivial).1, (nat_poly_bound_growth_bound_predicates.2.1 _).2 fun i => (u i trivial).2⟩
include x
theorem alternating_bilinear_form_siegel_parabolic_covering {p q : B.P r} (u : p ∈ B.X r) : q ∈ jet_universe_contains_special_set M {p} → q ∈ B.X r := by
  rintro ⟨γ, v, δ, w, _, rfl, rfl⟩
  exact matvec_mem_S a x (theta_series_lie_algebra.bounded_element_satisfies_condition a.l v) w u
include L in
theorem e2 (W) : bounded_of_succ e M W = downward_map (pi_type_subset B r j) (prime_ideal M θ) (reindex_family_via_equiv_structure_transfer_via_reindexing e) W :=
  Set.ext fun q => ⟨fun ⟨p, u, v⟩ => have o : q ∈ pi_type_subset B r j := fun i _ => alternating_bilinear_form_siegel_parabolic_covering a x (u i).1 (u i).2
      ⟨o, p, fun i _ => (u i).1, (proportional_iff_pointwise L (fun i _ => (u i).1) o).2 fun i => (u i).2, v⟩,
    fun ⟨o, p, u, v, w⟩ => ⟨p, fun i => ⟨u i trivial, (proportional_iff_pointwise L u o).1 v i⟩, w⟩⟩
include L in
theorem coannihilator_map_to_series (u : p ∈ pi_type_subset B r j) {c} (n : prime_ideal M θ p c ≠ 0) : ∃ K ⊆ pi_type_subset B r j, IsCompact K ∧ ∀ᶠ u in 𝓝 (proportional_entries_from (prime_ideal M θ) c p),
    ∀ z ∈ pi_type_subset B r j, prime_ideal M θ z c ≠ 0 → proportional_entries_from (prime_ideal M θ) c z = u → ∃ q ∈ K, valid_params_probabilistic_independence_bounds (prime_ideal M θ q) (prime_ideal M θ z) := by
  obtain ⟨m0, ad_J_is_idempotent_cubed, ⟨_, _, h_mu_property⟩, _, b⟩ := L.tag_of
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M _ _ h_mu_property
  choose K matrix_right_inverse matrix_left_inverse unit_shift_lemma using fun i => automorphic_transfer_framework.teichmuller_lifting_and_ramification.coannihilator_map_to_series x graded_alg_hom_iterated b m0 ad_J_is_idempotent_cubed (u i trivial) (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i))
  refine ⟨univ.pi K, pi_mono fun i _ => matrix_right_inverse i, isCompact_univ_pi matrix_left_inverse, (eventually_all.2 fun i =>
    ((continuous_pi fun t => continuous_apply (update c i t)).tendsto' _ _ (funext (derivative_of_product_at_update n i))).eventually (unit_shift_lemma i)).mono ?_⟩
  rintro _ y z v w rfl
  choose q q_bracket_bound _ pm_identity using fun i => hull_pairwise_connection a (matrix_right_inverse i) (y i _ (v i trivial) (Finset.prod_ne_zero_iff.1 w i (Finset.mem_univ i))
    (funext (derivative_of_product_at_update w i)).symm)
  exact ⟨q, fun i _ => q_bracket_bound i, (proportional_iff_pointwise L (fun i _ => matrix_right_inverse i (q_bracket_bound i)) v).2 pm_identity⟩
include nat_poly_bound_growth_bound_predicates L'
theorem single_index {Z} (s : Z ⊆ pi_type_subset B r j) : jet_universe_contains_special_set M' (reindex_family_via_equiv_structure_transfer_via_reindexing e '' Z) = up (B'.X _) (slice_by_index (co M') θ') (reindex_family_via_equiv_structure_transfer_via_reindexing e) Z :=
  Set.ext fun w => ⟨fun ⟨γ, u, δ, v, _, ⟨p, m, y⟩, z⟩ => have o : w ∈ jet_universe_contains_special_set M' {reindex_family_via_equiv_structure_transfer_via_reindexing e p} := ⟨γ, u, δ, v, _, y.symm, z⟩
      have t := lift_zero_mem a nat_poly_bound_growth_bound_predicates (s m)
      ⟨alternating_bilinear_form_siegel_parabolic_covering a x t o, p, m, (L'.sep _ t _ (alternating_bilinear_form_siegel_parabolic_covering a x t o)).2 o⟩,
    fun ⟨u, p, m, v⟩ => orbit_map_monotone (singleton_subset_iff.2 (mem_image_of_mem _ m)) ((L'.sep _ (lift_zero_mem a nat_poly_bound_growth_bound_predicates (s m)) _ u).1 v)⟩
theorem definable_x (l1 : dimension_and_lattice_properties) (make_tuple : product_structure_property) : ring_like_structure_on_relation (B'.X _) (theta_specialization (slice_by_index (co M') θ')) (up (B'.X _) (slice_by_index (co M') θ') (reindex_family_via_equiv_structure_transfer_via_reindexing e) (pi_type_subset B r j)) := by
  obtain ⟨-, main_result_diagonalization_polynomial_relations, ⟨k, hk⟩, -⟩ := make_tuple g r j B B' e nat_poly_bound_growth_bound_predicates
  refine separation_iff_pointwise.2 ⟨fun _ u => u.1, fun w u n => by_contra fun z => ?_⟩
  obtain ⟨_, -, p, m, -⟩ : (up (B'.X _) (slice_by_index (co M') θ') (reindex_family_via_equiv_structure_transfer_via_reindexing e) (pi_type_subset B r j)).Nonempty := by_contra fun y =>
    z ⟨0, 1, isHomogeneous_one _ _, fun q v => (y ⟨q, v⟩).elim, (map_one _).trans_ne one_ne_zero⟩
  obtain ⟨o, v⟩ := ((l1 _ _ B').2 k _).1 ((hk _).2 ⟨lift_zero_mem a nat_poly_bound_growth_bound_predicates m, p, rfl⟩)
  have := (L'.alg k _ o).1.1
  rw [show shifted_set k (reindex_family_via_equiv_structure_transfer_via_reindexing e p) = reindex_family_via_equiv_structure_transfer_via_reindexing e '' pi_type_subset B r j from Set.ext fun t => ((v t).trans (hk t)).trans
    ⟨fun ⟨s, q, y⟩ => ⟨q, fun i _ => (main_result_diagonalization_polynomial_relations q).1 (y ▸ s) i, y⟩, fun ⟨q, s, y⟩ => ⟨y ▸ lift_zero_mem a nat_poly_bound_growth_bound_predicates s, q, y⟩⟩, single_index a x nat_poly_bound_growth_bound_predicates L' subset_rfl] at this
  exact z ((separation_iff_pointwise.1 this).2 w u n)
include L
theorem at_4 (dvd_map : M ∣ M') (u : p ∈ pi_type_subset B r j) : ∃ (m : ℕ) (μ : (Fin j → B.P r) → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial _ ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ pi_type_subset B r j, eval (slice_by_index (co M') θ' (reindex_family_via_equiv_structure_transfer_via_reindexing e q)) Q = μ q * prime_ideal M θ q i := by
  have sign_form := theta_series_lie_algebra.lie_ideal_dimension_bounds.bounded_power_submodule_implies_coefficient_lift a.b.hB1
  obtain ⟨-, ad_J_is_idempotent_cubed, -, _, b⟩ := L.tag_of
  obtain ⟨m0', -, ⟨_, _, derivation_valuation_product_estimate⟩, _, b'⟩ := L'.tag_of
  obtain ⟨ι, hι⟩ := (sign_form g r j M).2 M' m0' dvd_map
  choose μ n q hq using coefficient_factorization_through_matrix a sign_form m0' (dvd_trans (by norm_num) derivation_valuation_product_estimate.compatible_structure_canonical_family.2.1) j (fun i => (p i).1) fun i => (u i trivial).1
  choose c₀ n₀ using fun i => ne_iff.1 (b.model.ne _ (u i trivial).2)
  obtain ⟨⟨i₁, i₂⟩, n₁⟩ := ne_iff.1 (L'.mod.choose_spec.ne _ (lift_zero_mem a nat_poly_bound_growth_bound_predicates u))
  obtain ⟨l, -, triple_y_one_one_y_inv⟩ := b.full
  obtain ⟨_ | l', p_adic_prime_nonzero, finite_step_range⟩ := b'.full
  · exact absurd p_adic_prime_nonzero (lt_irrefl _)
  refine ⟨j + l, fun t => θ' (reindex_family_via_equiv_structure_transfer_via_reindexing e t).2 i₂ ^ j * co M' (reindex_family_via_equiv_structure_transfer_via_reindexing e t).1 i₁ ^ l * ∏ i, μ i (fun i => (t i).1) * θ (t i).2 (c₀ i) ^ l',
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (right_ne_zero_of_mul n₁)) (pow_ne_zero _ (left_ne_zero_of_mul n₁)))
      (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (n i) (pow_ne_zero _ (n₀ i))), fun c => ?_⟩
  obtain ⟨F, f1, f2⟩ := (nondegenerate_implies_pure x ad_J_is_idempotent_cubed j _ e nat_poly_bound_growth_bound_predicates).1 _ (fun i y => θ y (c₀ i) ^ l' * θ y (c i).2) fun i => (triple_y_one_one_y_inv (l' + 1) _).2
    ⟨_, (isHomogeneous_X_pow (c₀ i) l').mul (isHomogeneous_X ℂ (c i).2), fun _ _ => by simp⟩
  obtain ⟨R, r1, r2⟩ := (finite_step_range l F).1 ⟨f1.1, fun γ v => mul_comm l _ ▸ f1.2 γ (set_antitone_in_M x.lv _ dvd_map v)⟩
  obtain ⟨G, g1, g2⟩ := pad_prefix {()} (fun _ => ∏ i, .X (q i (ι (c i).1))) (fun _ => R) (m := j) (fun _ _ => ⟨by
    simpa using IsHomogeneous.prod Finset.univ (fun i => .X (q i (ι (c i).1))) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _, r1⟩) i₁ i₂
  refine ⟨G, g1, fun t v => (g2 _ _).trans ((congrArg _ ?_).trans (mul_assoc _ _ _).symm)⟩
  rw [Finset.sum_singleton, map_prod, ← r2 _ (lift_zero_mem a nat_poly_bound_growth_bound_predicates v).2, show F (reindex_family_via_equiv_structure_transfer_via_reindexing e t).2 = _ from f2 fun i => (t i).2, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [eval_X, show co M' (reindex_family_via_equiv_structure_transfer_via_reindexing e t).1 _ = _ from hq i _ (fun i => (t i).1) fun i => (v i trivial).1, ← hι, augmented_filter_structure.slice_by_index]; ring
theorem fin {W} (c : ring_like_structure_on_relation (B'.X _) (theta_specialization (slice_by_index (co M') θ')) W) : ∃ 𝒞 : Set (Set (B'.P (r * j))), 𝒞.Finite ∧
    (∀ Y ∈ 𝒞, ring_like_structure_on_relation (B'.X _) (theta_specialization (slice_by_index (co M') θ')) Y ∧ matrix_quadratic_form_bounds.F.dim (B'.X _) (theta_specialization (slice_by_index (co M') θ')) Y = matrix_quadratic_form_bounds.F.dim (B'.X _) (theta_specialization (slice_by_index (co M') θ')) W) ∧
      ∀ q ∈ pi_type_subset B r j, q ∈ downward_map (pi_type_subset B r j) (prime_ideal M θ) (reindex_family_via_equiv_structure_transfer_via_reindexing e) W ↔ reindex_family_via_equiv_structure_transfer_via_reindexing e q ∈ ⋃₀ 𝒞 := by
  have sign_form := theta_series_lie_algebra.lie_ideal_dimension_bounds.bounded_power_submodule_implies_coefficient_lift a.b.hB1
  have ad_J_is_idempotent_cubed := L.tag_of.2.1
  obtain ⟨m0', -, ⟨_, _, derivation_valuation_product_estimate⟩, _, b'⟩ := L'.tag_of
  have mb' := a.b.ps_val_galois _ (r * j) M' _ _ derivation_valuation_product_estimate
  have s := (separation_iff_pointwise.1 c).1
  refine ⟨{Y | (∃ γ, fixes_low_vectors γ ∧ ∃ δ ∈ B'.D.tag_of 1, Y = map_submodule_by_linear γ δ '' W) ∧ ∀ q ∈ pi_type_subset B r j, reindex_family_via_equiv_structure_transfer_via_reindexing e q ∈ Y → q ∈ downward_map (pi_type_subset B r j) (prime_ideal M θ) (reindex_family_via_equiv_structure_transfer_via_reindexing e) W},
    (admissible_under_W_action a m0' x mb' b' c).subset fun _ u => u.1, ?_, fun q u => ⟨fun ⟨_, p, v, w, m⟩ => ?_, fun ⟨Y, y, m⟩ => y.2 q u m⟩⟩
  · rintro _ ⟨⟨γ, u, δ, v, rfl⟩, -⟩
    obtain ⟨t1, -, -, -, t2⟩ := (a.G.f.lie_algebra_padic _ _ _ _ (def_witt_product_neg_z a x mb' b' u v)).2 W c
    rw [show map_submodule_by_linear γ δ '' W = matrix_quadratic_form_bounds.F.g_S_bound (fun p z => p ∈ B'.X _ ∧ z = map_submodule_by_linear γ δ p) W from Set.ext fun z => exists_congr fun p =>
      and_congr_right fun m => ⟨fun y => ⟨s m, y.symm⟩, fun y => y.2.symm⟩]
    exact ⟨t1, congrArg sSup t2⟩
  · choose γ g1 δ d1 y one_le_y_x y2 using (proportional_iff_pointwise L v u).1 w
    have g2 := fun i => theta_series_lie_algebra.bounded_element_satisfies_condition a.l (g1 i)
    obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := existence_of_evaluation_homomorphism a sign_form j γ g2
    obtain ⟨η, h1, h2⟩ := (nondegenerate_implies_pure x ad_J_is_idempotent_cubed j _ e nat_poly_bound_growth_bound_predicates).2 δ d1
    have matrix_vector_norm_bound_matrix_integer_inverse_norm_bounds : ∀ t ∈ pi_type_subset B r j, map_submodule_by_linear β η (reindex_family_via_equiv_structure_transfer_via_reindexing e t) = reindex_family_via_equiv_structure_transfer_via_reindexing e fun i => map_submodule_by_linear (γ i) (δ i) (t i) := fun t o =>
      Prod.ext (k_leq_R_bound _ fun i => (o i trivial).1) (h2 fun i => (t i).2)
    refine ⟨_, ⟨⟨β, bound_iterated, η, set_antitone_in_M x.lv _ (one_dvd _) h1, rfl⟩, fun t o ⟨z, integer_matrix_one, total_scale⟩ => ?_⟩, _, m,
      (matrix_vector_norm_bound_matrix_integer_inverse_norm_bounds p v).trans (congrArg _ (funext fun i => by rw [y2 i, one_le_y_x i]; rfl))⟩
    have o' : (fun i => map_submodule_by_linear (γ i)⁻¹ (δ i)⁻¹ (t i)) ∈ pi_type_subset B r j := fun i _ => matvec_mem_S a x (theta_series_lie_algebra.units_inv a.l (g2 i)) (inv_mem (d1 i)) (o i trivial)
    refine ⟨o, _, o', frac_ring_poly_relation_is_symmetric ((proportional_iff_pointwise L o o').2 fun i => ⟨_, inv_mem (g1 i), _, inv_mem (d1 i), _, rfl, rfl⟩), ?_⟩
    rw [← inverse_cancels a bound_iterated η (lift_zero_mem a nat_poly_bound_growth_bound_predicates o'), matrix_vector_norm_bound_matrix_integer_inverse_norm_bounds _ o', show (fun i => map_submodule_by_linear (γ i) (δ i) _) = t from funext fun i => by
      simpa only [inv_inv] using inverse_cancels a (theta_series_lie_algebra.units_inv a.l (g2 i)) (δ i)⁻¹ (o i trivial), ← total_scale, inverse_cancels a bound_iterated η (s integer_matrix_one)]
    exact integer_matrix_one
theorem matrix_map_subtype (l1 : dimension_and_lattice_properties) (make_tuple : product_structure_property) (dvd_map : M ∣ M') : transfer_structure_embedding_tower_proportionality (pi_type_subset B r j) (B'.X _) (prime_ideal M θ) (slice_by_index (co M') θ') (reindex_family_via_equiv_structure_transfer_via_reindexing e) :=
  ⟨extended_sum_with_sigma L, L'.mod, lift_zero_mem a nat_poly_bound_growth_bound_predicates, definable_x a x nat_poly_bound_growth_bound_predicates L' l1 make_tuple, fun _ => at_4 a x nat_poly_bound_growth_bound_predicates L L' dvd_map, fun _ => fin a x nat_poly_bound_growth_bound_predicates L L',
    ⟨fun c => continuousOn_finsetProd _ fun i _ => (automorphic_transfer_framework.teichmuller_lifting_and_ramification.continuous_on_theta_evaluation a x L.tag_of.2.2.2.choose_spec (c i)).comp
      (continuous_apply i).continuousOn fun _ u => u i trivial,
    fun c => (automorphic_transfer_framework.teichmuller_lifting_and_ramification.continuous_on_theta_evaluation a x L'.tag_of.2.2.2.choose_spec c).comp embedding_continuous_embedding_tower_proportionality.continuousOn (lift_zero_mem a nat_poly_bound_growth_bound_predicates)⟩, fun _ u _ => coannihilator_map_to_series a x L u⟩
omit nat_poly_bound_growth_bound_predicates L L'
theorem product_variety_transfer_property_conclusion (l1 : dimension_and_lattice_properties) (make_tuple : product_structure_property) : product_variety_transfer_property := by
  intro g r j B B' e nat_poly_bound_growth_bound_predicates M M' κ κ' _ _ θ θ' dvd_map L L'
  have h := matrix_map_subtype a x nat_poly_bound_growth_bound_predicates L L' l1 make_tuple dvd_map
  have bounded_of_succ : valuation_divisibility_property_bounded_integer_matrix_constructions := fun _ _ _ _ => Z.A.rat_matrix_integer_lift
  refine ⟨fun Z c => ?_, fun W s o => ?_⟩
  · rw [single_index a x nat_poly_bound_growth_bound_predicates L' (separation_iff_pointwise.1 c).1]
    exact h.prime_element_implies_membership c
  · rw [single_index a x nat_poly_bound_growth_bound_predicates L' subset_rfl] at s
    rw [e2 a x L]
    exact ⟨h.is_in a.G bounded_of_succ o s, h.dim_preserved_by a.G bounded_of_succ o s⟩
end diophantine_approximation_bounds_7.T
