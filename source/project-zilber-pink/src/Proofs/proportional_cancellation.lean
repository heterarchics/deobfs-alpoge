import Proofs.pairwise_product_monomial
import Proofs.distinguished_set_properties
import Proofs.block_matrix_bilinear_swap

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.T
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure augmented_filter_structure
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (ring_like_structure_on_relation theta_specialization algebraic_closure_Q_in_C)
open theta_series_lie_algebra (combine_integrals extended_siegel_domain co pair_well_formed)
open theta_series_lie_algebra.C (frac_ring_poly_relation_is_symmetric)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

section
variable {κ κ₂ : Type} {π₁ π₂ : κ₂ → κ} {a a' b b' : κ → ℂ} {u : κ} (trace_zero_sl2_subalgebra : ∀ k, ∃ i, π₁ i = k ∧ π₂ i = u) (hu : b u ≠ 0)
include trace_zero_sl2_subalgebra hu
theorem proportional_factor_cancellation (h : valid_params_probabilistic_independence_bounds (fun i => a (π₁ i) * b (π₂ i)) fun i => a' (π₁ i) * b' (π₂ i)) (n : a ≠ 0) : valid_params_probabilistic_independence_bounds a a' := by
  obtain ⟨s, -, e⟩ := frac_ring_poly_relation_is_symmetric h
  have e : a = (s * b' u / b u) • a' := funext fun k => by
    obtain ⟨i, rfl, rfl⟩ := trace_zero_sl2_subalgebra k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, congrFun e i, Pi.smul_apply, smul_eq_mul]
    ring
  exact frac_ring_poly_relation_is_symmetric ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem ratio_in_subfield_integrality_embedding_bounded {K : Subfield ℂ} (h : ∀ i j, a (π₁ j) * b (π₂ j) / (a (π₁ i) * b (π₂ i)) ∈ K) (i j : κ) : a j / a i ∈ K := by
  obtain ⟨i, rfl, v⟩ := trace_zero_sl2_subalgebra i
  obtain ⟨j, rfl, w⟩ := trace_zero_sl2_subalgebra j
  have := h i j
  rwa [v, w, mul_div_mul_right _ _ hu] at this
end

section
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (𝒟 : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) {κ : Type} [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ}
  {𝒯 : Finset (Finset κ)} (b : B.D.Base M θ 𝒯) {p z : B.P r} (m : p ∈ B.X r) (h : z ∈ jet_universe_contains_special_set M {p})
include a 𝒟 m h in
theorem theta_image_set {T} (t : T ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p.1) : ∃ w ∈ jet_universe_contains_special_set M {((T, p.2) : B.P r)}, w.1 ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) z.1 ∧ B.shifted_value w = B.shifted_value z := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  have i := theta_series_lie_algebra.bounded_element_satisfies_condition a.l u
  have w := ((theta_series_lie_algebra.approx_trace_zero a.G a.l i ((a.l.h_symplectic_axioms g r _ ((a.l.symplectic_embedding_axioms_2 g r).2.2.1 γ i).1).2.1 𝔲)).2.2 _ m.1).2.2.1.le ⟨T, t, rfl⟩
  refine ⟨_, ⟨γ, u, δ, v, _, rfl, rfl⟩, w, ?_⟩
  obtain ⟨S, -, e⟩ := (theta_series_lie_algebra.C.orbit_under_symmetric_subspace a.l 𝒟.symm (theta_series_lie_algebra.group_action_preserves_subset a.G a.l i m.1)).le w
  refine congrArg (fun τ => probability_x B.e (B.π τ) _) (show theta_series_lie_algebra.delta_i (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T) = _ from ?_)
  rw [e]
  ext i j
  simp [theta_series_lie_algebra.delta_i, theta_series_lie_algebra.corner_pair]
include a x b m h in
theorem z_in_domain_and_proportional : z ∈ B.X r ∧ valid_params_probabilistic_independence_bounds (slice_by_index 𝒟.θ θ p) (slice_by_index 𝒟.θ θ z) := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  have d := bounded_lattice_approximation.action_preserves_parabolic (((x.lv _ M).1 δ).1 v).1 m.2
  exact ⟨⟨theta_series_lie_algebra.group_action_preserves_subset a.G a.l (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u) m.1, d⟩, pairwise_product_proportional_integrality_embedding_bounded (𝒟.theta_equivariance a.G a.l u m.1) ((b.sep _ m.2 _ d).2 ⟨δ, v, rfl⟩)⟩
include a x b in
theorem continuous_on_theta_evaluation (i) : ContinuousOn (fun p => slice_by_index 𝒟.θ θ p i) (B.X r) :=
  ContinuousOn.mul (ContinuousOn.comp (g := fun T => 𝒟.θ T i.1) (fun _ t => (theta_series_lie_algebra.C.analytic_at_evaluation a.b.hB1 t _).continuousAt.continuousWithinAt)
    continuousOn_fst fun _ t => t.1) (((x.frame_topology_imply_algebra_automorphic_forms_approximation_3 _).2.1 _ (b.jet_implies i.2).1).1.comp continuousOn_snd fun _ t => t.2)
end

theorem main_result_65 (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (l1 : dimension_and_lattice_properties) (weighted_matrix_sum : rank_comparison_and_fiber_condition) (al : property_dimension_bound) (bounded_search_existence : density_of_rational_ratio_points) (iterated_power_tower_bounded_height_finiteness : polynomial_step_bound) : product_zariski_membership := by
  refine fun g => theta_series_lie_algebra.chain_threshold_structure.mono (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (a.b.base_data_prop g) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (a.b.base_data_prop (g + g)) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (a.b.sym_sub_nonempty (g + g))
    (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (al (g + g)) (weighted_matrix_sum (g + g)))))) ?_
  rintro M m0 ⟨⟨c, 𝒮, hg⟩, ⟨c₂, h_c_2, hg₂⟩, mu, al, weighted_matrix_sum⟩ ad_J_is_idempotent_cubed r 𝔲 h_sub 𝒟 h_base_changed_data B B' E₂ e₂ 𝔥 G κ κ' _ _ θ θ' 𝒯 hl_bound K p₂ b b' le cm bounded_index_implies_property h_intro_96
  generalize hW : {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ jet_universe_contains_special_set M {p.1}, ∃ z' ∈ jet_universe_contains_special_set M {p.2}, paired_relation_structure B B' e₂ 𝔥 G z z'} = W
  have mem_sup_iff_sub_mul : ∀ p, p ∈ W ↔ (p.1 ∈ B.X r ∧ p.2 ∈ B'.X r) ∧ ∃ z ∈ jet_universe_contains_special_set M {p.1}, ∃ z' ∈ jet_universe_contains_special_set M {p.2}, paired_relation_structure B B' e₂ 𝔥 G z z' :=
    fun p => hW ▸ Iff.rfl
  have sigma_mem_W_iff : W ⊆ B.X r ×ˢ B'.X r := fun p h => ((mem_sup_iff_sub_mul p).1 h).1
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M c 𝒮 hg
  have h_aux_bound_4 := a.b.ps_val_galois _ (r + r) M c₂ h_c_2 hg₂
  obtain ⟨π₁, π₂, hπ, trace_zero_sl2_subalgebra⟩ := (a.b.hB1 g r).2 g r M
  obtain ⟨B₂, e, perm_cond_apply⟩ : ∃ (B₂ : augmented_filter_structure (g + g)) (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n), is_product_embedding e :=
    let ⟨D, e, perm_cond_apply⟩ := y.pd B.D B'.D
    let ⟨S, ρ, π, s⟩ := y.zero_is_symplectic (g + g)
    let ⟨E, f, q⟩ := y.pd S D
    ⟨⟨D, S, E, ρ, π, f, s, q⟩, e, perm_cond_apply⟩
  obtain ⟨-, _, iterated_power_tower_bounded_height_finiteness⟩ := iterated_power_tower_bounded_height_finiteness g r B B' B₂ e E₂ e₂ perm_cond_apply p₂
  obtain ⟨U, -, iterated_power_tower_bounded_height_finiteness⟩ := iterated_power_tower_bounded_height_finiteness G
  replace iterated_power_tower_bounded_height_finiteness := iterated_power_tower_bounded_height_finiteness 𝔥
  let J : B.P r × B'.P r → B₂.P (r + r) := fun p => (combine_integrals p.1.1 p.2.1, probability_x e p.1.2 p.2.2)
  have irrelevant_ideal : ∀ p, J p ∈ B₂.X (r + r) ↔ p ∈ B.X r ×ˢ B'.X r := fun p =>
    (and_congr ((a.l.pair_product_compat g r g r).1 _ _).1 (perm_cond_apply.2.1 _ _)).trans and_and_and_comm
  have ad := fun Z => ((l1 _ (r + r) B₂).2 (𝔥, U) Z).1
  have sp : ∀ Z, good_sequence_properties (B := B₂) (𝔥, U) Z → ∃ p ∈ W, Z = J p ∧ paired_relation_structure B B' e₂ 𝔥 G p.1 p.2 := fun ⟨Z, w⟩ h => by
    obtain ⟨T, T', rfl, -⟩ := h_intro_96 Z h.1
    obtain ⟨w, w', rfl⟩ := sumElimReindex_surjective e w
    have t := (iterated_power_tower_bounded_height_finiteness (T, w) (T', w')).1 h
    exact ⟨((T, w), (T', w')), (mem_sup_iff_sub_mul _).2 ⟨(irrelevant_ideal ((T, w), (T', w'))).1 ⟨h.1.1, ((B₂.prod_card_bound.2.1 _ _).1 h.2.1).2⟩,
      _, ⟨1, one_mem _, 1, one_mem _, _, rfl, Prod.ext (theta_series_lie_algebra.gl_rep_one _).symm (bounded_lattice_approximation.gl_rep_one _).symm⟩,
      _, ⟨1, one_mem _, 1, one_mem _, _, rfl, Prod.ext (theta_series_lie_algebra.gl_rep_one _).symm (bounded_lattice_approximation.gl_rep_one _).symm⟩, t⟩, rfl, t⟩
  have vec_to_int : ∀ p ∈ B.X r ×ˢ B'.X r, co M (J p).1 = fun k => co M p.1.1 (π₁ k) * co M p.2.1 (π₂ k) := fun p h =>
    funext (hπ _ h.1.1 _ h.2.1)
  have s1 := fun u k => trace_zero_sl2_subalgebra k (none, u) (.inr rfl)
  have s2 := fun u k => (trace_zero_sl2_subalgebra (none, u) k (.inl rfl)).imp fun _ => And.symm
  have n1 := fun p (h : p ∈ B.X r ×ˢ B'.X r) => theta_series_lie_algebra.C.complement_level_set_sup graded_alg_hom_iterated h.1.1
  have shift_two := fun p (h : p ∈ B.X r ×ˢ B'.X r) => theta_series_lie_algebra.C.complement_level_set_sup graded_alg_hom_iterated h.2.1
  have degree_triple := fun p (h : p ∈ B.X r ×ˢ B'.X r) => univariate_slice_nonzero (b.model.ne _ h.1.2) (b'.model.ne _ h.2.2)
  have cl : ring_like_structure_on_relation (B.X r ×ˢ B'.X r) (theta_specialization fun p => top_level_sigma_equals_base (slice_by_index 𝒟.θ θ p.1) (slice_by_index h_base_changed_data.θ θ' p.2)) W := by
    obtain rfl | ⟨p₀, h₀⟩ := W.eq_empty_or_nonempty
    · exact separation_iff_pointwise.2 ⟨sigma_mem_W_iff, fun _ _ _ => ⟨0, 1, MvPolynomial.isHomogeneous_one _ _, nofun, by simp⟩⟩
    obtain ⟨-, z₀, -, z_prime, -, t₀⟩ := (mem_sup_iff_sub_mul _).1 h₀
    obtain ⟨o, w⟩ := ad _ ((iterated_power_tower_bounded_height_finiteness _ _).2 t₀)
    obtain ⟨h_cover_exists⟩ := mu (r + r) ⊥ fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
    obtain ⟨n, Θ, b_element, b₂⟩ := x.base B₂.D M m0 ad_J_is_idempotent_cubed
    have c0 := ((((weighted_matrix_sum _ _ h_cover_exists ad_J_is_idempotent_cubed B₂ _ Θ b_element b₂).2.1 ⊤).1 _).1 (al _ _ h_cover_exists ad_J_is_idempotent_cubed B₂ _ Θ b_element b₂ _ _ o (LieSubalgebra.lieSpan_le.2 (by
      rintro _ ⟨S, h, rfl⟩
      simp [(Submodule.mem_bot ℚ).1 h]))).1.1).1
    have c1 : ring_like_structure_on_relation (B.X r ×ˢ B'.X r) (theta_specialization fun p => top_level_sigma_equals_base (Θ (vec_concat e p.1.2 p.2.2)) (top_level_sigma_equals_base (co M p.1.1) (co M p.2.1))) W :=
      project_all c0 J (fun i => (i.2, π₁ i.1, π₂ i.1)) sigma_mem_W_iff fun p h => ⟨(irrelevant_ideal p).2 h, fun i => by
        rw [augmented_filter_structure.slice_by_index, vec_to_int p h, mul_comm]; rfl, (mem_sup_iff_sub_mul p).trans ((and_iff_right h).trans ⟨?_, ?_⟩)⟩
    · have c2 := separation_via_direct_sum_decomposition x perm_cond_apply ad_J_is_idempotent_cubed b b' b₂ _ _ (fun p h => ⟨h.1.2, h.2.2, univariate_slice_nonzero (n1 p h) (shift_two p h)⟩) c1
      have abs_le_one_cases := hensel_lemma_style a.l a.b.hB1 𝒟 (·.1.1) (fun p h => ⟨h.1.1, univariate_slice_nonzero (shift_two p h) (degree_triple p h)⟩) (fun p h T t => by
        obtain ⟨m, z, u, z', u', v⟩ := (mem_sup_iff_sub_mul p).1 h
        obtain ⟨w, k, matrix_right_inverse, matrix_left_inverse⟩ := theta_image_set a 𝒟 m.1 u t
        obtain ⟨_, _, q, unit_shift_lemma⟩ := h_intro_96 _ v.1
        obtain ⟨rfl, rfl⟩ := theta_series_lie_algebra.LT.block_matrix_bilinear.block_diag_injective_block_matrix_bilinear q
        exact ⟨((T, p.1.2), p.2), (mem_sup_iff_sub_mul _).2 ⟨⟨⟨t.1, m.1.2⟩, m.2⟩, w, k, z', u',
          unit_shift_lemma _ matrix_right_inverse _ (theta_series_lie_algebra.y_in _ (z_in_domain_and_proportional a x h_base_changed_data b' m.2 u').1.1), matrix_left_inverse ▸ v.2⟩, rfl, rfl⟩)
        (separation_reindex c2 (fun i => (i.2.1, i.2.2, i.1)) fun p i => by simp only [top_level_sigma_equals_base]; ring)
      have main_result_step_three := hensel_lemma_style a.l a.b.hB1 h_base_changed_data (·.2.1) (fun p h => ⟨h.2.1, univariate_slice_nonzero (b := top_level_sigma_equals_base _ _) (a := 𝒟.θ p.1.1) (𝒟.model.ne _ h.1.1) (degree_triple p h)⟩)
        (fun p h T t => by
        obtain ⟨m, z, u, z', u', v⟩ := (mem_sup_iff_sub_mul p).1 h
        obtain ⟨w, k, matrix_right_inverse, matrix_left_inverse⟩ := theta_image_set a h_base_changed_data m.2 u' t
        obtain ⟨_, _, q, unit_shift_lemma⟩ := h_intro_96 _ v.1
        obtain ⟨rfl, rfl⟩ := theta_series_lie_algebra.LT.block_matrix_bilinear.block_diag_injective_block_matrix_bilinear q
        exact ⟨(p.1, (T, p.2.2)), (mem_sup_iff_sub_mul _).2 ⟨⟨m.1, t.1, m.2.2⟩, z, u, w, k,
          unit_shift_lemma _ (theta_series_lie_algebra.y_in _ (z_in_domain_and_proportional a x 𝒟 b m.1 u).1.1) _ matrix_right_inverse, matrix_left_inverse ▸ v.2⟩, rfl, rfl⟩)
        (separation_reindex abs_le_one_cases (fun i => (i.2.1, i.1, i.2.2)) fun p i => by simp only [top_level_sigma_equals_base]; ring)
      exact separation_reindex main_result_step_three (fun i => ((i.2.1, i.2.2.1), i.1, i.2.2.2)) fun p i => by simp only [top_level_sigma_equals_base, augmented_filter_structure.slice_by_index]; ring
    · rintro ⟨z, u, z', u', t⟩
      have m : (z, z') ∈ B.X r ×ˢ B'.X r := ⟨(z_in_domain_and_proportional a x 𝒟 b h.1 u).1, (z_in_domain_and_proportional a x h_base_changed_data b' h.2 u').1⟩
      obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := u
      obtain ⟨γ', u', δ', v', _, rfl, rfl⟩ := u'
      obtain ⟨s, s0, q⟩ := frac_ring_poly_relation_is_symmetric (pairwise_product_proportional_integrality_embedding_bounded (((graded_alg_hom_iterated.mem γ).1 u).2 _ h.1.1) (((graded_alg_hom_iterated.mem γ').1 u').2 _ h.2.1))
      obtain ⟨β, k, k'⟩ := h_aux_bound_4.sep _ ((irrelevant_ideal _).2 m).1 _ ((irrelevant_ideal p).2 h).1 (by
        rw [vec_to_int _ m, vec_to_int p h]; exact ⟨s, s0, funext fun i => congrFun q (_, _)⟩)
      refine ⟨β, k, _, inv_mem ((mem_special_subset_iff_pair perm_cond_apply x.lv ad_J_is_idempotent_cubed _).2 ⟨δ, v, δ', v', rfl⟩), _, (w _).2 ((iterated_power_tower_bounded_height_finiteness _ _).2 t), Prod.ext k' ?_⟩
      change vec_concat e _ _ = multiplicative_action_instance _ (vec_concat e (multiplicative_action_instance δ _) (multiplicative_action_instance δ' _))
      rw [← action_pair_decompose, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]
    · rintro ⟨β, k, δ, v, Z, t, q⟩
      obtain ⟨z, m, rfl, t'⟩ := sp Z ((w Z).1 t)
      have m := sigma_mem_W_iff m
      have pa := frac_ring_poly_relation_is_symmetric (((h_aux_bound_4.mem β).1 k).2 _ ((irrelevant_ideal z).2 m).1)
      rw [← show (J p).1 = matrix_quadratic_form_bounds.multiplicative_action_instance β.1 (J z).1 from congrArg Prod.fst q, vec_to_int p h, vec_to_int z m] at pa
      obtain ⟨u, hu⟩ := (graded_alg_hom_iterated.off _ h.1.1).2 none
      obtain ⟨u', hu'⟩ := (graded_alg_hom_iterated.off _ h.2.1).2 none
      obtain ⟨γ, i, j⟩ := graded_alg_hom_iterated.sep _ h.1.1 _ m.1.1 (proportional_factor_cancellation (s1 u') hu' pa (n1 p h))
      obtain ⟨γ', i', j'⟩ := graded_alg_hom_iterated.sep _ h.2.1 _ m.2.1 (proportional_factor_cancellation (b' := co M z.1.1) (s2 u) hu (by simpa only [mul_comm] using pa) (shift_two p h))
      obtain ⟨α, f, α', f', d⟩ := (mem_special_subset_iff_pair perm_cond_apply x.lv ad_J_is_idempotent_cubed _).1 (inv_mem v)
      have d2 : vec_concat e z.1.2 z.2.2 = vec_concat e (multiplicative_action_instance α p.1.2) (multiplicative_action_instance α' p.2.2) := by
        rw [← action_pair_decompose, ← d, show vec_concat e p.1.2 p.2.2 = multiplicative_action_instance δ (J z).2 from congrArg Prod.snd q, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel,
          bounded_lattice_approximation.gl_rep_one]; rfl
      obtain ⟨d3, D4_vec_mul_injective⟩ := (sum_embedding_injective _ _ _ _).1 d2
      exact ⟨_, ⟨γ, i, α, f, _, rfl, Prod.ext j d3⟩, _, ⟨γ', i', α', f', _, rfl, Prod.ext j' D4_vec_mul_injective⟩, t'⟩
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := a.G.f.valuation_bounds_3 _ _ (B.X r ×ˢ B'.X r) fun p => top_level_sigma_equals_base (slice_by_index 𝒟.θ θ p.1) (slice_by_index h_base_changed_data.θ θ' p.2)
  refine (matrix_right_inverse W cl).2.1 K (matrix_left_inverse K W {p ∈ W | ∀ i j, top_level_sigma_equals_base (slice_by_index 𝒟.θ θ p.1) (slice_by_index h_base_changed_data.θ θ' p.2) i / top_level_sigma_equals_base (slice_by_index 𝒟.θ θ p.1) (slice_by_index h_base_changed_data.θ θ' p.2) j ∈ K}
    (fun _ h => h.1) (fun p h => ⟨univariate_slice_nonzero (univariate_slice_nonzero (𝒟.model.ne _ (sigma_mem_W_iff h.1).1.1) (b.model.ne _ (sigma_mem_W_iff h.1).1.2))
      (univariate_slice_nonzero (h_base_changed_data.model.ne _ (sigma_mem_W_iff h.1).2.1) (b'.model.ne _ (sigma_mem_W_iff h.1).2.2)), fun _ _ => h.2 _ _⟩) fun f hf z0 p h => ?_)
  obtain ⟨m, z, u, z', u', t⟩ := (mem_sup_iff_sub_mul p).1 h
  obtain ⟨m1, q_bracket_bound⟩ := z_in_domain_and_proportional a x 𝒟 b m.1 u
  obtain ⟨double_poly_map, pm_identity⟩ := z_in_domain_and_proportional a x h_base_changed_data b' m.2 u'
  refine (theta_series_lie_algebra.relation_at_zero hf (b := (z, z')) (pairwise_product_proportional_integrality_embedding_bounded q_bracket_bound pm_identity)).1 ?_
  let π : B₂.P (r + r) → B.P r × B'.P r := fun Z =>
    ((Z.1.submatrix (theta_series_lie_algebra.box_add_rearrangement g r g r ∘ .inl) (theta_series_lie_algebra.box_add_rearrangement g r g r ∘ .inl), fun i => Z.2 (e (.inl i))),
      (Z.1.submatrix (theta_series_lie_algebra.box_add_rearrangement g r g r ∘ .inr) (theta_series_lie_algebra.box_add_rearrangement g r g r ∘ .inr), fun i => Z.2 (e (.inr i))))
  have πJ : ∀ p, π (J p) = p := fun p => Prod.ext (Prod.ext (Matrix.ext fun i j => by simp [π, J, combine_integrals]) (sumElimReindex_inl_recovers_x _ _))
    (Prod.ext (Matrix.ext fun i j => by simp [π, J, combine_integrals]) (sumElimReindex_inr_recovers_xprime _ _))
  obtain ⟨N, hN⟩ := theta_series_lie_algebra.C.exists_uniform_degree 𝒟
  obtain ⟨N', hN'⟩ := theta_series_lie_algebra.C.exists_uniform_degree h_base_changed_data
  obtain ⟨k, P, -, -, rfl⟩ := hf
  refine closure_minimal (t := {0}) (Set.image_subset_iff.2 z0) isClosed_singleton
    ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
      ((continuous_on_theta_evaluation a x 𝒟 b i.1).comp continuousOn_fst fun _ t => t.1).mul ((continuous_on_theta_evaluation a x h_base_changed_data b' i.2).comp continuousOn_snd fun _ t => t.2))
      (z, z') (show (z, z') ∈ B.X r ×ˢ B'.X r from ⟨m1, double_poly_map⟩)).mono fun _ h => sigma_mem_W_iff h.1).mem_closure_image ?_)
  rw [← πJ (z, z')]
  refine map_mem_closure (f := π) (((continuous_fst.matrix_submatrix _ _).prodMk (by fun_prop)).prodMk
    ((continuous_fst.matrix_submatrix _ _).prodMk (by fun_prop))) (bounded_search_existence _ _ B₂ M c₂ h_c_2 hg₂ _ _ ((iterated_power_tower_bounded_height_finiteness _ _).2 t)) fun Z h => ?_
  obtain ⟨w, i, rfl, -⟩ := sp Z (((ad _ ((iterated_power_tower_bounded_height_finiteness _ _).2 t)).2 Z).1 h.1)
  have j := sigma_mem_W_iff i
  obtain ⟨c1, c2⟩ := (matroid_structure_entropy_decomposition_determinant_4.product_distinguished_set_iff perm_cond_apply).1 h.2.2
  have q := fun i j => le (h.2.1 i j)
  rw [vec_to_int w j] at q
  obtain ⟨v, boolean_component_weight⟩ := (graded_alg_hom_iterated.off _ j.1.1).2 none
  obtain ⟨v', hv'⟩ := (graded_alg_hom_iterated.off _ j.2.1).2 none
  rw [πJ]
  exact ⟨i, pairwise_product_ratio_in_subfield (pairwise_product_ratio_in_subfield (fun _ _ => theta_series_lie_algebra.C.ratio_of_monomial_evals_in_subfield hN (n1 w j) (ratio_in_subfield_integrality_embedding_bounded (s1 v') hv' q) _ _) (cm _ c1))
    (pairwise_product_ratio_in_subfield (fun _ _ => theta_series_lie_algebra.C.ratio_of_monomial_evals_in_subfield hN' (shift_two w j) (ratio_in_subfield_integrality_embedding_bounded (s2 v) boolean_component_weight (by simpa only [mul_comm] using q)) _ _) (bounded_index_implies_property _ c2))⟩
end automorphic_transfer_framework.T
