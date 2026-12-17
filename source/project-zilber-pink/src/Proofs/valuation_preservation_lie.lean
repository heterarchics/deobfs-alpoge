import Proofs.monomial_subfield_independence

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.C
open Matrix Complex matrix_quadratic_form_bounds Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}

theorem valuation_preservation_under_automorphism (D : cell_lifting_data g r M 𝔲) {σ : ℂ ≃+* ℂ} {p p' : triplet_structure (g + r)} (h : F.filtered_module_data (extended_siegel_domain g r) (co M) σ p p') :
    F.filtered_module_data (extended_siegel_domain g r) D.θ σ p p' := by
  obtain ⟨N, hN⟩ := exists_uniform_degree D
  refine ⟨h.1, h.2.1, ?_⟩
  rw [show (fun i => σ (D.θ p i)) = monomial_two_var D.α fun i => σ (co M p i) from funext fun i => by
    simp only [cell_lifting_data.θ, monomial_two_var, map_finsuppProd, map_pow]]
  exact weighted_degree_preservation hN h.2.2
theorem vanishing_via_local_zeros (cl : prop_canonical_bound) {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (hg : good_function_structure_probabilistic_independence_bounds g M c 𝒯) {𝔥 : Lie (g + r)} {T : triplet_structure (g + r)}
    (a : good_sequence_properties 𝔥 T) {x : coefficient_sum_type g r M → ℂ} (o : bounded_prime_predicate 𝒯 x) (h : ∀ n P, P.IsHomogeneous n → Over F.algebraic_closure_Q_in_C P →
      (∀ y ∈ shifted_set 𝔥 T, eval (co M y) P = 0) → eval x P = 0) : ∃ y ∈ shifted_set 𝔥 T, valid_params_probabilistic_independence_bounds (co M y) x := by
  obtain ⟨-, -, d, im⟩ := cl g r M c 𝒯 hg 𝔥 T a
  refine im x o fun n P hP z => ?_
  have := d n P hP z
  clear hP z
  induction this using Submodule.span_induction with
  | mem Q q => exact h n Q q.1 q.2.1 q.2.2
  | zero => exact map_zero _
  | add _ _ _ _ a b => rw [map_add, a, b, add_zero]
  | smul t _ _ a => rw [smul_eval, a, mul_zero]

variable (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle)
include G l
theorem hull_idempotent_subset {V W : Set (triplet_structure (g + r))} (h : W ⊆ extended_siegel_domain g r) (s : V ⊆ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) W) :
    jet_universe_contains_special_set (star_preserves_lie_bracket g r M) V ⊆ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) W := by
  rintro _ ⟨γ, a, x, b, rfl⟩
  obtain ⟨δ, c, y, d, rfl⟩ := s b
  exact ⟨γ * δ, mul_mem a c, y, d, (action_composition_group_action_height_bounds_2 G l (bounded_element_satisfies_condition l c) (bounded_element_satisfies_condition l a) (h d)).symm⟩
theorem exists_dominating_lie_element {𝔥 : Lie (g + r)} {T p : triplet_structure (g + r)} (a : good_sequence_properties 𝔥 T) (h : p ∈ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T)) :
    ∃ witness_lie, (good_sequence_properties witness_lie p ∧ shifted_set witness_lie p ⊆ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T)) ∧ ∀ 𝔲, pair_well_formed g 𝔲 ≤ 𝔥 → pair_well_formed g 𝔲 ≤ witness_lie := by
  obtain ⟨γ, hγ, x, hx, rfl⟩ := h
  obtain ⟨witness_lie, c⟩ := exists_equivariant_conjugate G γ 𝔥
  obtain ⟨-, u, t⟩ := approx_trace_zero G l (bounded_element_satisfies_condition l hγ) c
  refine ⟨witness_lie, ⟨(t x hx.1).2.1 (a.kernel_membership_iff_stability.1 hx), ?_⟩, u⟩
  rw [← (t x hx.1).2.2.1, a.equivalence_of_members (a.kernel_membership_iff_stability.1 hx)]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨γ, hγ, y, hy, rfl⟩

theorem main_result_with_class (bound_iterated : germ_valuation_axioms) (good : base_data_existence_prop) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (matrix_conjugate : invariant_preservation_under_sigma) (gc : galois_equivariance_prop) (bounded_search_existence : refinement_existence) (cl : prop_canonical_bound) (weighted_matrix_sum : transcendence_rank_stratification_properties) : spectral_dimension_formula := by
  refine fun g => chain_threshold_structure.mono (good g) fun M _ ⟨c, 𝒯, hg⟩ r 𝔲 D => ?_
  have b := graded_alg_hom_iterated g r M c 𝒯 hg
  obtain ⟨d0, q, -⟩ := weighted_matrix_sum g r M c 𝒯 hg 𝔲 D
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ := q F.algebraic_closure_Q_in_C
  have key : ∀ 𝔥 T, good_sequence_properties 𝔥 T → pair_well_formed g 𝔲 ≤ 𝔥 → F.is_irreducible_component_irreducible_component_dimension_3 (extended_siegel_domain g r) D.theta_specialization (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T)) ∧
      F.dim (extended_siegel_domain g r) D.theta_specialization (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T)) + Module.finrank ℚ 𝔲 = product_height 𝔥 T := fun 𝔥 T a u => by
    obtain ⟨x, hx, e, s⟩ := (cl g r M c 𝒯 hg 𝔥 T a).2.1
    have e1 : jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T) = F.unit_avoidance_subset (extended_siegel_domain g r) (co M) F.algebraic_closure_Q_in_C x := by
      refine Set.Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨γ, hγ, y, hy, rfl⟩
        exact ⟨group_action_preserves_subset G l (bounded_element_satisfies_condition l hγ) hy.1, fun f m z =>
          (relation_at_zero m (((b.mem γ).1 hγ).2 y hy.1)).2 ((s hy).2 f m z)⟩
      · obtain ⟨z, hz, p⟩ := vanishing_via_local_zeros cl hg a (b.off y hy.1) fun n P h o z => hy.2 _ ⟨n, P, h, o, rfl⟩ (z x hx)
        obtain ⟨γ, hγ, e⟩ := b.sep z hz.1 y hy.1 p
        exact ⟨γ, hγ, z, hz, e⟩
    have st : ∀ y ∈ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T), shifted_set (pair_well_formed g 𝔲) y ⊆ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T) := fun y hy =>
      let ⟨_, h, h'⟩ := exists_dominating_lie_element G l a hy
      (lie_ideal_kernel_subset (h' 𝔲 u) y).trans h.2
    have e2 : jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T) = D.unit_avoidance_subset F.algebraic_closure_Q_in_C x := Set.Subset.antisymm
      (fun y hy => ⟨(e1.le hy).1, fun f m => (e1.le hy).2 f (q_bracket_bound m)⟩)
      (trunc_sub_x ((pm_identity _).2 ⟨e1 ▸ fiber_is_in_equivalence_class _ _ _ _, st⟩) (element_in_closure _ hx))
    rw [← e, (ev_negation_identity x hx.1).2.2.2 (e1 ▸ st x (element_in_closure _ hx)), e2, (ev_negation_identity x hx.1).2.2.1 inferInstance]
    exact ⟨((G.f.lie_adjoint_bilinear_forms _ _ _ _ _ D.model).2 d0 _ inferInstance x hx.1).1, rfl⟩
  have property_N := fun T h => ((l.orbit_stabilizer_axioms_2 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  refine ⟨⟨?_, ?_, fun p hp => ⟨⟨⟨_, p, (property_N p hp).1, le_sup_right, rfl⟩, element_in_closure _ (y_in _ hp)⟩, ?_⟩,
    fun σ hσ p hp => ?_, fun N => ?_⟩, fun 𝔥 T a u => (key 𝔥 T a u).2⟩
  · obtain ⟨𝔭, T, a, e, h⟩ := lie_subalgebra_existence_symmetric_algebra_coefficients G l (g := g) (r := r)
    refine ⟨𝔭, T, a, fun A m => h A ((property_N T a.1).2.1.2.1 A m), ?_⟩
    rw [e]
    refine Set.Subset.antisymm (fun _ => element_in_closure _) ?_
    rintro _ ⟨γ, hγ, y, hy, rfl⟩
    exact group_action_preserves_subset G l (bounded_element_satisfies_condition l hγ) hy
  · rintro _ ⟨𝔥, T, a, u, rfl⟩
    exact ⟨(key 𝔥 T a u).1, field_containment_from_closure_property G bound_iterated hg b bounded_search_existence D fun y hy => (exists_dominating_lie_element G l a hy).imp fun _ h => h.1⟩
  · rintro _ ⟨⟨𝔥, T, a, u, rfl⟩, m⟩
    obtain ⟨witness_lie, h, h'⟩ := exists_dominating_lie_element G l a m
    exact hull_idempotent_subset G l (fun _ h => h.1) ((lie_ideal_kernel_subset (sup_le (h.1.point_stabilizer_le_submodule l) (h' 𝔲 u)) p).trans h.2)
  · obtain ⟨p', u, mk, co⟩ := gc g r M hg.compatible_structure_canonical_family.1 hg.p_adic_main_theorem σ hσ p hp
    exact ⟨p', valuation_preservation_under_automorphism D co, Nat.add_right_cancel ((key _ p' (property_N p' mk.tgt).1 le_sup_right).2.trans
      ((matrix_conjugate g r σ p p' u 𝔲 mk D.symm).1.trans (key _ p (property_N p hp).1 le_sup_right).2.symm))⟩
  · obtain ⟨𝒩, f, h_up_result⟩ := (l.approx_eigen_valuation g r).2.1 c N hg.red.1
    obtain ⟨s, hs⟩ := b.fin
    refine ((s.finite_toSet.image2 (fun (γ : multiplicative_submultiplicative (g + r)) 𝔥 => jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (multiplicative_action_instance γ⁻¹.1 '' {x | good_sequence_properties 𝔥 x})) f)).subset ?_
    rintro _ ⟨-, 𝔥, T, a, z, rfl⟩
    obtain ⟨γ, hγ, red⟩ := (l.orbit_decomposition_axioms_2 g r).2.2.2.2.2.2 c hg.red.2 T a.1
    obtain ⟨witness_lie, matrix_conjugate⟩ := exists_equivariant_conjugate G γ 𝔥
    obtain ⟨t1, -, t⟩ := approx_trace_zero G l hγ matrix_conjugate
    obtain ⟨δ, hδ, i, m⟩ := (hs γ hγ).2
    have a' := (t T a.1).2.1 a
    refine ⟨δ, hδ, witness_lie, (h_up_result _ _ red (t1 N z)).1 a', ?_⟩
    dsimp only
    rw [show {x | good_sequence_properties witness_lie x} = multiplicative_action_instance γ.1 '' shifted_set 𝔥 T from (t T a.1).2.2.1 ▸ Set.ext fun x => a'.kernel_membership_iff_stability.symm, Set.image_image,
      Set.image_congr fun x (h : x ∈ shifted_set 𝔥 T) => (action_composition_group_action_height_bounds_2 G l hγ (units_inv l i) h.1).symm]
    refine Set.Subset.antisymm (hull_idempotent_subset G l (fun _ h => h.1) ?_) (hull_idempotent_subset G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (action_inv_right G l (bounded_element_satisfies_condition l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, group_action_preserves_subset G l (bounded_element_satisfies_condition l m) hy.1]

theorem main_result_simplified (bound_iterated : germ_valuation_axioms) (good : base_data_existence_prop) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (gc : galois_equivariance_prop) (cl : prop_canonical_bound) : subgroup_lift_for_polynomials := by
  refine fun g => chain_threshold_structure.mono (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (good g) (good (g + g))) ?_
  rintro M - ⟨⟨c, 𝒯, hg⟩, c₂, b_element, hg₂⟩ r 𝔮 𝔟 h_lie_subalgebra theta_series_sub a a' sl ha hw ha'
  have b := graded_alg_hom_iterated g r M c 𝒯 hg
  obtain ⟨𝔥, h_intro_96⟩ := (l.pair_product_compat g r g r).2.2.2 𝔮 𝔟 h_lie_subalgebra ha.2.1 sl.le.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (h_intro_96 _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, trace_zero_sl2_subalgebra⟩ := (bound_iterated g r).2 g r M
  let 𝒜 : Set (MvPolynomial (coefficient_sum_type g r M × coefficient_sum_type g r M) ℂ) := {P | (Over F.algebraic_closure_Q_in_C P ∧ ∃ n, P.IsHomogeneous n) ∧
    ∀ x y, good_sequence_properties 𝔮 x → good_sequence_properties h_lie_subalgebra y → y ∈ shifted_set 𝔟 x → eval (fun k => co M x k.1 * co M y k.2) P = 0}
  have pp : ∀ P ∈ 𝒜, ∀ {x x' y y' : coefficient_sum_type g r M → ℂ}, valid_params_probabilistic_independence_bounds x x' → valid_params_probabilistic_independence_bounds y y' → eval (fun k => x k.1 * y k.2) P = 0 →
      eval (fun k => x' k.1 * y' k.2) P = 0 := by
    rintro P ⟨⟨-, n, hP⟩, -⟩ x _ y _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩ e
    rw [← mul_eq_zero_of_right ((s * t) ^ n) e, ← hom_preserves_smul hP]
    congr 2
    exact funext fun k => mul_mul_mul_comm _ _ _ _
  have key : ∀ p ∈ extended_siegel_domain g r, ∀ p' ∈ extended_siegel_domain g r, (∀ P ∈ 𝒜, eval (fun k => co M p k.1 * co M p' k.2) P = 0) →
      ∃ γ ∈ star_preserves_lie_bracket g r M, ∃ γ' ∈ star_preserves_lie_bracket g r M, good_sequence_properties 𝔮 (multiplicative_action_instance γ.1 p) ∧ good_sequence_properties h_lie_subalgebra (multiplicative_action_instance γ'.1 p') ∧
        multiplicative_action_instance γ'.1 p' ∈ shifted_set 𝔟 (multiplicative_action_instance γ.1 p) := fun p hp p' hp' h => by
    obtain ⟨z, hz, s, s0, e⟩ := vanishing_via_local_zeros cl hg₂ a₂ ((graded_alg_hom_iterated _ _ M c₂ b_element hg₂).off _ (((l.pair_product_compat g r g r).1 p p').1.2 ⟨hp, hp'⟩))
      fun n P hP o z => by
        rw [funext (hπ p hp p' hp')]
        refine (eval_rename (fun k => (π₁ k, π₂ k)) (fun k => co M p k.1 * co M p' k.2) P).symm.trans
          (h _ ⟨⟨over_preserved_by_rename o _, n, hP.rename_isHomogeneous⟩,
          fun x y a1 a2 a3 => (eval_rename _ _ P).trans ?_⟩)
        have := z _ (a₂.kernel_membership_iff_stability.2 ((h_intro_96 _).2 ⟨x, y, rfl, a1, a2, a3⟩))
        rwa [funext (hπ x a1.1 y a2.1)] at this
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (h_intro_96 z).1 (a₂.kernel_membership_iff_stability.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → co M p k * co M p' k' = s * (co M x k * co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := trace_zero_sl2_subalgebra k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (frac_ring_poly_relation_is_symmetric ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', g_inverse_lipschitz⟩ := b.sep p' hp' y a2.1 (frac_ring_poly_relation_is_symmetric ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, g_inverse_lipschitz ▸ a2, e2 ▸ g_inverse_lipschitz ▸ a3⟩
  constructor
  · intro 𝔲 D D₁ u c₀ i
    refine (G.f.galois_irred_dim _ (countable_field_generated_by_ratios _ _)).2.1 _ ((Set.countable_iUnion (ι := multiplicative_submultiplicative (g + r)) (t := fun δ =>
      (fun y => D₁.θ y i / D₁.θ y c₀) '' {y | good_sequence_properties 𝔮 (multiplicative_action_instance δ.1 a) ∧ y ∈ shifted_set 𝔟 (multiplicative_action_instance δ.1 a) ∧ good_sequence_properties h_lie_subalgebra y})
      fun δ => Set.Subsingleton.countable ?_).mono ?_)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      exact proportional_ratios ((D₁.sep y' hy'.2.2.1 y hy.2.2.1).2 (element_in_closure _
        ((l.rank_exchange g r 𝔮 𝔟 h_lie_subalgebra 𝔲 theta_series_sub _ y' sl u hy'.1 hy'.2.1 hy'.2.2).2.2.le ⟨hy.2.1, hy'.2.2.kernel_membership_iff_stability.2 hy.2.2⟩))) _ _
    rintro _ ⟨σ, fx, rfl⟩
    have scale_integer_matrix : ∀ t ∈ F.algebraic_closure_Q_in_C, σ t = t := fun t h => fx t ((le_sup_left : F.algebraic_closure_Q_in_C ≤ _) h)
    obtain ⟨p, -, -, c1⟩ := gc g r M hg.compatible_structure_canonical_family.1 hg.p_adic_main_theorem σ (scale_integer_matrix _ (reciprocal_even_square_is_algebraic hg.compatible_structure_canonical_family.1)) a ha.1
    obtain ⟨p', -, -, c2⟩ := gc g r M hg.compatible_structure_canonical_family.1 hg.p_adic_main_theorem σ (scale_integer_matrix _ (reciprocal_even_square_is_algebraic hg.compatible_structure_canonical_family.1)) a' ha'.1
    obtain ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ := key p c1.2.1 p' c2.2.1 fun P m => pp P m c1.2.2 c2.2.2 (by
      have := congrArg σ (m.2 a a' ha ha' hw)
      simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, scale_integer_matrix _ (m.1.1 _)] at this ⊢
      exact this)
    obtain ⟨δ, hδ, x, hx, e⟩ := (D.sep a ha.1 _ a1.1).1 (relation_trans_bounded_dependence_structure (relation_trans_bounded_dependence_structure (ring_iso_preserves_ratios (D.spectrum_ncard ha.1) fx)
      (valuation_preservation_under_automorphism D c1).2.2) (D.theta_equivariance G l hγ c1.2.1))
    have i_two_ge_one := bounded_element_satisfies_condition l hδ
    have w := lie_ideal_kernel_subset u _ (((approx_trace_zero G l i_two_ge_one ((l.h_symplectic_axioms g r _ ((l.symplectic_embedding_axioms_2 g r).2.2.1 δ i_two_ge_one).1).2.1 𝔲)).2.2 a ha.1).2.2.1.le
      ⟨x, hx, e.symm⟩)
    refine Set.mem_iUnion.2 ⟨δ, _, ⟨⟨group_action_preserves_subset G l i_two_ge_one ha.1, ha.2.1, ?_⟩, ⟨a3.1, ?_⟩, a2⟩, ?_⟩
    · simpa using sub_mem a1.2.2 (orthogonal_antitone sl.le.1 w.2)
    · simpa using add_mem a3.2 w.2
    · rw [map_div₀]
      exact proportional_ratios (relation_trans_bounded_dependence_structure (valuation_preservation_under_automorphism D₁ c2).2.2 (D₁.theta_equivariance G l hγ' c2.2.1)) _ _
  · obtain ⟨𝒬, s, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝒜).1
      (IsNoetherian.noetherian (Ideal.span 𝒜))
    refine ⟨𝒬, fun P h => (s h).1, fun p hp p' hp' => ⟨fun h => key p hp p' hp' fun P m =>
      (Ideal.span_le (I := RingHom.ker (eval _))).2 h (e.le (Submodule.subset_span m)), ?_⟩⟩
    rintro ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ P h
    exact pp P (s h) (frac_ring_poly_relation_is_symmetric (((b.mem γ).1 hγ).2 p hp)) (frac_ring_poly_relation_is_symmetric (((b.mem γ').1 hγ').2 p' hp')) ((s h).2 _ _ a1 a2 a3)

end theta_series_lie_algebra.C
