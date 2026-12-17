import Proofs.cartan_subalgebra_variety
import Proofs.generic_point_valuation_bound
import Proofs.diagonalization_degree_one
import Proofs.alg_closure_countability

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.lie_ideal_dimension_bounds.main_arithmetic_geometry_results
open matrix_quadratic_form_bounds Matrix MvPolynomial good_triples_height theta_series_lie_algebra.C theta_series_lie_algebra.lie_ideal_dimension_bounds.cartan_positive_definite_data
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

theorem over_rename_preserves {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → τ) : Over K (rename f P) :=
  let ⟨Q, e⟩ := over_subfield_iff_liftable.1 h
  over_subfield_iff_liftable.2 ⟨rename f Q, by rw [map_rename, e]⟩

theorem over_subset_of_index_injection {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (ι : κ → κ') (h : ∀ T k, θ T k = θ' T (ι k))
    (K : Subfield ℂ) : F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K ⊆ F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ' K := by
  rintro _ ⟨n, P, a, b, rfl⟩
  exact ⟨n, rename ι P, a.rename_isHomogeneous, over_rename_preserves b ι, funext fun T => by
    rw [eval_rename]; exact congrArg (eval · P) (funext (h T))⟩

theorem is_algebraic_mono {E E' : Subfield ℂ} (h : E ≤ E') {t : ℂ} (ht : IsAlgebraic E t) : IsAlgebraic E' t :=
  let ⟨P, a, b⟩ := ht
  ⟨P.map (Subfield.inclusion h), Polynomial.map_ne_zero a, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact b⟩

theorem ratio_in_field_generated_algebraic_dependence_and_valuation {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ pair_action_identity K x :=
  le_sup_right (a := K) (Subfield.subset_closure ⟨c₀, c, rfl⟩)

theorem ratio_equivalence_implies_algebraic_dependence {κ κ' : Type} {K : Subfield ℂ} {x : κ → ℂ} {y : κ' → ℂ} (h : ∀ c₀ c, ∃ d₀ d, y c / y c₀ = x d / x d₀) :
    algebraic_dependence_over_subfield_theta_series_lie_algebra K x y := fun c₀ c => by
  obtain ⟨d₀, d, e⟩ := h c₀ c
  rw [e]
  exact isAlgebraic_algebraMap (⟨_, ratio_in_field_generated_algebraic_dependence_and_valuation K x d₀ d⟩ : pair_action_identity K x)

variable (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle)
include l in
theorem bot_le_lie_ideal (𝔥 : Lie (g + r)) : pair_well_formed g ⊥ ≤ 𝔥 := fun A h => by
  obtain ⟨S, hS, rfl⟩ := ((l.seminorm_axioms_2 g r).2.2.1 ⊥ A).1 h
  rw [(Submodule.mem_bot ℚ).1 hS, show submodule_of_sub (0 : ℚ) (0 : matrix_over g ℚ) (0 : is_product_function g r ℚ) 0 = 0 by simp [submodule_of_sub, fromBlocks_2]]
  exact 𝔥.zero_mem

include G l k b
theorem homogenize_with_none : approximation_condition_torus_fourier_theta_series := by
  intro good alg pr g M lv
  have choice_H_plus_one_le_2_b := lv.mono (show 6 ≤ 7 by norm_num) le_rfl
  have hg := (good g M choice_H_plus_one_le_2_b).good
  have key : ∀ r, ∃ D : cell_lifting_data g r M ⊥, (∀ K : Subfield ℂ, F.homogeneous_poly_eval_set_irreducible_component_dimension_3 (co M) K = F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ K) ∧
      ∀ K, ∀ T ∈ extended_siegel_domain g r, rank_in_subset K (D.θ T) = rank_in_subset K (co M T) := fun r => by
    obtain ⟨hl_bound, md'⟩ := (b.exists_reduction_family_2 g r M _ _ hg).1
    have graded_alg_hom_iterated := b.ps_val_galois g r M _ _ hg
    obtain ⟨D, e, -, d⟩ := good_triples_height.siegel_parabolic_covering.diagonalization_with_degree_one l.orbit_stabilizer_axioms_2 graded_alg_hom_iterated md'
    have d' : ∀ T i, co M T i = D.θ T (e.symm i) := fun T i => by rw [d, e.apply_symm_apply]
    exact ⟨D, fun K => (over_subset_of_index_injection _ d' K).antisymm (over_subset_of_index_injection _ d K), fun K T t =>
      (valuation_inequality_under_relation k.hRK (complement_level_set_sup graded_alg_hom_iterated t) (D.spectrum_ncard t) (ratio_equivalence_implies_algebraic_dependence fun c₀ c => ⟨_, _, by rw [d, d]⟩)).antisymm
        (valuation_inequality_under_relation k.hRK (D.spectrum_ncard t) (complement_level_set_sup graded_alg_hom_iterated t) (ratio_equivalence_implies_algebraic_dependence fun c₀ c => ⟨_, _, by rw [d', d']⟩))⟩
  refine ⟨⟨hg, fun r 𝔥 T a => ?_, fun r K hK p hp => ?_⟩, fun r 𝔥 T a => ?_⟩
  · obtain ⟨D, e, -⟩ := key r
    have al : D.polynomial_data_structure := alg g M choice_H_plus_one_le_2_b r ⊥ D
    have s : D.is_toric_image_set _ := ⟨𝔥, T, a, bot_le_lie_ideal l 𝔥, rfl⟩
    have e1 : F.theta_specialization (co M) = D.theta_specialization := e ⊤
    rw [vector_weight_support, good_dim, e1, e]
    exact ⟨(al.1.sub _ s).1, by simpa using al.2 𝔥 T a (bot_le_lie_ideal l 𝔥), cell_lifting_data.spec_gives_finite_vanishing G al.1 s⟩
  · obtain ⟨D, e, scaled_lambda⟩ := key r
    have al : D.polynomial_data_structure := alg g M choice_H_plus_one_le_2_b r ⊥ D
    have e1 : F.theta_specialization (co M) = D.theta_specialization := e ⊤
    have e2 : cluster_set_def M K p = D.unit_avoidance_subset K p := by rw [cluster_set_def, F.unit_avoidance_subset, e]; rfl
    have g_inverse_lipschitz := cell_lifting_data.degree_plus_finrank_identity_for_torus l al hp
    rw [finrank_bot, add_zero, combined_lie_algebra, sup_eq_left.2 (bot_le_lie_ideal l _)] at g_inverse_lipschitz
    obtain ⟨d0, q, -⟩ := b.transc_rank_props g r M _ _ hg ⊥ D
    simp only [vector_weight_support, good_dim, relation_monotone_zero_level, e1, e2, sd, ← g_inverse_lipschitz, ← scaled_lambda K p hp]
    exact ⟨((G.f.lie_adjoint_bilinear_forms _ _ _ D.θ D.𝒯 D.model).2 d0 K hK p hp).1, ((q K).2.2 p hp).2.2.1 hK,
      ((G.f.gaussian_sum_period_domain_2 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.1 K hK p hp).2⟩
  · have graded_alg_hom_iterated := b.ps_val_galois g r M _ _ hg
    obtain ⟨𝔮, s1, s2, cancellation_mod_three⟩ := tower_one_lower_bound l a
    obtain ⟨h_lie_subalgebra, theta_series_sub, -, sl, -⟩ := l.sl_condition g r 𝔮 𝔥 ⊥ T s1 s2 cancellation_mod_three (bot_le_lie_ideal l 𝔥)
    obtain ⟨a', w, existence_bound_nat_param, -⟩ := sl.ex T s1
    obtain ⟨𝒬, h1, h2⟩ := (pr g M lv r 𝔮 𝔥 h_lie_subalgebra theta_series_sub T a' sl s1 w existence_bound_nat_param).2
    have r1 := matrix_full_rank G l k b.hB1 graded_alg_hom_iterated a b.galois_equivariance hg sl (bot_le_lie_ideal l 𝔥) s1 w existence_bound_nat_param h1 h2
    have large_bound_formula := countable_field_generated_by_ratios F.algebraic_closure_Q_in_C (co M a')
    refine ⟨{h ∈ F.theta_specialization (co M) | ∀ y ∈ shifted_set 𝔥 T, h y = 0}, fun _ h => h.1, Set.Subset.antisymm ?_ fun y hy => ?_⟩
    · rintro _ ⟨γ, hγ, y, hy, rfl⟩
      exact ⟨group_action_preserves_subset G l (bounded_element_satisfies_condition l hγ) hy.1, fun h m => (relation_at_zero m.1 (((graded_alg_hom_iterated.mem γ).1 hγ).2 y hy.1)).2 (m.2 y hy)⟩
    · obtain ⟨z, hz, p⟩ := local_data_update G l k b.hB1 graded_alg_hom_iterated a _ r1 _ (graded_alg_hom_iterated.off y hy.1) fun n P h z =>
        hy.2 _ ⟨⟨n, P, h, fun _ => trivial, rfl⟩, z⟩
      obtain ⟨γ, hγ, e⟩ := graded_alg_hom_iterated.sep z hz.1 y hy.1 p
      exact ⟨γ, hγ, z, hz, e⟩

omit l in
theorem valuation_subadditivity_from_coefficient_lift (reindex_family_via_equiv_structure_transfer_via_reindexing : prop_forall_lambda_zero) : valuation_subadditivity_lie_ideal_dimension_bounds := by
  refine ⟨fun g r M M' L L' d T t c₀ c => ?_, fun g₁ r₁ g r M K L₁ L s hs T t => ?_⟩
  · have M0 := L'.good.compatible_structure_canonical_family.1
    obtain ⟨ι, hι⟩ := (reindex_family_via_equiv_structure_transfer_via_reindexing g r 0 M).2 M' M0 d
    have graded_alg_hom_iterated := b.ps_val_galois g r M _ _ L.good
    refine (G.f.galois_irred_dim _ (countable_field_generated_by_ratios F.algebraic_closure_Q_in_C (co M T))).2.1 _ ((Set.countable_range fun γ : multiplicative_submultiplicative (g + r) =>
      co M' (multiplicative_action_instance γ.1 T) c / co M' (multiplicative_action_instance γ.1 T) c₀).mono ?_)
    rintro _ ⟨σ, fx, rfl⟩
    obtain ⟨T', u, -, -, t', p⟩ := b.galois_equivariance g r M' M0 L'.good.p_adic_main_theorem σ
      (fx _ (le_sup_left (a := F.algebraic_closure_Q_in_C) (reciprocal_even_square_is_algebraic M0))) T t
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (complement_level_set_sup graded_alg_hom_iterated t)
    have h1 : σ (co M T i) ≠ 0 := (map_ne_zero σ).2 hi
    obtain ⟨γ, -, rfl⟩ := graded_alg_hom_iterated.sep T t T' t' (by
      obtain ⟨s, s0, e⟩ := p
      refine ⟨s * (σ (co M T i) / co M T i), mul_ne_zero s0 (div_ne_zero h1 hi), funext fun j => ?_⟩
      have := fx _ (ratio_in_field_generated_algebraic_dependence_and_valuation F.algebraic_closure_Q_in_C (co M T) i j)
      rw [map_div₀, div_eq_iff h1] at this
      rw [hι, e, Pi.smul_apply, Pi.smul_apply, ← hι, this, smul_eq_mul, smul_eq_mul]
      ring)
    exact ⟨γ, (proportional_ratios p c₀ c).trans (map_div₀ σ _ _).symm⟩
  · obtain ⟨π₁, π₂, e, trace_zero_sl2_subalgebra⟩ := (b.hB1 g r).2 g₁ r₁ M
    have m₁ := b.ps_val_galois g₁ r₁ M _ _ L₁.good
    have m := b.ps_val_galois g r M _ _ L.good
    obtain ⟨c₁, h₁⟩ := (m₁.off s hs).2 none
    obtain ⟨c₂, h₂⟩ := (m.off T t).2 none
    choose u u1 double_submodule_via_product using fun x => trace_zero_sl2_subalgebra x (none, c₂) (Or.inr rfl)
    choose v v1 v2 using fun x => trace_zero_sl2_subalgebra (none, c₁) x (Or.inl rfl)
    have z : co M (combine_integrals s T) ≠ 0 := fun z => mul_ne_zero h₁ h₂ (by
      simpa only [e s hs T t, u1, double_submodule_via_product, Pi.zero_apply] using congrFun z (u (none, c₁)))
    have a1 := (k.hRK _ _ K _ _ (complement_level_set_sup m₁ hs) z).2.1
    rw [((k.hRK _ _ K _ _ z (complement_level_set_sup m₁ hs)).2.2.1).1 (ratio_equivalence_implies_algebraic_dependence fun c₀ c => ⟨u c₀, u c, by
      simp only [e s hs T t, u1, double_submodule_via_product, mul_div_mul_right _ _ h₂]⟩)] at a1
    have a2 := valuation_inequality_under_relation k.hRK (K := pair_action_identity K (co M s)) z (complement_level_set_sup m t) (ratio_equivalence_implies_algebraic_dependence fun c₀ c => ⟨v c₀, v c, by
      simp only [e s hs T t, v1, v2, mul_div_mul_left _ _ h₁]⟩)
    omega

omit G l k b in
theorem lie_countable (n : ℕ) : Countable (Lie n) := by
  have : Countable (Submodule ℚ (matrix_over n ℚ)) := Function.Surjective.countable
    (f := fun s : Finset (matrix_over n ℚ) => Submodule.span ℚ (s : Set (matrix_over n ℚ))) fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable

theorem low (hb : prop_forall_lambda_zero) (fb : degree_additivity_via_cartan_subalgebra) (ad_orthogonality : valuation_subadditivity_lie_ideal_dimension_bounds) : lub_bound_property := by
  intro g r j M M' V K c₀ I n p L omega_matrix_def L' h_proximity d hV large_bound_formula k_le_pred_submodule base_exp_two_b_pow_b hn hp ind
  induction j with
  | zero => simp
  | succ j ih =>
    have i0 := ih (Fin.init p) (fun i h => h_proximity i (by omega)) (fun i => hp _)
      (ind.comp (Prod.map Fin.castSucc id) ((Fin.castSucc_injective j).prodMap fun _ _ h => h))
    obtain ⟨ι, hι⟩ := (hb g r 0 M).2 M' L'.good.compatible_structure_canonical_family.1 d
    have graded_alg_hom_iterated := b.ps_val_galois g r M _ _ L.good
    have mb' := b.ps_val_galois g r M' _ _ L'.good
    obtain ⟨𝒯, monomial_to_poly⟩ := (b.exists_reduction_family_2 g r M _ _ L.good).1
    obtain ⟨hl_bound, h_exists_13⟩ := (b.exists_reduction_family_2 g r M' _ _ L'.good).1
    obtain ⟨-, -, -, n1, shift_two⟩ := G.f.height_bound_implies_2 _ _ _ (G.f.dimension_equals_height _ _ _ _ _ monomial_to_poly).1
    have sV : V ⊆ extended_siegel_domain g r := by
      obtain ⟨_, -, rfl⟩ := base_exp_two_b_pow_b
      exact fun _ h => h.1
    have one_point_to_k := fun i => sV (hp i).1
    obtain ⟨π, hπ⟩ := (hb g r j M').1
    obtain ⟨hs, twisted_eval_hom⟩ := hπ (Fin.init p) fun i => one_point_to_k _
    show _ ≤ sd (combine_integrals (reindex_family_via_equiv_structure_transfer_via_reindexing j (Fin.init p)) (p (Fin.last j)))
    generalize reindex_family_via_equiv_structure_transfer_via_reindexing j (Fin.init p) = s at hs twisted_eval_hom i0
    let y : Fin (j + 1) → Fin (good_dim M V) → ℂ := fun i a => F.proportional_entries_from (co M) c₀ (p i) (I a)
    let F₀ := (IntermediateField.adjoin K (Set.range fun x : Fin j × Fin (good_dim M V) => y x.1.castSucc x.2)).toSubfield
    have cyclotomic_field_properties : K ≤ F₀ := fun x h => IntermediateField.algebraMap_mem _ (⟨x, h⟩ : K)
    have cF : Countable F₀ := Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans
      (max_le ((Set.countable_range _).union (Set.countable_range _)).le_aleph0 le_rfl))
    obtain ⟨K₁, e₁⟩ : ∃ K₁, K₁ = (algebraicClosure F₀ ℂ).toSubfield := ⟨_, rfl⟩
    have c₁ : Countable K₁ := e₁ ▸ approximation_growth_bounds.lie_ideal_chart_cover_axioms_bundle.algebraic_closure_countable_algebraic_closure_countability_3 F₀
    have a₁ : IsAlgClosed K₁ := e₁ ▸ approximation_growth_bounds.lie_ideal_chart_cover_axioms_bundle.algebraic_closure_is_alg_closed_algebraic_closure_countability_3 F₀
    have k₁ : K ≤ K₁ := e₁ ▸ fun x h => IntermediateField.algebraMap_mem _ (⟨x, cyclotomic_field_properties h⟩ : F₀)
    have i_two_ge_one : AlgebraicIndependent K₁ (y (Fin.last j)) := by
      rw [e₁]
      refine (IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 ?_).2).algebraicClosure
      convert ind.comp (Sum.elim (fun a => (Fin.last j, a)) (Prod.map Fin.castSucc id))
        (Function.Injective.sumElim (Prod.mk_right_injective _) ((Fin.castSucc_injective j).prodMap fun _ _ h => h)
          fun a x h => (Fin.castSucc_lt_last x.1).ne' (congrArg Prod.fst h)) using 1
      funext x
      cases x <;> rfl
    have m1 : ∀ (i : Fin j) c, co M (p i.castSucc) c / co M (p i.castSucc) c₀ ∈ K₁ := fun i c => by
      rw [e₁]
      refine approximation_growth_bounds.lie_ideal_chart_cover_axioms_bundle.dependent_element_in_algebraic_closure (y i.castSucc)
        (fun x h => isAlgebraic_algebraMap (⟨x, cyclotomic_field_properties h⟩ : F₀)) (fun a => IntermediateField.subset_adjoin _ _ ⟨(i, a), rfl⟩)
        (ind.comp (fun a => (i.castSucc, a)) (Prod.mk_right_injective _)) _ fun h => ?_
      have x0 := complement_level_set_sup graded_alg_hom_iterated (one_point_to_k i.castSucc)
      have := ((k.hRK _ _ K _ _ x0 x0).1 c₀ (hp _).2 _).2 ⟨Fin.cons c I, by
        convert h using 1
        funext a
        refine Fin.cases rfl (fun _ => rfl) a⟩
      rw [← (L.gen r K k_le_pred_submodule _ (one_point_to_k _)).2.1] at this
      exact absurd (this.trans (n1 _ _ (trunc_sub_x base_exp_two_b_pow_b (hp _).1))) (Nat.not_succ_le_self _)
    have double_poly_map : ∀ c c', co M' s c / co M' s c' ∈ K₁ := fun c c' => by
      rw [twisted_eval_hom, twisted_eval_hom, ← Finset.prod_div_distrib]
      refine prod_mem fun i _ => alg_elem_in_alg_closed_subfield (is_algebraic_mono (sup_le (algebraic_closure_le_intermediate K₁) (Subfield.closure_le.2 ?_))
        (ad_orthogonality.1 g r M M' L L' d _ (one_point_to_k i.castSucc) _ _))
      rintro _ ⟨a, a', rfl⟩
      rw [← div_div_div_cancel_right₀ (hp i.castSucc).2]
      exact div_mem (m1 i a') (m1 i a)
    have t := one_point_to_k (Fin.last j)
    have tV := (hp (Fin.last j)).1
    have r1 : good_dim M V ≤ rank_in_subset K₁ (co M' (p (Fin.last j))) :=
      (((k.hRK _ _ K₁ _ _ (complement_level_set_sup graded_alg_hom_iterated t) (complement_level_set_sup graded_alg_hom_iterated t)).1 c₀ (hp _).2 _).2 ⟨I, i_two_ge_one⟩).trans
        (valuation_inequality_under_relation k.hRK (complement_level_set_sup mb' t) (complement_level_set_sup graded_alg_hom_iterated t) (ratio_equivalence_implies_algebraic_dependence fun c₀ c => ⟨_, _, by rw [hι, hι]⟩))
    generalize p (Fin.last j) = T at t tV r1
    let Z := fun 𝔥 : Lie (g * j + g + (r * j + r)) => jet_universe_contains_special_set (star_preserves_lie_bracket g r M) {T' | good_sequence_properties 𝔥 (combine_integrals s T')}
    have : ∀ 𝔥, ∃ u : Finset ℂ, F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.theta_specialization (co M)) (Z 𝔥) →
        F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 (co M) (Subfield.closure (u : Set ℂ))) (Z 𝔥) := fun 𝔥 => by
      by_cases h : F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.theta_specialization (co M)) (Z 𝔥)
      · exact ((G.f.valuation_bounds_3 _ _ _ _).1 _ h).1.imp fun _ x _ => x
      · exact ⟨∅, fun x => absurd x h⟩
    choose u hu using this
    have := lie_countable (g * j + g + (r * j + r))
    obtain ⟨K', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := is_alg_closed_of K₁ (⋃ 𝔥, (u 𝔥 : Set ℂ)) c₁ (Set.countable_iUnion fun _ => Finset.countable_toSet _)
    obtain ⟨one_le_y_x, y2, -⟩ := L'.gen r K₁ a₁ T t
    obtain ⟨T', t1, t2⟩ := (G.f.lie_adjoint_bilinear_forms _ _ _ _ _ h_exists_13).1 _ K' one_le_y_x unit_shift_lemma
    have sum_bounded_by_next_growth : T' ∈ V := trunc_sub_x (uniform_eqicontinuity_widen_family k₁ base_exp_two_b_pow_b) tV ⟨t1.1, fun f h => t1.2 f (over_subset_of_index_injection ι hι K₁ h)⟩
    obtain ⟨integer_matrix_one, total_scale, -⟩ := L.gen r K' pair_four_eq_neg_2 T' t1.1
    have r2 : good_dim M V ≤ good_dim M (cluster_set_def M K' T') := by
      rw [total_scale]
      refine r1.trans (y2.ge.trans (((G.f.height_bound_implies_2 _ _ _ (G.f.dimension_equals_height _ _ _ _ _ h_exists_13).1).2.2.2.1 _ _ t2).trans
        ((L'.gen r K' pair_four_eq_neg_2 T' t1.1).2.1.le.trans (valuation_inequality_under_relation k.hRK (complement_level_set_sup graded_alg_hom_iterated t1.1) (complement_level_set_sup mb' t1.1) fun c c' =>
          is_algebraic_mono (sup_le_sup_right (algebraic_closure_le_intermediate K') _) (ad_orthogonality.1 g r M M' L L' d _ t1.1 c c')))))
    have eval_at_point_derivation_wronskian_galois_invariance : cluster_set_def M K' T' = V := by_contra fun h => absurd ((shift_two _ integer_matrix_one).2 V hV
      ((trunc_sub_x (uniform_eqicontinuity_widen_family (k₁.trans matrix_right_inverse) base_exp_two_b_pow_b) sum_bounded_by_next_growth).ssubset_of_ne h)) (not_lt.2 r2)
    obtain ⟨𝔨, f1, f2, l_fixes_vector_c⟩ := fb _ _ g r s hs T' t1.1
    have bracket_mul_vec_commute_phi := hn 𝔨 T' f1 (eval_at_point_derivation_wronskian_galois_invariance.superset.trans (trunc_sub_x (K := K') (by
      rw [f2]
      exact uniform_eqicontinuity_widen_family (Subfield.closure_le.2 ((Set.subset_iUnion (fun 𝔥 => (u 𝔥 : Set ℂ)) _).trans matrix_left_inverse))
        (hu _ (by have := omega_matrix_def r 𝔨 T' f1; rwa [f2] at this))) (element_in_closure _ (y_in _ t1.1))))
    have main_result_diagonalization_polynomial_relations : ∀ {x : triplet_structure (g + r)}, x ∈ extended_siegel_domain g r → combine_integrals s x ∈ extended_siegel_domain (g * j + g) (r * j + r) := fun h =>
      ((l.pair_product_compat _ _ g r).1 _ _).1.2 ⟨hs, h⟩
    have L2 : lifting_condition_integrality_embedding_bounded (g * j + g) M' := h_proximity (j + 1) le_rfl
    have ad := ((l.orbit_stabilizer_axioms_2 _ _).2.2 _ (main_result_diagonalization_polynomial_relations t)).1
    obtain ⟨-, w_of_WEx_identity, W_cubed_zero⟩ := L2.main_existence_with_rank _ _ _ ad
    obtain ⟨π₁, π₂, e, -⟩ := (b.hB1 g r).2 (g * j) (r * j) M'
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (complement_level_set_sup (b.ps_val_galois _ _ M' _ _ (h_proximity j (Nat.le_succ j)).good) hs)
    have W_Ex_zero_if_EE_eigen := trunc_sub_x W_cubed_zero (element_in_closure _ (y_in _ (main_result_diagonalization_polynomial_relations t))) (show combine_integrals s T' ∈ _ from ⟨main_result_diagonalization_polynomial_relations t1.1, by
      rintro _ ⟨m, P, h1, h2, rfl⟩ z
      have ev : ∀ x ∈ extended_siegel_domain g r, eval (co M' x) (bind₁ (fun i => C (co M' s (π₁ i) / co M' s c) * X (π₂ i)) P) =
          (co M' s c)⁻¹ ^ m * eval (co M' (combine_integrals s x)) P := fun x h => by
        rw [eval_bind_eval, ← hom_preserves_smul h1]
        refine congrArg (eval · P) (funext fun i => ?_)
        rw [map_mul, eval_C, eval_X, Pi.smul_apply, e s hs x h, smul_eq_mul]
        ring
      have := t1.2 _ ⟨_, _, h1.aeval _ fun i => isHomogeneous_C_mul_X (co M' s (π₁ i) / co M' s c) (π₂ i),
        over_bind1 (fun a => algebraic_closure_le_intermediate K₁ (h2 a)) _ fun i => (over_C (double_poly_map _ _)).mul (over_X _ _), rfl⟩
        ((ev T t).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev T' t1.1).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hc))⟩)
    have h_val_eq_max := (L2.gen _ F.algebraic_closure_Q_in_C inferInstance _ (main_result_diagonalization_polynomial_relations t1.1)).2.2 {combine_integrals s T'} rfl
      (Set.singleton_subset_iff.2 (element_in_own_fiber _ _ (main_result_diagonalization_polynomial_relations t1.1)))
    have extended_weight_root_height_bounds_3 := Nat.sInf_le (s := {m | ∃ S, diophantine_approximation_structure_automorphic_transfer_framework M' S ∧ {combine_integrals s T'} ⊆ S ∧ good_dim M' S = m}) (m := sd (combine_integrals s T))
      ⟨_, ⟨_, _, ad, bot_le_lie_ideal l _, rfl⟩, Set.singleton_subset_iff.2 W_Ex_zero_if_EE_eigen, w_of_WEx_identity⟩
    rw [relation_monotone_zero_level, F.codimension_irreducible_component_dimension_3, sub_left_inj, Nat.cast_inj] at h_val_eq_max
    rw [h_val_eq_max, l_fixes_vector_c] at extended_weight_root_height_bounds_3
    rw [Nat.succ_mul]
    exact (Nat.add_le_add i0 bracket_mul_vec_commute_phi).trans extended_weight_root_height_bounds_3

end theta_series_lie_algebra.lie_ideal_dimension_bounds.main_arithmetic_geometry_results
