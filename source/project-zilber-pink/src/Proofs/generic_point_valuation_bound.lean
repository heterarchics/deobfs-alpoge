import Proofs.valuation_preservation_lie

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_ideal_dimension_bounds.cartan_positive_definite_data
open Matrix Complex matrix_quadratic_form_bounds Filter Topology MvPolynomial theta_series_lie_algebra.C
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} {𝔥 : Lie (g + r)} {T : triplet_structure (g + r)}

theorem is_alg_closed_of (K : Subfield ℂ) (t : Set ℂ) (hK : Countable K) (ht : t.Countable) :
    ∃ L : Subfield ℂ, K ≤ L ∧ t ⊆ L ∧ Countable L ∧ IsAlgClosed L := by
  have : Countable (Subfield.closure (K ∪ t : Set ℂ)) := Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.Countable.union hK ht).le_aleph0 le_rfl))
  have s : (K ∪ t : Set ℂ) ⊆ (algebraicClosure (Subfield.closure (K ∪ t : Set ℂ)) ℂ).toSubfield := fun x h =>
    IntermediateField.algebraMap_mem _ (⟨x, Subfield.subset_closure h⟩ : Subfield.closure (K ∪ t : Set ℂ))
  exact ⟨_, fun x h => s (.inl h), fun x h => s (.inr h), ((Algebraic.countable (Subfield.closure (K ∪ t : Set ℂ)) ℂ).mono
    fun _ h => mem_algebraicClosure_iff.1 h).to_subtype, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed⟩

variable (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (bound_iterated : germ_valuation_axioms) (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (a : compatible_tau_lie 𝔥 T)
include l a in
theorem tower_one_lower_bound : ∃ 𝔮, good_sequence_properties 𝔮 T ∧ 𝔥 ≤ 𝔮 ∧ 𝔮 ≤ 𝔥.normalizer :=
  let ⟨_, hp, h⟩ := (l.orbit_stabilizer_axioms_2 g r).2.1
  ⟨_, (h T a.1).1.weight_meets_normalizer l a, le_inf (fun A m => (hp A).2 (a.2.1 A m)) 𝔥.le_normalizer, inf_le_right⟩
include G l a in
theorem closure_subset_original_set : ∀ q ∈ extended_siegel_domain g r, q ∈ closure (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T)) → q ∈ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T) := by
  intro q hq cl
  obtain ⟨𝔮, q_bracket_bound, pm_identity, ev_negation_identity⟩ := tower_one_lower_bound l a
  obtain ⟨m1, double_poly_map, -, galois_division_valuation⟩ := l.pair_product_compat g r g r
  obtain ⟨𝔨, h_lie_char⟩ := galois_division_valuation 𝔮 𝔥 𝔮 q_bracket_bound.2.1 pm_identity ev_negation_identity le_rfl
  have main_result_diagonalization_polynomial_relations : ∀ {s y : triplet_structure (g + r)}, s ∈ extended_siegel_domain g r → y ∈ extended_siegel_domain g r → combine_integrals s y ∈ extended_siegel_domain (g + g) (r + r) := fun u v => (m1 _ _).1.2 ⟨u, v⟩
  have a₂ := (h_lie_char _).2 ⟨T, T, rfl, q_bracket_bound, q_bracket_bound, y_in _ a.1⟩
  let Γ : Subgroup (multiplicative_submultiplicative ((g + g) + (r + r))) :=
    { carrier := {δ | fixes_low_vectors δ ∧ ∃ γ ∈ star_preserves_lie_bracket g r M, ∀ s ∈ extended_siegel_domain g r, ∀ y ∈ extended_siegel_domain g r, multiplicative_action_instance δ.1 (combine_integrals s y) = combine_integrals s (multiplicative_action_instance γ.1 y)}
      mul_mem' := fun ⟨u, γ, v, w⟩ ⟨u', γ', v', w'⟩ => ⟨units_mul l u u', γ * γ', mul_mem v v', fun s hs y hy => by
        rw [action_composition_group_action_height_bounds_2 G l u' u (main_result_diagonalization_polynomial_relations hs hy), w' s hs y hy, w s hs _ (group_action_preserves_subset G l (bounded_element_satisfies_condition l v') hy),
          action_composition_group_action_height_bounds_2 G l (bounded_element_satisfies_condition l v') (bounded_element_satisfies_condition l v) hy]⟩
      one_mem' := ⟨fun _ => one_mulVec _, 1, one_mem _, fun s _ y _ => by rw [gl_rep_one, gl_rep_one]⟩
      inv_mem' := fun ⟨u, γ, v, w⟩ => ⟨units_inv l u, γ⁻¹, inv_mem v, fun s hs y hy => by
        have i := bounded_element_satisfies_condition l (inv_mem v)
        have := action_inv_right G l u (main_result_diagonalization_polynomial_relations hs (group_action_preserves_subset G l i hy))
        rwa [w s hs _ (group_action_preserves_subset G l i hy), ← action_composition_group_action_height_bounds_2 G l i (bounded_element_satisfies_condition l v) hy, mul_inv_cancel, gl_rep_one] at this⟩ }
  obtain ⟨δ, ⟨-, γ, v, w⟩, X, hX, e⟩ := (l.approx_eigen_valuation _ _).2.2 Γ 𝔨 _ (fun _ h => h.1) a₂ _ (main_result_diagonalization_polynomial_relations a.1 hq) (map_mem_closure (f := combine_integrals T)
    ((Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const continuous_id).matrix_reindex _ _) cl (by
      rintro _ ⟨γ, v, y, hy, rfl⟩
      obtain ⟨δ, u, -, w⟩ := double_poly_map 1 γ (fun _ => one_mulVec _) (bounded_element_satisfies_condition l v)
      simp only [gl_rep_one] at w
      exact ⟨δ, ⟨u, γ, v, w⟩, _, a₂.kernel_membership_iff_stability.2 ((h_lie_char _).2 ⟨T, y, rfl, q_bracket_bound, q_bracket_bound.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset pm_identity T hy), hy⟩), (w T a.1 y hy.1).symm⟩))
  obtain ⟨s, y, rfl, a1, a2, a3⟩ := (h_lie_char X).1 (a₂.kernel_membership_iff_stability.1 hX)
  obtain ⟨rfl, -, -, e⟩ := fromBlocks_inj.1 ((reindex _ _).injective (e.trans (w s a1.1 y a2.1)))
  exact ⟨γ, v, y, a3, e⟩

include G l k bound_iterated b a
theorem gen (K : Subfield ℂ) [Countable K] :
    ∃ x ∈ shifted_set 𝔥 T, product_height 𝔥 T ≤ rank_in_subset K (co M x) ∧ shifted_set 𝔥 T ⊆ F.unit_avoidance_subset (extended_siegel_domain g r) (co M) K x := by
  obtain ⟨D, Φ, Ξ, h⟩ := l.chart_existence g r 𝔥 T a
  obtain ⟨op, matrix_map_subtype, z, -, im⟩ := h.op
  have analytic : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    analyticAt_eval_mvPolynomial (coefficient_analytic bound_iterated (fun i j => h.analytic i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  have : Countable (MvPolynomial (coefficient_sum_type g r M) K) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.identity_theorem_countable _ D (Set.range fun Q w => eval (co M (Φ w)) (map K.subtype Q)) op
    (matrix_map_subtype.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact analytic _)
  have m₀ : Φ w₀ ∈ shifted_set 𝔥 T := im.le ⟨_, hw₀, rfl⟩
  have sub : shifted_set 𝔥 T ⊆ F.unit_avoidance_subset (extended_siegel_domain g r) (co M) K (Φ w₀) := fun x hx => ⟨hx.1, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := over_subfield_iff_liftable.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := complement_level_set_sup b m₀.1
  refine ⟨_, m₀, ?_, sub⟩
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (complement_level_set_sup b a.1)
    obtain ⟨Ψ, ρ, product_triple_homomorphism, -, d, inj, mem⟩ := affine_substitution l bound_iterated b a hc rfl
    obtain ⟨j, hj⟩ := G.f.implicit_function_2 _ _ Ψ ρ product_triple_homomorphism d inj
    refine ((k.hRK _ _ K _ _ x0 x0).1 c₀ (algebraic_dependence_transfer_symmetric_algebra_coefficients (sub (y_in _ a.1)) hc).1 _).2
      ⟨j, alg_indep_iff_poly_vanishes.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact algebraic_dependence_transfer_generalized (sub hy.1) hy.2 j o e

theorem local_data_update (K : Subfield ℂ) [Countable K] (r1 : ∀ x ∈ shifted_set 𝔥 T, rank_in_subset K (co M x) ≤ product_height 𝔥 T) (x : coefficient_sum_type g r M → ℂ) (o : bounded_prime_predicate 𝒯 x)
    (hx : ∀ n (P : MvPolynomial (coefficient_sum_type g r M) ℂ), P.IsHomogeneous n → (∀ y ∈ shifted_set 𝔥 T, eval (co M y) P = 0) → eval x P = 0) :
    ∃ y ∈ shifted_set 𝔥 T, valid_params_probabilistic_independence_bounds (co M y) x := by
  classical
  obtain ⟨⟨U, hU, xU⟩, option_elim_fun⟩ := o
  obtain ⟨x₀, m₀, -, sub⟩ := gen G l k bound_iterated b a K
  have x0 := complement_level_set_sup b m₀.1
  obtain ⟨D, Φ, Ξ, h⟩ := l.chart_existence g r 𝔥 T a
  obtain ⟨op, matrix_map_subtype, z, -, im⟩ := h.op
  have analytic : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    analyticAt_eval_mvPolynomial (coefficient_analytic bound_iterated (fun i j => h.analytic i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  choose cc hcc using option_elim_fun
  obtain ⟨c₀, hc⟩ : ∃ c₀, x c₀ ≠ 0 := ⟨_, hcc none⟩
  let A := F.proportional_entries_from (co M) c₀ '' {y ∈ shifted_set 𝔥 T | co M y c₀ ≠ 0}
  have mv : ∀ P, P ∈ vanishingIdeal ℂ A ↔ ∀ y ∈ shifted_set 𝔥 T, co M y c₀ ≠ 0 → eval (F.proportional_entries_from (co M) c₀ y) P = 0 := fun P =>
    ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
  have zeta_eval_triple : ∀ P ∈ vanishingIdeal ℂ A, eval (fun i => x i / x c₀) P = 0 := fun P h =>
    let ⟨n, Q, q_bracket_bound, pm_identity⟩ := homogeneous_decomposition_ratio P c₀
    (pm_identity x).1 (hx n Q q_bracket_bound fun y a => (pm_identity _).2 ((mv P).1 h y a)) hc
  have pr : (vanishingIdeal ℂ A).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using zeta_eval_triple 1 h, fun {P P'} h => by
    obtain ⟨n, Q, -, q⟩ := homogeneous_decomposition_ratio P c₀
    obtain ⟨n', Q', -, q'⟩ := homogeneous_decomposition_ratio P' c₀
    refine ((G.f.homogeneous_ideal_membership_2 _ D _ op matrix_map_subtype (analytic Q).differentiableOn).2 _ (analytic Q').differentiableOn fun w hw => ?_).imp
      (fun e => (mv _).2 fun y a => ?_) fun e => (mv _).2 fun y a => ?_
    · rw [mul_eq_zero, q, q', ← imp_or]
      exact fun n => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((mv _).1 h _ (im.le ⟨w, hw, rfl⟩) n))
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q _).1 (e w hw)
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q' _).1 (e w hw)⟩
  have hh : ∀ y : coefficient_sum_type g r M → ℂ, eval y ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) ≠ 0 ↔
      (∀ i ∈ U, y (none, i) ≠ 0) ∧ ∀ o, y (o, cc o) ≠ 0 := fun y => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  obtain ⟨y, hy, e⟩ := G.f.analytic_dense _ _ ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) (product_height 𝔥 T) A pr rfl
    (prime_ideal_aeval_existence pr fun j => by
      by_contra! n
      have c0 : co M x₀ c₀ ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 ((mv 1).2 fun y a b =>
        ((algebraic_dependence_transfer_symmetric_algebra_coefficients (sub a) b).1 e).elim))
      have := ((k.hRK _ _ K _ _ x0 x0).1 c₀ c0 _).2 ⟨j, alg_indep_iff_poly_vanishes.2 fun P o e => by_contra fun p => n P p
        ((mv _).2 fun y a b => (eval_rename j (F.proportional_entries_from (co M) c₀ y) P).trans (algebraic_dependence_transfer_generalized (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨K, K1, K2, base_case_prop⟩ := local_compact_nhds ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne h0)
      obtain ⟨K', s1, s2, cancellation_mod_three⟩ := b.proper K base_case_prop fun y h =>
        ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 ((hh y).1 (K2 h)).1⟩, fun o => ⟨_, ((hh y).1 (K2 h)).2 o⟩⟩
      have : ∀ y, ∃ p, y ∈ K ∩ A → p ∈ K' ∧ p ∈ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T) ∧ ∀ i, co M p i = y i * co M p c₀ := fun y => by
        by_cases h : y ∈ K ∩ A
        swap
        · exact ⟨T, fun a => (h a).elim⟩
        obtain ⟨h, p, hp, rfl⟩ := h
        obtain ⟨γ, hγ, p', hp', rfl⟩ := cancellation_mod_three p hp.1.1 (co M p c₀)⁻¹ (by
          convert h using 1; funext i; exact (div_eq_inv_mul _ _).symm)
        obtain ⟨s, s0, twisted_eval_hom⟩ := ((b.mem γ).1 hγ).2 p' (s1 hp')
        refine ⟨p', fun _ => ⟨hp', ⟨γ⁻¹, inv_mem hγ, _, hp.1, (action_inv_right G l (bounded_element_satisfies_condition l hγ) (s1 hp')).symm⟩, fun i => ?_⟩⟩
        rw [F.proportional_entries_from, proportional_ratios ⟨s, s0, twisted_eval_hom⟩, div_mul_cancel₀ _ (right_ne_zero_of_mul (congrFun twisted_eval_hom c₀ ▸ hp.2))]
      choose p hp using this
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      have u := Ultrafilter.of_le (𝓝[A] y)
      have ev := Eventually.mono (f := Ultrafilter.of (𝓝[A] y)) (p := (· ∈ K ∩ A))
        (u (inter_mem (nhdsWithin_le_nhds K1) self_mem_nhdsWithin)) hp
      obtain ⟨q, hq, t⟩ := s2.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[A] y)).map p)
        (le_principal_iff.2 (ev.mono fun _ h => h.1))
      have complex_analytic_bound := fun i => (continuous_on_co_map bound_iterated M i q (s1 hq)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨t, ev.mono fun _ h => s1 h.1⟩)
      have e : ∀ i, co M q i = y i * co M q c₀ := fun i => tendsto_nhds_unique (complex_analytic_bound i)
        (((((continuous_apply i).tendsto y).mono_left (u.trans nhdsWithin_le_nhds)).mul (complex_analytic_bound c₀)).congr'
          (ev.mono fun _ h => (h.2.2 i).symm))
      have q0 : co M q c₀ ≠ 0 := fun n => complement_level_set_sup b (s1 hq) (funext fun i => by rw [e, n, mul_zero]; rfl)
      obtain ⟨γ, hγ, q', hq', rfl⟩ := closure_subset_original_set G l a q (s1 hq)
        (mem_closure_of_tendsto t (ev.mono fun _ h => h.2.1))
      obtain ⟨s, s0, twisted_eval_hom⟩ := ((b.mem γ).1 hγ).2 q' hq'.1
      exact ⟨q', ⟨hq', right_ne_zero_of_mul (congrFun twisted_eval_hom c₀ ▸ q0)⟩, funext fun i => by
        rw [F.proportional_entries_from, ← proportional_ratios ⟨s, s0, twisted_eval_hom⟩, e i, mul_div_cancel_right₀ _ q0]⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩ -
      obtain ⟨n1, shift_two, degree_triple⟩ := (l.orbit_topology g r 𝔥 T a).2.1 y hy.1
      have := affine_substitution l bound_iterated b n1 hy.2 degree_triple
      rwa [shift_two] at this)
    _ zeta_eval_triple ((hh _).2 ⟨fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc, fun o => div_ne_zero (hcc o) hc⟩)
  refine ⟨y, hy.1, x c₀ / co M y c₀, div_ne_zero hc hy.2, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show co M y i / co M y c₀ = _ from congrFun e i, div_mul_cancel₀ _ hc]


theorem matrix_full_rank (gc : galois_equivariance_prop) (hg : good_function_structure_probabilistic_independence_bounds g M c 𝒯) {𝔮 h_lie_subalgebra : Lie (g + r)} {𝔲 theta_series_sub : Sub r} {a' : triplet_structure (g + r)} (sl : lie_algebra_extension_property 𝔮 𝔥 h_lie_subalgebra theta_series_sub)
    (u : pair_well_formed g 𝔲 ≤ 𝔥) (q : good_sequence_properties 𝔮 T) (w : a' ∈ shifted_set 𝔥 T) (q' : good_sequence_properties h_lie_subalgebra a') {𝒬 : Finset (MvPolynomial (coefficient_sum_type g r M × coefficient_sum_type g r M) ℂ)}
    (h1 : ∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.algebraic_closure_Q_in_C) ∧ ∃ n, P.IsHomogeneous n)
    (h2 : ∀ p ∈ extended_siegel_domain g r, ∀ p' ∈ extended_siegel_domain g r, (∀ P ∈ 𝒬, eval (fun i => co M p i.1 * co M p' i.2) P = 0) ↔
      ∃ γ ∈ star_preserves_lie_bracket g r M, ∃ γ' ∈ star_preserves_lie_bracket g r M, good_sequence_properties 𝔮 (multiplicative_action_instance γ.1 p) ∧ good_sequence_properties h_lie_subalgebra (multiplicative_action_instance γ'.1 p') ∧ multiplicative_action_instance γ'.1 p' ∈ shifted_set 𝔥 (multiplicative_action_instance γ.1 p)) :
    ∀ x ∈ shifted_set 𝔥 T, rank_in_subset (pair_action_identity F.algebraic_closure_Q_in_C (co M a')) (co M x) ≤ product_height 𝔥 T := by
  intro x hx
  have x0 := complement_level_set_sup b hx.1
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 x0
  have large_bound_formula := countable_field_generated_by_ratios F.algebraic_closure_Q_in_C (co M a')
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (pair_action_identity F.algebraic_closure_Q_in_C (co M a')) _ _ x0 x0).1 c₀ hc _).1 le_rfl
  refine k.transcendence_degree_bound_2 _ _ _ ((fun δ : multiplicative_submultiplicative (g + r) => (fun y i => co M y (j i) / co M y c₀) ''
    {y ∈ shifted_set 𝔥 (multiplicative_action_instance δ.1 a') | co M y c₀ ≠ 0}) '' {δ | good_sequence_properties h_lie_subalgebra (multiplicative_action_instance δ.1 a')}) large_bound_formula ((Set.to_countable _).image _) ?_ fun t ht => ?_
  · rintro _ ⟨δ, (z : good_sequence_properties h_lie_subalgebra (multiplicative_action_instance δ.1 a')), rfl⟩
    have integer_matrix_one := z.up sl.le.2.2.1 q.2.1
    obtain ⟨D, Φ, Ξ, h⟩ := l.chart_existence g r 𝔥 _ ((((l.orbit_stabilizer_axioms_2 g r).2.2 _ z.1).2.2.2.1 𝔥 a.2.1).2 ((integer_matrix_one.point_stabilizer_le_submodule l).trans sl.le.2.1))
    have im := h.op.2.2.2.2
    have e1 := (l.rank_exchange g r 𝔮 𝔥 h_lie_subalgebra 𝔲 theta_series_sub _ _ sl u integer_matrix_one (y_in _ z.1) z).2.1
    have e2 := (l.rank_exchange g r 𝔮 𝔥 h_lie_subalgebra 𝔲 theta_series_sub _ _ sl u q w q').2.1
    have g_inverse_lipschitz := q.rank_formula_two_times_dim l integer_matrix_one
    have eventually_property_c_at_top := q'.rank_formula_two_times_dim l z
    refine ⟨product_height 𝔥 (multiplicative_action_instance δ.1 a'), by omega, {w ∈ D | co M (Φ w) c₀ ≠ 0}, fun w i => co M (Φ w) (j i) / co M (Φ w) c₀, fun w hw =>
      analyticAt_pi_iff.2 fun i => (coefficient_analytic bound_iterated (fun a b => h.analytic a b w hw.1) (im.le ⟨w, hw.1, rfl⟩).1 M _).div
        (coefficient_analytic bound_iterated (fun a b => h.analytic a b w hw.1) (im.le ⟨w, hw.1, rfl⟩).1 M _) hw.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := im.ge hy.1
      exact ⟨w, ⟨hw, hy.2⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, ⟨im.le ⟨w, hw.1, rfl⟩, hw.2⟩, rfl⟩
  · obtain ⟨σ, fx, hσ⟩ := (G.f.galois_irred_dim _ large_bound_formula).1 _ _ t hj ht
    have scale_integer_matrix : ∀ t ∈ F.algebraic_closure_Q_in_C, σ t = t := fun t h => fx t ((le_sup_left : F.algebraic_closure_Q_in_C ≤ _) h)
    obtain ⟨p, -, -, -, hp, par⟩ := gc g r M hg.compatible_structure_canonical_family.1 hg.p_adic_main_theorem σ (scale_integer_matrix _ (reciprocal_even_square_is_algebraic hg.compatible_structure_canonical_family.1)) x hx.1
    obtain ⟨γ, hγ, δ, -, a1, a2, a3⟩ := (h2 p hp a' w.1).1 fun P m => by
      have := congrArg σ ((h2 x hx.1 a' w.1).2 ⟨1, one_mem _, 1, one_mem _, by
        simp only [gl_rep_one]
        exact ⟨q.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset sl.le.1 T hx), q', ((l.orbit_topology g r 𝔥 T a).2.1 x hx).2.1.ge w⟩⟩ P m)
      obtain ⟨n, hP⟩ := (h1 P m).2
      obtain ⟨s, -, e⟩ := par
      obtain ⟨s', -, e'⟩ := frac_ring_poly_relation_is_symmetric (ring_iso_preserves_ratios (complement_level_set_sup b w.1) fx)
      have z : eval (fun i : coefficient_sum_type g r M × coefficient_sum_type g r M => σ (co M x i.1) * σ (co M a' i.2)) P = 0 := by
        simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, scale_integer_matrix _ ((h1 P m).1 _)] at this ⊢
        exact this
      rw [← mul_eq_zero_of_right ((s * s') ^ n) z, ← hom_preserves_smul hP]
      exact congrArg (eval · P) (funext fun i => (congrArg₂ (· * ·) (congrFun e i.1) (congrFun e' i.2)).trans
        (mul_mul_mul_comm _ _ _ _))
    have pr := relation_trans_bounded_dependence_structure par (((b.mem γ).1 hγ).2 p hp)
    refine ⟨_, ⟨δ, a2, rfl⟩, multiplicative_action_instance γ.1 p, ⟨⟨a1.1, by simpa using neg_mem a3.2⟩, ?_⟩, funext fun i => by
      rw [← hσ, map_div₀]; exact proportional_ratios pr _ _⟩
    obtain ⟨s, s0, e⟩ := pr
    rw [e]; exact mul_ne_zero s0 ((map_ne_zero σ).2 hc)

end theta_series_lie_algebra.lie_ideal_dimension_bounds.cartan_positive_definite_data
