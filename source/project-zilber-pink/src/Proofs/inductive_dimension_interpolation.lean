import Proofs.lie_algebra_group_action

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

def submodule_weight_bounds (cls : local_data_structure_local_embedding_approximation_2) (g r M n : ℕ) : Prop := ∀ 𝔲 (D : cell_lifting_data g r M 𝔲) 𝔮 T₀, good_sequence_properties 𝔮 T₀ → pair_well_formed g 𝔲 ≤ 𝔮 →
  cls g r M 𝔲 (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔮 T₀)) → product_height 𝔮 T₀ < n + Module.finrank ℚ 𝔲 →
  ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → triplet_structure (g + r)) q, (∀ m, p m ∈ extended_siegel_domain g r) →
    (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔮 T₀)) → D.structure_good_function F.algebraic_closure_Q_in_C 𝒰 p q →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.specialized_invariant_int (D.unit_avoidance_subset F.algebraic_closure_Q_in_C q) ≤ D.specialized_invariant_int (D.unit_avoidance_subset F.algebraic_closure_Q_in_C (p m))

theorem subalgebra_elements_symmetric (l : symplectic_orbit_axioms_bundle) {𝔲 : Sub r} {𝔥 : Lie (g + r)} (h : pair_well_formed g 𝔲 ≤ 𝔥) (hp : ∀ A ∈ 𝔥, is_block_upper_triangular A) :
    ∀ S ∈ 𝔲, S.IsSymm := fun S hS => by
  obtain ⟨h1, c, hc⟩ := hp _ (h (((l.seminorm_axioms_2 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩))
  obtain ⟨a, v, S', -, hs, e⟩ := ((l.seminorm_axioms_2 g r).2.1 ℚ _ (-c)).1 ⟨h1, by simpa using hc⟩
  rw [(((l.seminorm_axioms_2 g r).1 ℚ 0 (-c) 0 0 a 0 v S S').2.1.1 e).2.2.2]; exact hs

theorem dimension_formula_for_limit (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) {M : ℕ} {𝔲 : Sub r} {D : cell_lifting_data g r M 𝔲} (ha : D.polynomial_data_structure) {T : triplet_structure (g + r)}
    (hT : T ∈ extended_siegel_domain g r) : D.specialized_invariant_int (D.unit_avoidance_subset F.algebraic_closure_Q_in_C T) = (product_height (combined_lie_algebra 𝔲 T) T : ℤ) - Module.finrank ℚ 𝔲 - D.height_of_evaluation T := by
  have e : D.height_of_evaluation T = D.good_dim (D.unit_avoidance_subset F.algebraic_closure_Q_in_C T) := rfl
  rw [cell_lifting_data.dimension_identity G ha.1 F.algebraic_closure_Q_in_C hT, ← cell_lifting_data.degree_plus_finrank_identity_for_torus l ha hT, e]; push_cast; ring

theorem approximate_function (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) {cls : local_data_structure_local_embedding_approximation_2} (st : filter_structure_shift_lift_convexity cls) {M n : ℕ} (alg : ∀ 𝔲 (D : cell_lifting_data g r M 𝔲), D.polynomial_data_structure)
    (ih : submodule_weight_bounds cls g r M n) {𝔲 theta_series_sub : Sub r} {D : cell_lifting_data g r M 𝔲} {D₁ : cell_lifting_data g r M theta_series_sub} {𝔮 h_subgroup_bound 𝔟 h_lie_subalgebra : Lie (g + r)}
    {T₀ q q' : triplet_structure (g + r)} (h₀ : good_sequence_properties 𝔮 T₀) (hn : product_height 𝔮 T₀ < n + 1 + Module.finrank ℚ 𝔲) (le : h_subgroup_bound ≤ 𝔮)
    (s : lie_algebra_extension_property h_subgroup_bound 𝔟 h_lie_subalgebra theta_series_sub) (hu : pair_well_formed g 𝔲 ≤ 𝔟) (hc : cls g r M theta_series_sub (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔮 T₀))) (hq : good_sequence_properties h_subgroup_bound q)
    (hb : Module.finrank ℚ 𝔲 < product_height 𝔟 q) (w : q' ∈ shifted_set 𝔟 q) (val_in_ring_of_int : good_sequence_properties h_lie_subalgebra q') {𝒰 : Ultrafilter ℕ} {a a' : ℕ → triplet_structure (g + r)}
    (lim : D₁.structure_good_function F.algebraic_closure_Q_in_C 𝒰 a' q') (ev : ∀ᶠ m in (𝒰 : Filter ℕ), a' m ∈ shifted_set 𝔟 (a m) ∧ a m ∈ extended_siegel_domain g r ∧ good_sequence_properties h_lie_subalgebra (a' m) ∧
      D₁.height_of_evaluation (a' m) = 0 ∧ product_height 𝔟 q + D₁.height_of_evaluation q' + D.height_of_evaluation (a m) ≤ product_height (𝔟 ⊓ combined_lie_algebra 𝔲 (a m)) (a m) + D.height_of_evaluation q) :
    ∀ᶠ m in (𝒰 : Filter ℕ), D.specialized_invariant_int (D.unit_avoidance_subset F.algebraic_closure_Q_in_C q) ≤ D.specialized_invariant_int (D.unit_avoidance_subset F.algebraic_closure_Q_in_C (a m)) := by
  obtain ⟨a'', h1, h2⟩ := ultrafilter_choice (P := fun x => good_sequence_properties h_lie_subalgebra x) (Q := fun m x => x = a' m)
    (ev.mono fun m h => ⟨_, h.2.2.1, rfl⟩)
  have lim' : D₁.structure_good_function F.algebraic_closure_Q_in_C 𝒰 a'' q' := lim.congr (h2.mono fun m h => by
    rw [← h]; exact ⟨element_in_own_fiber _ _ (h1 m).1, element_in_own_fiber _ _ (h1 m).1⟩)
  obtain ⟨m1, double_poly_map, -⟩ := l.rank_exchange g r _ _ _ 𝔲 theta_series_sub q q' s hu hq w val_in_ring_of_int
  have e1 := h₀.rank_formula_two_times_dim l (hq.up le h₀.2.1)
  have e2 := lie_ideal_monotone le q
  have g_inverse_lipschitz := lie_ideal_monotone (inf_le_left : 𝔟 ⊓ combined_lie_algebra 𝔲 q ≤ 𝔟) q
  have := ih theta_series_sub D₁ h_lie_subalgebra q' val_in_ring_of_int (s.le.2.2.2.trans inf_le_left)
    ((st _ _ _ _ _ hc D₁.symm).1 _ (orbit_map_monotone _ fun T h => h₀.kernel_membership_iff_stability.2
      ((val_in_ring_of_int.kernel_membership_iff_stability.1 h).up (s.le.2.2.1.trans le) h₀.2.1))) (by omega) 𝒰 a'' q' (fun m => (h1 m).1)
    (Eventually.of_forall fun m => element_in_closure _ (val_in_ring_of_int.kernel_membership_iff_stability.2 (h1 m))) lim'
  filter_upwards [this, h2, ev] with m hm e h
  obtain ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, n_is_positive_choice_cardinality_bounds⟩ := h
  have am : good_sequence_properties h_subgroup_bound (a m) := ⟨c0_prime_bound, hq.2.1, by
    simpa using (cons_bit h_subgroup_bound).sub_mem (orthogonal_antitone s.le.2.2.1 n0_times_c0_cubed_bound.2.2) (orthogonal_antitone s.le.1 x1.2)⟩
  obtain ⟨ad_J_is_idempotent_cubed, -⟩ := l.rank_exchange g r _ _ _ 𝔲 theta_series_sub _ _ s hu am x1 n0_times_c0_cubed_bound
  rw [e, dimension_formula_for_limit G l (alg _ _) val_in_ring_of_int.1, dimension_formula_for_limit G l (alg _ _) n0_times_c0_cubed_bound.1] at hm
  rw [dimension_formula_for_limit G l (alg _ _) hq.1, dimension_formula_for_limit G l (alg _ _) c0_prime_bound]
  omega

theorem alg_indep_from_vanishing (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (inverse_p_power_tendsto_zero : chart_compatibility_condition_theta_series_lie_algebra) (wz : separation_implies_finiteness) (galois_span : spectral_data_statement) : interpolation_property := by
  intro cls st ar g
  refine chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (b.base_data_prop g) (chain_threshold_structure.tower_le_prod (b.sym_sub_nonempty g) (chain_threshold_structure.tower_le_prod (b.spectral_dim_formula g) (chain_threshold_structure.tower_le_prod (wz g) (chain_threshold_structure.tower_le_prod (galois_span g)
    (chain_threshold_structure.tower_le_prod (b.subgroup_lift g) (ar g))))))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, mu, al, wz, galois_span, pr, ar⟩ r
  have alg : ∀ 𝔲 (D : cell_lifting_data g r M 𝔲), D.polynomial_data_structure := al r
  have graded_alg_hom_iterated := b.ps_val_galois g r M c 𝒯 hg
  have pl := fun (𝒰 : Ultrafilter ℕ) (p : ℕ → triplet_structure (g + r)) => inverse_p_power_tendsto_zero g r M c 𝒯 hg F.algebraic_closure_Q_in_C 𝒰 p inferInstance le_rfl
  have dim_rank_eq : ∀ 𝔲 (D : cell_lifting_data g r M 𝔲), ∀ T ∈ extended_siegel_domain g r, D.height_of_evaluation T = rank_in_subset F.algebraic_closure_Q_in_C (D.θ T) := fun 𝔲 D T hT =>
    (((b.transc_rank_props g r M c 𝒯 hg 𝔲 D).2.1 F.algebraic_closure_Q_in_C).2.2 T hT).2.2.1 inferInstance
  have main : ∀ n, submodule_weight_bounds cls g r M n := by
    intro n
    induction n with
    | zero =>
      intro 𝔲 D 𝔮 T₀ h₀ hu _ hn
      have := (((l.orbit_stabilizer_axioms_2 g r).2.2 T₀ h₀.1).2.2.2.2.2 𝔲 D.symm).2.2.1
      have := lie_ideal_monotone hu T₀
      omega
    | succ n ih =>
      intro 𝔲 D 𝔮 T₀ h₀ hu hc hn 𝒰
      have hs := (alg 𝔲 D).1
      have sl : ∀ 𝔟 T, good_sequence_properties (𝔮 ⊓ 𝔟.normalizer) T → 𝔟 ≤ 𝔮 → pair_well_formed g 𝔲 ≤ 𝔟 → ∃ h_lie_subalgebra theta_series_sub, lie_algebra_extension_property (𝔮 ⊓ 𝔟.normalizer) 𝔟 h_lie_subalgebra theta_series_sub ∧
          cls g r M theta_series_sub (jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔮 T₀)) ∧ Nonempty (cell_lifting_data g r M theta_series_sub) := fun 𝔟 T hT h1 h2 => by
        have sum_selected_in_T := hT.up inf_le_left h₀.2.1
        obtain ⟨h_lie_subalgebra, theta_series_sub, s, c'⟩ := (st _ _ _ _ _ hc D.symm).2.2.1 𝔮 _ 𝔟 T hT inf_le_left sum_selected_in_T (by rw [h₀.equivalence_of_members sum_selected_in_T])
          (le_inf h1 𝔟.le_normalizer) inf_le_right h2
        exact ⟨h_lie_subalgebra, theta_series_sub, s, c', mu r theta_series_sub (subalgebra_elements_symmetric l ((s.le.2.2.2.trans inf_le_right).trans h1) h₀.2.1)⟩
      have pos : ∀ (p : ℕ → triplet_structure (g + r)) q, (∀ m, p m ∈ extended_siegel_domain g r) →
          (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔮 T₀) ∧ 0 < D.height_of_evaluation (p m)) → D.structure_good_function F.algebraic_closure_Q_in_C 𝒰 p q →
          ∀ᶠ m in (𝒰 : Filter ℕ), D.specialized_invariant_int (D.unit_avoidance_subset F.algebraic_closure_Q_in_C q) ≤ D.specialized_invariant_int (D.unit_avoidance_subset F.algebraic_closure_Q_in_C (p m)) := by
        intro p q hp ev lim
        have hl := (((pl 𝒰 p hp).2 𝔲 D).2 q lim).1
        obtain ⟨z, -, hz⟩ := (Ultrafilter.eventually_exists_mem_iff (P := fun z m => D.height_of_evaluation (p m) = z)
          (Set.finite_Iic (D.height_of_evaluation q))).1 (hl.mono fun m h => ⟨_, D.degree_monotone_in_subset G (trunc_sub_x (fiber_is_in_equivalence_class _ _ _ _) h), rfl⟩)
        obtain ⟨a₀, h1, h2⟩ := ultrafilter_choice (P := fun x => good_sequence_properties 𝔮 x ∧ D.height_of_evaluation x = z)
          (Q := fun m x => D.unit_avoidance_subset F.algebraic_closure_Q_in_C x = D.unit_avoidance_subset F.algebraic_closure_Q_in_C (p m)) ((ev.and hz).mono fun m h => by
            obtain ⟨⟨⟨γ, hγ, T, hT, e⟩, -⟩, int_weight_to_lie⟩ := h
            have : D.unit_avoidance_subset F.algebraic_closure_Q_in_C (p m) = D.unit_avoidance_subset F.algebraic_closure_Q_in_C T := by rw [e]; exact equivalent_theta_same_fiber _ (D.theta_equivariance G l hγ hT.1)
            exact ⟨T, ⟨h₀.kernel_membership_iff_stability.1 hT, by rw [← int_weight_to_lie]; unfold cell_lifting_data.height_of_evaluation; rw [this]⟩, this.symm⟩)
        have z0 : 0 < z := by
          obtain ⟨m, ⟨-, h⟩, e⟩ := (ev.and hz).exists
          omega
        obtain ⟨𝔟, q₁, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩ := wz r 𝔲 D 𝔮 𝒰 a₀ z hu z0 h1
        obtain ⟨h_lie_subalgebra, theta_series_sub, s, c', ⟨D₁⟩⟩ := sl 𝔟 q₁ card_le_two_pow_T k_leq_R_bound bound_iterated
        obtain ⟨a, a', q', w, val_in_ring_of_int, lim', eval2_vanishing_specialized⟩ := poly_struct_invariance h_lie_subalgebra theta_series_sub D₁ s
        have padic_tendsto_zero : D.structure_good_function F.algebraic_closure_Q_in_C 𝒰 a₀ q := lim.congr (h2.mono fun m h =>
          ⟨by rw [← h]; exact element_in_own_fiber _ _ (h1 m).1.1, by rw [h]; exact element_in_own_fiber _ _ (hp m)⟩)
        have := approximate_function G l st alg ih (D := D) h₀ hn inf_le_left s bound_iterated c' card_le_two_pow_T le_two_pow_T w val_in_ring_of_int lim' (a := a) (eval2_vanishing_specialized.mono fun m h =>
          ⟨h.2.1, h.2.2.1.1, h.2.2.2.1, h.2.2.2.2.1, by
            have : D.height_of_evaluation (a m) = z := by rw [← (h1 m).2]; unfold cell_lifting_data.height_of_evaluation; rw [h.1]
            rw [this]; exact h.2.2.2.2.2⟩)
        rw [block_matrix_assembly.sign_type_product_evaluation padic_tendsto_zero]
        filter_upwards [this, eval2_vanishing_specialized, h2] with m x y e
        rwa [y.1, e] at x
      intro p q hp ev lim
      rcases 𝒰.em fun m => 0 < D.height_of_evaluation (p m) with h | h
      · exact pos p q hp (ev.and h) lim
      have hl := (((pl 𝒰 p hp).2 𝔲 D).2 q lim).1
      have cS := cell_lifting_data.spec_gives_finite_vanishing G hs (⟨𝔮, T₀, h₀, hu, rfl⟩ : D.is_toric_image_set _)
      have mean_width : D.unit_avoidance_subset F.algebraic_closure_Q_in_C q ⊆ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔮 T₀) := trunc_sub_x cS (lim.lift_zero_mem cS ev)
      have lie_adjoint_and_bilinear_forms := G.f.lie_adjoint_bilinear_forms _ _ _ D.θ D.𝒯 D.model
      rcases 𝒰.em fun m => D.level_relation (D.unit_avoidance_subset F.algebraic_closure_Q_in_C q) (p m) with hj | hj
      · obtain ⟨a, h1, h2⟩ := ultrafilter_choice (P := fun x => x ∈ D.unit_avoidance_subset F.algebraic_closure_Q_in_C q ∧ 0 < D.height_of_evaluation x)
          (Q := fun m x => p m ∈ D.unit_avoidance_subset F.algebraic_closure_Q_in_C x ∧ D.specialized_invariant_int (D.unit_avoidance_subset F.algebraic_closure_Q_in_C x) ≤ D.specialized_invariant_int (D.unit_avoidance_subset F.algebraic_closure_Q_in_C (p m)))
          ((hj.and h).mono fun m hm => by
            obtain ⟨⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen, h_val_eq_max⟩, h0⟩ := hm
            obtain ⟨x, x1, c0_prime_bound⟩ := lie_adjoint_and_bilinear_forms.1 W F.algebraic_closure_Q_in_C w_of_EE_identity alg_closure_countable
            have e : D.good_dim W ≤ D.good_dim (D.unit_avoidance_subset F.algebraic_closure_Q_in_C x) := D.degree_monotone_in_subset G c0_prime_bound
            have bounded_height_and_index_main_implication : D.good_dim (D.closure_transfer_across_spans x) ≤ D.good_dim (D.closure_transfer_across_spans (p m)) + D.good_dim W := h_val_eq_max x x1
            have e0 : D.good_dim (D.unit_avoidance_subset F.algebraic_closure_Q_in_C (p m)) = 0 := Nat.eq_zero_of_not_pos h0
            refine ⟨x, ⟨W_cubed_zero x1, lt_of_lt_of_le W_Ex_zero_if_EE_eigen e⟩, c0_prime_bound w_of_WEx_identity, ?_⟩
            rw [cell_lifting_data.dimension_identity G hs F.algebraic_closure_Q_in_C (W_cubed_zero x1).1, cell_lifting_data.dimension_identity G hs F.algebraic_closure_Q_in_C (hp m)]
            omega)
        have := pos a q (fun m => (h1 m).1.1) (Eventually.of_forall fun m => ⟨mean_width (h1 m).1, (h1 m).2⟩)
          (lim.up (h2.mono fun m y => ⟨(h1 m).1, y.1⟩))
        filter_upwards [this, h2] with m x y using x.trans y.2
      obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ := exists_finite_subset_vanishing (D.bdd_above_implies G) (fiber_is_in_equivalence_class (extended_siegel_domain g r) D.θ F.algebraic_closure_Q_in_C q) F.algebraic_closure_Q_in_C.zero_mem
      obtain ⟨E, A_succ2_E1, E2, lie_adjugation_intertwining⟩ := finite_subset_in_finite_dim_subfield (t1.insert _) (Set.insert_subset (reciprocal_even_square_is_algebraic hM) t2)
      have base_exp_two_b_pow_b : F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ E) (D.unit_avoidance_subset F.algebraic_closure_Q_in_C q) :=
        uniform_eqicontinuity_widen_family ((Set.subset_insert _ _).trans E2) sum_bounded_by_next_growth
      have h_z_mem_e := E2 (Set.mem_insert _ _)
      obtain ⟨c₁, k₁, hA⟩ := ar r 𝔲 D E _ A_succ2_E1 h_z_mem_e base_exp_two_b_pow_b ((st _ _ _ _ _ hc D.symm).1 _ mean_width)
      have irrationality_coe_rat_to_real : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ c₀ i, D.θ (p m) i / D.θ (p m) c₀ ∈ F.algebraic_closure_Q_in_C := h.mono fun m h0 =>
        (valuation_zero_iff_ratios_in_subfield k.hRK (D.spectrum_ncard (hp m))).1 (by rw [← dim_rank_eq _ _ _ (hp m)]; omega)
      have gaussian_sum_period_domain := G.f.gaussian_sum_period_domain_2 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs
      rcases 𝒰.em fun m => ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.filtered_module_data (extended_siegel_domain g r) D.θ σ (p m) p' →
        ∀ d, F.bounded_field_degree E d (D.θ p') → D.bound_predicate (D.closure_transfer_across_spans p') (c₁ * d ^ k₁) with hx | hx
      · have fin := k.algebraic_finiteness _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs (galois_span r 𝔲 D) E (alg_closure_countable.mono lie_adjugation_intertwining).to_subtype h_z_mem_e _ base_exp_two_b_pow_b c₁ k₁
        obtain ⟨S, -, hS⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun S m => S = D.closure_transfer_across_spans (p m)) fin).1 (by
          filter_upwards [hl, irrationality_coe_rat_to_real, hj, hx] with m x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T
          exact ⟨_, ⟨p m, x1, fun c₀ i => alg_closure_elem_is_algebraic E (c0_prime_bound c₀ i), n0_times_c0_cubed_bound, rfl, delta_le_v0_times_two_pow_T⟩, rfl⟩)
        obtain ⟨m₀, e₀⟩ := hS.exists
        have eta_to_fourth : D.is_toric_image_set S := by rw [e₀]; exact (hs.least _ (hp m₀)).1.1
        have q_sequence : q ∈ S := lim.lift_zero_mem (cell_lifting_data.spec_gives_finite_vanishing G hs eta_to_fourth) (hS.mono fun m e => by rw [e]; exact (hs.least _ (hp m)).1.2)
        have e1 : D.good_dim (D.closure_transfer_across_spans q) ≤ D.good_dim S := D.degree_monotone_in_subset G ((hs.least q lim.1).2 ⟨eta_to_fourth, q_sequence⟩)
        filter_upwards [hS, h] with m e h0
        have e0 : D.good_dim (D.unit_avoidance_subset F.algebraic_closure_Q_in_C (p m)) = 0 := Nat.eq_zero_of_not_pos h0
        rw [cell_lifting_data.dimension_identity G hs F.algebraic_closure_Q_in_C lim.1, cell_lifting_data.dimension_identity G hs F.algebraic_closure_Q_in_C (hp m), ← e]
        omega
      obtain ⟨𝒩, h_n, h_up_result⟩ := finite_decomposition_existence G l hg graded_alg_hom_iterated h₀ c₁
      have eval_snd_map : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ exponential_size_witness ∈ 𝒩, ∃ x, (good_sequence_properties 𝔮 x ∧ compatible_tau_lie exponential_size_witness x ∧ pair_well_formed g 𝔲 ≤ exponential_size_witness ∧
          shifted_set exponential_size_witness x ⊆ shifted_set (combined_lie_algebra 𝔲 x) x ∧ Module.finrank ℚ 𝔲 < product_height exponential_size_witness x ∧ D.height_of_evaluation x = 0 ∧ x ∈ D.unit_avoidance_subset F.algebraic_closure_Q_in_C q) ∧
          D.unit_avoidance_subset E x = D.unit_avoidance_subset E (p m) ∧ D.good_dim (D.closure_transfer_across_spans x) = D.good_dim (D.closure_transfer_across_spans (p m)) := by
        filter_upwards [hl, irrationality_coe_rat_to_real, hj, hx] with m x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T
        simp only [not_forall] at delta_le_v0_times_two_pow_T
        obtain ⟨σ, hσ, p', c1, d, hd, implies_E⟩ := delta_le_v0_times_two_pow_T
        obtain ⟨d1, d2⟩ := (gaussian_sum_period_domain.2.2 σ (hσ _ h_z_mem_e)).2 _ _ c1
        obtain ⟨d3, D4_vec_mul_injective⟩ := d2 E hσ
        obtain ⟨complex_sum_bounded_by, derivation_six_is_zero⟩ := D4_vec_mul_injective _ base_exp_two_b_pow_b
        obtain ⟨σ', p'', 𝔫, hσ', c2, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := (hA d p' (complex_sum_bounded_by.1 x1) hd fun j => n0_times_c0_cubed_bound (derivation_six_is_zero j)).resolve_left implies_E
        obtain ⟨e1, e2⟩ := (gaussian_sum_period_domain.2.2 σ' (hσ' _ h_z_mem_e)).2 _ _ c2
        obtain ⟨g_inverse_lipschitz, eventually_property_c_at_top⟩ := e2 E hσ'
        have v'' := (eventually_property_c_at_top _ base_exp_two_b_pow_b).1.1 (complex_sum_bounded_by.1 x1)
        obtain ⟨exponential_size_witness, m', γ, hγ, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := h_up_result p'' (mean_width v'') 𝔫 n1 triple_product_cubic_bound
        have h_witness_54 := bounded_element_satisfies_condition l hγ
        have par := D.theta_equivariance G l hγ n1.1
        obtain ⟨h_equiv_conjugate, equivariant_conjugate_2⟩ := exists_equivariant_conjugate G γ 𝔫
        obtain ⟨t1, -, t2, sum_bounded_by_next_growth⟩ := (approx_trace_zero G l h_witness_54 equivariant_conjugate_2).2.2 _ n1.1
        obtain ⟨-, -, opaque_implication_3, implies_four_properties⟩ := (approx_trace_zero G l h_witness_54 (subalgebra_action_compatibility G l h_witness_54 𝔲 n1.1)).2.2 _ n1.1
        have lq : D.unit_avoidance_subset F.algebraic_closure_Q_in_C (multiplicative_action_instance γ.1 p'') = D.unit_avoidance_subset F.algebraic_closure_Q_in_C p'' := equivalent_theta_same_fiber _ par
        refine ⟨exponential_size_witness, m', _, ⟨g1, g2, analytic_zeta_polynomial_dependence_result 𝔲 shift_two, by rw [eta2_over_eta3_cubed, ← opaque_implication_3]; exact Set.image_mono degree_triple, ?_, ?_, ?_⟩, ?_, ?_⟩
        · have := (weight_meet_inequality l (t1 n1) g2 (by rw [eta2_over_eta3_cubed, t2])).trans (lie_ideal_monotone inf_le_right _)
          omega
        · have : D.height_of_evaluation p'' = 0 := by
            rw [dim_rank_eq _ _ _ n1.1]; exact (valuation_zero_iff_ratios_in_subfield k.hRK (D.spectrum_ncard n1.1)).2 (ratio_in_field_under_equivalence c2 (ratio_in_field_under_equivalence c1 c0_prime_bound))
          rw [← this]; unfold cell_lifting_data.height_of_evaluation; rw [lq]
        · have y : multiplicative_action_instance γ.1 p'' ∈ D.unit_avoidance_subset F.algebraic_closure_Q_in_C p'' := by rw [← lq]; exact element_in_own_fiber _ _ g1.1
          exact trunc_sub_x (fiber_is_in_equivalence_class _ _ _ _) v'' y
        · exact (equivalent_theta_same_fiber _ par).trans (g_inverse_lipschitz.trans d3)
        · have a1 := cell_lifting_data.degree_plus_finrank_identity_for_torus l (alg 𝔲 D) g1.1
          have a2 := cell_lifting_data.degree_plus_finrank_identity_for_torus l (alg 𝔲 D) n1.1
          have a3 : D.good_dim (D.closure_transfer_across_spans p'') = D.good_dim (D.closure_transfer_across_spans (p m)) := e1.trans d1
          omega
      obtain ⟨exponential_size_witness, -, primes_exceed_three⟩ := (Ultrafilter.eventually_exists_mem_iff h_n).1 eval_snd_map
      obtain ⟨a, h1, h2⟩ := ultrafilter_choice primes_exceed_three
      have nb : ∀ m, compatible_tau_lie (exponential_size_witness ⊓ 𝔮) (a m) := fun m => ((l.orbit_topology g r exponential_size_witness _ (h1 m).2.1).2.2.2.1 𝔮 ((h1 m).1.top_divides_y0 l)).1
      have a1 : ∀ m, good_sequence_properties (𝔮 ⊓ (exponential_size_witness ⊓ 𝔮).normalizer) (a m) := fun m => (h1 m).1.weight_meets_normalizer l (nb m)
      have ub : pair_well_formed g 𝔲 ≤ exponential_size_witness ⊓ 𝔮 := le_inf (h1 0).2.2.1 hu
      obtain ⟨h_lie_subalgebra, theta_series_sub, s, c', ⟨D₁⟩⟩ := sl _ (a 0) (a1 0) inf_le_right ub
      choose a' w' ex_witness_2 _ using fun m => s.ex (a m) (a1 m)
      obtain ⟨q₁, hq₁, q₁', h_in_weight_le, c₀, c_prime, n0, h_nonzero_cond, h_last_bound_8⟩ := (pl 𝒰 a fun m => (a1 m).1).1 a' fun m => (ex_witness_2 m).1
      obtain ⟨-, 𝒬, bad_prime_condition, matrix_auxiliary_linear_relation_existence⟩ := pr r _ _ h_lie_subalgebra theta_series_sub _ _ s (a1 0) (w' 0) (ex_witness_2 0)
      obtain ⟨γ, hγ, γ', hγ', r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := (matrix_auxiliary_linear_relation_existence q₁ hq₁ q₁' h_in_weight_le).1 fun P hP => by
        obtain ⟨o, e, he⟩ := bad_prime_condition P hP
        have := (limit_product_of_sums h_last_bound_8 P o).2 (Eventually.of_forall fun m => by
          have z := (matrix_auxiliary_linear_relation_existence _ (a1 m).1 _ (ex_witness_2 m).1).2 ⟨1, one_mem _, 1, one_mem _, by rw [gl_rep_one]; exact a1 m,
            by rw [gl_rep_one]; exact ex_witness_2 m, by rw [gl_rep_one, gl_rep_one]; exact w' m⟩ P hP
          exact (eval_homogeneous_scaling_theta_series_lie_algebra_2 he _ _ _ _).trans (by rw [z, mul_zero]))
        exact (mul_eq_zero.1 ((eval_homogeneous_scaling_theta_series_lie_algebra_2 he _ _ _ _).symm.trans this)).resolve_left
          (pow_ne_zero _ (inv_ne_zero (mul_ne_zero n0 h_nonzero_cond)))
      have L1 : D.structure_good_function F.algebraic_closure_Q_in_C 𝒰 a (multiplicative_action_instance γ.1 q₁) :=
        (((pl 𝒰 a fun m => (a1 m).1).2 𝔲 D).1 q₁ hq₁ c₀ n0 (h_last_bound_8.comp Sum.inl)).theta_proportionality r1.1 (D.theta_equivariance G l hγ hq₁)
      have L2 : D₁.structure_good_function F.algebraic_closure_Q_in_C 𝒰 a' (multiplicative_action_instance γ'.1 q₁') :=
        (((pl 𝒰 a' fun m => (ex_witness_2 m).1).2 theta_series_sub D₁).1 q₁' h_in_weight_le c_prime h_nonzero_cond (h_last_bound_8.comp Sum.inr)).theta_proportionality r2.1 (D₁.theta_equivariance G l hγ' h_in_weight_le)
      have transcendence_degree_bound_algebraic_independence_heights_2 : ∀ x x', good_sequence_properties (𝔮 ⊓ (exponential_size_witness ⊓ 𝔮).normalizer) x → x' ∈ shifted_set (exponential_size_witness ⊓ 𝔮) x → good_sequence_properties h_lie_subalgebra x' → D₁.height_of_evaluation x' ≤ D.height_of_evaluation x :=
        fun x x' one_le_y_x y2 h_zero_set_cover => by
          rw [dim_rank_eq _ _ _ one_le_y_x.1, dim_rank_eq _ _ _ h_zero_set_cover.1]
          exact valuation_inequality_under_relation k.hRK (D.spectrum_ncard one_le_y_x.1) (D₁.spectrum_ncard h_zero_set_cover.1) ((pr r _ _ h_lie_subalgebra theta_series_sub _ _ s one_le_y_x y2 h_zero_set_cover).1 𝔲 D D₁ ub)
      have relation_determined_by_element : ∀ m, product_height (exponential_size_witness ⊓ 𝔮) (multiplicative_action_instance γ.1 q₁) = product_height (exponential_size_witness ⊓ 𝔮) (a m) := fun m => by
        have one_le_y_x := (l.rank_exchange g r _ _ _ 𝔲 theta_series_sub _ _ s ub r1 minimum_exponential_sum_implies_zero_derivative r2).2.1
        have y2 := (l.rank_exchange g r _ _ _ 𝔲 theta_series_sub _ _ s ub (a1 m) (w' m) (ex_witness_2 m)).2.1
        have h_zero_set_cover := r1.rank_formula_two_times_dim l (a1 m)
        have def_delta_weighted_term := r2.rank_formula_two_times_dim l (ex_witness_2 m)
        omega
      have h_half_dim_le : ∀ m, product_height exponential_size_witness (a m) ≤ product_height (exponential_size_witness ⊓ 𝔮 ⊓ combined_lie_algebra 𝔲 (a m)) (a m) := fun m =>
        (weight_meet_inequality l (h1 m).2.1 ((((l.orbit_stabilizer_axioms_2 g r).2.2 _ (h1 m).1.1).2.2.2.2.2 𝔲 D.symm).1.top_divides_y0 l) (h1 m).2.2.2.1).trans
          (lie_ideal_monotone (le_inf (le_inf inf_le_left (inf_le_right.trans (sup_le ((h1 m).1.point_stabilizer_le_submodule l) hu))) inf_le_right) _)
      have key := approximate_function G l st alg ih (D := D) h₀ hn inf_le_left s ub c' r1 (by
          have one_le_y_x := h_half_dim_le 0
          have y2 := lie_ideal_monotone (inf_le_left : exponential_size_witness ⊓ 𝔮 ⊓ combined_lie_algebra 𝔲 (a 0) ≤ _) (a 0)
          have h_zero_set_cover := (h1 0).2.2.2.2.1
          have def_delta_weighted_term := relation_determined_by_element 0
          omega) minimum_exponential_sum_implies_zero_derivative r2 L2 (a := a) (Eventually.of_forall fun m => ⟨w' m, (a1 m).1, ex_witness_2 m, by
          have one_le_y_x := transcendence_degree_bound_algebraic_independence_heights_2 _ _ (a1 m) (w' m) (ex_witness_2 m)
          have y2 := (h1 m).2.2.2.2.2.1
          omega, by
          have one_le_y_x := transcendence_degree_bound_algebraic_independence_heights_2 _ _ r1 minimum_exponential_sum_implies_zero_derivative r2
          have y2 := relation_determined_by_element m
          have h_zero_set_cover := h_half_dim_le m
          have def_delta_weighted_term := lie_ideal_monotone (inf_le_left : exponential_size_witness ⊓ 𝔮 ≤ exponential_size_witness) (a m)
          have h_self_of_nhds_2 := (h1 m).2.2.2.2.2.1
          omega⟩)
      have sub : D.unit_avoidance_subset F.algebraic_closure_Q_in_C (multiplicative_action_instance γ.1 q₁) ⊆ D.unit_avoidance_subset F.algebraic_closure_Q_in_C q := trunc_sub_x (fiber_is_in_equivalence_class _ _ _ _)
        (L1.lift_zero_mem (fiber_is_in_equivalence_class _ _ _ _) (Eventually.of_forall fun m => (h1 m).2.2.2.2.2.2))
      have ultrafilter_limsup : D.structure_good_function E 𝒰 a q := (lim.teichmuller_downward lie_adjugation_intertwining).congr (h2.mono fun m y =>
        ⟨by rw [← y.1]; exact element_in_own_fiber _ _ (a1 m).1, by rw [y.1]; exact element_in_own_fiber _ _ (hp m)⟩)
      have e_poly : q ∈ D.unit_avoidance_subset E (multiplicative_action_instance γ.1 q₁) := by rw [ultrafilter_limsup.sign_type_product_evaluation (L1.teichmuller_downward lie_adjugation_intertwining)]; exact element_in_own_fiber _ _ lim.1
      have etale_lifting_2 := valuation_bound_on_relation k.hRK (D.spectrum_ncard lim.1) e_poly
      have exp_quadratic_approx : ∀ T ∈ extended_siegel_domain g r, D.height_of_evaluation T = rank_in_subset E (D.θ T) := fun T hT => by
        rw [dim_rank_eq _ _ _ hT]
        exact ((k.hRK _ _ E _ _ (D.spectrum_ncard hT) (D.spectrum_ncard hT)).2.2.2 F.algebraic_closure_Q_in_C lie_adjugation_intertwining).2 fun t ht => alg_closure_elem_is_algebraic E ht
      have eq : D.unit_avoidance_subset F.algebraic_closure_Q_in_C (multiplicative_action_instance γ.1 q₁) = D.unit_avoidance_subset F.algebraic_closure_Q_in_C q := by
        by_contra kernel_nonzero
        have dq := (b.transc_rank_props g r M c 𝒯 hg 𝔲 D).1
        have : D.height_of_evaluation (multiplicative_action_instance γ.1 q₁) < D.height_of_evaluation q := ((G.f.height_bound_implies_2 _ _ _ (D.bdd_above_implies G)).2.2.2.2 _
          (lie_adjoint_and_bilinear_forms.2 dq F.algebraic_closure_Q_in_C inferInstance _ r1.1).1).2 _ (lie_adjoint_and_bilinear_forms.2 dq F.algebraic_closure_Q_in_C inferInstance _ lim.1).1 (sub.ssubset_of_ne kernel_nonzero)
        rw [exp_quadratic_approx _ r1.1, exp_quadratic_approx _ lim.1] at this
        omega
      rw [← eq]
      filter_upwards [key, h2, h] with m x y h0
      have e0 : D.good_dim (D.unit_avoidance_subset F.algebraic_closure_Q_in_C (p m)) = 0 := Nat.eq_zero_of_not_pos h0
      have e1 : D.good_dim (D.unit_avoidance_subset F.algebraic_closure_Q_in_C (a m)) = 0 := (h1 m).2.2.2.2.2.1
      have e2 := y.2
      rw [cell_lifting_data.dimension_identity G hs F.algebraic_closure_Q_in_C (a1 m).1] at x
      rw [cell_lifting_data.dimension_identity G hs F.algebraic_closure_Q_in_C (hp m)]
      omega
  intro 𝔲 D 𝒰 p q hp lim hc
  obtain ⟨𝔮, T, h1, h2, h3, h4⟩ := (st _ _ _ _ _ hc D.symm).2.1
  exact main (product_height 𝔮 T + 1) 𝔲 D 𝔮 T h1 h2 h4 (by omega) 𝒰 p q hp
    ((((pl 𝒰 p hp).2 𝔲 D).2 q lim).1.mono fun m h => h3 ⟨h, hp m⟩) lim
end theta_series_lie_algebra
