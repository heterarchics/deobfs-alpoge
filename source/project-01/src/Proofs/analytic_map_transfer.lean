import Proofs.analytic_equiv_bounds
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
variable {g g' : ℕ}

theorem map_preserves_property_number_theoretic_transfer {a : analytic_chart_data_structure g} (ha : a.domain_membership) {f : upper_triangle_function g → upper_triangle_function g'} (hf : AnalyticOnNhd ℂ f (transcendence_flatness_framework g))
    (hm : Set.MapsTo f (transcendence_flatness_framework g) (transcendence_flatness_framework g')) : (a.map f).domain_membership :=
  ⟨ha.1, hf.comp ha.2.1 ha.2.2, hm.comp ha.2.2⟩

theorem map_preserves_relation_number_theoretic_transfer {k : ℕ} {a b : analytic_chart_data_structure g} (h : relation_path_of_length auxiliary_data_transcendence_bounded_freeness k a b) {f : upper_triangle_function g → upper_triangle_function g'} (hf : AnalyticOnNhd ℂ f (transcendence_flatness_framework g))
    (hm : Set.MapsTo f (transcendence_flatness_framework g) (transcendence_flatness_framework g')) : relation_path_of_length auxiliary_data_transcendence_bounded_freeness k (a.map f) (b.map f) := by
  obtain ⟨x, rfl, rfl, hx⟩ := h
  refine ⟨fun i => (x i).map f, rfl, rfl, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx i hi
  exact ⟨map_preserves_property_number_theoretic_transfer h1 hf hm, map_preserves_property_number_theoretic_transfer h2 hf hm, h3, h4, fun t ht => congrArg f (h5 ht)⟩

theorem eqOn_implies_relation {a b : analytic_chart_data_structure g} (ha : a.domain_membership) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
    auxiliary_data_transcendence_bounded_freeness a b := by
  have := ha.1
  refine ⟨ha, ⟨hR ▸ ha.1, ?_, ?_⟩, ?_, ?_, h.mono Set.inter_subset_left⟩
  · rw [hc, hR]
    exact ha.2.1.congr isOpen_ball h
  · rw [hc, hR]
    exact ha.2.2.congr h
  · rw [hc, hR, sub_self, norm_zero, min_self]
    positivity
  · rw [hc, hR, sub_self, sub_self, abs_zero, norm_zero]

theorem negation_equiv : main_implication_4_number_theoretic_transfer := by
  intro j_cusp_form_discriminant_decay h_main_implication construct_submodule_family main_implication_one_holds_number_theoretic_transfer aeval_valuation_one_preserved g k a ha
  obtain ⟨C, -, hE⟩ := aeval_valuation_one_preserved g
  have hs : ∀ b : analytic_chart_data_structure g, b.domain_membership → sym (b.β b.c) ∈ symm_implies g := fun b hb => hb.2.2 (mem_ball_self hb.1)
  have two : ∀ b b' : analytic_chart_data_structure g, auxiliary_data_transcendence_bounded_freeness b b' → Eqv 2 (sym (b.β b.c)) (sym (b'.β b'.c)) := by
    rintro b b' ⟨h1, h2, h3, -, h5⟩
    have hR := h1.1
    have reduction_coordinate_height_dichotomy : ‖b'.c - b.c‖ ≤ b.R / 10 := by
      rw [norm_sub_rev]
      exact h3.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h7 : b'.c ∈ ball b.c b.R := by
      rw [mem_ball, dist_eq_norm]
      linarith
    have z_sub_x_ne_zero := main_implication_one_holds_number_theoretic_transfer g b h1 _ h7
    rw [h5 ⟨h7, mem_ball_self h2.1⟩] at z_sub_x_ne_zero
    have h_sub_ne_zero := norm_nonneg (b'.c - b.c)
    refine (((hE _ (hs b h1)).2.2.2 _ (hs b' h2)).2 _ ?_ z_sub_x_ne_zero).2.1 2 ?_
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith
  refine ⟨fun b hb => ?_, fun b => eqOn_implies_relation ha, fun G _ ρ A m γ hA ⟨L, hL, h_witness_71, hγ⟩ => ?_⟩
  · have key : b.domain_membership ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) := by
      obtain ⟨x, rfl, rfl, hx⟩ := hb
      induction k with
      | zero => exact ⟨ha, by simpa using (hE _ (hs _ ha)).2.2.1⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih fun i hi => hx i (by omega)
        have h3 := hx k (by omega)
        refine ⟨h3.2.1, ?_⟩
        rw [pow_succ]
        exact (((hE _ (hs _ ha)).2.2.2 _ (hs _ h1)).2 _ (one_le_pow₀ one_le_two) h2).2.2.1 2 _ zero_le_two
          (two _ _ h3)
    exact ⟨key.1, key.2, fun g' f hf hm => ⟨map_preserves_property_number_theoretic_transfer ha hf hm, map_preserves_relation_number_theoretic_transfer hb hf hm⟩⟩
  have han : ∀ δ : multiplicative_submultiplicative g, AnalyticOnNhd ℂ (extend_action δ) (transcendence_flatness_framework g) := fun δ => ((h_main_implication g).2.2 δ).1
  have hmp : ∀ δ : multiplicative_submultiplicative g, Set.MapsTo (extend_action δ) (transcendence_flatness_framework g) (transcendence_flatness_framework g) := fun δ v ratio_le_sum_cross => ((j_cusp_form_discriminant_decay g).2.2.2 δ v ratio_le_sum_cross).2.1
  have one : ∀ b b' : analytic_chart_data_structure g, auxiliary_data_transcendence_bounded_freeness b b' → relation_path_of_length auxiliary_data_transcendence_bounded_freeness 1 b b' := fun b b' => (construct_submodule_family _ _ auxiliary_data_transcendence_bounded_freeness (auxiliary_data_transcendence_bounded_freeness (g := g)) 0 0 b b' b).2.2.2.1.1
  have cat : ∀ (i j : ℕ) (b b' b'' : analytic_chart_data_structure g), relation_path_of_length auxiliary_data_transcendence_bounded_freeness i b b' → relation_path_of_length auxiliary_data_transcendence_bounded_freeness j b' b'' → relation_path_of_length auxiliary_data_transcendence_bounded_freeness (i + j) b b'' :=
    fun i j b b' b'' => (construct_submodule_family _ _ auxiliary_data_transcendence_bounded_freeness (auxiliary_data_transcendence_bounded_freeness (g := g)) i j b b' b'').2.1
  have key : relation_path_of_length auxiliary_data_transcendence_bounded_freeness (L.length * (k + 1) + 1) a (a.map (extend_action (ρ L.prod))) := by
    clear hL hγ
    induction L with
    | nil =>
      simp only [List.length_nil, zero_mul, zero_add, List.prod_nil, map_one]
      exact one _ _ (eqOn_implies_relation ha rfl rfl fun t ht => ((j_cusp_form_discriminant_decay g).2.2.1 _ (ha.2.2 ht)).symm)
    | cons δ L ih =>
      have h1 := map_preserves_relation_number_theoretic_transfer (ih fun x hx => h_witness_71 x (List.mem_cons_of_mem _ hx)) (han (ρ δ)) (hmp _)
      have h2 : auxiliary_data_transcendence_bounded_freeness ((a.map (extend_action (ρ L.prod))).map (extend_action (ρ δ))) (a.map (extend_action (ρ δ * ρ L.prod))) :=
        eqOn_implies_relation (map_preserves_property_number_theoretic_transfer (map_preserves_property_number_theoretic_transfer ha (han _) (hmp _)) (han _) (hmp _)) rfl rfl fun t ht =>
          (((j_cusp_form_discriminant_decay g).2.2.2 _ _ (ha.2.2 ht)).2.2.2 _).symm
      have h3 := cat _ _ _ _ _ (cat _ _ _ _ _ (hA δ (h_witness_71 δ List.mem_cons_self)) h1) (one _ _ h2)
      rw [List.prod_cons, map_mul, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact (construct_submodule_family _ _ auxiliary_data_transcendence_bounded_freeness (auxiliary_data_transcendence_bounded_freeness (g := g)) _ _ a _ a).1 (by gcongr)
    (eqOn_implies_relation (map_preserves_property_number_theoretic_transfer ha (han _) (hmp _)) rfl rfl fun _ _ => rfl) key

end matrix_quadratic_form_bounds.number_theoretic_transfer
