import Proofs.diophantine_join_analytic_bounds
import Proofs.inductive_fiber_predicates
import Proofs.stabilizer_submodule

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7
open automorphic_transfer_framework almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.L automorphic_transfer_framework.augmented_filter_structure matrix_quadratic_form_bounds.F automorphic_transfer_framework.diophantine_approximation_structure_automorphic_transfer_framework MvPolynomial Module Matrix
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem lattice_relation_uniqueness (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (from_a : submodule_correspondence_property) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (basis_product : extension_compatibility_property) (sg : finite_set_linear_traversal) (algebraicity_transfer : bounded_entry_prop) {k : ℕ} (monomial_to_poly : diophantine_height_bound.property_existence_and_separation k)
    (rel : diophantine_height_bound.product_zariski_membership k) (w_is_grade_zero : diophantine_height_bound.countable_cover_property k) (al : diophantine_height_bound.property_dimension_bound k) {S : zeta_measure_structure} {g M : ℕ} (lv : good_triples_height.OpSubgroupStructure k g M) (h3 : 3 ∣ M) {b : separating_model_data g M} {E' E₂ : data_bundle_almost_complex_lattice_automorphic} {e'}
    {h : transfer_structure_congruence.is_product_embedding (E := E') e'} {e₂} (h₂ : transfer_structure_congruence.is_product_embedding (E := E₂) e₂) {l : b.B.L b.r} {𝔮 h_lie_subalgebra theta_series_sub} {h_cell_lifting : theta_series_lie_algebra.cell_lifting_data g b.r M theta_series_sub} {t c} (fb : pair_nb_condition S b)
    (h_eq_8 : pair_nb_condition S ⟨b.r, theta_series_sub, h_cell_lifting, b.B.up h⟩) {x₁} (n₁ : compatible_tau_lie l x₁) (q₁ : theta_series_lie_algebra.good_sequence_properties 𝔮 x₁.1) (u : theta_series_lie_algebra.pair_well_formed g b.𝔲 ≤ l.1) (sc : Sc h e₂ l 𝔮 h_lie_subalgebra theta_series_sub t c) :
    (∀ x, compatible_tau_lie l x → theta_series_lie_algebra.good_sequence_properties 𝔮 x.1 → product_height l x = product_height l x₁ ∧ ∃ x', bounded_by_s_class l h_lie_subalgebra t x x') ∧ ∃ R : fb.closure_transfer_across_spans.projection_pair_data h_eq_8.closure_transfer_across_spans, R.lam + finrank ℚ b.𝔲 = product_height l x₁ ∧
      ∀ p p', R.R p p' ↔ p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧ ∃ x ∈ jet_universe_contains_special_set M {p}, ∃ x' ∈ jet_universe_contains_special_set (B := b.B.up h) M {p'},
        theta_series_lie_algebra.good_sequence_properties 𝔮 x.1 ∧ bounded_by_s_class l h_lie_subalgebra t x x' := by
  replace al := al g M lv
  replace w_is_grade_zero := w_is_grade_zero g M lv
  replace monomial_to_poly := monomial_to_poly g M lv
  replace rel := rel g M lv
  have M0 := lv.1
  have s := sc.sl
  have bs := fun D => ((S.C D).base M M0 h3).1
  have L := (l1 g b.r b.B).2
  have u₁ := le_inf_iff.1 s.le.2.2.2
  have ex : ∀ x, compatible_tau_lie l x → theta_series_lie_algebra.good_sequence_properties 𝔮 x.1 → ∃ x', bounded_by_s_class l h_lie_subalgebra t x x' := fun x n q =>
    let ⟨T', a1, a2, _⟩ := s.ex _ q
    let ⟨y', bound_iterated, k_leq_R_bound⟩ := sc.linear_form_in_ideal _ n.2
    ⟨(T', y'), n, a1, a2, bound_iterated, k_leq_R_bound⟩
  have map_ofReal_formula : ∀ x, compatible_tau_lie l x → theta_series_lie_algebra.good_sequence_properties 𝔮 x.1 → product_height l x = product_height l x₁ := fun x n q => by
    obtain ⟨x', w⟩ := ex x n q
    obtain ⟨x'', w'⟩ := ex x₁ n₁ q₁
    have e2 := (a.l.rank_exchange g b.r _ _ _ b.𝔲 _ _ _ s u q w.2.1 w.2.2.1).2.1
    have eventually_property_c_at_top := (a.l.rank_exchange g b.r _ _ _ b.𝔲 _ _ _ s u q₁ w'.2.1 w'.2.2.1).2.1
    have bounded_height_and_index_main_implication := q.rank_formula_two_times_dim a.l q₁
    have nonzero_weight_existence_main_implication_chains_2 := w.2.2.1.rank_formula_two_times_dim a.l w'.2.2.1
    obtain ⟨c1, c2, -⟩ := split_pi_fiber (B := b.B) a from_a n.1
    obtain ⟨d1, d2, -⟩ := split_pi_fiber (B := b.B) a from_a n₁.1
    have abs_le_one_cases := maximizer_dominates c1 d1.1
    have main_result_step_three := maximizer_dominates d1 c1.1
    have linear_bound_coefficient := maximizer_dominates (E_fiber_correspondence a from_a n).1 n₁.2.1
    have main_result_final := maximizer_dominates (E_fiber_correspondence a from_a n₁).1 n.2.1
    rw [automorphic_transfer_framework.L.rank_formula_two_times_dim a n.1.2.1, automorphic_transfer_framework.L.rank_formula_two_times_dim a n.1.2.1]; omega
  let b' : separating_model_data g M := ⟨b.r, theta_series_sub, h_cell_lifting, b.B.up h⟩
  let R := fun (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ jet_universe_contains_special_set M {p}, ∃ x' ∈ jet_universe_contains_special_set (B := b.B.up h) M {p'}, theta_series_lie_algebra.good_sequence_properties 𝔮 x.1 ∧ bounded_by_s_class l h_lie_subalgebra t x x'
  have cl : ring_like_structure_on_relation (b.B.X b.r ×ˢ (b.B.up h).X b.r) (homogeneous_poly_eval_set_irreducible_component_dimension_3 (fun x (i : _ × _) => b.θ S x.1 i.1 * b'.θ S x.2 i.2) algebraic_closure_Q_in_C) {p | R p.1 p.2} := by
    obtain ⟨𝔥, G, -, -, h_intro_96, iterated_power_tower_bounded_height_finiteness⟩ := sc.two
    have := rel h3 b.r _ _ b.𝒟 h_cell_lifting b.B (b.B.up h) E₂ e₂ 𝔥 G _ _ _ _ _ _ algebraic_closure_Q_in_C h₂ (bs _) (bs _) le_rfl (fun y => algebraicity_transfer _ _ M y M0 h3)
      (fun y => algebraicity_transfer _ _ M y M0 h3) fun Y hY => by
        obtain ⟨T, T', e, a1, a2, a3⟩ := (h_intro_96 Y).1 hY
        refine ⟨T, T', e, fun Z z Z' z' => (h_intro_96 _).2 ⟨Z, Z', rfl, a1.kernel_membership_iff_stability.1 (theta_series_lie_algebra.lie_ideal_kernel_subset (u.trans s.le.1) _ z),
          a2.kernel_membership_iff_stability.1 (theta_series_lie_algebra.lie_ideal_kernel_subset u₁.1 _ z'), z'.1, ?_⟩⟩
        simpa using sub_mem (add_mem (theta_series_lie_algebra.orthogonal_antitone u₁.2 z'.2) a3.2) (theta_series_lie_algebra.orthogonal_antitone u z.2)
    simp only [iterated_power_tower_bounded_height_finiteness] at this
    convert this using 1
    exact Set.ext fun p => and_assoc.symm
  have h_in_closure_2 := ((sg _ _ _ _ _ _ _ _ _ _ fb.model h_eq_8.model).2 algebraic_closure_Q_in_C _ fun p q => ⟨q.1, q.2.1⟩).1 cl
  have ad := fun (b : separating_model_data g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_orbit_dim_eq : ∀ (b : separating_model_data g M) (φ : pair_nb_condition S b), ∀ p ∈ b.B.X b.r, ∀ x ∈ jet_universe_contains_special_set M {p}, x ∈ b.B.X b.r ∧ φ.closure_transfer_across_spans.sd p + finrank ℚ b.𝔲 = product_height (combined_lie_algebra b.𝔲 x) x := by
    rintro b φ p hp _ ⟨γ, c, δ, d, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    obtain ⟨t1, -, t2⟩ := transport_preserves_fiber_and_metric trace_nonneg_from_posdef l1 b.𝒟.symm (theta_series_lie_algebra.bounded_element_satisfies_condition a.l c) (set_antitone_in_M x₀.lv _ h3 d) hp
    exact ⟨t1, (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _) _ p (((l1 g b.r b.B).2 _ p).1 (ad b p hp)).1 le_sup_right).2.trans t2.symm⟩
  have inverse_right_mul_eq_one : ∀ p ∈ b.B.X b.r, ∀ p' ∈ (b.B.up h).X b.r, ∀ x ∈ jet_universe_contains_special_set M {p}, ∀ x' ∈ jet_universe_contains_special_set (B := b.B.up h) M {p'}, theta_series_lie_algebra.good_sequence_properties 𝔮 x.1 → bounded_by_s_class l h_lie_subalgebra t x x' →
      h_eq_8.closure_transfer_across_spans.sd p' + product_height (l ⊓ combined_lie_algebra b.𝔲 x) x = fb.closure_transfer_across_spans.sd p + finrank ℚ b.𝔲 := fun p hp p' hp' x c x' d q w => by
    have one_le_y_x := (basis_product g b.r b.B _ _ h l _ _ b.𝔲 _ _ x x' s u q w).1
    have y2 := (h_orbit_dim_eq b fb p hp x c).2
    have h_zero_set_cover : h_eq_8.closure_transfer_across_spans.sd p' + finrank ℚ theta_series_sub = product_height (combined_lie_algebra theta_series_sub x') x' := (h_orbit_dim_eq b' h_eq_8 p' hp' x' d).2
    omega
  have lie_subalgebra_from_embedding : finrank ℚ b.𝔲 ≤ product_height l x₁ := by
    obtain ⟨-, c1, c2, -⟩ := (l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x₁ (((L l x₁).2 n₁).2.1 ((L l x₁).2 n₁).1)
    have := (((L l x₁).2 n₁).2.2.2 _ c1).2.2.1
    rwa [inf_eq_right.2 (show (theta_series_lie_algebra.pair_well_formed g b.𝔲, ⊥) ≤ l from ⟨u, bot_le⟩), c2] at this
  have map_int_poly_to_rat : ∀ x z, theta_series_lie_algebra.good_sequence_properties 𝔮 x.1 → z ∈ shifted_set l x → theta_series_lie_algebra.good_sequence_properties 𝔮 z.1 := fun x z q m => q.kernel_membership_iff_stability.1 (theta_series_lie_algebra.lie_ideal_kernel_subset s.le.1 _ m.1)
  refine ⟨fun x n q => ⟨map_ofReal_formula x n q, ex x n q⟩,
    ⟨R, product_height l x₁ - finrank ℚ b.𝔲, fun p p' r => ⟨r.1, r.2.1, ?_, ?_, ?_⟩, h_in_closure_2⟩, Nat.sub_add_cancel lie_subalgebra_from_embedding, fun _ _ => Iff.rfl⟩
  · intro c₀ c
    obtain ⟨t₁, -, t2, sum_bounded_by_next_growth⟩ := special_set_factorization_property (S := fb.closure_transfer_across_spans) (S' := h_eq_8.closure_transfer_across_spans) (R := R) h_in_closure_2
    have sep := (monomial_to_poly b.r theta_series_sub h_cell_lifting h3 (b.B.up h) _ _ _ (bs _)).2
    choose! φ hφ using ex
    refine (a.G.f.galois_irred_dim _ (countable_range_of_complex_function _)).2.1 _ ((Set.countable_range fun q : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + b.r) × gl_int b.B.D.n =>
      b'.θ S (φ (map_submodule_by_linear q.1 q.2 p)) c / b'.θ S (φ (map_submodule_by_linear q.1 q.2 p)) c₀).mono ?_)
    rintro _ ⟨σ, hσ, rfl⟩
    have hq : ∀ z ∈ algebraic_closure_Q_in_C, σ z = z := fun z q => hσ z (le_sup_left (a := algebraic_closure_Q_in_C) q)
    obtain ⟨p₁, c1, -⟩ := h_eq_8.spec.p_adic_main_theorem σ (hq _ (theta_series_lie_algebra.iff_is_algebraic.2 h_eq_8.alg)) p' r.2.1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (fb.model.ne p r.1)
    have kappa_injective : σ (b.θ S p k) ≠ 0 := (map_ne_zero σ).2 hk
    obtain ⟨-, -, _, ⟨γ, -, δ, -, p₀, e, rfl⟩, x', d, q, w⟩ := sum_bounded_by_next_growth σ (fun z q => hq z (t2 q)) p p' p p₁ r ⟨r.1, r.1, b.θ S p k / σ (b.θ S p k),
      div_ne_zero hk kappa_injective, funext fun i => by
        have : σ (b.θ S p i / b.θ S p k) = b.θ S p i / b.θ S p k := hσ _ (le_sup_right (a := algebraic_closure_Q_in_C) (Subfield.subset_closure ⟨k, i, rfl⟩))
        rw [map_div₀, div_eq_div_iff kappa_injective hk] at this
        show b.θ S p i = b.θ S p k / σ (b.θ S p k) * σ (b.θ S p i)
        rw [div_mul_eq_mul_div, eq_div_iff kappa_injective, ← this, mul_comm]⟩ c1
    rw [show p₀ = p from e] at w q
    have w' := hφ _ w.1 q
    have combined_left_adjustment : x' ∈ (b.B.up h).X b.r := ⟨w.2.1.1, w.2.2.2.1.1⟩
    obtain ⟨p₂, e₂', o, -⟩ := hull_pairwise_connection a (Set.singleton_subset_iff.2 c1.2.1) d
    rw [show p₂ = p₁ from e₂'] at o
    have nu := ((l1 g b.r (b.B.up h)).1 theta_series_sub h_cell_lifting.symm x' combined_left_adjustment).2.1
    have integer_matrix_one := (sep x' combined_left_adjustment p₁ c1.2.1).2 (orbit_map_monotone (Set.singleton_subset_iff.2 (((l1 g b.r _).2 _ _).2 nu).1) o)
    have formal_deriv_coeff := (a.l.rank_exchange g b.r _ _ _ b.𝔲 _ _ _ s u q w.2.1 w.2.2.1).2.2.le ⟨w'.2.1, w.2.2.1.kernel_membership_iff_stability.2 w'.2.2.1⟩
    have e2 := (basis_product g b.r b.B _ _ h l _ _ b.𝔲 _ _ _ x' s u q w).2.2 _ w'
    have e1 := (split_pi_fiber (B := b.B.up h) a from_a nu.1).2.2 _ formal_deriv_coeff
    have total_scale := (sep x' combined_left_adjustment _ ⟨w'.2.1.1, w'.2.2.2.1.1⟩).2 (element_in_closure ⟨formal_deriv_coeff, by
      have index_three : p_is_unit (b.B.up h) (theta_series_lie_algebra.pair_well_formed g theta_series_sub) ≤ ⊥ := fun c hc => b.B.pi_single_one_degree_bound.1 (((LieSubalgebra.mem_bot _).1
        (map_le_self_coproduct_maps_and_lie_subalgebra_structure a (project_lie_subalgebra_monotone ((bounded_and_property a nu.1.2.1).1.trans eq_bottom_of.le) hc))).trans (map_zero _).symm)
      have g_inverse_lipschitz := sub_eq_zero.1 (orbit_closure_of_bot.le (real_span_mono.2 index_three e1.2))
      rw [show (b.B.up h).shifted_value (φ _) = (b.B.up h).shifted_value x' from congrArg₂ (transfer_structure_congruence.probability_x e') g_inverse_lipschitz e2]
      exact ⟨nu.2.1, by simp⟩⟩)
    refine ⟨(γ, δ), (relation_trans_bounded_dependence_structure total_scale integer_matrix_one c c₀).trans ?_⟩
    rw [map_div₀]
    exact relation_trans_bounded_dependence_structure c1.2.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩ c c₀
  · obtain ⟨hp, hp', x, c, x', d, q, w⟩ := r
    have one_le_y_x := inverse_right_mul_eq_one p hp p' hp' x c x' d q w
    have y2 := (((L l x).2 w.1).2.2.2 _ ((L _ x).1 (ad b x (h_orbit_dim_eq b fb p hp x c).1)).1).2.2.1
    have h_zero_set_cover := map_ofReal_formula x w.1 q
    exact (by omega : ∀ s s' k u m m', s' + k = s + u → k ≤ m → m = m' → u ≤ m' → s ≤ s' + (m' - u)) _ _ _ _ _ _ one_le_y_x y2 h_zero_set_cover lie_subalgebra_from_embedding
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 (h_eq_8.model.ne p' r.2.1)
    have := countable_range_of_complex_function (b'.θ S p')
    obtain ⟨K, K1, K2, base_case_prop⟩ : ∃ K : Subfield ℂ, IsAlgClosed K ∧ theta_series_lie_algebra.pair_action_identity algebraic_closure_Q_in_C (b'.θ S p') ≤ K ∧ ∀ t ∈ K, IsAlgebraic (theta_series_lie_algebra.pair_action_identity algebraic_closure_Q_in_C (b'.θ S p')) t :=
      ⟨(algebraicClosure (theta_series_lie_algebra.pair_action_identity algebraic_closure_Q_in_C (b'.θ S p')) ℂ).toSubfield, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
        fun z q => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨z, q⟩ : theta_series_lie_algebra.pair_action_identity algebraic_closure_Q_in_C (b'.θ S p'))), fun _ q => mem_algebraicClosure_iff.1 q⟩
    have n0 := fb.model.ne p r.1
    have s0 := theta_in_specialization_locus (S := fb.closure_transfer_across_spans) (K := K) a.G r.1
    have h_integral_5 : algebraic_closure_Q_in_C ≤ K := le_sup_left.trans K2
    have h_bounded_dependence : ∀ w ∈ fb.closure_transfer_across_spans.cluster_set_def K p, R w p' := fun w hw => by
      obtain ⟨𝓕, f1, f2⟩ := cl
      refine (Set.ext_iff.1 f2 (w, p')).2 ⟨⟨hw.1, r.2.1⟩, fun F hF => ?_⟩
      have z := ((Set.ext_iff.1 f2 (p, p')).1 r).2 F hF
      obtain ⟨j, P, q_bracket_bound, pm_identity, rfl⟩ := f1 hF
      have ev : ∀ w, eval (b.θ S w) (bind₁ (fun i => MvPolynomial.X i.1 * C (proportional_entries_from (b'.θ S) k p' i.2)) P) =
          (b'.θ S p' k)⁻¹ ^ j * eval (fun i => b.θ S w i.1 * b'.θ S p' i.2) P := fun w => by
        rw [theta_series_lie_algebra.eval_bind_eval, ← theta_series_lie_algebra.hom_preserves_smul q_bracket_bound]
        congr 2; funext i; simp only [map_mul, eval_X, eval_C, proportional_entries_from, Pi.smul_apply, smul_eq_mul]; ring
      have := hw.2 _ ⟨1 * j, _, q_bracket_bound.aeval _ fun i => (isHomogeneous_X ℂ i.1).mul (isHomogeneous_C _ _),
        theta_series_lie_algebra.over_bind1 (fun m => h_integral_5 (pm_identity m)) _ fun i => (theta_series_lie_algebra.over_X K _).mul (theta_series_lie_algebra.over_C (K2 (le_sup_right (a := algebraic_closure_Q_in_C)
          (Subfield.subset_closure ⟨k, i.2, rfl⟩)))), rfl⟩ ((ev p).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev w).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hk))
    have h_al_bound := al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
    have block_to_move_alt := (w_is_grade_zero b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)).2
    have joint_condition_transfer : ∀ x z x', bounded_by_s_class l h_lie_subalgebra t x x' → bounded_by_s_class l h_lie_subalgebra t z x' → z ∈ shifted_set l x := fun x z x' c d =>
      ⟨⟨d.1.1.1, by simpa using sub_mem c.2.1.2 d.2.1.2⟩, d.1.2.1, by simpa using sub_mem c.2.2.2.1.2 d.2.2.2.1.2⟩
    obtain ⟨_, ⟨x', d, x, ⟨q, w⟩, rfl⟩, one_point_weighted_sum_probabilistic_independence_bounds⟩ := block_to_move_alt _ {Z | ∃ x' ∈ jet_universe_contains_special_set (B := b.B.up h) M {p'}, ∃ x, (theta_series_lie_algebra.good_sequence_properties 𝔮 x.1 ∧ bounded_by_s_class l h_lie_subalgebra t x x') ∧ Z = jet_universe_contains_special_set M (shifted_set l x)} s0
      ((Set.countable_range fun q : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + b.r) × gl_int b.B.E.n =>
        jet_universe_contains_special_set M {x | bounded_by_s_class l h_lie_subalgebra t x (map_submodule_by_linear (B := b.B.up h) q.1 q.2 p')}).mono (by
          rintro _ ⟨_, ⟨γ, -, δ, -, p₀, e, rfl⟩, x, ⟨-, w⟩, rfl⟩
          rw [show p₀ = p' from e] at w
          exact ⟨(γ, δ), congrArg _ (Set.ext fun z => ⟨joint_condition_transfer x z _ w, w.move l1⟩)⟩))
      (by rintro _ ⟨_, -, x, w, rfl⟩; exact (h_al_bound l x w.2.1 u).1.1) fun w hw => by
        obtain ⟨c1, -, x, c, x', d, q⟩ := h_bounded_dependence w hw
        obtain ⟨w₀, e, o, -⟩ := hull_pairwise_connection a (Set.singleton_subset_iff.2 c1) c
        rw [show w₀ = w from e] at o
        exact ⟨_, ⟨x', d, x, q, rfl⟩, orbit_map_monotone (Set.singleton_subset_iff.2 ((L l x).2 q.2.1).1) o⟩
    obtain ⟨z, integer_matrix_one, total_scale, -, power_p_minus_one_in_closure, four_vector_interleave⟩ := orbit_set_def a x₀.lv trace_nonneg_from_posdef l1 b.𝒟.symm h3 (fun l x u v => (h_al_bound l x u v).1.1) (bdd_above_implies a.G fb.closure_transfer_across_spans).empty block_to_move_alt
      w.1 u r.1 s0 (theta_series_lie_algebra.element_in_own_fiber _ _ r.1) one_point_weighted_sum_probabilistic_independence_bounds (theta_series_lie_algebra.trunc_sub_x (theta_series_lie_algebra.uniform_eqicontinuity_widen_family h_integral_5 (theta_is_specialization_of (S := fb.closure_transfer_across_spans) a.G r.1)) (fb.spec.least p r.1).1.2)
    have one_le_y_x := inverse_right_mul_eq_one p r.1 p' r.2.1 z total_scale x' d (map_int_poly_to_rat _ _ q integer_matrix_one) (w.move l1 integer_matrix_one)
    have y2 := (h_al_bound _ z power_p_minus_one_in_closure (le_inf u le_sup_right)).2
    have h_zero_set_cover := mono (S := fb.closure_transfer_across_spans) a.G four_vector_interleave
    have def_delta_weighted_term := (specialization_measure_eq_theta_val (S := fb.closure_transfer_across_spans) (K := K) a.G a.k r.1).trans (((a.k.hRK _ _ _ _ _ n0 n0).2.2.2 K K2).2 base_case_prop)
    exact (by omega : ∀ s s' k u d o e, s' + k = s + u → d + u = k → o ≤ d → o = e → s' + e ≤ s) _ _ _ _ _ _ _ one_le_y_x y2 h_zero_set_cover def_delta_weighted_term
end diophantine_approximation_bounds_7
