import Proofs.gauge_data_framework
import Proofs.mv_poly_subst_adjoin
import Proofs.transcendence_basis_lift_2

set_option autoImplicit false
noncomputable section
open MvPolynomial derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B
open Filter hiding map

namespace ideal_saturation_main_theorems.C

theorem field_extension_degree_chain : structure_gauge_data → transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer → galois_descent_statement → prime_generation_criterion → eventual_property_via_valuation → ring_homomorphism_transfer_property → eventual_homogeneous_form_property → ideal_generation_and_covering →
    E.distance_completeness main_implication_effective_nullstellensatz_framework_2 := by
  rintro o fb log2_color_count ii cc bound_card_product_function_space bi range_x_subset_elim_x_y ⟨s, N, n, d, a, b, e, T, G, y, g⟩
  by_cases h1 : ∀ k, nonvanishing_with_ideal_membership (N - (n + 1)) d k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h1
    exact ⟨k, fun _ _ _ h => (hk (h k le_rfl)).elim⟩
  by_cases h2 : ∀ k, prime_ideal_property k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h2
    exact ⟨k, fun _ _ _ _ h => (hk h).elim⟩
  by_cases h3 : (0 < a ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧ linear_independence_condition_effective_nullstellensatz_framework n d a e G ∧ valuation_membership_condition_effective_nullstellensatz_framework (zero_adjoined_range y) (N - (n + 1)) e G
  swap
  · exact ⟨0, fun _ p q _ _ r t => (h3 ⟨p, q, r, t⟩).elim⟩
  obtain ⟨⟨a0, hN⟩, hG, gt, rc⟩ := h3
  have sum_is_type_fn := (o.smooth_case_iff_characterization N d ℂ _ G hG _).2 h1
  have pr := (ii N d ℂ _ G hG _ sum_is_type_fn).2 h2
  have fa : homogeneous_effective_property n d 0 0 G := ⟨hG, sum_is_type_fn, 0, (o.bounded_degree_equiv N d ℂ _ G hG n 0 0 0 hN sum_is_type_fn).1 ⟨fun _ _ => 1,
    fun _ _ => by simpa using isHomogeneous_one (Fin N) ℂ, fun x _ => ⟨⟨⟨n, hN⟩, Fin.elim0, by simp⟩,
      fun _ _ _ _ _ _ => by simp⟩⟩⟩
  obtain ⟨K, _, _, _, z, rfl, top⟩ := derivation_frame_existence.primcodable_structure.mv_poly_subst_adjoin.gen y
  have sub : ∀ O : Set K, 0 ∈ O → (∀ i, z i ∈ O) → zero_adjoined_range (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' O := fun O integral_operator_analytic l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, integral_operator_analytic, map_zero _⟩, ⟨z i, l i, rfl⟩]
  obtain ⟨G₀, rfl, hG₀⟩ := floor_interval_norm_bounds.alg_indep_elim (algebraMap K ℂ) G
    (fun j α => Set.image_subset_range _ _ (sub Set.univ trivial (fun _ => trivial) ((rc.1 j).2 α))) hG
  obtain ⟨φ, hφ⟩ := floor_interval_norm_bounds.lift (K := K)
  have f₀ := floor_interval_norm_bounds.fg_implies_finite_span o.base_change_property _ G₀ hG₀ fa
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.good_point_exists N n d K _ G₀ f₀ (floor_interval_norm_bounds.probability_x o.field o.gen φ _ (by rwa [floor_interval_norm_bounds.local_pairing_log, hφ]))
  obtain ⟨pt, -, -, ex⟩ := o.valuation_divisibility_axioms N d K R _ G₀ x hG₀ g₀
  obtain ⟨R₁, _, _, j₁, l₁⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  obtain ⟨R₂, _, _, j₂, l₂⟩ := (ex ℂ (algebraMap K ℂ)).1
  obtain ⟨g₂, -, q₂⟩ := (ex ℂ _).2 R₂ j₂ ge l₂
  obtain ⟨w, hw⟩ := floor_interval_norm_bounds.transcendence_basis_from_generic (l₂.2.2.trans t₀)
  obtain ⟨D, hD⟩ := (o.main_result_6_2 ℂ R₂ (o.valuation_divisibility_axioms N d ℂ R₂ _ _ _ hG g₂).2.1 (Fin n) w hw).1.exists
  obtain ⟨p, m, τ, π, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2⟩ := fb N n d K R R₁ _ _ z G₀ x j₁ top f₀ pt t₀ ge
    (q₂.1 (log2_color_count N n d ℂ R₂ _ _ _ w D fa g₂ hD a e a0 gt)) l₁
  have c1 := cc _ K p m z τ π top choice_I2_lower_bound choice_alpha_exponential_bound fun O hO => by
    have h := choice_K_times_bound_choice_cardinality_bounds_2 O hO
    rwa [show {u | (∀ i, z i ∈ O) ∧ exists_lift_with_bounded_coeff (N - (n + 1)) O G₀ → O.valuation u = 1} =
      {u | (∀ i, z i ∈ O) → O.valuation u = 1} from Set.ext fun u => ⟨fun k l => k ⟨l,
        (range_x_subset_elim_x_y.1 N _ e K ℂ _ _ G₀).2 O _ (sub O O.zero_mem l) rc⟩, fun k l => k l.1⟩] at h
  have c2 := bi N n d p _ K R₁ _ φ z τ (span_2 _ G₀) _ top (fun j => (hG₀ j).map _) ((ex _ _).2 R₁ j₁ ge l₁).1 (l₁.2.2.trans t₀) choice_lower_bound
  rw [floor_interval_norm_bounds.local_pairing_log, ← Function.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, hφ] at c2
  obtain ⟨k, ⟨nat_index_eq, pair_two_eq_add⟩, pair_three_eq_mul⟩ := ((c1.and c2).and (eventually_ge_atTop p)).exists
  exact ⟨k, fun E _ _ _ _ _ _ => ⟨p, pair_three_eq_mul, _, (bound_card_product_function_space _ K ℂ _ E k p z _).2 ⟨τ, rfl, nat_index_eq E⟩, pair_two_eq_add⟩⟩

end ideal_saturation_main_theorems.C
