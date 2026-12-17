import Proofs.good_valuation_transfer
import Proofs.mv_poly_subalgebra_lift

set_option autoImplicit false
noncomputable section

open MvPolynomial Set

namespace ideal_saturation_main_theorems.B
open mv_polynomial_subalgebra_lift

theorem small_height_null_vector.commute_with_ring_hom {N : ℕ} {A E J : Type} [CommRing A] [CommRing E] (f : A →+* E) (G : J → exponential_map_posdef N A) (q : MvPolynomial (J × (Fin N →₀ ℕ)) ℤ) : eval_coeff_hom_ambient_hypotheses_valuation_transfer (span_2 f G) q = f (eval_coeff_hom_ambient_hypotheses_valuation_transfer G q) :=
  RingHom.congr_fun (show eval_coeff_hom_ambient_hypotheses_valuation_transfer (span_2 f G) = f.comp (eval_coeff_hom_ambient_hypotheses_valuation_transfer G) from MvPolynomial.ringHom_ext (fun c => by simp) fun u => by simp [eval_coeff_hom_ambient_hypotheses_valuation_transfer, span_2, coeff_map]) q

theorem global_presentation_approximation_main_implication : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → global_presentation_existence_conjecture → main_inductive_statement_ambient_hypotheses_valuation_transfer → complex_reduction_statement → descent_conclusion → bounded_valuation_condition_prop → bounded_valuation_with_parameters_prop → conditional_bounded_valuation_property_prop → axiom_structure_exists → inductive_step_bound_ambient_hypotheses_valuation_transfer → main_approximation_property_ambient_hypotheses_valuation_transfer := by
  intro o ratio_le_sum_cross det_nonzero_adjoin pa substitution_hom sum_of_coefficients pm pu el interleave_sequences_arithmetical_definability N n d p E R J H _ _ _ _ _ _ τ δ G x₀ base dim holds_commutation_under_algebra_map gt va equiv_fin_to_finsupp _
  obtain ⟨u, u', ratio_le_sum_cross⟩ := ratio_le_sum_cross N n d
  obtain ⟨el⟩ := el N (N - (n + 1)) d J
  obtain ⟨u₁, interleave_sequences_arithmetical_definability⟩ := interleave_sequences_arithmetical_definability N n d u u' J el
  choose T₀ f₀ sp using fun h => o.prop_finite_descent N n d 0 0 E _ _ (equiv_fin_to_finsupp h).1
  obtain ⟨t, ht⟩ := ((el.good E ⊤ _ (equiv_fin_to_finsupp none).1.1).1 (by
    have s : Function.Surjective (⊤ : ValuationSubring E).subtype := fun a => ⟨⟨a, ValuationSubring.mem_top a⟩, rfl⟩
    choose G₀ e using fun j => map_surjective _ s (G none j)
    refine ⟨G₀, funext e, fun K _ φ x h => ?_⟩
    obtain ⟨ι, κ, g, -, w⟩ := (sp none _ _ G₀ Subtype.val_injective (fun a _ => s a) (funext e)).2.1 K φ x h
    exact ⟨ι, κ, right_ne_zero_of_mul (eval₂_mul φ x ▸ w)⟩)).2
  have combined_map_first_component : eval_coeff_hom_ambient_hypotheses_valuation_transfer (G none) (el.φ t) ≠ 0 := fun q => zero_ne_one (((congrArg _ q).trans (map_zero _)).symm.trans ht)
  obtain ⟨⟨m, y, A₀, r₀, hy⟩, -⟩ := o.rings algebraic_closure_Q_galois_stabilizer_arithmetic E p τ δ (insert (eval_coeff_hom_ambient_hypotheses_valuation_transfer (G none) (el.φ t))⁻¹ ((⋃ h, T₀ h) ∪ ((⋃ h, ⋃ j, range (G h j).coeff) ∪ ⋃ i, ⋃ j, δ i '' range (G none j).coeff))) base
    (((finite_iUnion f₀).union ((finite_iUnion fun _ => finite_iUnion fun _ => fin _).union (finite_iUnion fun i => finite_iUnion fun _ => (fin _).image _))).insert _)
  simp only [insert_subset_iff, union_subset_iff, iUnion_subset_iff] at hy
  obtain ⟨parameter_y_at_least_one, y2, h_zero_set_cover, def_delta_weighted_term⟩ := hy
  have y_coord : range y ⊆ A₀ := r₀.gen ▸ Algebra.subset_adjoin
  have fg_implies_finite_span : ∀ A : Subalgebra algebraic_closure_Q_galois_stabilizer_arithmetic E, A₀ ≤ A → ∀ h, ∃ F₁ : J → exponential_map_posdef N A, span_2 (A.val : A →+* E) F₁ = G h ∧ homogeneous_effective_property n d 0 0 F₁ := fun A l h => by
    choose F₁ e using fun j => lift A (G h j) fun x m => l (y_coord (h_zero_set_cover h j m))
    exact ⟨F₁, funext e, sp h A _ _ Subtype.val_injective (fun x m => ⟨⟨x, l (y_coord (y2 h m))⟩, rfl⟩) (funext e)⟩
  choose δ₀ hδ₀ using fun i => project_x A₀ (δ i) (r₀.keep i)
  let τ₀ : Fin p → A₀ := fun i => ⟨τ i, y_coord (r₀.mem ⟨i, rfl⟩)⟩
  let y₀ : Fin m → A₀ := fun i => ⟨y i, y_coord ⟨i, rfl⟩⟩
  obtain ⟨κ, mollified_bound⟩ := o.bounded algebraic_closure_Q_galois_stabilizer_arithmetic E p m A₀ τ₀ δ δ₀ y₀ base r₀ hδ₀ (u₁ + u' + 1)
  obtain ⟨r, L, _, _, _, _, η, D, ω, x, predicate_pullback_morphism, fiber_over_set, int⟩ := det_nonzero_adjoin N n d p E R J H τ δ G x₀ base dim holds_commutation_under_algebra_map gt va equiv_fin_to_finsupp m κ y A₀ r₀ fun j α => y_coord (h_zero_set_cover none j ⟨α, rfl⟩)
  obtain ⟨N', d', q, e, q', l, S, G', P, z, approx_of_leq_R⟩ := pa algebraic_closure_Q_galois_stabilizer_arithmetic E L J n r m p κ τ δ y A₀ η D ω base r₀ predicate_pullback_morphism N d (Option H) G x fiber_over_set
  choose T₁ f₁ substitution_hom using fun h h' => substitution_hom algebraic_closure_Q_galois_stabilizer_arithmetic E L J n r m p κ τ δ y A₀ η D ω base r₀ predicate_pullback_morphism N d N' d' q e q' l S (G h) (x h) (x h') G' (P h) (P h') z (fiber_over_set h) (approx_of_leq_R h) (approx_of_leq_R h')
  choose T₂ f₂ sum_of_coefficients using fun h => sum_of_coefficients algebraic_closure_Q_galois_stabilizer_arithmetic E L J n r m p κ τ δ y A₀ η D ω base r₀ predicate_pullback_morphism N d N' d' q e q' l S (G h) (x h) (x h) G' (P h) (P h) z (fiber_over_set h) (approx_of_leq_R h) (approx_of_leq_R h)
  obtain ⟨T₃, f₃, pu⟩ := pu algebraic_closure_Q_galois_stabilizer_arithmetic E L J n r m p κ τ δ y A₀ η D ω base r₀ predicate_pullback_morphism N d N' d' q e q' l S _ _ _ G' _ _ z (fiber_over_set none) (approx_of_leq_R none) (approx_of_leq_R none)
  obtain ⟨h_rho_bound_3, f₄, pm⟩ := pm algebraic_closure_Q_galois_stabilizer_arithmetic E L J n r m p κ τ δ y A₀ η D ω base r₀ predicate_pullback_morphism N d N' d' q e q' l S _ _ _ G' _ _ z (fiber_over_set none) (approx_of_leq_R none) (approx_of_leq_R none)
  obtain ⟨c, θ, ϑ, ν, lattice_admits_trivialization, iter, equiv_centers⟩ := ratio_le_sum_cross ⟨N, n, d, N', d', r, q, e, l, S⟩ J (Fin q') rfl rfl rfl
  refine ⟨N', d', r, q, e, q', u, u', l, S, c, θ, ϑ, ν, G', lattice_admits_trivialization, (approx_of_leq_R none).fg_implies_finite_span, equiv_centers, fun T param_power => ?_⟩
  obtain ⟨Δ, A, delta_ne_zero, r₁, hT⟩ := (o.rings algebraic_closure_Q_galois_stabilizer_arithmetic E p τ δ ((T ∪ (((⋃ h, ⋃ h', T₁ h h') ∪ ⋃ h, T₂ h) ∪ (T₃ ∪ h_rho_bound_3))) ∪ (((⋃ j, range (G' j).coeff) ∪ ⋃ h, ⋃ β, range ((P h).h β).coeff) ∪
    ((⋃ h, ⋃ β, range ((P h).u β).coeff) ∪ ⋃ h, ⋃ β, ⋃ i, ⋃ j, range ((P h).ψ β i j).coeff))) base ((param_power.union (((finite_iUnion fun h => finite_iUnion (f₁ h)).union (finite_iUnion f₂)).union
      (f₃.union f₄))).union (((finite_iUnion fun _ => fin _).union (finite_iUnion fun _ => finite_iUnion fun _ => fin _)).union ((finite_iUnion fun _ => finite_iUnion fun _ => fin _).union
        (finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => fin _))))).2 m y A₀ r₀
  simp only [union_subset_iff, iUnion_subset_iff] at hT
  obtain ⟨⟨t0, ⟨t1, t2⟩, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en⟩, ⟨c1, c2⟩, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := hT
  have eA : A = Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic (insert (aeval τ Δ)⁻¹ (A₀ : Set E)) := by
    rw [r₁.gen, Fin.range_cons, r₀.gen, Algebra.adjoin_insert_adjoin]
  have h : A₀ ≤ A := fun w m => eA ▸ Algebra.subset_adjoin (.inr m)
  have fg : A.FG := Subalgebra.fg_def.2 ⟨_, finite_range _, r₁.gen.symm⟩
  choose F₁ g₁ term_irkuwq using fg_implies_finite_span A h
  choose δ₁ hδ₁ using fun i => project_x A (δ i) (r₁.keep i)
  choose G₁ gb_result using fun j => lift A _ (c1 j)
  choose is_real_differentiable algebra_extension_property_valuation_approximation_main using fun g β => lift A _ (c2 g β)
  choose theta_operator_algebra exists_derivative_operator using fun g β => lift A _ (matrix_divisibility_implies_subspace_preservation g β)
  choose h_patch_data h_homogeneous_psi using fun g β i j => lift A _ (four_element_fin_vector g β i j)
  let P₁ : Option H → algebraic_patch_data ⟨N, n, d, N', d', r, q, e, l, S⟩ A := fun g => ⟨is_real_differentiable g, theta_operator_algebra g, h_patch_data g⟩
  have eisenstein_e2 : ∀ g, (P₁ g).span_2 (A.val : A →+* E) = P g := fun g => by simp only [algebraic_patch_data.span_2, P₁, algebra_extension_property_valuation_approximation_main, exists_derivative_operator, h_homogeneous_psi]
  have g_def : span_2 (A.val : A →+* E) G₁ = G' := funext gb_result
  let τ₁ : Fin p → A := fun i => Subalgebra.inclusion h (τ₀ i)
  let y₁ : Fin m → A := fun i => Subalgebra.inclusion h (y₀ i)
  let y₂ : Fin (m + 1) → A := fun i => ⟨(Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) i, r₁.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have substitution_hom := fun g g' => substitution_hom g g' A τ₁ y₁ _ G₁ _ _ fg (t1 g g') (fun _ => rfl) (fun _ => rfl) (g₁ g) g_def (eisenstein_e2 g) (eisenstein_e2 g')
  have coeff_map_sum : ∀ g, iterative_bound_structure algebraic_closure_Q_galois_stabilizer_arithmetic u u' θ ϑ ν (F₁ g) G₁ (P₁ g) := fun g =>
    ⟨iter, term_irkuwq g, (substitution_hom g g).1, (substitution_hom g g).2.1, sum_of_coefficients g A τ₁ y₁ _ G₁ _ _ fg (t2 g) (fun _ => rfl) (fun _ => rfl) (g₁ g) g_def (eisenstein_e2 g) (eisenstein_e2 g)⟩
  obtain ⟨B₁, interleave_sequences_arithmetical_definability⟩ := interleave_sequences_arithmetical_definability algebraic_closure_Q_galois_stabilizer_arithmetic E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ N' d' r q e l S (Fin q') θ ϑ ν _ G₁ _ (coeff_map_sum none)
  obtain ⟨B, hB⟩ := mollified_bound Δ A h δ₁ _ _ _ u u' θ ϑ ν _ G₁ _ (B₁ * p) delta_ne_zero eA (fun U Φ sh => (o.covering_basic_props algebraic_closure_Q_galois_stabilizer_arithmetic E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ U Φ sh).1) (coeff_map_sum none)
    (pu A τ₁ y₁ _ G₁ _ _ fg bound_on_bind_one_pow_height_bound_parameters (fun _ => rfl) (fun _ => rfl) (g₁ none) g_def (eisenstein_e2 none) (eisenstein_e2 none) ⟨fg_implies_finite_span A₀ le_rfl none, int⟩)
    (pm A τ₁ y₁ _ G₁ _ _ fg symplectic_action_implies_matrix_en (fun _ => rfl) (fun _ => rfl) (g₁ none) g_def (eisenstein_e2 none) (eisenstein_e2 none)) fun φ R v good_pair_condition_algebraic_independence_heights_3 hR => by
      have le : ∀ w : A, (w : E) ∈ range y → ‖φ w‖ ≤ R := fun w ⟨i, e⟩ => (show y₁ i = w from Subtype.ext e) ▸ hR i
      have cf : ∀ j α, ((F₁ none j).coeff α : E) = (G none j).coeff α := fun j α => g₁ none ▸ (coeff_map (A.val : A →+* E) (F₁ none j) α).symm
      rcases eq_or_ne v 0 with rfl | v0
      · rw [iterate_bounded_function_transfer, MultilinearMap.map_coord_zero _ 0 (by simp [one_point_from_gamma])]
        simp
      have p0 : 0 < p := Nat.pos_of_ne_zero fun e => v0 (funext fun i => (e ▸ i : Fin 0).elim0)
      have w : eval_coeff_hom_ambient_hypotheses_valuation_transfer (F₁ none) (el.φ t) * ⟨(eval_coeff_hom_ambient_hypotheses_valuation_transfer (G none) (el.φ t))⁻¹, h (y_coord parameter_y_at_least_one)⟩ = 1 := Subtype.ext (by
        have := small_height_null_vector.commute_with_ring_hom (A.val : A →+* E) (F₁ none) (el.φ t)
        rw [g₁] at this
        exact (congrArg (· * _) this.symm).trans (mul_inv_cancel₀ combined_map_first_component))
      refine le_of_le_default (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [← norm_mul, ← map_mul, w, map_one, norm_one]) (le _ parameter_y_at_least_one)
        (interleave_sequences_arithmetical_definability φ t 1 ![v] R (p * ‖v‖ * R) good_pair_condition_algebraic_independence_heights_3 (by have := norm_pos_iff.2 v0; positivity) fun g α => ⟨le _ (h_zero_set_cover none g ⟨α, (cf g α).symm⟩), fun i => ?_⟩)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * R) fun j _ => ?_).trans_eq (by simp [mul_assoc]))
      rw [norm_mul, Subsingleton.elim i 0]
      exact mul_le_mul (norm_le_pi_norm v j) (le _ (def_delta_weighted_term j g ⟨_, ⟨α, rfl⟩, by rw [hδ₁, cf]⟩)) (norm_nonneg _) (norm_nonneg _)
  exact ⟨m + 1, A, τ₁, y₂, δ₁, F₁, G₁, P₁, B, rfl, r₁, t0, hδ₁, g_def, fun g => ⟨g₁ g, coeff_map_sum g, (substitution_hom none g).2.2⟩, hB⟩

end ideal_saturation_main_theorems.B
