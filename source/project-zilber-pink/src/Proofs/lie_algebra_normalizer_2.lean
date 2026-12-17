import Proofs.stabilizer_submodule
import Proofs.lie_subalgebra_fiber_membership
import Proofs.constrained_zero_locus

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.G
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.L augmented_filter_structure MvPolynomial Matrix
open matrix_quadratic_form_bounds.F (proportional_entries_from ring_like_structure_on_relation homogeneous_poly_eval_set_irreducible_component_dimension_3)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : augmented_filter_structure g} {l : B.L r}

theorem lie_algebra_extension_with_normalizer (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {𝔩 : matrix_quadratic_form_bounds.Lie (g + r)} (p : ∀ A ∈ 𝔩, theta_series_lie_algebra.is_block_upper_triangular A) : ∃ 𝔮 : matrix_quadratic_form_bounds.Lie (g + r), (∀ A ∈ 𝔮, theta_series_lie_algebra.is_block_upper_triangular A) ∧ 𝔩 ≤ 𝔮 ∧
    𝔮 ≤ 𝔩.normalizer ∧ ∀ T, theta_series_lie_algebra.compatible_tau_lie 𝔩 T ↔ theta_series_lie_algebra.good_sequence_properties 𝔮 T := by
  obtain ⟨𝔭, p1, p2⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
  exact ⟨𝔭 ⊓ 𝔩.normalizer, fun A h => (p1 A).1 h.1, le_inf (fun A h => (p1 A).2 (p A h)) 𝔩.le_normalizer, inf_le_right, fun T =>
    ⟨fun h => (p2 T h.1).1.weight_meets_normalizer a.l h, fun h => (((a.l.orbit_stabilizer_axioms_2 g r).2.2 T h.1).2.2.2.1 _ p).2 ((h.point_stabilizer_le_submodule a.l).trans inf_le_right)⟩⟩
theorem relation_determined_by_element (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (from_a : submodule_correspondence_property) {x x₁ : B.P r} (n : compatible_tau_lie l x) (n₁ : compatible_tau_lie l x₁) : product_height l x = product_height l x₁ := by
  obtain ⟨𝔮, -, q_bracket_bound, pm_identity, val_in_ring_of_int⟩ := lie_algebra_extension_with_normalizer a n.1.2.1
  obtain ⟨h_lie_subalgebra, theta_series_sub, -, s, -⟩ := a.l.sl_condition g r _ l.1 ⊥ _ ((val_in_ring_of_int _).1 n₁.1) q_bracket_bound pm_identity (bot_le_lie_ideal a _)
  obtain ⟨T, w_of_EE_identity, w_of_WEx_identity, -⟩ := s.ex _ ((val_in_ring_of_int _).1 n.1)
  obtain ⟨T', W_cubed_zero, W_Ex_zero_if_EE_eigen, -⟩ := s.ex _ ((val_in_ring_of_int _).1 n₁.1)
  have e2 := (a.l.rank_exchange g r _ _ _ ⊥ _ _ _ s (bot_le_lie_ideal a _) ((val_in_ring_of_int _).1 n.1) w_of_EE_identity w_of_WEx_identity).2.1
  have eventually_property_c_at_top := (a.l.rank_exchange g r _ _ _ ⊥ _ _ _ s (bot_le_lie_ideal a _) ((val_in_ring_of_int _).1 n₁.1) W_cubed_zero W_Ex_zero_if_EE_eigen).2.1
  have bounded_height_and_index_main_implication := ((val_in_ring_of_int _).1 n.1).rank_formula_two_times_dim a.l ((val_in_ring_of_int _).1 n₁.1)
  have nonzero_weight_existence_main_implication_chains_2 := w_of_WEx_identity.rank_formula_two_times_dim a.l W_Ex_zero_if_EE_eigen
  obtain ⟨c1, c2, -⟩ := split_pi_fiber (B := B) a from_a n.1
  obtain ⟨d1, d2, -⟩ := split_pi_fiber (B := B) a from_a n₁.1
  have abs_le_one_cases := maximizer_dominates c1 d1.1
  have main_result_step_three := maximizer_dominates d1 c1.1
  have linear_bound_coefficient := maximizer_dominates (E_fiber_correspondence a from_a n).1 n₁.2.1
  have main_result_final := maximizer_dominates (E_fiber_correspondence a from_a n₁).1 n.2.1
  rw [L.rank_formula_two_times_dim a n.1.2.1, L.rank_formula_two_times_dim a n.1.2.1]; omega
theorem exists_subspace_compatibility {E E₂ : data_bundle_almost_complex_lattice_automorphic} {f f' : Fin E.n → Fin E₂.n} (i : L.separating_model_data E₂ E f) (i' : L.separating_model_data E₂ E f') {U : nat_le_mul_class E.n} (s : E.Sub U) :
    ∃ G, E₂.Sub G ∧ ∀ z, z ∈ real_span_lie G ↔ (∀ x ∈ U, ad E.L ℝ (z ∘ f) *ᵥ int_to_rat_coe x ∈ real_span_lie U) ∧ z ∘ f' - z ∘ f ∈ real_span_lie U := by
  refine ⟨make_tuple f (p_adic_norm_formula E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ f' - LinearMap.funLeft ℚ ℚ f),
    fun a u b v => ⟨i.sub_2 (stabilizer_is_sub_automorphic_transfer_framework le_rfl) a u.1 b v.1, ?_⟩, fun z => ?_⟩
  · have u1 : a ∘ f' - a ∘ f ∈ U := u.2
    have v1 : b ∘ f' - b ∘ f ∈ U := v.2
    show (ad E₂.L ℚ a *ᵥ b) ∘ f' - (ad E₂.L ℚ a *ᵥ b) ∘ f ∈ U
    rw [i, i']
    convert add_mem (s _ u1 _ v1) (sub_mem (u.1 _ v1) (v.1 _ u1)) using 1
    show _ = _ + (ad E.L ℚ (a ∘ f) *ᵥ _ - ad E.L ℚ (b ∘ f) *ᵥ _)
    rw [ad_antisymmetric_simultaneous_diagonalization_lie (b ∘ f)]
    simp only [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mulVec_sub]; abel
  · rw [real_span_inf, Submodule.mem_inf, mem_comap_iff_comp, stabilizer_real_span_membership]
    simp only [toR_mem_span_toR]
    refine and_congr_right fun _ => forall_congr' fun φ => Iff.of_eq (congrArg (· ∈ U) (funext fun k => ?_))
    simp [LinearMap.funLeft_apply]

theorem rel_zero_explicit_form (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y₀ : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (rel : product_zariski_membership) : base_property_quantifier fun g r M _ _ B κ _ θ => ∀ c₀ (l : B.L r),
    ∃ 𝓡 : Finset (MvPolynomial ((theta_series_lie_algebra.coefficient_sum_type g r M × κ) ⊕ theta_series_lie_algebra.coefficient_sum_type g r M × κ) ℂ), ∀ p ∈ B.X r, ∀ q ∈ B.X r, slice_by_index (theta_series_lie_algebra.co M) θ p c₀ ≠ 0 →
      slice_by_index (theta_series_lie_algebra.co M) θ q c₀ ≠ 0 → ((∀ f ∈ 𝓡, eval (Sum.elim (proportional_entries_from (slice_by_index (theta_series_lie_algebra.co M) θ) c₀ p) (proportional_entries_from (slice_by_index (theta_series_lie_algebra.co M) θ) c₀ q)) f = 0) ↔
        ∃ y, compatible_tau_lie l y ∧ p ∈ jet_universe_contains_special_set M {y} ∧ q ∈ jet_universe_contains_special_set M (shifted_set l y)) := fun g =>
  theta_series_lie_algebra.chain_threshold_structure.mono (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (rel g) (a.b.sym_sub_nonempty g)) fun M _ ⟨rel, mu⟩ r _ _ h3 B κ _ θ 𝒯 b c₀ l => by
  by_cases ex : ∃ y, compatible_tau_lie l y
  swap
  · exact ⟨{1}, fun p _ q _ _ _ => ⟨fun h => (one_ne_zero ((map_one _).symm.trans (h 1 (Finset.mem_singleton_self _)))).elim,
      fun ⟨y, h, _⟩ => (ex ⟨y, h⟩).elim⟩⟩
  obtain ⟨x₁, n₁⟩ := ex
  obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
  obtain ⟨𝔮, q0, q_bracket_bound, pm_identity, val_in_ring_of_int⟩ := lie_algebra_extension_with_normalizer a n₁.1.2.1
  obtain ⟨𝔥, h_intro_96⟩ := (a.l.pair_product_compat g r g r).2.2.2 _ l.1 𝔮 q0 q_bracket_bound pm_identity le_rfl
  obtain ⟨E₂, e₂, h₂⟩ := y₀.pd B.E B.E
  obtain ⟨G, g1, g2⟩ := exists_subspace_compatibility (left_inclusion_is_embedding h₂) (right_inclusion_is_embedding h₂) n₁.2.2.1
  obtain ⟨T, t1, t2⟩ := rel h3 r _ _ 𝒟 𝒟 B B E₂ e₂ 𝔥 G _ _ _ _ _ _ ⊤ h₂ b b le_top (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    fun Y hY => by
      obtain ⟨T, T', e, a1, a2, a3⟩ := (h_intro_96 Y).1 hY
      refine ⟨T, T', e, fun Z z Z' z' => (h_intro_96 _).2 ⟨Z, Z', rfl, a1.kernel_membership_iff_stability.1 (theta_series_lie_algebra.lie_ideal_kernel_subset (bot_le_lie_ideal a _) _ z),
        a2.kernel_membership_iff_stability.1 (theta_series_lie_algebra.lie_ideal_kernel_subset (bot_le_lie_ideal a _) _ z'), z'.1, ?_⟩⟩
      simpa using sub_mem (add_mem (theta_series_lie_algebra.orthogonal_antitone (bot_le_lie_ideal a _) z'.2) a3.2) (theta_series_lie_algebra.orthogonal_antitone (bot_le_lie_ideal a _) z.2)
  have iterated_power_tower_bounded_height_finiteness : ∀ z z', paired_relation_structure B B e₂ 𝔥 G z z' ↔ compatible_tau_lie l z ∧ z' ∈ shifted_set l z := fun z z' => by
    have ev_negation_identity := g2 (transfer_structure_congruence.probability_x e₂ (B.shifted_value z) (B.shifted_value z'))
    rw [projection_recovery, cross_projection_vanishes] at ev_negation_identity
    refine ⟨fun ⟨c1, c2, _, abs_le_one_cases⟩ => ?_, fun w => ⟨(h_intro_96 _).2 ⟨_, _, rfl, (val_in_ring_of_int _).1 w.1.1,
      ((val_in_ring_of_int _).1 w.1.1).kernel_membership_iff_stability.1 (theta_series_lie_algebra.lie_ideal_kernel_subset q_bracket_bound _ w.2.1), w.2.1⟩, (h₂.2.1 _ _).2 ⟨w.1.2.1, w.2.2.1⟩, g1, ev_negation_identity.2 ⟨w.1.2.2.2, w.2.2.2⟩⟩⟩
    obtain ⟨T, T', e, a1, -, a3⟩ := (h_intro_96 _).1 c1
    obtain ⟨rfl, rfl⟩ := block_diag_injective_block_matrix_bilinear e
    obtain ⟨m1, double_poly_map⟩ := (h₂.2.1 _ _).1 c2
    exact ⟨⟨(val_in_ring_of_int _).2 a1, m1, n₁.2.2.1, (ev_negation_identity.1 abs_le_one_cases).1⟩, a3, double_poly_map, (ev_negation_identity.1 abs_le_one_cases).2⟩
  obtain ⟨d, hd⟩ : ∃ d, ∀ i, (𝒟.α i).degree = d := (isEmpty_or_nonempty _).elim (fun h => ⟨0, h.elim⟩) fun ⟨i⟩ => ⟨_, fun k => (𝒟.hom k i).1⟩
  let smul_zero_is_zero := fun i : Fin 𝒟.n × κ => rename (·, c₀.2) (monomial (𝒟.α i.1) (1 : ℂ)) * .X (c₀.1, i.2)
  have int_weight_to_lie : ∀ p, slice_by_index (theta_series_lie_algebra.co M) θ p c₀ ≠ 0 → ∃ s, s ≠ 0 ∧ ∀ i, eval (proportional_entries_from (slice_by_index (theta_series_lie_algebra.co M) θ) c₀ p) (smul_zero_is_zero i) = s * slice_by_index 𝒟.θ θ p i := fun p n =>
    have n := mul_ne_zero_iff.1 n
    ⟨_, mul_ne_zero (pow_ne_zero d (inv_ne_zero n.1)) (inv_ne_zero n.2), fun i => by
      rw [map_mul, eval_rename, eval_X, show proportional_entries_from (slice_by_index (theta_series_lie_algebra.co M) θ) c₀ p ∘ (·, c₀.2) = (theta_series_lie_algebra.co M p.1 c₀.1)⁻¹ • theta_series_lie_algebra.co M p.1 from
        funext fun k => (mul_div_mul_right _ _ n.2).trans (div_eq_inv_mul _ _), almost_complex_lattice_automorphic.G.hom (isHomogeneous_monomial _ (hd _)), eval_monomial,
        one_mul, show proportional_entries_from (slice_by_index (theta_series_lie_algebra.co M) θ) c₀ p (c₀.1, i.2) = _ from (mul_div_mul_left _ _ n.1).trans (div_eq_inv_mul _ _),
        mul_mul_mul_comm]
      rfl⟩
  choose! k P hP using t1
  obtain ⟨𝓡, finite_vanishing⟩ := almost_complex_lattice_automorphic.G.finite_subset_vanishing ((fun F => bind₁ (fun i => rename Sum.inl (smul_zero_is_zero i.1) * rename Sum.inr (smul_zero_is_zero i.2)) (@P F)) '' T)
  refine ⟨𝓡, fun p hp q hq p0 q0 => (finite_vanishing _).trans (Iff.trans ?_ ((Set.ext_iff.1 t2 (p, q)).symm.trans ?_))⟩
  · obtain ⟨s, s0, e⟩ := int_weight_to_lie p p0
    obtain ⟨s', s1, e'⟩ := int_weight_to_lie q q0
    refine Set.forall_mem_image.trans ((forall₂_congr fun F u => ?_).trans (and_iff_right ⟨hp, hq⟩).symm)
    simp only [theta_series_lie_algebra.eval_bind_eval, map_mul, almost_complex_lattice_automorphic.G.mv_polynomial_eval, almost_complex_lattice_automorphic.G.eval_rename_inr, e, e', mul_mul_mul_comm s]
    rw [congrFun (hP u).2.2 (p, q)]
    exact (iff_of_eq (congrArg (· = 0) (almost_complex_lattice_automorphic.G.hom (hP u).1 (s * s') _))).trans (mul_eq_zero.trans
      (or_iff_right (pow_ne_zero _ (mul_ne_zero s0 s1))))
  · simp only [Set.mem_setOf_eq, iterated_power_tower_bounded_height_finiteness]
    refine ⟨fun ⟨_, z, c1, z', c2, abs_le_one_cases, main_result_step_three⟩ => ?_, fun ⟨y, c1, c2, abs_le_one_cases⟩ => ?_⟩
    · obtain ⟨_, rfl, d1, -⟩ := hull_pairwise_connection a (Set.singleton_subset_iff.2 hp) c1
      obtain ⟨_, rfl, d2, -⟩ := hull_pairwise_connection a (Set.singleton_subset_iff.2 hq) c2
      exact ⟨z, abs_le_one_cases, d1, orbit_map_monotone (Set.singleton_subset_iff.2 main_result_step_three) d2⟩
    · obtain ⟨_, rfl, d1, -⟩ := hull_pairwise_connection a (Set.singleton_subset_iff.2 (membership_X_r_iff c1.1.1 c1.2.1)) c2
      obtain ⟨z', d2, d3, -⟩ := hull_pairwise_connection a (fun z u => membership_X_r_iff u.1.1 u.2.1) abs_le_one_cases
      exact ⟨⟨hp, hq⟩, _, d1, z', d3, c1, d2⟩
end automorphic_transfer_framework.G
