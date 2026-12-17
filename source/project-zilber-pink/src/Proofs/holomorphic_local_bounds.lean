import Proofs.diophantine_zero_sets

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.F.differential_matrix_data
open Matrix Complex Filter Topology almost_complex_lattice_automorphic almost_complex_lattice_automorphic.N almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt almost_complex_lattice_automorphic.N.linear_combination_adjoint almost_complex_lattice_automorphic.N.analytic_path_existence Metric
open matrix_quadratic_form_bounds.noetherian_fiberwise_analysis (root_of_unity_map)
variable {D : data_bundle_almost_complex_lattice_automorphic} (property_N : N.structural_axioms) {x₀ : vec_2 D.n ℝ} (h₀ : x₀ ∈ D.X) {a : D.cone_data_approximation_admissibility} {k M : ℕ} {ξ : Fin k → vec_2 D.n ℂ}
  (hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i) (jet_universe_contains_special_set : N.spectral_data_statement) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {η : ℝ}
  (eta_pos : 0 < η) {Θ : (Fin a.m → ℂ) × vec_2 D.n ℂ → κ → ℂ}
  (analytic : AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ ball (D.co D.y₀ x₀) η))
  (entropy_bound_m : ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.structure_morphism_data (a.cone_vector z) x y →
    matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (Θ (fun j => matrix_quadratic_form_bounds.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y))

include hM in
theorem uniform_bound_on_scaled_sum (B : ℝ) : ∃ c : ℝ, 2 ≤ c ∧ ∀ (z : Fin a.m → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖z j - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
    ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B → ‖delta_to_real_matrix a ℂ ((2 * M : ℂ) • z) + (2 * I) • unit_conjugate y‖ ≤ c := by
  obtain ⟨c, hc⟩ := ((isCompact_closedBall (0 : Fin a.m → ℂ) 2).prod
    (isCompact_closedBall (0 : vec_2 D.n ℝ) B)).exists_bound_of_continuousOn
      (f := fun p => delta_to_real_matrix a ℂ ((2 * M : ℂ) • p.1) + (2 * I) • unit_conjugate p.2) (Continuous.continuousOn (by
        have := (delta_to_real_matrix a ℂ).continuous_of_finiteDimensional
        unfold unit_conjugate
        fun_prop))
  refine ⟨max 2 c, le_max_left _ _, fun z t y h1 h3 => le_max_of_le_right (le_of_eq_of_le (congrArg _ (funext fun i => ?_))
    (hc (_, _) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2 h1), mem_closedBall_zero_iff.2 h3⟩))⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [linear_combination_map_apply_linear_combination_adjoint, unit_conjugate, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_sum, mul_add,
    Finset.mul_sum]
  rw [add_left_comm, add_comm, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  push_cast
  field_simp
  ring

include property_N h₀ jet_universe_contains_special_set hM eta_pos analytic entropy_bound_m
include hξ in
theorem local_holomorphic_extension_existence : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → r ≤ 1 / 4 → ∃ F : (Fin (a.m + k) → ℂ) → κ → ℂ,
    (∀ q ∈ closure (root_of_unity_map '' {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r}), is_polynomial_function_analytic_geometry_and_lie_algebra (analytic_at_subalgebra_matrix_regularity_and_sqrt q) F) ∧
    ∀ ζ y, (∀ j, -r < ((P M r ζ).1 j).im) → ‖(P M r ζ).2‖ < r → is_fixed_point_condition D (G a ξ (P M r ζ)) x₀ y →
      matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (F (root_of_unity_map ζ)) (θ y) := by
  obtain ⟨ψ, r₁, height_zero_real, hψ⟩ := min_gap_nnreal property_N h₀ hξ jet_universe_contains_special_set eta_pos (a := a) entropy_bound_m
  clear entropy_bound_m jet_universe_contains_special_set
  refine ⟨min r₁ η, lt_min height_zero_real eta_pos, fun r height_zero_real r1 r2 => ⟨fun q => Θ (fun j => Real.exp (Real.pi * r / M) *
    q (Fin.castAdd k j), ψ fun i => theta_log_map (q (Fin.natAdd a.m i))), fun q hq => ?_, fun ζ y h1 h2 t => ?_⟩⟩
  · obtain ⟨q_bracket_bound, u, hu, e⟩ : q ∈ closedBall 0 1 ∩ (fun q i => q (Fin.natAdd a.m i)) ⁻¹'
        ((fun u i => exp (2 * Real.pi * I * (u i + I))) '' closedBall (0 : Fin k → ℂ) r) := by
      refine closure_minimal ?_ (isClosed_closedBall.inter
        (((isCompact_closedBall _ _).image (by fun_prop)).isClosed.preimage (by fun_prop))) hq
      rintro _ ⟨ζ, ⟨b, c⟩, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), _,
        mem_closedBall_zero_iff.2 c.le, funext fun i => by simp only [P, root_of_unity_map, sub_add_cancel]⟩
      rw [root_of_unity_map, norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonneg Real.two_pi_pos.le (b j)
    rw [mem_closedBall_zero_iff] at q_bracket_bound hu
    have l := fun i => inverse_exp_shift_near_identity (((norm_le_pi_norm u i).trans hu).trans r2)
    simp only [fun i => show exp (2 * Real.pi * I * (u i + I)) = q (Fin.natAdd a.m i) from congrFun e i] at l
    obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := hψ u (mem_ball_zero_iff.2 (hu.trans_lt (r1.trans_le (min_le_left _ _))))
    have c : ∀ j, AnalyticAt ℂ (fun q : Fin (a.m + k) → ℂ => q j) q := analytic_at_iff_subalgebra_membership.2 analyticAt_id
    have e' : (fun i => theta_log_map (q (Fin.natAdd a.m i))) = u := funext fun i => (l i).1
    have c1 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) i => theta_log_map (q (Fin.natAdd a.m i))) q :=
      analytic_at_iff_subalgebra_membership.1 fun i => (l i).2.comp_of_eq (c _) rfl
    have c2 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) j => (Real.exp (Real.pi * r / M) : ℂ) * q (Fin.castAdd k j)) q :=
      analytic_at_iff_subalgebra_membership.1 fun j => analyticAt_const.mul (c _)
    refine (analytic_at_iff_subalgebra_membership.2 ((analytic _ ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => ?_),
      ?_⟩).comp_of_eq (c2.prod (bound_iterated.comp_of_eq c1 e')) rfl))
    · refine (norm_mul _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm q _).trans q_bracket_bound)).trans_lt ?_)
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (r1.trans_le (min_le_right _ _)) Real.pi_pos) (Nat.cast_pos.2 hM)
    · rwa [← e'] at k_leq_R_bound
  · obtain ⟨-, -, x, m, t', e⟩ := hψ _ (mem_ball_zero_iff.2 (h2.trans (r1.trans_le (min_le_left _ _))))
    have := m _ y (fun j => (neg_lt_neg (r1.trans_le (min_le_right _ _))).trans (h1 j)) ((coprimality_of_Z_up property_N h₀ hξ t' _ y).2 (by
      rwa [Prod.mk_add_mk, add_zero, zero_add]))
    rw [e] at this
    have e1 : (fun j => (Real.exp (Real.pi * r / M) : ℂ) * root_of_unity_map ζ (Fin.castAdd k j)) =
        fun j => matrix_quadratic_form_bounds.ex ((P M r ζ).1 j / (2 * M)) := funext fun j => by
      simp only [matrix_quadratic_form_bounds.ex, root_of_unity_map, P]
      rw [ofReal_exp, ← exp_add, sub_div, mul_div_cancel_left₀ _ (galois_analytic_division_framework hM)]
      congr 1
      push_cast
      linear_combination (Real.pi * r / M : ℂ) * I_mul_I
    have e2 : (fun i => theta_log_map (root_of_unity_map ζ (Fin.natAdd a.m i))) = (P M r ζ).2 := funext fun i => by
      simpa only [P, root_of_unity_map, sub_add_cancel] using (inverse_exp_shift_near_identity (((norm_le_pi_norm _ i).trans h2.le).trans r2)).1
    rw [← e1, ← e2] at this
    exact this

theorem neighborhood_property_at_x0 (sl : local_uniqueness_decomposition) (B : ℝ) : ∃ s ∈ 𝓝[D.X] x₀, direct_sum_decomposition θ (separable_element a B s) := by
  obtain ⟨k, ξ, hξ, s1, O, hO, s2⟩ := sl D a x₀ h₀
  replace s1 : ∀ O ∈ 𝓝 0, {x | ∃ p ∈ O, is_fixed_point_condition D (G a ξ p) x₀ x} ∈ 𝓝[D.X] x₀ := s1
  replace s2 : ∀ p ∈ O, ∀ p' ∈ O, ∀ x, is_fixed_point_condition D (G a ξ p) x₀ x → is_fixed_point_condition D (G a ξ p') x₀ x → p = p' := s2
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨r₁, height_zero_real, hr⟩ := local_holomorphic_extension_existence property_N h₀ hξ jet_universe_contains_special_set hM eta_pos analytic entropy_bound_m
  obtain ⟨r, height_zero_real, r1⟩ := exists_between (lt_min height_zero_real (lt_min δ0 (by norm_num : (0 : ℝ) < 1 / 4)))
  rw [lt_min_iff, lt_min_iff] at r1
  obtain ⟨F, solve_linear_system, zmod_two⟩ := hr r height_zero_real r1.1 r1.2.2.le
  obtain ⟨c, c1, hc⟩ := uniform_bound_on_scaled_sum (a := a) hM B
  clear hr entropy_bound_m analytic sl
  have component_x := G_is_in_domain a property_N h₀ hξ
  refine ⟨_, s1 _ (ball_mem_nhds 0 height_zero_real), a.m + k, Fin k, inferInstance, x₀, fun ζ => G a ξ (P M r ζ),
    delta_to_real_matrix a ℂ ∘ₗ ((2 * M : ℂ) • LinearMap.funLeft ℂ ℂ (Fin.castAdd k)), LinearMap.funLeft ℂ ℂ (Fin.natAdd a.m),
    {ζ | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r ∧
    (∃ x, is_fixed_point_condition D (G a ξ ((-fun j => I * (t j : ℂ), 0) + P M r ζ)) x₀ x) ∧ is_fixed_point_condition D (G a ξ (P M r ζ)) x₀ (scaled_y0 (G a ξ (P M r ζ)) x₀) ∧
      ‖scaled_y0 (G a ξ (P M r ζ)) x₀ + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}, c, F, ⟨h₀, ⟨fun ζ h i => ?_, fun ζ h i => h _⟩,
    fun _ _ ζ h => G_measurable_or_analytic a ξ (P_preserves_subalgebra_membership M r h).1 (P_preserves_subalgebra_membership M r h).2, fun _ => component_x _, fun ζ s h => ?_, fun ζ ⟨t, ht, e, _, w, b⟩ => ?_,
    fun p ⟨t, ht, e, ⟨x, u⟩, w, _⟩ => ?_, fun q hq => solve_linear_system q (closure_mono (Set.image_mono ?_) hq)⟩, fun y ⟨t, ht, x, ⟨p, m, u⟩, w, b⟩ => ?_⟩
  · rw [LinearMap.comp_apply, linear_combination_map_apply_linear_combination_adjoint, Finset.sum_apply]
    exact sum_mem fun l _ => mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ M)) (h _)) (intCast_mem _ _)
  · rw [P_additive_on_kernel M r ζ (congrFun h), g_additive_in_gamma a ξ property_N, exponential_linearity]
    rfl
  · obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, -⟩ := box hM e height_zero_real r1.2.2.le ht
    exact ⟨fun j => ⟨(bound_iterated j).1, (bound_iterated j).2.trans (by linarith)⟩, fun i => (card_le_two_pow_T i).trans c1, hc _ t _ k_leq_R_bound b, w⟩
  · have ev : ∀ᶠ ζ in 𝓝 p, ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r :=
      (continuous_const.add (map_P_is_continuous M r)).norm.continuousAt.eventually_lt continuousAt_const e
    exact ev.mono fun ζ e' => ⟨fun w' => map_P_is_injective r hM (add_left_cancel (s2 _ (hδ (mem_ball_zero_iff.2 (e'.trans r1.2.1))) _
      (hδ (mem_ball_zero_iff.2 (e.trans r1.2.1))) x ((coprimality_of_Z_up property_N h₀ hξ w' _ x).1 ((coprimality_of_Z_up property_N h₀ hξ w _ x).2 u)) u)),
      fun y => zmod_two _ _ (box hM e' height_zero_real r1.2.2.le ht).2.2.2 (Z_satisfies_relation hM e').2⟩
  · exact fun ζ ⟨t, ht, e, _⟩ => ⟨fun j => ((box hM e height_zero_real r1.2.2.le ht).1 j).1, (Z_satisfies_relation hM e).2⟩
  · obtain ⟨ζ, e⟩ := map_P_is_surjective r hM ((fun j => I * (t j : ℂ), 0) + p)
    have e' : (-fun j => I * (t j : ℂ), 0) + P M r ζ = p := by
      rw [e]; exact Prod.ext (neg_add_cancel_left _ _) (by simp)
    have w' := (coprimality_of_Z_up property_N h₀ hξ u _ y).1 w
    rw [← e] at w'
    have f := eq_scaled_up property_N h₀ (component_x _) w'
    exact ⟨ζ, ⟨t, ht, by rw [e']; exact mem_ball_zero_iff.1 m, ⟨x, by rw [e']; exact u⟩, by rwa [f], by rwa [f]⟩, f⟩

omit h₀ eta_pos analytic entropy_bound_m in
theorem finite_cover_by_property_sets (sl : local_uniqueness_decomposition) (extract_witness_from_existential_bounded_field_degree_framework : orbit_boundedness) (entropy_bound_m : orbit_growth_bound) (h3 : 3 ∣ M) {𝒯} (b : D.Base M θ 𝒯) (a : D.cone_data_approximation_admissibility) : ∃ (n : Type) (_ : Fintype n)
    (𝔊 : n → Set (vec_2 D.n ℝ)), (∀ i, direct_sum_decomposition θ (𝔊 i)) ∧ ∀ y ∈ a.set, ∃ i, y ∈ 𝔊 i := by
  obtain ⟨B, hB⟩ := extract_witness_from_existential_bounded_field_degree_framework D a
  choose s s1 s2 using fun x (hx : x ∈ a.K) => show ∃ s ∈ 𝓝[a.K] x, direct_sum_decomposition θ (separable_element a B s) by
    obtain ⟨η, eta_pos, Θ, analytic, m⟩ := entropy_bound_m D M κ θ 𝒯 hM h3 b a x hx
    obtain ⟨s, hs, h⟩ := neighborhood_property_at_x0 property_N (a.annihilator_is_zero.2 hx) jet_universe_contains_special_set hM eta_pos analytic m sl B
    exact ⟨s, nhdsWithin_mono _ a.annihilator_is_zero.2 hs, h⟩
  obtain ⟨T, hT⟩ := a.annihilator_is_zero.1.elim_nhdsWithin_subcover' s s1
  refine ⟨T, inferInstance, fun x => separable_element a B (s x.1 x.1.2), fun x => s2 _ _, fun y hy => ?_⟩
  obtain ⟨t, ht, x, m, w⟩ := hB hy
  obtain ⟨i, hi, m'⟩ := Set.mem_iUnion₂.1 (hT m)
  exact ⟨⟨i, hi⟩, t, ht, x, m', w⟩
end fast_growing_bounds_algebraic.F.differential_matrix_data
