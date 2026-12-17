import Proofs.shift_compat_discriminant

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem not_isomorphic_to_polynomial_ring (product_gaussian_measure : subalgebra_genus_properties) {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations ℂ g} (hg : 0 < g) (hC : C.good_hypotheses)
    (hn : IsIntegrallyClosed C.ring) : ¬ C.axiomatic_witness_structure := by
  rintro ⟨T, hT, house_pow_le_pow_house⟩
  have hr_intro := product_gaussian_measure.1 g C hC
  obtain ⟨B, -, hB, -, -, -, hBA⟩ := (product_gaussian_measure.2 C.ring g hr_intro).2.2.2
  have hint : IsIntegral C.ring T :=
    IsIntegral.of_pow (n := 2 * g) (by omega) (isIntegral_algebraMap (x := (⟨_, house_pow_le_pow_house _ le_rfl⟩ : C.ring)))
  have hmem : T ∈ C.ring := hBA.1 hn ▸ (hB T).2 ⟨hint, _, house_pow_le_pow_house _ le_rfl, pow_ne_zero _ hT.map_ne_zero_2,
    pow_succ T (2 * g) ▸ house_pow_le_pow_house _ (Nat.le_succ _)⟩
  have hempty : {j : ℕ | ∀ y ∈ C.ring, y.order ≠ -j} = ∅ := eq_empty_of_forall_notMem fun j hj =>
    hj _ (pow_mem hmem j) (by simpa using (hT.pow j).hahn_order_preserved)
  have h := hr_intro.2
  rw [hempty, encard_empty] at h
  exact hg.ne (Nat.cast_injective (R := ℕ∞) h)

theorem auxiliary_prop_implies_bogomolov_main : aux_prop_2 := by
  intro cl product_gaussian_measure pf mm product_at_index_definition level_weight g R _ _ _ _ C hg hC hs
  have hd : (4 * g + 3) + 2 + 1 = 2 * g + (2 * g + 6) := by ring
  obtain ⟨a, h, hh, cone_satisfaction⟩ := product_at_index_definition g (2 * g + 6) ((4 * g + 3) + 2) R C hC hs le_rfl hd
  refine ⟨h, hh, fun n X _ U ρ ψ θ hρ h_main_hyp hU infimum_related_value => ?_⟩
  have complex_sign_to_zmod2 : ∀ x, (C.map (ρ x)).good_hypotheses := fun x => ((cl g R C hC).2.2.2.2 ℂ (ρ x)).1
  obtain ⟨y, hy₁, hy₂, -, hy⟩ := pf g (2 * g + 6) ((4 * g + 3) + 2) X continuousSubalgebra C.cardinality_delta_norm_bounds
    (fun x => C.map (ρ x)) (fun _ j => a j) (fun _ => 0) (by omega) (by omega) hd (fun x => ⟨complex_sign_to_zmod2 x, rfl⟩)
    (fun j w => hρ (C.c j w)) (fun _ => continuous_const) fun _ => continuous_const
  have h_swap_eq_sum : ∀ x (φ f : (C.map (ρ x)).ring), φ.1 = shift (C.map (ρ x)) (2 * g + 6) (fun j => a j) →
      f.1 = (C.map (ρ x)).f (2 * g + 6 + 1) → quadratic_extension_data φ f (y x) := fun x φ f hφ hf =>
    (hy x φ f hφ (hf.trans (shift_zero_is_id _ _).symm) _).2 rfl
  have hyg : ∀ x, (y x).good_function_structure_probabilistic_independence_bounds := fun x => by
    obtain ⟨φ, hφ, -⟩ := cl.existence_shifted_curve (complex_sign_to_zmod2 x) (k := 2 * g + 6) (by omega) fun j => a j
    obtain ⟨f, hf, -⟩ := cl.existence_shifted_curve (complex_sign_to_zmod2 x) (k := 2 * g + 6 + 1) (by omega) 0
    exact cone_satisfaction (ρ x) φ f (y x) (h_main_hyp x) hφ (h_swap_eq_sum x φ f hφ (hf.trans (shift_zero_is_id _ _)))
  refine level_weight n (2 * g + 6) (4 * g + 3) X U y ψ θ (by omega) (by omega) hU
    ((continuous_pi hy₁).prodMk (continuous_pi hy₂)) hyg fun σ hσ => ?_
  have hmm := fun N e C' hm hb => mm g (2 * g + 6) ((4 * g + 3) + 2) N e ((fun x => C.map (ρ x)) ∘ σ) C'
    (fun j => a j) (y ∘ σ) (by omega) hd hm hb fun s => ⟨complex_sign_to_zmod2 _, hyg _, h_swap_eq_sum _⟩
  obtain ⟨⟨N, e, C', hm, hb, hψ, hθ⟩, h_theta_2⟩ := infimum_related_value σ hσ
  constructor
  · obtain ⟨u, hu, hc, hn⟩ := hmm N e C' hm hb
    exact ⟨N, -e, u, hu, hc, by simpa using hψ, fun he h₀ => hθ (neg_eq_zero.1 he) (hn.1 h₀)⟩
  · intro h₀
    obtain ⟨N, C', hm, hn⟩ := h_theta_2 h₀
    obtain ⟨r, hr, -, frame_derivative_formula, -⟩ := hm.2
    obtain ⟨u, hu, hc, hn'⟩ := hmm N 0 C' hm
      (not_isomorphic_to_polynomial_ring product_gaussian_measure hg (frame_derivative_formula 0 (mem_ball_self hr)).2 hn)
    exact ⟨N, u, by simpa using hu, hc, hn'.2 hn⟩

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
