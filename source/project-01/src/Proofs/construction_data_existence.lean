import Proofs.local_analytic_factorization
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem existence_of_construction_data_under_extended_hypothesis : extended_hypothesis_bundle → ∀ N n d : ℕ, ∃ u u' : ℕ,
    induction_on_construction fun σ J _ _ _ D => σ.N = N → σ.n = n → σ.d = d → approx_def.growth_estimate J u u' D.ϑ := by
  intro o N n d
  obtain ⟨B, e, e_base_sequence, hB⟩ := o.homogeneous_poly_estimates n N d
  refine ⟨e, 2, ?_⟩
  rintro σ J J' _ _ D hD rfl rfl rfl
  obtain ⟨C, C0, hC⟩ := o.up_map_composition σ.n σ.r D.m D.𝒢
  refine ⟨C * B, fun p U G G' P hc G₁ g f₁ component_2 hg y hy j v R ρ good_pair_condition_algebraic_independence_heights_3 product_triple_homomorphism hR hρ => ?_⟩
  have cross_ratio_field : 0 ≤ R := zero_le_one.trans good_pair_condition_algebraic_independence_heights_3
  rcases product_triple_homomorphism.eq_or_lt with rfl | product_triple_homomorphism
  · rcases j with _ | j
    · rw [Subsingleton.elim v ![]]
      simp
    · rw [zero_pow (by omega), mul_zero]
      positivity
  have h := fun t ht => hD (G' t) (o.zeta_theta_valuation_subring _ _ _ _ 0 0 J' U G' hc.top t ht)
  have pj : ∀ t ∈ U, projection_structure_step_filtration_projection σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht => (h t ht).1
  obtain ⟨X₀, ε₀, -⟩ := o.zeta_theta_valuation_subring _ _ _ _ 0 0 J U G₁ f₁ y hy
  have ex : ∀ t, ∃ (X : compact_riemannian_manifold_data σ.n) (ε : X.M → sq_matrix σ.N), t ∈ U → projection_structure_step_filtration_projection σ.d (G₁ t) X ε := fun t => by
    by_cases ht : t ∈ U
    · exact (o.zeta_theta_valuation_subring _ _ _ _ 0 0 J U G₁ f₁ t ht).imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨X₀, ε₀, fun h => (ht h).elim⟩
  choose X ε₁ h_epsilon_2 using ex
  choose μ hμ using fun i => (o.Box_g6_eval.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj y hy (v i)).1
  choose ν hν using fun i => (o.Box_g6_eval.2 _ _ _ _ 0 0 J U G₁ X ε₁ f₁ h_epsilon_2 y hy (v i)).1
  obtain ⟨b, -, ι, fr, -, h_threshold_pos⟩ := (h y hy).2.1 _ rfl
  obtain ⟨ψ, mp, fiber_over_set⟩ := o.state_sequence_bound σ J J' (G y) (G' y) (P y) _ _ (hc.patch y hy) (pj y hy) (G₁ y) (X y) (ε₁ y) (g y) _ (h_epsilon_2 y hy)
    (hg y hy).1 (hg y hy).2 ((h y hy).2.2 (G y) (P y) (hc.patch y hy)).1
  obtain ⟨O, measurable_option_wrap, -, Φ, μ', mt, cyclic_triplet_cost, -⟩ := o.linear_dependence_coefficient_bound σ J J' D hD p U G G' P hc y hy
  have key := hC _ (X y) (D.K (G' y)) ψ _ _ b j μ ν (B * R ^ e / ρ ^ 2) fiber_over_set fr fun i => ⟨o.quaternionic_adjoin_extension σ J J' p U G G' P hc G₁ g f₁ component_2 hg
    y hy _ _ (X y) (ε₁ y) ψ (v i) (μ i) (ν i) (pj y hy) (h_epsilon_2 y hy) mp fiber_over_set.1 (hμ i) (hν i), by
      rw [← (o.linear_map_algebraic_identities _ _ D.𝒢 _ (D.K (G' y)) _ b fr _ (μ i) ((o.eval_subst_valuation _ _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt ⟨y, measurable_option_wrap⟩).2.1 (v i))
        ((o.Box_g6_eval.1 _ _ _ J' _ _ _ _ (pj y hy)).2.2 _ (hμ i)).1).2.1 (cyclic_triplet_cost y measurable_option_wrap (v i) _ (hμ i))]
      exact o.local_boundedness _ _ D.𝒢 _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt y measurable_option_wrap _ _ b fr (v i),
    hB J (G₁ y) _ (X y) (ε₁ y) (ν i) R ρ (h_epsilon_2 y hy) (hν i) good_pair_condition_algebraic_independence_heights_3 product_triple_homomorphism (fun m α => ⟨(hR m α).1, (hR m α).2 i⟩) hρ⟩
  have squared_norm_equals_ev_norm_sq : ∀ β : Fin (D.K (G' y)).rank_in_subset → ℂ, squared_norm_vector β = ‖ι (ev β)‖ ^ 2 := fun β => by
    rw [LinearIsometry.norm_map]
    exact (EuclideanSpace.norm_sq_eq (ev β)).symm
  have e0 : iterate_system D.ϑ G' P y ![] = ι (ev ((D.K (G' y)).mk_word b [] (D.Ω (G' y) (P y)))) :=
    (h_threshold_pos (P y) 0 _ (fun i => i.elim0) fun i => i.elim0).trans (by rw [List.ofFn_zero])
  have e1 : iterate_system D.ϑ G' P y v = _ := h_threshold_pos (P y) j _ μ hμ
  rw [squared_norm_equals_ev_norm_sq, squared_norm_equals_ev_norm_sq, ← e0, ← e1, ← mul_pow] at key
  have pair_two_eq_add := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key
  rw [← le_div_iff₀ (by positivity)]
  refine pair_two_eq_add.trans_eq ?_
  rw [← mul_div_assoc, div_pow, pow_mul, mul_assoc C, div_mul_eq_mul_div]

end ideal_saturation_main_theorems.spectral_sl2_analytic
