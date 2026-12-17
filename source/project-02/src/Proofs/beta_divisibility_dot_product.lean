import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace prop_multi_hyp_to_holds
open AlgebraicGeometry CategoryTheory

theorem beta_divisibility_monotone {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : norm_structure_extended_scheme_height_properties β) {M M' : ℕ+}
    (h : M ∣ M') {x : L} (hx : x ∈ β M) : x ∈ β M' := by
  obtain ⟨k, rfl⟩ := h
  exact hβ.mono M k hx

theorem beta_sum_bound {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : norm_structure_extended_scheme_height_properties β) (K : ℕ+) :
    ∀ (n : ℕ) (x : Fin n → L), (∀ l, x l ∈ β K) → ∑ l, x l ∈ β ((2 * K) ^ n)
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero]
    rcases hβ.total 0 with h | h
    · exact h
    · simpa using h
  | n + 1, x, hx => by
    rw [Fin.sum_univ_succ, pow_succ']
    exact hβ.add K _ (x 0) (hx 0) _ (beta_sum_bound hβ K n (fun l => x l.succ) fun l => hx l.succ)

theorem valuation_additive_on_ideal {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    (p : Spec (.of L) ⟶ X) {n : ℕ} (x y : Fin n → X.functionField) (variable_radius_two zy : Fin n → L)
    (hx : ∀ l, stalk_eval_at_point p (x l) (variable_radius_two l)) (hy : ∀ l, stalk_eval_at_point p (y l) (zy l)) :
    stalk_eval_at_point p (∑ l, x l * y l) (∑ l, variable_radius_two l * zy l) := by
  choose a ha ha' using hx
  choose b hb hb' using hy
  refine ⟨∑ l, a l * b l, ?_, ?_⟩
  · simp [map_sum, map_mul, ha, hb]
  · simp [map_sum, map_mul, ha', hb']

end prop_multi_hyp_to_holds

open AlgebraicGeometry CategoryTheory prop_multi_hyp_to_holds

theorem prop_multi_hyp_to_holds : six_hypotheses_to_ultraproduct_and_double_cover := by
  intro _ gaussian_theta_chain intro_param_4 h_core_indexed _ h_identity_fixes_period product_applied Φ ι κ _ _ W V U S S' intro_hyp_6 h_continuity h_surj_5 h_obtained_4
  have h_frobenius_defect_eq : ∀ i j f, ∃ (n : ℕ) (a g' : Fin n → Φ.X.functionField),
      (f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i) →
      (∀ l, is_expressible_over_set (U j) (a l) ∧ ∃ g : Γ(Φ.T, V i), equivariant_lift_condition Φ.π g (g' l)) ∧
        f = ∑ l, a l * g' l := by
    intro i j f
    by_cases h : f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i
    · obtain ⟨n, a, g', g, hg, hf⟩ := product_applied Φ.X Φ.T Φ.π Φ.b (U j) (V i) f (h_obtained_4 i j).1
        (h_surj_5 i).2.1 h.2 ((h_obtained_4 i j).2.2 f h.1)
      exact ⟨n, a, g', fun _ => ⟨fun l => ⟨(hg l).1, g l, (hg l).2⟩, hf⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun h' => absurd h' h⟩
  choose len coef pull hP using h_frobenius_defect_eq
  let D : ι → κ → Set Φ.X.functionField := fun i j =>
    {f | f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i}
  have hD : ∀ i j, (D i j).Finite := fun i j => (h_obtained_4 i j).2.1.subset fun _ hf => hf.1
  let A : κ → Set Φ.X.functionField := fun j => ⋃ i, ⋃ f ∈ D i j, Set.range (coef i j f)
  let G : ι → Set Φ.X.functionField := fun i => ⋃ j, ⋃ f ∈ D i j, Set.range (pull i j f)
  have hA : ∀ j, (A j).Finite ∧ ∀ a ∈ A j, is_expressible_over_set (U j) a := by
    refine fun j => ⟨Set.finite_iUnion fun i => (hD i j).biUnion fun f _ => Set.finite_range _,
      fun a ha => ?_⟩
    simp only [A, Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨i, f, hf, l, rfl⟩ := ha
    exact ((hP i j f hf).1 l).1
  have hG : ∀ i, (G i).Finite ∧ ∀ g ∈ G i, is_expressible_over_set (W i) g := by
    refine fun i => ⟨Set.finite_iUnion fun j => (hD i j).biUnion fun f _ => Set.finite_range _,
      fun a ha => ?_⟩
    simp only [G, Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨j, f, hf, l, rfl⟩ := ha
    obtain ⟨g, h, hh⟩ := ((hP i j f hf).1 l).2
    intro z hz
    rw [← hh]
    exact ((gaussian_theta_chain Φ.X).2.2 _ h _ z ((h_surj_5 i).1 hz)).1
  obtain ⟨h_bdd_above_4, h_bdd_above_3⟩ : BddAbove (⋃ i, ⋃ j, len i j '' D i j) :=
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => (hD i j).image _).bddAbove
  obtain ⟨height_bound_implications, hN1⟩ := h_identity_fixes_period Φ.X (Φ.π ≫ Φ.b) ι W (fun i => S i ∪ G i) intro_hyp_6 fun i =>
    ⟨(h_surj_5 i).2.2.1.union (hG i).1, fun f hf => hf.elim ((h_surj_5 i).2.2.2 f) ((hG i).2 f)⟩
  obtain ⟨N2, hN2⟩ := h_identity_fixes_period Φ.X (Φ.π ≫ Φ.b) κ U A h_continuity hA
  refine ⟨height_bound_implications * N2 * (2 * (height_bound_implications * N2 * (height_bound_implications * N2))) ^ h_bdd_above_4, fun E _ p β hβ => ?_⟩
  obtain ⟨i, hpi, hpS⟩ := hN1 E p β hβ
  have h_dvd_self : height_bound_implications ∣ height_bound_implications * N2 * (2 * (height_bound_implications * N2 * (height_bound_implications * N2))) ^ h_bdd_above_4 :=
    (dvd_mul_right height_bound_implications N2).trans (dvd_mul_right _ _)
  refine ⟨i, ⟨hpi, fun f hf => ?_⟩, fun L _ σ q β' hβ' hmaps hq => ?_⟩
  · obtain ⟨z, hz, frame_derivative_formula⟩ := hpS f (Or.inl hf)
    exact ⟨z, beta_divisibility_monotone hβ h_dvd_self hz, frame_derivative_formula⟩
  obtain ⟨j, q_pow_ne_zero, h_coeff_bounded⟩ := hN2 L q β' hβ'
  have hpV : derivative_region p ∈ Φ.π ⁻¹ᵁ V i := (h_surj_5 i).1 hpi
  have hqV : derivative_region q ∈ Φ.π ⁻¹ᵁ V i := by
    have e1 : derivative_region (q ≫ Φ.π) = derivative_region (spec σ ≫ p ≫ Φ.π) := by rw [hq]
    have e2 : derivative_region (q ≫ Φ.π) = Φ.π (derivative_region q) := rfl
    have eval_one_neg_three_sum_twelve : derivative_region (spec σ ≫ p ≫ Φ.π) = Φ.π (derivative_region (spec σ ≫ p)) := rfl
    have eval_one_plus_three_sum_twelve : derivative_region (spec σ ≫ p) = derivative_region p := ((intro_param_4 Φ.X E p).2.2 L σ).1
    show Φ.π (derivative_region q) ∈ V i
    rw [← e2, e1, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve]
    exact hpV
  refine ⟨j, q_pow_ne_zero, fun f hf => ?_⟩
  have nat_degree_eq_d : f ∈ D i j := ⟨hf, ((genericPoint_spec Φ.X).mem_open_set_iff
    (U j ⊓ Φ.π ⁻¹ᵁ V i).isOpen).2 ⟨derivative_region q, trivial, q_pow_ne_zero, hqV⟩⟩
  obtain ⟨hreg, hfeq⟩ := hP i j f nat_degree_eq_d
  have ha : ∀ l, ∃ z ∈ β' N2, stalk_eval_at_point q (coef i j f l) z := fun l =>
    h_coeff_bounded _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨f, nat_degree_eq_d, Set.mem_range_self l⟩⟩)
  have hg : ∀ l, ∃ z ∈ β' height_bound_implications, stalk_eval_at_point q (pull i j f l) z := by
    intro l
    obtain ⟨z, hz, frame_derivative_formula⟩ := hpS _ (Or.inr
      (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨f, nat_degree_eq_d, Set.mem_range_self l⟩⟩))
    obtain ⟨g, h, hh⟩ := (hreg l).2
    refine ⟨σ z, hmaps height_bound_implications hz, ?_⟩
    rw [← hh] at frame_derivative_formula ⊢
    have s1 := ((intro_param_4 Φ.X E p).2.1 _ h _ z hpV).1 frame_derivative_formula
    rw [Scheme.Hom.app_eq_appLE] at s1
    have s2 := (((h_core_indexed Φ.X _ E).1 p).2.2 Φ.T Φ.π (V i) le_rfl g z hpV).1 s1
    have main_theorem_chain_2_main_implication_chains := (((h_core_indexed Φ.T (V i) E).1 (p ≫ Φ.π)).2.1 L σ g z s2)
    rw [← hq] at main_theorem_chain_2_main_implication_chains
    have main_theorem_chain_3_main_implication_chains := (((h_core_indexed Φ.X _ L).1 q).2.2 Φ.T Φ.π (V i) le_rfl g (σ z) hqV).2 main_theorem_chain_2_main_implication_chains
    rw [← Scheme.Hom.app_eq_appLE] at main_theorem_chain_3_main_implication_chains
    exact ((intro_param_4 Φ.X L q).2.1 _ h _ _ hqV).2 main_theorem_chain_3_main_implication_chains
  choose complex_norm_bound hza hva using ha
  choose choose_approximation_element_filtration_pair_tov_chain h_z_pow_mem injective_power_product using hg
  have frame_derivative_formula := valuation_additive_on_ideal q _ _ _ _ hva injective_power_product
  rw [← hfeq] at frame_derivative_formula
  refine ⟨∑ l, complex_norm_bound l * choose_approximation_element_filtration_pair_tov_chain l, ?_, frame_derivative_formula⟩
  have hlen : len i j f ≤ h_bdd_above_4 :=
    h_bdd_above_3 (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ⟨f, nat_degree_eq_d, rfl⟩⟩⟩)
  refine beta_divisibility_monotone hβ' ((pow_dvd_pow _ hlen).trans (dvd_mul_left _ _))
    (beta_sum_bound hβ' _ _ _ fun l => hβ'.mul _ _ _ ?_ _ ?_)
  · exact beta_divisibility_monotone hβ' (dvd_mul_left N2 height_bound_implications) (hza l)
  · exact beta_divisibility_monotone hβ' (dvd_mul_right height_bound_implications N2) (h_z_pow_mem l)

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
