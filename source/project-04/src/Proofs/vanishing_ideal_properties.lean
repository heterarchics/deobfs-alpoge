import Proofs.valuation_ring_extension

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.derivation_vanishing_ideal
open MvPolynomial IntermediateField special_subvariety_dynamical_conjectures Set derivation_approximation_framework.span_relation_weighted_sum_generators
variable {k : Type} [Field k] {N : ℕ}

theorem encard_union_bounded_by_card_times_bound {α β : Type} {s : Set α} (hs : s.Finite) (f : α → Set β) (b : ℕ∞) (h : ∀ i ∈ s, (f i).encard ≤ b) : (⋃ i ∈ s, f i).encard ≤ s.encard * b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert ha _ ih =>
    rw [biUnion_insert, encard_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (encard_union_le _ _).trans (add_le_add (h _ (mem_insert _ _)) (ih fun i hi => h i (mem_insert_of_mem _ hi)))

def vanishing_ideal_derivation_vanishing_ideal (Z : Set (Fin N → k)) : Ideal (MvPolynomial (Fin N) k) := ⨅ x ∈ Z, RingHom.ker (eval x)
theorem vanishing_ideal_iff_eval {Z : Set (Fin N → k)} {P : MvPolynomial (Fin N) k} : P ∈ vanishing_ideal_derivation_vanishing_ideal Z ↔ ∀ x ∈ Z, eval x P = 0 := by
  simp only [vanishing_ideal_derivation_vanishing_ideal, Ideal.mem_iInf, RingHom.mem_ker]
theorem vanishing_ideal_is_prime_derivation_vanishing_ideal {X Z : Set (Fin N → k)} (h : is_prime_variety X Z) : (vanishing_ideal_derivation_vanishing_ideal Z).IsPrime := by
  refine ⟨fun e => ?_, fun {A B} q => ?_⟩
  · obtain ⟨x, hx⟩ := h.2.1
    simpa using vanishing_ideal_iff_eval.1 ((Ideal.eq_top_iff_one _).1 e) x hx
  · simpa only [vanishing_ideal_iff_eval] using h.2.2 A B (vanishing_ideal_iff_eval.1 q)
theorem vanishing_ideal_height_le_N {X Z : Set (Fin N → k)} (h : is_prime_variety X Z) : (vanishing_ideal_derivation_vanishing_ideal Z).height ≤ N := by
  have := Ideal.height_le_ringKrullDim_of_ne_top (vanishing_ideal_is_prime_derivation_vanishing_ideal h).ne_top
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact WithBot.coe_le_coe.1 this
theorem Z_subset_X {X Z : Set (Fin N → k)} (h : is_prime_variety X Z) : Z ⊆ X := by
  obtain ⟨T, rfl⟩ := h.1
  exact fun _ hx => hx.1
theorem monotone_fiber_count_bounds {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : span_relation_weighted_sum_generators.main_sieve_estimate δ X) : span_relation_weighted_sum_generators.main_sieve_estimate δ' X := c.imp fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩
theorem monotone_derivation_vanishing_ideal_3 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation δ X) : span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation δ' X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5⟩ := c
  refine ⟨L, inferInstance, inferInstance, ξ, fun i => if q : i.1 < δ then a ⟨i, q⟩ else 0, b, W, h1, fun i => ?_, h3.trans h, h4.trans (le_antisymm ?_ ?_), h5⟩
  · by_cases q : i.1 < δ
    · simpa only [q, dite_true] using (h2 _).trans h
    · simp [q]
  · refine adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨i, i.2.trans_le h⟩, ?_⟩)
    simp only [i.2, dite_true]
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    by_cases q : i.1 < δ
    · simp only [q, dite_true]
      exact subset_adjoin k _ ⟨⟨i, q⟩, rfl⟩
    · simp only [q, dite_false, map_zero, zero_div]
      exact zero_mem _

theorem ite_one_zero (μ : ℕ → ℕ) (Q : Set k → Prop)
    (comp : ∀ δ, ∃ B : ℕ, ∀ X : Set (Fin N → k), span_relation_weighted_sum_generators.main_sieve_estimate δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ span_relation_weighted_sum_generators.main_sieve_estimate B Z)
    (teichm_ller_lift : ∀ δ, ∃ B : ℕ, ∀ K, Q K → ∀ X : Set (Fin N → k), span_relation_weighted_sum_generators.main_sieve_estimate δ X → span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation δ X → ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧
      ∀ x ∈ span_relation_weighted_sum_generators.morphism_group K X, eval x P = 0) (n : ℕ) : ∀ δ, ∃ B : ℕ, ∀ K, Q K → ∀ X : Set (Fin N → k), span_relation_weighted_sum_generators.main_sieve_estimate δ X → (∀ Z, is_prime_variety X Z → (N : ℕ∞) < (vanishing_ideal_derivation_vanishing_ideal Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ span_relation_weighted_sum_generators.morphism_group K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ ∃ e ≤ B, span_relation_weighted_sum_generators.main_sieve_estimate e Z ∧ ¬ span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation (μ e) Z := by
  induction n with
  | zero =>
    intro δ
    obtain ⟨B, hB⟩ := comp δ
    refine ⟨B, fun K _ X c h => ?_⟩
    obtain ⟨𝒵, h1, h2, h3⟩ := hB X c
    refine ⟨𝒵, h1, fun x hx => h2.ge hx.1, fun Z morphism_evaluation_at_points => ((h Z (h3 Z morphism_evaluation_at_points).1).not_ge ?_).elim⟩
    simpa using vanishing_ideal_height_le_N (h3 Z morphism_evaluation_at_points).1
  | succ n ih =>
    intro δ
    obtain ⟨B₁, h₁⟩ := comp δ
    obtain ⟨B₂, h₂⟩ := teichm_ller_lift (max B₁ (μ B₁))
    obtain ⟨B₃, h₃⟩ := ih (max B₁ B₂)
    refine ⟨B₁ * (B₃ + 1) + (B₁ + B₃), fun K hK X c h => ?_⟩
    obtain ⟨𝒵, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := h₁ X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ (B₃ + 1 : ℕ) ∧ span_relation_weighted_sum_generators.morphism_group K Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, is_prime_variety X Y ∧ ∃ e ≤ B₁ + B₃, span_relation_weighted_sum_generators.main_sieve_estimate e Y ∧ ¬ span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation (μ e) Y := fun Z morphism_evaluation_at_points => by
      obtain ⟨iZ, int_to_complex_embedding_multivariate_system_framework⟩ := power_p_minus_one_in_closure Z morphism_evaluation_at_points
      by_cases q : span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation (μ B₁) Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, two_pow_le_ack_three⟩ := h₂ K hK Z (monotone_fiber_count_bounds (le_max_left _ _) int_to_complex_embedding_multivariate_system_framework) (monotone_derivation_vanishing_ideal_3 (le_max_right _ _) q)
        obtain ⟨𝒴, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := h₃ K hK {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := int_to_complex_embedding_multivariate_system_framework
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1.trans (le_max_right _ _), fun A hA => (hT A hA).trans (le_max_left _ _)⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := vanishing_ideal_is_prime_derivation_vanishing_ideal iZ
            have := vanishing_ideal_is_prime_derivation_vanishing_ideal iY
            have lt : vanishing_ideal_derivation_vanishing_ideal Z < vanishing_ideal_derivation_vanishing_ideal Y := ⟨fun A hA => vanishing_ideal_iff_eval.2 fun y hy => vanishing_ideal_iff_eval.1 hA y (Z_subset_X iY hy).1,
              fun le => p2 (vanishing_ideal_iff_eval.1 (le (vanishing_ideal_iff_eval.2 fun y hy => (Z_subset_X iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        refine ⟨𝒴, parameter_y_at_least_one.trans (Nat.cast_le.2 B₃.le_succ), fun y hy => y2 ⟨⟨hy.1, two_pow_le_ack_three y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, e, he, discriminant_coeff, aux_expression⟩ := h_zero_set_cover Y hY
        refine ⟨⟨?_, iY.2⟩, e, he.trans (Nat.le_add_left _ _), discriminant_coeff, aux_expression⟩
        obtain ⟨T, -, hT⟩ := discriminant_coeff
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨Z_subset_X iZ (Z_subset_X iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 B₃.succ_pos, fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, B₁, Nat.le_add_right _ _, int_to_complex_embedding_multivariate_system_framework, q⟩
    choose! f f1 f2 parametric_hypotheses_imply_cardinality_bound using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (encard_union_bounded_by_card_times_bound (finite_of_encard_le_coe derivation_pair_in_closure) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' derivation_pair_in_closure le_rfl).trans ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · obtain ⟨Z, morphism_evaluation_at_points, x_left_var⟩ := total_scale.ge hx.1
      obtain ⟨Y, hY, combined_right_adjustment⟩ := f2 Z morphism_evaluation_at_points ⟨x_left_var, hx.2⟩
      exact ⟨Y, mem_biUnion morphism_evaluation_at_points hY, combined_right_adjustment⟩
    · obtain ⟨Z, morphism_evaluation_at_points, hY⟩ := mem_iUnion₂.1 hY
      obtain ⟨iY, e, he, q⟩ := parametric_hypotheses_imply_cardinality_bound Z morphism_evaluation_at_points Y hY
      exact ⟨iY, e, he.trans (Nat.le_add_left _ _), q⟩

theorem implication_chain_a_holds_derivation_vanishing_ideal : derivation_approximation_framework.prop_implication_chain_a_derivation_approximation_framework := by
  intro comp teichm_ller_lift μ k _ _ _ N δ d
  obtain ⟨B, hB⟩ := ite_one_zero μ (fun K => ∃ t : Set k, AlgebraicIndepOn ℚ id t ∧ ∃ K' : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K' ≤ d ∧ K = K') (comp k N)
    (fun δ => (teichm_ller_lift k N δ d).imp fun B hB K ⟨t, ht, K', hK, e⟩ => e ▸ hB t ht K' hK) (N + 1) δ
  exact ⟨B, fun t ht K hK X c => hB K ⟨t, ht, K, hK, rfl⟩ X c fun Z _ => (Nat.cast_lt.2 N.lt_succ_self).trans_le le_add_self⟩

end derivation_approximation_framework.derivation_vanishing_ideal
