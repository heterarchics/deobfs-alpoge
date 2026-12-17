import Proofs.number_field_root_counting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.valuation_compatible_data
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem swap_commutes_with_map {L M : Type} [Field L] [Field M] (j : L →+* M) (H : L[X][X]) :
    swap (H.map (mapRingHom j)) = (swap H).map (mapRingHom j) := by
  induction H using Polynomial.induction_on' with
  | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
    | monomial m r => simp only [map_monomial, coe_mapRingHom, Bivariate.swap_monomial_monomial]

private theorem resultant_commutes_with_map_main_implication_chains {L M : Type} [Field L] [Field M] (j : L →+* M) (H : L[X][X]) (v : L) :
    ef (H.map (mapRingHom j)) (j v) = (ef H v).map j := by
  ext n
  simp [ef, eval_map]

private theorem cycle_depth_indicator {L : Type} [Field L] (j : L →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (H : L[X][X]) (v : L)
    (h : ∀ y ∈ matrix_factorization_consequence (H.map (mapRingHom j)) (j v), y ∈ j.range) :
    (ef H v).Splits ∧ ∀ r ∈ matrix_factorization_consequence H v, j r ∈ matrix_factorization_consequence (H.map (mapRingHom j)) (j v) := by
  unfold matrix_factorization_consequence at h ⊢
  rw [resultant_commutes_with_map_main_implication_chains] at h ⊢
  have hs : (ef H v).Splits := (IsAlgClosed.splits _).of_splits_map j fun a ha => h a (Multiset.mem_toFinset.2 ha)
  refine ⟨hs, fun r hr => ?_⟩
  rw [Multiset.mem_toFinset, hs.roots_map_of_injective j.injective]
  exact Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.1 hr)

theorem base_flat_property_holds : polynomial_lifting_with_boundedness := by
  intro G V n
  have main : ∀ V : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∃ Y : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ (L : Type) [Field L] (j : L →+* algebraic_closure_Q_galois_stabilizer_arithmetic), (∀ y ∈ Y, y ∈ j.range) →
      ∀ H : L[X][X], H.map (mapRingHom j) = G → ∀ v, j v ∈ V → fundamental_strip H n v := by
    induction n with
    | zero => exact fun V => ⟨∅, fun _ _ _ _ H _ v _ => iterated_splitting_base H v⟩
    | succ n ih =>
      intro V
      obtain ⟨Y, hY⟩ := ih (V.biUnion (matrix_factorization_consequence G) ∪ V.biUnion (matrix_factorization_consequence (swap G)))
      refine ⟨Y ∪ (V.biUnion (matrix_factorization_consequence G) ∪ V.biUnion (matrix_factorization_consequence (swap G))), fun L _ j hj H hH v ratio_le_sum_cross => ?_⟩
      have h_apply_14 : (swap H).map (mapRingHom j) = swap G := by rw [← swap_commutes_with_map, hH]
      have m₁ : ∀ y ∈ matrix_factorization_consequence G (j v), y ∈ V.biUnion (matrix_factorization_consequence G) ∪ V.biUnion (matrix_factorization_consequence (swap G)) := fun y hy =>
        mem_union_left _ (mem_biUnion.2 ⟨_, ratio_le_sum_cross, hy⟩)
      have m₂ : ∀ y ∈ matrix_factorization_consequence (swap G) (j v), y ∈ V.biUnion (matrix_factorization_consequence G) ∪ V.biUnion (matrix_factorization_consequence (swap G)) := fun y hy =>
        mem_union_right _ (mem_biUnion.2 ⟨_, ratio_le_sum_cross, hy⟩)
      obtain ⟨a₁, a₂⟩ := cycle_depth_indicator j H v (by rw [hH]; exact fun y hy => hj y (mem_union_right _ (m₁ y hy)))
      obtain ⟨b₁, b₂⟩ := cycle_depth_indicator j (swap H) v (by rw [h_apply_14]; exact fun y hy => hj y (mem_union_right _ (m₂ y hy)))
      rw [hH] at a₂
      rw [h_apply_14] at b₂
      have := hY L j (fun y hy => hj y (mem_union_left _ hy)) H hH
      exact (iterated_splitting_succ H n v).2 ⟨a₁, b₁, fun r hr => this r (m₁ _ (a₂ r hr)), fun r hr => this r (m₂ _ (b₂ r hr))⟩
  obtain ⟨Y, hY⟩ := main V
  refine ⟨Y ∪ G.support.biUnion fun a => (G.coeff a).support.image (G.coeff a).coeff, fun L _ j hj => ?_⟩
  obtain ⟨H, hH⟩ : G ∈ lifts (mapRingHom j) := by
    rw [lifts_iff_coeff_lifts]
    intro a
    have : G.coeff a ∈ lifts j := by
      rw [lifts_iff_coeff_lifts]
      intro b
      by_cases h : (G.coeff a).coeff b = 0
      · exact ⟨0, by rw [h, map_zero]⟩
      · exact hj _ (mem_union_right _ (mem_biUnion.2 ⟨a, mem_support_iff.2 fun h' => h (by rw [h', coeff_zero]),
          mem_image.2 ⟨b, mem_support_iff.2 h, rfl⟩⟩))
    exact this
  exact ⟨H, hH, hY L j (fun y hy => hj y (mem_union_left _ hy)) H hH⟩

theorem F_b_relation : box_properties → valuation_matrix_bounds → kth_power_subalgebra_galois_action → bilinear_vanishing_from_condition → polynomial_lifting_with_boundedness → monomial_key := by
  intro box_properties_2 s1 s2 bilinear_vanishing_main_implication base_flat_property_holds K _ _ σ σ' P U X t hD hU hT hS
  have hm := P.m_ge_three
  by_cases hX : P.m + 1 ≤ X.card
  swap
  · refine ⟨1, 0, 0, 0, fun h => one_ne_zero h.1, ∅, empty_subset _, ?_, fun x hx => absurd hx (notMem_empty x)⟩
    have hM' : 0 < P.M' := lt_of_lt_of_le (by have := P.hQ; have := P.hD; positivity) P.hM'
    have hN : 0 < P.N := lt_of_lt_of_le (by positivity) P.hN
    have : 2 * P.m ≤ 2 * P.m * P.N := Nat.le_mul_of_pos_right _ hN
    omega
  have mk : ∀ Y : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (S : mirror_pair_structure K L),
      (∀ y ∈ Y, y ∈ j.range) ∧ S.P = P ∧ S.X = X ∧ S.t = t ∧ (∀ x, j (S.s x) = σ x) ∧ ∀ x, j (S.s' x) = σ' x := by
    intro Y
    obtain ⟨L, _, _, j, s, s', hs, hs', hY, Λ, hΛ⟩ := hT Y
    obtain ⟨A, hA⟩ := hS L s
    obtain ⟨A', hA'⟩ := hS L s'
    have elliptic_curve_axioms : (0 : ℝ) < P.Q := by exact_mod_cast P.hQ
    refine ⟨L, inferInstance, inferInstance, j, ⟨P, U * finrank ℚ L, s, s', Λ, A, A', X, t, hD,
      le_mul_of_one_le_left (Nat.cast_nonneg _) hU, ?_, hX, hA, hA'⟩, hY, rfl, rfl, rfl,
      fun x => DFunLike.congr_fun hs x, fun x => DFunLike.congr_fun hs' x⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ elliptic_curve_axioms] at hΛ
    linarith
  have eval_map_iff_aeval : ∀ (L : Type) [Field L] (j : L →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (H : L[X][X]) (x y : L),
      ev (H.map (mapRingHom j)) (j x, j y) = 0 ↔ ev H (x, y) = 0 := fun L _ j H x y => by
    simp only [ev, map_mapRingHom_evalEval, map_eq_zero]
  have inj : ∀ (L : Type) [Field L] (j : L →+* algebraic_closure_Q_galois_stabilizer_arithmetic), Function.Injective (mapRingHom j) := fun L _ j =>
    Polynomial.map_injective j j.injective
  have poly_field_statement : ∀ (L : Type) [Field L] (j : L →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (H : L[X][X]),
      H.map (mapRingHom j) ∈ box P.m P.m ↔ H ∈ box P.m P.m := fun L _ j H => by
    rw [(box_properties_2 algebraic_closure_Q_galois_stabilizer_arithmetic P.m P.m 0 0 _ 0).2.2.2.2.2.1, (box_properties_2 L P.m P.m 0 0 _ 0).2.2.2.2.2.1,
      natDegree_map_eq_of_injective (inj L j)]
    simp only [coeff_map, coe_mapRingHom, natDegree_map]
  obtain ⟨L₁, _, _, j₁, S₁, -, rfl, rfl, rfl, k₁, k₁'⟩ := mk ∅
  obtain ⟨τ, A, hA⟩ := s1 K L₁ S₁
  obtain ⟨relation_data_fast_growing_bounds_algebraic, h0, hb, ratio_le_sum_cross⟩ := s2 K L₁ S₁ τ A hA
  obtain ⟨Y, hY⟩ := base_flat_property_holds (relation_data_fast_growing_bounds_algebraic.map (mapRingHom j₁)) (S₁.X.image σ ∪ S₁.X.image σ') (2 * S₁.P.m + 2)
  obtain ⟨L, _, _, j, S, hj, eisenstein_e2, teichmuller_lift_zero_teichmuller_lift_aggregation, cylinder_indicator, k, k'⟩ := mk Y
  obtain ⟨H, hH, h_intro_hypothesis_2⟩ := hY L j hj
  have tr : ∀ x, ev relation_data_fast_growing_bounds_algebraic (S₁.bound_sum_involving_T6 x) = 0 → ev H (S.bound_sum_involving_T6 x) = 0 := fun x h => by
    refine (eval_map_iff_aeval L j H _ _).1 ?_
    rw [hH, k, k', ← k₁, ← k₁']
    exact (eval_map_iff_aeval L₁ j₁ relation_data_fast_growing_bounds_algebraic _ _).2 h
  have hp : S.exact_normal_structure H := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro rfl
      exact (Polynomial.map_ne_zero_iff (inj L₁ j₁)).2 h0 (by rw [← hH, Polynomial.map_zero])
    · rw [eisenstein_e2, ← poly_field_statement L j, hH, poly_field_statement]; exact hb
    · rw [teichmuller_lift_zero_teichmuller_lift_aggregation, cylinder_indicator]; exact fun x hx => ⟨tr _ (ratio_le_sum_cross x hx).1, tr _ (ratio_le_sum_cross x hx).2⟩
    · rw [teichmuller_lift_zero_teichmuller_lift_aggregation, eisenstein_e2]
      exact fun x hx => ⟨h_intro_hypothesis_2 _ (by rw [k]; exact mem_union_left _ (mem_image_of_mem _ hx)),
        h_intro_hypothesis_2 _ (by rw [k']; exact mem_union_right _ (mem_image_of_mem _ hx))⟩
  obtain ⟨a, b, c, e, kernel_nonzero, X', hX', hc, hr⟩ := bilinear_vanishing_main_implication K L S H hp
  · rw [eisenstein_e2, teichmuller_lift_zero_teichmuller_lift_aggregation] at hc
    rw [teichmuller_lift_zero_teichmuller_lift_aggregation] at hX'
    refine ⟨j a, j b, j c, j e, by simpa only [map_eq_zero] using kernel_nonzero, X', hX', hc, fun x hx => ?_⟩
    have := congrArg j (hr x hx)
    simpa only [map_add, map_mul, map_zero, k, k'] using this

end height_comparison_framework.valuation_compatible_data
