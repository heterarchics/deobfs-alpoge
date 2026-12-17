module
public import Proofs.height_degree_monotonicity

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity

section Point
variable {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F)

private theorem val_respects_aeval {ι : Type} (u : ι → K) (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval u p ∈ z.A ∧ z.val (aeval u p) = aeval (z.val ∘ u) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, valuation_sends_integers_to_integers z a⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by rw [add_preserves_val z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu i), by rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hp.1 (hu i), hp.2]; rfl⟩

private theorem holds_for_integral_elements {ι : Type} (u : ι → K) (hu : ∀ l, u l ∈ z.A) : val_in_adjoin u (z.val ∘ u) :=
  fun f hf => by rw [← (val_respects_aeval z u hu f).2, hf, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]

private theorem division_in_integral_closure (hz : is_closed_under_inverse z) {ι : Type} {u : ι → K} (hu : ∀ l, u l ∈ z.A) {e : ℕ} {x : K}
    {a b : MvPolynomial ι ℤ} (ha : main_estimates_and_descent e a) (hb : main_estimates_and_descent e b) (corollary_Q : aeval u b ≠ 0)
    (hx : aeval u b * x = aeval u a) (boolean_component_weight : z.val (aeval u b) ≠ 0) :
    x ∈ z.A ∧ bounded_rational_expression e (z.val ∘ u) (z.val x) := by
  obtain ⟨bound_le_t, hbv⟩ := val_respects_aeval z u hu b
  obtain ⟨h_succ_le_pow_two, hav⟩ := val_respects_aeval z u hu a
  have hxe : x = aeval u a / aeval u b := eq_div_of_mul_eq corollary_Q (by rw [mul_comm]; exact hx)
  obtain ⟨hxA, hxv⟩ := valuation_map_div z hz h_succ_le_pow_two bound_le_t boolean_component_weight
  rw [← hxe] at hxA hxv
  refine ⟨hxA, a, b, ha, hb, by rw [← hbv]; exact boolean_component_weight, ?_⟩
  rw [← hbv, ← hav, hxv]
  field_simp

end Point

private theorem pred_holds_for_one {σ : Type} (k : ℕ) : main_estimates_and_descent k (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

namespace filtration_data_structure_submodule_filtration_floor_decomposition
variable (X : filtration_data_structure_submodule_filtration_floor_decomposition)

private def enumeration_map : (X.γ ⊕ X.ι) ⊕ Fin X.s → X.K := Sum.elim (Sum.elim X.c X.w) X.T

variable {X}

private theorem enumeration_in_integral_closure : ∀ l, X.enumeration_map l ∈ X.z.A := by
  rintro ((k | l) | i)
  exacts [X.mem.1 k, X.mem.2.1 l, X.mem.2.2 i]

private theorem enumeration_satisfies_bound {g : ℕ} (hS : X.size_bound_class g) : ∀ l, bounded_dependence_with_constant g X.y (X.enumeration_map l) := by
  rintro ((k | l) | i)
  exacts [hS.size.1 k, hS.size.2.1 l, hS.size.2.2 i]

private theorem enumeration_composes_to_y : X.enumeration_map ∘ Sum.elim (fun i => Sum.inl (Sum.inl (X.j i))) Sum.inr = X.y := by
  funext i
  rcases i with i | i <;> rfl

private theorem gen_eq_top {g : ℕ} (hS : X.size_bound_class g) : gen X.enumeration_map = ⊤ := by
  refine eq_top_iff.2 (hS.top ▸ IntermediateField.adjoin.mono _ _ _ ?_)
  rintro _ ⟨l, rfl⟩
  exact ⟨Sum.inl l, rfl⟩

private theorem card_fin_sum_le_g {g : ℕ} (hS : X.size_bound_class g) : Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by
  have := hS.card_le; omega

private theorem card_gamma_iota_sum_le_g {g : ℕ} (hS : X.size_bound_class g) : Fintype.card ((X.γ ⊕ X.ι) ⊕ Fin X.s) ≤ g := by
  have := hS.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
  omega

variable {G : ℕ → ℕ}

private theorem gen_membership_implies_span (f_is_additive : size_bound_class.entropy_admissibility G) {g : ℕ} (hS : X.size_bound_class g) {ι : Type} [Fintype ι] (u : ι → X.K)
    (hc : Fintype.card ι ≤ g) (hu : ∀ l, bounded_dependence_with_constant g X.y (u l)) {x : X.K} (hx : bounded_dependence_with_constant g X.y x)
    (hxu : x ∈ gen u) : bounded_rational_expression (G g) u x :=
  f_is_additive.2.2.2.2.1 (bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.filtration_data_structure_submodule_filtration_floor_decomposition.mk_setup_from X hS) g ι u x ⟨card_fin_sum_le_g hS, hc, hu⟩ hx hxu

private theorem aeval_nonzero_preserved (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : size_bound_class.entropy_admissibility G) {g e : ℕ} (hS : X.size_bound_class g)
    (hE : ¬ has_small_degree_annihilator e (X.z.val ∘ X.y)) (he : G (G g) ≤ e) {b : MvPolynomial ((X.γ ⊕ X.ι) ⊕ Fin X.s) ℤ}
    (hb : main_estimates_and_descent (G g) b) (corollary_Q : aeval X.enumeration_map b ≠ 0) : X.z.val (aeval X.enumeration_map b) ≠ 0 := by
  intro boolean_component_weight
  obtain ⟨H, h_alg_indep_apply, h_second_component_9, hH⟩ := f_is_additive.2.2.2.2.2.2.2.2.1 (bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.filtration_data_structure_submodule_filtration_floor_decomposition.mk_setup_from X hS) (G g)
    _ X.enumeration_map _ b enumeration_composes_to_y (fun l => approximation_monotone_in_degree_approximation_ring_operations (enumeration_satisfies_bound hS l) (hG.lower_tail_sup g).le) hb corollary_Q
  have h0 := hH ℚ (X.z.val ∘ X.enumeration_map) (holds_for_integral_elements X.z X.enumeration_map enumeration_in_integral_closure)
    (by rw [← (val_respects_aeval X.z X.enumeration_map enumeration_in_integral_closure b).2]; exact boolean_component_weight)
  refine hE ⟨H, h_alg_indep_apply, integrality_degree_monotone_polynomial_homogenization_lift h_second_component_9 he, ?_⟩
  have hc : (X.z.val ∘ X.enumeration_map) ∘ Sum.elim (fun i => Sum.inl (Sum.inl (X.j i))) Sum.inr = X.z.val ∘ X.y :=
    congrArg (X.z.val ∘ ·) enumeration_composes_to_y
  exact (congrArg (fun f => aeval f H) hc).symm.trans h0

private theorem element_nonzero_preserved (f_is_additive : size_bound_class.entropy_admissibility G) {g e k : ℕ} (hS : X.size_bound_class g) (hR : exponent_bound_membership e X.y X.z)
    {x : X.K} (hx : bounded_dependence_with_constant k X.y x) (hk : k ≤ e) (h_g_le_k : G k ≤ e) (hx0 : x ≠ 0) : X.z.val x ≠ 0 := by
  have hi := (f_is_additive.1 (bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.filtration_data_structure_submodule_filtration_floor_decomposition.mk_setup_from X hS) k x x hx hx).2.2.2.1
  have h1 := hR x (approximation_monotone_in_degree_approximation_ring_operations hx hk)
  have h2 := hR x⁻¹ (approximation_monotone_in_degree_approximation_ring_operations hi h_g_le_k)
  intro h0
  have h := valuation_preserves_multiplication_valuation_ring_hom_and_derivations X.z h1 h2
  rw [mul_inv_cancel₀ hx0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations, h0, zero_mul] at h
  exact one_ne_zero h

private theorem aeval_nonzero_via_triple_iterate (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : size_bound_class.entropy_admissibility G) {g e : ℕ} (hS : X.size_bound_class g)
    (hR : exponent_bound_membership e X.y X.z) (he : G (G (G g)) ≤ e) {ι : Type} [Fintype ι] {u : ι → X.K}
    (hu : ∀ l, bounded_dependence_with_constant g X.y (u l)) {b : MvPolynomial ι ℤ} (hb : main_estimates_and_descent (G g) b) (corollary_Q : aeval u b ≠ 0) :
    X.z.val (aeval u b) ≠ 0 := by
  have hs : bounded_dependence_with_constant (G (G g)) X.y (aeval u b) :=
    (f_is_additive.2.1 (bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.filtration_data_structure_submodule_filtration_floor_decomposition.mk_setup_from X hS) (G g) ι).1 u _
      (fun l => approximation_monotone_in_degree_approximation_ring_operations (hu l) (hG.lower_tail_sup g).le) ⟨b, 1, hb, pred_holds_for_one _, by simp, by rw [map_one]; exact one_mul _⟩
  exact element_nonzero_preserved f_is_additive hS hR hs ((hG.lower_tail_sup _).le.trans he) he corollary_Q

private theorem lift_preserves_bound {G' : ℕ → ℕ} (hL : Lift G G') (f_is_additive : size_bound_class.entropy_admissibility G) {g : ℕ} {J : ℝ}
    (h : X.existence_condition_embedding_conditions_and_enumeration G' g J) : X.valuation_compatibility_state_machine_expansion g g J := by
  obtain ⟨hS, hT, g', hg', height_and_eval_zero, h_last_component_5⟩ := h
  have hG := hL.1
  have h_in_radical : g ≤ G' g' := hg'.trans ((hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 99 g').trans (hL.2 g'))
  refine ⟨hS, hT, ⟨(Nat.cast_le.2 h_in_radical).trans height_and_eval_zero.1, fun k => ?_⟩, fun f hf => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_in_radical) (height_nonneg_height_reduction_main_theorem _)).trans (height_and_eval_zero.2 k)
  obtain ⟨a, b, ha, hb, corollary_Q, hx⟩ :=
    gen_membership_implies_span f_is_additive hS X.enumeration_map (card_gamma_iota_sum_le_g hS) (enumeration_satisfies_bound hS) hf ((gen_eq_top hS).symm ▸ IntermediateField.mem_top)
  have boolean_component_weight := aeval_nonzero_preserved hG f_is_additive hS (fun h => h_last_component_5 (Or.inl h))
    ((hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 2) (by norm_num) le_rfl).trans (hL.2 g)) hb corollary_Q
  exact (division_in_integral_closure X.z X.isLocal enumeration_in_integral_closure ha hb corollary_Q hx boolean_component_weight).1

private theorem height_bound_via_lift_embedding_conditions_and_enumeration {G' : ℕ → ℕ} (hL : Lift G G') (f_is_additive : size_bound_class.entropy_admissibility G) (hQ : height_bound_from_witness G) {g : ℕ}
    {J : ℝ} (h : X.valuation_compatibility_state_machine_expansion g (G' g) J) (f : X.K) (hf : bounded_dependence_with_constant g X.y f) :
    (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G' g * J ∧
      (f ∈ X.κ → ht (X.z.val f) ≤ G' g * (1 + ∑ k, ht (X.z.val (X.c k)))) := by
  obtain ⟨hS, hT, height_and_eval_zero, hR⟩ := h
  have hG := hL.1
  have is_match_at : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (hG.iterate_monotone_in_exponent_height_bounds_transfer hi le_rfl).trans (hL.2 g)
  have h3 : G (G (G g)) ≤ G' g := is_match_at 3 (by norm_num)
  have h2 : G (G g) ≤ G' g := is_match_at 2 (by norm_num)
  have h1 : (1 : ℝ) ≤ G' g := by
    have : 1 ≤ G' g := le_trans (by omega) ((hG.sum_le_iterate_bound 99 g).trans (hL.2 g))
    exact_mod_cast this
  have hJ1 : (1 : ℝ) ≤ J := h1.trans height_and_eval_zero.1
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨fun h0 => element_nonzero_preserved f_is_additive hS hR hf (is_match_at 0 (by norm_num)) (is_match_at 1 (by norm_num)) h0, ?_, ?_⟩
  · have hc : ∀ k, ht (X.z.val (X.c k)) ≤ J := fun k => by
      have := height_and_eval_zero.2 k
      have := height_nonneg_height_reduction_main_theorem (X.z.val (X.c k))
      nlinarith
    obtain ⟨a, b, ha, hb, corollary_Q, hx⟩ :=
      gen_membership_implies_span f_is_additive hS X.enumeration_map (card_gamma_iota_sum_le_g hS) (enumeration_satisfies_bound hS) hf ((gen_eq_top hS).symm ▸ IntermediateField.mem_top)
    have boolean_component_weight := aeval_nonzero_via_triple_iterate hG f_is_additive hS hR h3 (enumeration_satisfies_bound hS) hb corollary_Q
    have hq := hQ (G g) ℚ _ (X.z.val ∘ X.enumeration_map) (X.z.val f) (division_in_integral_closure X.z X.isLocal enumeration_in_integral_closure ha hb corollary_Q hx boolean_component_weight).2
    have hl : ∀ l, ht ((X.z.val ∘ X.enumeration_map) l) ≤ (g + 1) * J := by
      rintro ((k | l) | i)
      · exact (hc k).trans (by nlinarith)
      · exact (hT.1 l).trans (by nlinarith)
      · exact (hT.2 i).trans (by nlinarith)
    have hsum : ∑ l, ht ((X.z.val ∘ X.enumeration_map) l) ≤ g * ((g + 1) * J) := by
      refine (Finset.sum_le_sum fun l _ => hl l).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_gamma_iota_sum_le_g hS) (by nlinarith)
    have hn : G (G g) * (g + 1) ^ 2 ≤ G' g := by
      have hy : (g + 1) ^ 2 ≤ G^[2] g :=
        ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
          ((hG.2 g).trans (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (by norm_num) le_rfl))
      exact (hG.entropy_subadditive (i := 2) (b := g) (x := G (G g)) le_rfl hy).trans (is_match_at 3 (by norm_num))
    calc ht (X.z.val f) ≤ G (G g) * (1 + ∑ l, ht ((X.z.val ∘ X.enumeration_map) l)) := hq
      _ ≤ G (G g) * ((g + 1) ^ 2 * J) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        nlinarith [mul_nonneg hg0 j_squared_eq_neg_one]
      _ = ((G (G g) * (g + 1) ^ 2 : ℕ) : ℝ) * J := by push_cast; ring
      _ ≤ G' g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) j_squared_eq_neg_one
  · intro hκ
    rw [hS.base] at hκ
    obtain ⟨a, b, ha, hb, corollary_Q, hx⟩ := gen_membership_implies_span f_is_additive hS X.c (by have := hS.card_le; omega) hS.size.1 hf hκ
    have boolean_component_weight := aeval_nonzero_via_triple_iterate hG f_is_additive hS hR h3 hS.size.1 hb corollary_Q
    have hq := hQ (G g) ℚ _ (X.z.val ∘ X.c) (X.z.val f) (division_in_integral_closure X.z X.isLocal X.mem.1 ha hb corollary_Q hx boolean_component_weight).2
    exact hq.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => height_nonneg_height_reduction_main_theorem _)))

end filtration_data_structure_submodule_filtration_floor_decomposition

theorem main_result_height_bound_framework_3 : lift_preserves_property_height_bound_framework_3 := fun _ _ hL f_is_additive hQ _ _ _ =>
  ⟨filtration_data_structure_submodule_filtration_floor_decomposition.lift_preserves_bound hL f_is_additive, filtration_data_structure_submodule_filtration_floor_decomposition.height_bound_via_lift_embedding_conditions_and_enumeration hL f_is_additive hQ⟩

end bounded_height_framework.V.height_bound_framework_2
