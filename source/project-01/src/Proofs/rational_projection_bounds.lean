import Proofs.number_field_root_counting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.valuation_compatible_data
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem bounded_rational_function_roots {L : Type} [Field L] {P : sieve_parameter_conditions} {U : ℝ} [NumberField L] (A : auxiliary_height_data L P U) (c : L) :
    ∃ T : Finset L, T.card ≤ P.E ∧ ∀ x, A.B₁.eval x ≠ 0 → A.B₀.eval x / A.B₁.eval x = c → x ∈ T := by
  refine ⟨(A.B₀ - C c * A.B₁).roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    ((natDegree_sub_le _ _).trans (max_le A.neg_step_approximation_integrability ((natDegree_C_mul_le _ _).trans A.neg_log_V1_weight)))), fun x hx h => ?_⟩
  rw [Multiset.mem_toFinset, mem_roots (A.b0_minus_c_mul_b1_ne_zero c), IsRoot, eval_sub, eval_mul, eval_C, ← h, div_mul_cancel₀ _ hx, sub_self]

private theorem parametric_inequality_bound_diophantine_height_inequalities {a b m M G U E E' h h' : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) (hb : 1 ≤ b) (hM : 2 ≤ M) (hU : 0 ≤ U)
    (hG : 2 * m + 1 ≤ G) (h₁ : |E - h| ≤ U) (h₂ : |E' - h'| ≤ U) (h₃ : b * (M - 1) * h' ≤ a * M * h + G * U) :
    E' ≤ a / b * (M / (M - 1)) * E + 2 * G * U := by
  have exp_half_product : 1 ≤ M - 1 := by linarith
  have d1 : 1 ≤ b * (M - 1) := by nlinarith
  have germ_at_zero : 0 ≤ G * U := mul_nonneg (by linarith) hU
  have r : a / b * (M / (M - 1)) = a * M / (b * (M - 1)) := by field_simp
  have poly_f : 0 ≤ a * M / (b * (M - 1)) := by positivity
  have r2 : a * M / (b * (M - 1)) ≤ 2 * m := by
    rw [div_le_iff₀ (by linarith)]
    have : M ≤ 2 * (b * (M - 1)) := by nlinarith
    nlinarith
  have k : h' ≤ a * M / (b * (M - 1)) * h + G * U := by
    have : h' ≤ (a * M * h + G * U) / (b * (M - 1)) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [add_div, ← div_mul_eq_mul_div] at this
    linarith [div_le_self germ_at_zero d1]
  rw [r]
  have e₁ := (abs_le.1 h₁).1
  have e₂ := (abs_le.1 h₂).2
  nlinarith [mul_le_mul_of_nonneg_left (show h ≤ E + U by linarith) poly_f, mul_le_mul_of_nonneg_right r2 hU,
    mul_le_mul_of_nonneg_right hG hU]

theorem exp_split_pi_i_16 : box_properties → fiber_nonvanishing_and_roots → main_rank_bound → pigeonhole_height_bound_height_comparison_framework → existence_of_good_step → monomial_decomposition → weighted_finsupp_sum_def := by
  intro box_properties_2 box_to_fiber c2 shifted_cl_index main_result_104 main_classification_result K L _ _ _ _ S relation_data_fast_growing_bounds_algebraic product_finite_type ⟨height_product_bound, height_product_bound_height_invariance_and_dependence, ratio_le_sum_cross⟩ ⟨c, _, hN⟩
  have swap_flag := fun G : L[X][X] => box_properties_2 L S.P.m S.P.m 0 0 G 0
  have lie_tangent_space : ∀ (G : L[X][X]) (z : L × L), ev (swap G) z.swap = ev G z := fun G => (swap_flag G).2.2.2.2.2.2.1
  have c' := (swap_flag product_finite_type).2.2.2.2.2.2.2.2.2.1 _ c
  have hm := S.P.m_ge_three
  have hM : 2 ≤ S.P.M := by have := S.P.hM; omega
  have hU : (0 : ℝ) ≤ S.U := le_trans (Nat.cast_nonneg _) S.hU
  have hs₀ : (1 : ℝ) ≤ S.P.s₀ := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => by have := S.P.hm; simp [h] at this
  obtain ⟨F, hF, cover, hfac⟩ := (main_classification_result L S.P.m relation_data_fast_growing_bounds_algebraic height_product_bound height_product_bound_height_invariance_and_dependence).1
  have hN' : 2 * S.P.m * (S.P.E * (3 * S.P.m ^ 3 * S.P.M)) ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have e₁ : 2 * S.P.m * (S.P.E * (3 * S.P.m ^ 3 * S.P.M)) = 6 * (S.P.m ^ 4 * S.P.M * S.P.E) := by ring
    have e₂ : 16 * S.P.m ^ 4 * S.P.M * S.P.E = 16 * (S.P.m ^ 4 * S.P.M * S.P.E) := by ring
    omega
  obtain ⟨O, hO, h_det_norm_lower_bound⟩ : ∃ O ∈ F, S.P.E * (3 * S.P.m ^ 3 * S.P.M) <
      ((S.on product_finite_type).filter fun x => ev O (S.bound_sum_involving_T6 (S.t x)) = 0).card := by
    by_contra hn
    push Not at hn
    have a := card_biUnion_le_card_mul F _ _ hn
    have b : S.on product_finite_type ⊆ F.biUnion fun O => (S.on product_finite_type).filter fun x => ev O (S.bound_sum_involving_T6 (S.t x)) = 0 := fun x hx => by
      obtain ⟨O, hO, h⟩ := cover _ (ratio_le_sum_cross x (mem_filter.1 hx).1).2
      exact mem_biUnion.2 ⟨O, hO, mem_filter.2 ⟨hx, h⟩⟩
    have := (card_le_card b).trans (a.trans (Nat.mul_le_mul_right _ hF))
    omega
  set X₁ := (S.on product_finite_type).filter fun x => ev O (S.bound_sum_involving_T6 (S.t x)) = 0 with hX₁
  have zero_constant_coeff_in_span_vars : ∀ x ∈ X₁, x ∈ S.X := fun x hx => (mem_filter.1 (mem_filter.1 hx).1).1
  choose fb hfb h_bounded_roots using bounded_rational_function_roots S.A
  have inj : Function.Injective S.bound_sum_involving_T6 := fun a b h => S.s.injective (congrArg Prod.fst h)
  set Z := (X₁.image S.t).image S.bound_sum_involving_T6 with morphism_evaluation_at_points
  have hZc : 3 * S.P.m ^ 3 * S.P.M < Z.card := by
    rw [morphism_evaluation_at_points, card_image_of_injective _ inj]
    have := card_le_mul_card_image (f := S.t) X₁ S.P.E fun b _ => by
      rw [← card_image_of_injective _ S.s.injective]
      refine le_trans (card_le_card fun z hz => ?_) (hfb (S.s b))
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      have f := S.structure_property_gamma x (zero_constant_coeff_in_span_vars x (mem_filter.1 hx).1)
      exact h_bounded_roots _ _ f.1 (by rw [← f.2.1, (mem_filter.1 hx).2])
    exact Nat.lt_of_mul_lt_mul_left (h_det_norm_lower_bound.trans_le this)
  have ht : ∀ (A : auxiliary_height_data L S.P S.U) (s : K →+* L), A.tendsto_cubic_bound s S.X S.t → ∀ x ∈ S.X, logHeight₁ (s (S.t x)) ≤ 2 * S.U := by
    intro A s f x hx
    obtain ⟨f₁, f₂, f₃⟩ := f x hx
    have a := (abs_le.1 (A.close (s (S.t x)))).1
    have b : A.hh (s (S.t x)) = S.P.E * A.hh (s x) := by rw [f₂, A.mul _ f₁]
    nlinarith [A.nonneg (s (S.t x))]
  have digit_weighted_surjective : ∀ z ∈ Z, ∃ x ∈ X₁, z = S.bound_sum_involving_T6 (S.t x) := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact ⟨x, hx, rfl⟩
  have h_ev_and_height_bound : ∀ z ∈ Z, ev O z = 0 ∧ logHeight₁ z.1 ≤ 2 * S.U ∧ logHeight₁ z.2 ≤ 2 * S.U := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := digit_weighted_surjective z hz
    exact ⟨(mem_filter.1 hx).2, ht _ _ S.structure_property_gamma x (zero_constant_coeff_in_span_vars x hx), ht _ _ S.fits' x (zero_constant_coeff_in_span_vars x hx)⟩
  have implication_chain_14 : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
  have le_mul_of_pos : 3 * S.P.m ^ 3 ≤ 3 * S.P.m ^ 3 * S.P.M := Nat.le_mul_of_pos_right _ (by omega)
  have o : transcendental_extension_class_derivation_conductor_valuation S.P.m O := by
    refine (hfac O hO).2 Z (fun z hz => (h_ev_and_height_bound z hz).1) (fun z hz z' hz' h => ?_) (fun z hz z' hz' h => ?_) (by omega)
    · obtain ⟨x, -, rfl⟩ := digit_weighted_surjective z hz
      obtain ⟨x', -, rfl⟩ := digit_weighted_surjective z' hz'
      rw [S.s.injective h]
    · obtain ⟨x, -, rfl⟩ := digit_weighted_surjective z hz
      obtain ⟨x', -, rfl⟩ := digit_weighted_surjective z' hz'
      rw [S.s'.injective h]
  have o' := (swap_flag O).2.2.2.2.2.2.2.2.2.1 _ o
  obtain ⟨H, hH, pull⟩ := main_result_104 L S.P.m S.P.E O S.A.B₀ S.A.B₁ S.A'.B₀ S.A'.B₁ ⟨o.2.2.1, o.2.2.2.2⟩ S.A.neg_step_approximation_integrability S.A.neg_log_V1_weight
    S.A'.neg_step_approximation_integrability S.A'.neg_log_V1_weight
  have adjugate_times_eval : product_finite_type ∣ H := by
    by_contra hn
    have := c2 L S.P.m _ _ product_finite_type H (X₁.image S.bound_sum_involving_T6) c hH hn fun z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      have f := S.structure_property_gamma x (zero_constant_coeff_in_span_vars x hx)
      have f' := S.fits' x (zero_constant_coeff_in_span_vars x hx)
      refine ⟨(mem_filter.1 (mem_filter.1 hx).1).2, (pull _ _ f.1 f'.1).2 ?_⟩
      rw [← f.2.1, ← f'.2.1]
      exact (mem_filter.1 hx).2
    rw [card_image_of_injective _ inj] at this
    have e : S.P.m ^ 2 * (S.P.m * S.P.E + S.P.m * S.P.E) = S.P.E * (2 * S.P.m ^ 3) := by ring
    have : S.P.E * (2 * S.P.m ^ 3) ≤ S.P.E * (3 * S.P.m ^ 3 * S.P.M) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨E₁, e₁, k₁⟩ := shifted_cl_index L S.P.m S.P.M S.U O Z o hM S.hU h_ev_and_height_bound hZc
  obtain ⟨E₂, e₂, k₂⟩ := shifted_cl_index L S.P.m S.P.M S.U (swap O) (Z.image Prod.swap) o' hM S.hU (fun z hz => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
    exact ⟨(lie_tangent_space O u).trans (h_ev_and_height_bound u hu).1, (h_ev_and_height_bound u hu).2.2, (h_ev_and_height_bound u hu).2.1⟩)
    (by rwa [card_image_of_injective _ Prod.swap_injective])
  rw [(swap_flag O).2.2.2.2.2.2.2.1, (swap_flag O).2.2.2.2.2.2.2.2.1] at k₂
  have a1 : (1 : ℝ) ≤ bivariate_swap_nat_degree O := by exact_mod_cast o.2.1
  have am : (bivariate_swap_nat_degree O : ℝ) ≤ S.P.m := by exact_mod_cast o.2.2.1
  have box_power : (1 : ℝ) ≤ bivariate_nat_degree O := by exact_mod_cast o.2.2.2.1
  have monotone_in_exponent_height_place_bounds_3 : (bivariate_nat_degree O : ℝ) ≤ S.P.m := by exact_mod_cast o.2.2.2.2
  set inductive_hypothesis_statement_inductive_bound_existence := (E₁.image Prod.fst ∪ E₂.image Prod.snd).biUnion fb ∪ S.A.B₁.roots.toFinset with hBX
  refine ⟨bivariate_swap_nat_degree O / bivariate_nat_degree O, ?_, (div_le_self (by linarith) box_power).trans am,
    (inductive_hypothesis_statement_inductive_bound_existence.biUnion fun x => (matrix_factorization_consequence product_finite_type x).image fun y => (x, y)) ∪
      S.A'.B₁.roots.toFinset.biUnion fun y => (matrix_factorization_consequence (swap product_finite_type) y).image fun x => (x, y), ?_, fun z hz hE => ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ (by linarith)]; nlinarith
  · have r₁ := (Multiset.toFinset_card_le _).trans ((card_roots' S.A.B₁).trans S.A.neg_log_V1_weight)
    have r₂ := (Multiset.toFinset_card_le _).trans ((card_roots' S.A'.B₁).trans S.A'.neg_log_V1_weight)
    have r₃ : (E₁.image Prod.fst ∪ E₂.image Prod.snd).card ≤ 3 * S.P.m ^ 3 * S.P.M + 3 * S.P.m ^ 3 * S.P.M :=
      (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans e₁) (card_image_le.trans e₂))
    have r₄ : inductive_hypothesis_statement_inductive_bound_existence.card ≤ (3 * S.P.m ^ 3 * S.P.M + 3 * S.P.m ^ 3 * S.P.M) * S.P.E + S.P.E :=
      (card_union_le _ _).trans (Nat.add_le_add ((card_biUnion_le_card_mul _ _ _ fun a _ => hfb a).trans
        (Nat.mul_le_mul_right _ r₃)) r₁)
    refine (card_union_le _ _).trans ((Nat.add_le_add
      ((card_biUnion_le_card_mul _ _ S.P.m fun x _ => card_image_le.trans ((box_to_fiber L _ _ x c).2.1.trans c.2.2.2.2)).trans
        (Nat.mul_le_mul_right _ r₄))
      ((card_biUnion_le_card_mul _ _ S.P.m fun y _ => card_image_le.trans ((box_to_fiber L _ _ y c').2.1.trans c'.2.2.2.2)).trans
        (Nat.mul_le_mul_right _ r₂))).trans ?_)
    have : S.P.E * S.P.m ≤ S.P.E * S.P.m * (S.P.m ^ 3 * S.P.M) := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  · obtain ⟨x, y⟩ := z
    rw [mem_union, not_or] at hE
    have hx : x ∉ inductive_hypothesis_statement_inductive_bound_existence := fun h => hE.1 (mem_biUnion.2 ⟨x, h, mem_image.2 ⟨y, ((box_to_fiber L _ _ x c).2.2 y).2 hz, rfl⟩⟩)
    have hy : S.A'.B₁.eval y ≠ 0 := fun h => hE.2 (mem_biUnion.2 ⟨y, Multiset.mem_toFinset.2 ((mem_roots S.A'.nonzero_condition).2 h),
      mem_image.2 ⟨x, ((box_to_fiber L _ _ y c').2.2 x).2 ((lie_tangent_space product_finite_type (x, y)).trans hz), rfl⟩⟩)
    rw [hBX, mem_union, not_or] at hx
    have hx₁ : S.A.B₁.eval x ≠ 0 := fun h => hx.2 (Multiset.mem_toFinset.2 ((mem_roots S.A.nonzero_condition).2 h))
    have hx₂ : S.A.B₀.eval x / S.A.B₁.eval x ∉ E₁.image Prod.fst ∪ E₂.image Prod.snd := fun h =>
      hx.1 (mem_biUnion.2 ⟨_, h, h_bounded_roots _ _ hx₁ rfl⟩)
    have on : ev O (S.A.B₀.eval x / S.A.B₁.eval x, S.A'.B₀.eval y / S.A'.B₁.eval y) = 0 := by
      refine (pull x y hx₁ hy).1 ?_
      obtain ⟨R, rfl⟩ := adjugate_times_eval
      unfold ev at hz ⊢
      rw [evalEval_mul, hz, zero_mul]
    have l₁ := k₁ _ on fun h => hx₂ (mem_union_left _ (mem_image.2 ⟨_, h, rfl⟩))
    have l₂ := k₂ _ ((lie_tangent_space O _).trans on) fun h => hx₂ (mem_union_right _ (mem_image.2 ⟨_, h, rfl⟩))
    have q₁ := S.A.close (S.A.B₀.eval x / S.A.B₁.eval x)
    have q₂ := S.A'.close (S.A'.B₀.eval y / S.A'.B₁.eval y)
    rw [S.A.mul _ hx₁] at q₁
    rw [S.A'.mul _ hy] at q₂
    have hG : (2 : ℝ) * S.P.m + 1 ≤ S.P.galois_module_structure_galois_lattice_decomposition := by
      have a : S.P.m ≤ S.P.m ^ 4 := Nat.le_self_pow four_ne_zero _
      have b : 44 * S.P.m ^ 4 ≤ S.P.galois_module_structure_galois_lattice_decomposition := Nat.le_mul_of_pos_right _ (by positivity)
      exact_mod_cast (by omega : 2 * S.P.m + 1 ≤ S.P.galois_module_structure_galois_lattice_decomposition)
    have gb_result : (S.P.galois_module_structure_galois_lattice_decomposition : ℝ) = 44 * S.P.m ^ 4 * S.P.M ^ 2 := by unfold sieve_parameter_conditions.galois_module_structure_galois_lattice_decomposition; push_cast; ring
    have M2 : (2 : ℝ) ≤ S.P.M := by exact_mod_cast hM
    rw [← gb_result] at l₁ l₂
    refine ⟨parametric_inequality_bound_diophantine_height_inequalities (by linarith) am box_power M2 hU hG q₁ q₂ l₁, ?_⟩
    rw [inv_div]
    exact parametric_inequality_bound_diophantine_height_inequalities (by linarith) monotone_in_exponent_height_place_bounds_3 a1 M2 hU hG q₂ q₁ l₂

end height_comparison_framework.valuation_compatible_data
