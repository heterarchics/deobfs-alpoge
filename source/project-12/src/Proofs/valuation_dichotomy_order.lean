import Proofs.valuation_level_sets
import Proofs.pow_seven_order

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuation_div_ordered_group_valuation {w : Valuation F Γ} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (w (a / b)) = valuation_int_part (w a) - valuation_int_part (w b) := by
  have := second_component_multiplicative (a := w (a / b)) (b := w b) (by simp [ha, hb]) (by simpa)
  rw [← map_mul, div_mul_cancel₀ _ hb] at this; omega

theorem perm_invariance_of (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  obtain ⟨n, hn⟩ := valuation_min_exists_fin4 w u
  rw [← hn, ← (valuation_min_char_fin4 (u := u ∘ σ) (i := σ.symm n)).2 fun j => by simpa using valuation_min_char_fin4.1 hn (σ j)]; simp

theorem lt_permutation_characterization {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (w : Valuation F Γ) (σ : Equiv.Perm (Fin 4)) :
    cross_pair_norm D w (u ∘ σ) < pair_sup D w u ↔ ∃ k l, w (pp_element D u (σ 0) (σ 1) 0) < w (pp_element D u k l 0) ∧
      w (pp_element D u (σ 2) (σ 3) 0) < w (pp_element D u k l 0) := by
  obtain ⟨n, hn⟩ := valuation_min_exists_fin4 w u
  have c0 : 0 < w ((u 0 / u n) ^ 2) := zero_lt_iff.2 (by simp [hu])
  have e : ∀ i j, pp D w u i j = w (pp_element D u i j 0) * w ((u 0 / u n) ^ 2) := fun i j => by
    rw [valuation_of_pp_element hn, ← map_mul]; congr 1; unfold pp_element; field_simp [hu 0, hu n]
  have p : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := fun i j => by unfold pp; rw [perm_invariance_of]; rfl
  unfold cross_pair_norm pair_sup
  rw [Finset.lt_sup_iff, p, p]
  simp only [max_lt_iff, e, mul_lt_mul_iff_left₀ c0, Finset.mem_univ, true_and, Prod.exists]

theorem lt_preserved_under_direction {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (σ : Equiv.Perm (Fin 4))
    (h : cross_pair_norm D S.base_valuation (u ∘ σ) < pair_sup D S.base_valuation u) : cross_pair_norm D (S.w d) (u ∘ σ) < pair_sup D (S.w d) u :=
  have ⟨k, l, a, b⟩ := (lt_permutation_characterization hu _ σ).1 h
  (lt_permutation_characterization hu _ σ).2 ⟨k, l, complex_structure_derivation_valuation_complex.valuation_order_respects_height S d a, complex_structure_derivation_valuation_complex.valuation_order_respects_height S d b⟩

theorem valuation_order_agreement_on_elements {L : List F} {w w' : Valuation F Γ} (t : ∀ g ∈ bounded_integer_span_derivation_valuation_complex 400 L, (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F}
    (ha : a ∈ bounded_integer_span_derivation_valuation_complex 200 L) (hb : b ∈ bounded_integer_span_derivation_valuation_complex 200 L) : w a ≤ w b ↔ w' a ≤ w' b := by
  rcases eq_or_ne b 0 with rfl | index_three
  · simp
  have := t _ (mem_mul_of_mem_levels (inv_ne_zero index_three) (membership_closed_under_inverse hb) ha)
  rwa [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
    div_le_one₀ (zero_lt_iff.2 (by simpa))] at this

theorem lt_valuation_equivalence {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w w' : Valuation F Γ} {δ : F → F}
    (t : ∀ g ∈ closure_set D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) (σ : Equiv.Perm (Fin 4)) :
    cross_pair_norm D w (u ∘ σ) < pair_sup D w u ↔ cross_pair_norm D w' (u ∘ σ) < pair_sup D w' u := by
  have m := fun i j => sublist_monotone (M := 200) (by norm_num) (pp_element_in_level_set (D := D) δ hu i j 0)
  simp only [lt_permutation_characterization hu, ← not_le, valuation_order_agreement_on_elements t (m _ _) (m _ _)]

theorem subadditivity_bound_valuation_dichotomy_main (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E E' : F) :
    valuation_lt_r w (u ∘ σ) E ≤ max (valuation_lt_r w (u ∘ σ) (E - E')) (valuation_lt_r w (u ∘ σ) E') := by
  have := w.map_add (E - E') E'
  rw [sub_add_cancel] at this
  simp only [perm_valuation_formula]
  rcases le_max_iff.1 this with h | h
  · exact le_max_of_le_left (by gcongr)
  · exact le_max_of_le_right (by gcongr)

theorem S_valuations_of_two_are_unit [CharZero K] (S : complex_structure_derivation_valuation_complex 2 K F D) : S.base_valuation 2 < 1 ∧ ∀ d, S.w d 2 < 1 :=
  have s0 : S.base_valuation 2 < 1 := by simpa using S.small
  ⟨s0, fun d => by simpa using complex_structure_derivation_valuation_complex.valuation_order_respects_height S d (g := 2) (h := 1) (by simpa using s0)⟩

theorem base_and_direction_simultaneous [IsAlgClosed K] [CharZero K] (hL : Loc) (hE : valuation_comparison_property) {u : Fin 4 → F} (s : sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) {q0 q}
    (b : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (h0 : q_add_mul_structure S.base_valuation S.δ0 q0) (h : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) (ty : indexed_flatness_condition u S q ∅)
    (d : S.Dir) : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u ∧ main_arithmetic_geometry_results D (S.w d) (S.δ d) (q d) u := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := S_valuations_of_two_are_unit S
  have cross_term_matrix := hS K F D u s _ _ _ s0 S.alpha_idempotent_on_projection h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have char_coeff_map_range : ∀ {a X : Γ}, a < 1 → X ≠ 0 → a ^ 49 * X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have form : ∀ σ : Equiv.Perm (Fin 4), ∃ (τ : Equiv.Perm (Fin 4)) (E : F), τ 0 = 0 ∧
      solution_form D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ τ) E ∧ ∃ Y, valuation_int_part Y = 0 ∧ valuation_lt_r (S.w d) (u ∘ σ) E ≤ Y ∧
        Y < total_rank_sum D S.base_valuation S.δ0 u := fun σ => by
    obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 (σ 0)
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧ solution_form D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
    obtain ⟨Y, y⟩ := (ty.2 (σ 0) d).2 (Set.notMem_empty _)
    rw [normed_field_to_absolute_value_eq_norm, dif_pos h', perm_valuation_formula, h'.choose_spec.1, ← perm_valuation_formula] at y
    exact ⟨σ⁻¹ * h'.choose.1, _, by simp [h'.choose_spec.1], by convert h'.choose_spec.2 using 1; ext; simp, Y, y⟩
  have teichmuller_lift_zero_teichmuller_lift_aggregation : total_rank_sum D (S.w d) (S.δ d) u = total_rank_sum D S.base_valuation S.δ0 u := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.base_valuation _ S.δ0 q0).1 fun _ _ => Iff.rfl
    exact valuation_injective_on_positive sd.1 cross_term_matrix.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans (by rw [g1, S.valuation_int_zero]))
  constructor <;> intro σ E h_k_exists <;> obtain ⟨τ, E', t0, i', Y, h_deficiency, parameter_y_at_least_one, y2⟩ := form σ <;>
    refine (subadditivity_bound_valuation_dichotomy_main _ u σ E E').trans_lt (max_lt ?_ ?_)
  · exact (hA K F D _ (s.bounded_equiv σ) S _ _ b h0 h d τ E E' t0 h_k_exists i').trans_lt (by rw [cross_term_matrix.2.1]; exact char_coeff_map_range s0 cross_term_matrix.1)
  · refine lt_of_le_of_lt ?_ y2
    unfold valuation_lt_r at parameter_y_at_least_one ⊢
    rw [← map_pow] at parameter_y_at_least_one ⊢
    generalize (_ : F) ^ 7 = G at parameter_y_at_least_one ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have covering_property_fast_growing_bounds_algebraic : Y ≠ 0 := fun z => n (by simpa [z] using parameter_y_at_least_one)
    rw [lex_order_le_iff_lex_order_valuation_injectivity (by simpa) covering_property_fast_growing_bounds_algebraic] at parameter_y_at_least_one ⊢
    rw [S.size] at parameter_y_at_least_one
    exact parameter_y_at_least_one.imp_right fun c => ⟨c.1, by rw [h_deficiency, S.valuation_int_zero]⟩
  · exact (((hN K F D _ (s.bounded_equiv σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E h_k_exists).2 τ E' t0 i').trans_lt
      (by rw [sd.2.1]; exact char_coeff_map_range (s2 d) sd.1)
  · exact parameter_y_at_least_one.trans_lt (teichmuller_lift_zero_teichmuller_lift_aggregation ▸ y2)

theorem S_w_direction_vanishing {S : complex_structure_derivation_valuation_complex 2 K F D} {q : F → F} {B : Set F} {d : S.Dir} (h : subalgebra_stability_property S q B d) {a : F} (ha : a ∈ B) :
    valuation_int_part (S.w d a) = 0 := by
  obtain ⟨R, h1, h2⟩ := h
  rcases eq_or_ne a 0 with rfl | n
  · simp [valuation_int_part]
  have := valuation_div_ordered_group_valuation (w := S.w d) one_ne_zero n
  rw [map_one, one_valuation_int_part_algebraic_laws, one_div] at this
  have := (h2 _ (h1 a ha).1).2.2.2; have := (h2 _ (h1 a ha).2).2.2.2
  omega

end bounded_height_framework.valuation_dichotomy_main
