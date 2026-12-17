module

public import Proofs.orbit_prime_divisors
public import Proofs.iterate_homogeneous_eval
public import Proofs.iterated_map_evaluation

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField IsDedekindDomain diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding rigid_pair

variable {F : Type} [Field F]

private theorem valuation_polynomial_eval_bounded_computable_height_bounds_2 [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {p : Polynomial F} (hp : ∀ k, v.valuation F (p.coeff k) ≤ 1) {x : F}
    (hx : v.valuation F x ≤ 1) :
    v.valuation F (p.eval x) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine (v.valuation F).map_sum_le fun k _ => ?_
  rw [Valuation.map_mul, Valuation.map_pow]
  exact mul_le_one' (hp k) (pow_le_one' hx k)

private theorem iterate_linear_combo_beta {d : ℕ} (f : rigid_pair F d) (β a : F) (s : ℕ) :
    (specialized_aeval (f.difference_polynomial_resultant_iteration β s)).eval a =
      (f.apply^[s] ![a, 1]) 0 - β * (f.apply^[s] ![a, 1]) 1 := by
  simp [iterated_map_eval_property_main F d f s, dehomogenize_eval_eq_eval, difference_polynomial_resultant_iteration]

private theorem iterate_linear_combo_unit {d : ℕ} (f : rigid_pair F d) (a : F) (s : ℕ) :
    (specialized_aeval (f.iterated_polynomial_substitution_resultant_iteration s 1)).eval a = (f.apply^[s] ![a, 1]) 1 := by
  simp [iterated_map_eval_property_main F d f s, dehomogenize_eval_eq_eval]

private theorem valuation_diophantine_approximation {d : ℕ} (f : rigid_pair F d) (β : F) (i : ℕ)
    {P q a b : Polynomial F} (hq : specialized_aeval (f.difference_polynomial_resultant_iteration β i) = P * q)
    (hab : a * specialized_aeval (f.difference_polynomial_resultant_iteration β i) + b * specialized_aeval (f.iterated_polynomial_substitution_resultant_iteration i 1) = 1)
    [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (ha : ∀ k, v.valuation F (a.coeff k) ≤ 1)
    (hb : ∀ k, v.valuation F (b.coeff k) ≤ 1) (hqv : ∀ k, v.valuation F (q.coeff k) ≤ 1)
    {x : F} (hx : v.valuation F x ≤ 1) (hPx : v.valuation F (P.eval x) < 1) :
    ideal_supported_on_set v β (f.apply^[i] ![x, 1]) := by
  have h_moller_condition : v.valuation F ((specialized_aeval (f.difference_polynomial_resultant_iteration β i)).eval x) < 1 := by
    rw [hq, Polynomial.eval_mul, Valuation.map_mul]
    exact (mul_le_of_le_one_right' (valuation_polynomial_eval_bounded_computable_height_bounds_2 hqv hx)).trans_lt hPx
  have h_special_eigvec : 1 ≤ v.valuation F ((specialized_aeval (f.iterated_polynomial_substitution_resultant_iteration i 1)).eval x) := by
    have h1 := congrArg (fun p => v.valuation F (p.eval x)) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, map_one] at h1
    have h2 := Valuation.map_add (v.valuation F) (a.eval x * (specialized_aeval (f.difference_polynomial_resultant_iteration β i)).eval x)
      (b.eval x * (specialized_aeval (f.iterated_polynomial_substitution_resultant_iteration i 1)).eval x)
    rw [h1, le_max_iff, Valuation.map_mul, Valuation.map_mul] at h2
    rcases h2 with h | h
    · exact absurd h
        (not_le.2 ((mul_le_of_le_one_left' (valuation_polynomial_eval_bounded_computable_height_bounds_2 ha hx)).trans_lt h_moller_condition))
    · exact h.trans (mul_le_of_le_one_left' (valuation_polynomial_eval_bounded_computable_height_bounds_2 hb hx))
  rw [ideal_supported_on_set, ← iterate_linear_combo_beta, ← iterate_linear_combo_unit]
  exact h_moller_condition.trans_le h_special_eigvec

private theorem valuation_no_approximation {d : ℕ} (f : rigid_pair F d) (β : F) (s : ℕ)
    {P u w : Polynomial F} (huw : u * P + w * specialized_aeval (f.difference_polynomial_resultant_iteration β s) = 1)
    [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (hu : ∀ k, v.valuation F (u.coeff k) ≤ 1)
    (hw : ∀ k, v.valuation F (w.coeff k) ≤ 1)
    (hB : ∀ k, v.valuation F ((specialized_aeval (f.iterated_polynomial_substitution_resultant_iteration s 1)).coeff k) ≤ 1)
    {x : F} (hx : v.valuation F x ≤ 1) (hPx : v.valuation F (P.eval x) < 1) :
    ¬ ideal_supported_on_set v β (f.apply^[s] ![x, 1]) := by
  intro hm
  rw [ideal_supported_on_set, ← iterate_linear_combo_beta, ← iterate_linear_combo_unit] at hm
  have hT := hm.trans_le (valuation_polynomial_eval_bounded_computable_height_bounds_2 hB hx)
  have key : v.valuation F (u.eval x * P.eval x +
      w.eval x * (specialized_aeval (f.difference_polynomial_resultant_iteration β s)).eval x) < 1 :=
    (v.valuation F).map_add_lt
      (by
        rw [Valuation.map_mul]
        exact (mul_le_of_le_one_left' (valuation_polynomial_eval_bounded_computable_height_bounds_2 hu hx)).trans_lt hPx)
      (by
        rw [Valuation.map_mul]
        exact (mul_le_of_le_one_left' (valuation_polynomial_eval_bounded_computable_height_bounds_2 hw hx)).trans_lt hT)
  rw [← Polynomial.eval_mul, ← Polynomial.eval_mul, ← Polynomial.eval_add, huw,
    Polynomial.eval_one, map_one] at key
  exact lt_irrefl _ key

private theorem iterate_growth_bound_algebraic_height_bounds_2_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    2 * ((3 * g + 3) * (G (G (G g)) + 1)) * G (G (G g)) ≤ G^[8] g := by
  have h3 : G (G (G g)) ≤ G^[3] g := le_rfl
  have hc : ∀ j, 2 ≤ j → 3 ≤ G^[j] g := fun j hj =>
    le_trans (by norm_num) (hG.up (hG.thousand_le_double_iterate g) hj)
  have h4 : 3 * g ≤ G^[4] g := hG.entropy_subadditive (hc 3 (by norm_num)) (hG.le_iterate_self 3 g)
  have h5 : 3 * g + 3 ≤ G^[5] g := hG.c_plus_8_le_C h4 (hc 4 (by norm_num))
  have h_rank_bound : G (G (G g)) + 1 ≤ G^[5] g :=
    hG.c_plus_8_le_C (hG.up h3 (by norm_num)) (le_trans (by norm_num) (hc 4 (by norm_num)))
  have h7 : 2 * ((3 * g + 3) * (G (G (G g)) + 1)) ≤ G^[7] g :=
    hG.entropy_subadditive (le_trans (by norm_num) (hc 6 (by norm_num))) (hG.entropy_subadditive h5 h_rank_bound)
  exact hG.entropy_subadditive h7 (hG.up h3 (by norm_num))

theorem lift_preserves_valuation_bound_algebraic_height_bounds_2_3 : lift_preserves_valuation_bound_algebraic_height_bounds_2_2 := by
  intro G G' hL volume_zero hNe h_index_2 hDiv h_intro_var_21 h_conditional_b g F _ _ d f β i P hd hf hβ hi hP
  classical
  have hG := hL.1
  have h_thousand_le : G g ≤ G (G g) := (hG.lower_tail_sup _).le
  have h_iterate_monotone : G (G g) ≤ G (G (G g)) := (hG.lower_tail_sup _).le
  have hT : ∀ s ≤ i, poly_height_bounded_by (G g) (specialized_aeval (f.difference_polynomial_resultant_iteration β s)) ∧
      poly_height_bounded_by (G g) (specialized_aeval (f.iterated_polynomial_substitution_resultant_iteration s 1)) := fun s hs =>
    h_index_2 g F d f β s hf hβ (hs.trans hi)
  have hPb : poly_height_bounded_by (G (G g)) P :=
    hDiv (G g) F _ P (hNe F d f β i hd) (hT i le_rfl).1 hP.1 hP.2.2.1
  obtain ⟨q, hq⟩ := hP.2.2.1
  have hqb : poly_height_bounded_by (G (G (G g))) q :=
    h_conditional_b (G (G g)) F P q hP.1.ne_zero hPb (by rw [← hq]; exact (hT i le_rfl).1.mono h_thousand_le)
  obtain ⟨a, b, ha, hb, hab⟩ := h_intro_var_21 (G g) F _ _ (hT i le_rfl).1 (hT i le_rfl).2
    (coprime_dehomogenized_factors f β i)
  choose u w hu hw huw using fun s : Fin i =>
    h_intro_var_21 (G (G g)) F P _ hPb ((hT s s.2.le).1.mono h_thousand_le) (hP.2.2.2 s s.2)
  let L : Finset (Polynomial F) := {q, a, b} ∪ Finset.univ.image u ∪ Finset.univ.image w ∪
    Finset.univ.image fun s : Fin i => specialized_aeval (f.iterated_polynomial_substitution_resultant_iteration s 1)
  have h_good_structure_bound : ∀ p ∈ L, poly_height_bounded_by (G (G (G g))) p := by
    intro p hp
    simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hp
    rcases hp with (((rfl | rfl | rfl) | ⟨s, rfl⟩) | ⟨s, rfl⟩) | ⟨s, rfl⟩
    · exact hqb
    · exact ha.mono h_iterate_monotone
    · exact hb.mono h_iterate_monotone
    · exact hu s
    · exact hw s
    · exact (hT s s.2.le).2.mono (h_thousand_le.trans h_iterate_monotone)
  have h_card_le_4 : L.card ≤ 3 * g + 3 := by
    have himage {ι : Type} (e : Fin i → ι) [DecidableEq ι] :
        (Finset.univ.image e).card ≤ i :=
      Finset.card_image_le.trans (by simp)
    have h0 : ({q, a, b} : Finset (Polynomial F)).card ≤ 3 := Finset.card_le_three
    have h1 := himage u
    have h2 := himage w
    have h3 := himage fun s : Fin i => specialized_aeval (f.iterated_polynomial_substitution_resultant_iteration s 1)
    calc L.card ≤ ({q, a, b} : Finset (Polynomial F)).card + (Finset.univ.image u).card +
          (Finset.univ.image w).card +
          (Finset.univ.image fun s : Fin i => specialized_aeval (f.iterated_polynomial_substitution_resultant_iteration s 1)).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
      _ ≤ 3 * g + 3 := by omega
  set M := G (G (G g)) with hM
  let Y : Finset F := L.biUnion fun p => (Finset.range (M + 1)).image p.coeff
  have hY : ∀ y ∈ Y, ht y ≤ (M : ℝ) := by
    intro y hy
    obtain ⟨p, hp, k, -, rfl⟩ : ∃ p ∈ L, ∃ k ∈ Finset.range (M + 1), p.coeff k = y := by
      simpa [Y] using hy
    exact (h_good_structure_bound p hp).2 k
  have card_bound_8 : Y.card ≤ (3 * g + 3) * (M + 1) :=
    (Finset.card_biUnion_le_card_mul L _ (M + 1) fun p _ =>
      Finset.card_image_le.trans (Finset.card_range _).le).trans
      (Nat.mul_le_mul_right _ h_card_le_4)
  obtain ⟨S, hS, h_span_eq_germ_submodule⟩ := volume_zero F Y M hY
  refine ⟨hPb.mono (hL.le (i := 2) le_rfl (by norm_num)), S, ?_, ?_⟩
  · have hN : 2 * Y.card * M ≤ G' g := hL.le
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 card_bound_8)).trans (iterate_growth_bound_algebraic_height_bounds_2_3 hG g))
      (by norm_num)
    exact hS.trans (by exact_mod_cast hN)
  intro v boolean_component_weight x hx hPx
  have hint : ∀ p ∈ L, ∀ k, v.valuation F (p.coeff k) ≤ 1 := by
    intro p hp k
    by_cases h0 : p.coeff k = 0
    · simp [h0]
    have hk : k ≤ M := (Polynomial.le_natDegree_of_ne_zero h0).trans (h_good_structure_bound p hp).1
    refine (h_span_eq_germ_submodule v boolean_component_weight _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2
      ⟨k, Finset.mem_range.2 (by omega), rfl⟩⟩) h0).le
  refine ⟨valuation_diophantine_approximation f β i hq hab (hint a (by simp [L])) (hint b (by simp [L]))
    (hint q (by simp [L])) hx hPx, fun s hs => ?_⟩
  refine valuation_no_approximation f β s (huw ⟨s, hs⟩) (hint _ ?_) (hint _ ?_) (hint _ ?_) hx hPx
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩)))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩)

end valuation_height_bounds_4.algebraic_height_bounds
