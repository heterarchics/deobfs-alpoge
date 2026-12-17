import Proofs.ultrametric_valuation_frame
import Proofs.valuation_group_divisor

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem corollary_conjunction_of_four_props : four_hypothesis_implication_to_equivalent_characters := by
  intro k hU hS hG L Ω K _ _ _ _ _ t x ht hx B hB D N
  have := hx.closed
  have h := k.local_existence_main ht
  refine ⟨fun N' s hs hV => (integral_element_structure.linear_constraints.right hB ⟨s, hs, fun V hO => ?_⟩ D).symm, fun ψ hψ hc => ?_⟩
  · obtain ⟨u, h1, h2⟩ := hV V hO
    rw [← integral_element_structure.divisor_equiv_iff_valuation_eq.1 h1, ← integral_element_structure.divisor_equiv_iff_valuation_eq.1 h2, map_mul]
  obtain ⟨g1, g2, -⟩ := hG L Ω t ht
  have hf : ∀ b : ring_hom_data L t, ∃ c : Ω, b.1 c = max 1 (b.1 t) ∧ ∀ V, adjoin_simple_condition b.1 V →
      V.valuation (algebraMap Ω K c) = integral_element_structure.weight_function_sieve_bilinear_intersection_axioms (ef K t) V := fun b => by
    have e : ∀ V : ValuationSubring K, integral_element_structure.weight_function_sieve_bilinear_intersection_axioms (ef K t) V = max 1 (V.valuation (algebraMap Ω K t)) := fun V => by
      rw [ef, integral_element_structure.valuation_of_support_divisor (Function.ne_iff.2 ⟨0, by simp⟩)]
      simp [Finset.univ_fin2]
    rcases le_total (b.1 t) 1 with h1 | h1
    · exact ⟨1, by simp [h1], fun V hV => by simpa [e] using hV t h1⟩
    · have h0 : t ≠ 0 := fun h0 => by simp [h0] at h1
      refine ⟨t, by simp [h1], fun V hV => ?_⟩
      have := (V.valuation_le_one_iff _).2 (hV t⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1))
      rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))] at this
      rw [e, max_eq_right this]
  have root_in_subfield : ∀ (p : ℤ) (E : lattice_integral_closure K) V, integral_element_structure.weight_function_sieve_bilinear_intersection_axioms ((p : ℚ) • E) V = integral_element_structure.weight_function_sieve_bilinear_intersection_axioms E V ^ p := fun p E V => by
    obtain ⟨n, rfl | rfl⟩ := p.eq_nat_or_neg <;> simp [integral_element_structure.divisor_valuation_neg, integral_element_structure.valuation_nsmul_divisor]
  have equivalence_implies_property_transfer : ∀ p q : ℤ, 0 < p * step_mean ψ + q → algebraic_independence_bounding L Ω ((p : ℚ) • N + (q : ℚ) • ef K t) := fun p q hpq => by
    have s1 := h.map₂ (fun a _ => p * a) _ _ (by simp) hψ hψ
    have s2 := h.map₂ (fun a _ => -q * a) _ _ (by simp) g1 g1
    obtain ⟨a, ha, h1⟩ := hS L Ω t ht _ (h.map₂ (· + ·) _ _ (by simp) s1 s2) (by
      have e := h.integral_axioms_2.add _ _ s1 s2
      have e1 := h.integral_axioms_2.smul p _ hψ
      have e2 := h.integral_axioms_2.smul (-q) _ g1
      rw [g2] at e2
      exact hpq.trans_eq (e.trans (congrArg₂ _ e1 (e2.trans (by ring)))).symm)
    refine integral_element_structure.bounded_iff_exists_valuation_bound.2 ⟨algebraMap Ω K a, by simpa using ha, fun V hO => ?_⟩
    obtain ⟨b, hb⟩ := (hU L Ω t ht K V).1.1 hO
    obtain ⟨c, c1, c2⟩ := hc b
    obtain ⟨d, d1, d2⟩ := hf b
    have c0 : c ≠ 0 := by simpa using integral_element_structure.divisor_equiv_nonzero (c2 V hb)
    have d0 : d ≠ 0 := (map_ne_zero b.1).1 (d1 ▸ (zero_lt_one.trans_le (le_max_left _ _)).ne')
    have e0 := mul_ne_zero (zpow_ne_zero p c0) (zpow_ne_zero q d0)
    have := (V.valuation_le_one_iff _).2 (hb (a / (c ^ p * d ^ q)) (by
      rw [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero _).2 e0)),
        ← valuation_antitone_reduced_basis_valuation_3 ((map_ne_zero _).2 e0) ((map_ne_zero _).2 ha), map_mul, map_zpow₀, map_zpow₀,
        log_mul_nonneg (zpow_ne_zero _ ((map_ne_zero _).2 c0)) (zpow_ne_zero _ ((map_ne_zero _).2 d0)), valuation_mul_pow, valuation_mul_pow,
        c1, d1]
      linarith [h1 b]))
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 e0)))] at this
    simpa [integral_element_structure.S_bound_add_le_shift, root_in_subfield, ← d2 V hb, ← integral_element_structure.divisor_equiv_iff_valuation_eq.1 (c2 V hb)] using this
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' a a' => simp [a, a', mul_add]
  | single T r =>
    have key : ∀ p q : ℤ, 0 < p * step_mean ψ + q →
        0 ≤ p * B (Finsupp.single T 1) N + q * B (Finsupp.single T 1) (ef K t) := fun p q hpq => by
      simpa [Rat.smul_def] using hB.effective_hilbert_nullstellensatz_char_zero_reduction_valuation T _ (equivalence_implies_property_transfer p q hpq)
    rw [← mul_one r, ← smul_eq_mul r, ← Finsupp.smul_single, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      Rat.smul_def, Rat.smul_def, mul_left_comm]
    congr 1
    generalize B (Finsupp.single T 1) N = α at key
    generalize B (Finsupp.single T 1) (ef K t) = β at key
    have hβ : 0 ≤ β := by simpa using key 0 1 (by simp)
    have two : ∀ e : ℤ, e * (step_mean ψ * β) ≤ e * α := fun e => le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨q, q_bracket_bound, pm_identity⟩ := exists_rat_btwn (sub_lt_self (e * step_mean ψ) (div_pos hε (add_pos_of_nonneg_of_pos hβ one_pos)))
      have hd : (0 : ℝ) < q.den := Nat.cast_pos.2 q.den_pos
      have hq : (q.num : ℝ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
      have h1 := key (q.den * e) (-q.num) (by push_cast; rw [hq]; nlinarith)
      push_cast at h1
      rw [hq] at h1
      have h2 : 0 ≤ e * α - q * β := le_of_mul_le_mul_left (a := (q.den : ℝ)) (by linarith) hd
      have h3 : ε / (β + 1) * β ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith
    have h1 := two 1
    have h2 := two (-1)
    push_cast at h1 h2
    linarith

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
