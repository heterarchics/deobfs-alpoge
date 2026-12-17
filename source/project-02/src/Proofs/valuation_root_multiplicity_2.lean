import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

private noncomputable def valuation_root_multiplicity_sum (b : Valuation Ω ℝ≥0) (l : L) (p : Polynomial Ω) : ℤ :=
  ∑ᶠ (c : Ω) (_ : b (c - algebraMap L Ω l) < 1), (p.rootMultiplicity c : ℤ)

private theorem near_roots_finite (l : L) {p : Polynomial Ω} (hp : p ≠ 0) :
    {c | b (c - algebraMap L Ω l) < 1 ∧ (p.rootMultiplicity c : ℤ) ≠ 0}.Finite := by
  refine (p.roots.toFinset.finite_toSet).subset fun c hc => ?_
  have h0 : 0 < p.rootMultiplicity c := by
    have := hc.2
    omega
  simpa [Multiset.mem_toFinset, mem_roots hp] using (rootMultiplicity_pos hp).1 h0

private theorem valuation_root_multiplicity_mul (l : L) {p q : Polynomial Ω} (hp : p ≠ 0) (hq : q ≠ 0) :
    valuation_root_multiplicity_sum b l (p * q) = valuation_root_multiplicity_sum b l p + valuation_root_multiplicity_sum b l q := by
  unfold valuation_root_multiplicity_sum
  rw [← tsum_add_finitely_supported _ (near_roots_finite l hp) (near_roots_finite l hq)]
  refine finsum_congr fun c => finsum_congr fun _ => ?_
  rw [rootMultiplicity_mul (mul_ne_zero hp hq)]
  push_cast
  rfl

private theorem valuation_root_multiplicity_const (l : L) (a : Ω) : valuation_root_multiplicity_sum b l (C a) = 0 := by
  simp [valuation_root_multiplicity_sum, rootMultiplicity_C]

private theorem valuation_root_multiplicity_linear (l : L) (c : Ω) :
    valuation_root_multiplicity_sum b l (X - C c) = if b (c - algebraMap L Ω l) < 1 then 1 else 0 := by
  unfold valuation_root_multiplicity_sum
  rw [tsum_finite_support_eq_finset_sum _ _ {c} fun x _ hx => by
    rw [rootMultiplicity_X_sub_C] at hx
    by_contra h
    simp_all]
  by_cases h : b (c - algebraMap L Ω l) < 1 <;> simp [h, rootMultiplicity_X_sub_C]

private theorem const_approximates_x {a : Ω} {a' : L} (h : b (a - algebraMap L Ω a') < 1) :
    reduction_data_structure_perturbed_var_map_bounds b (C a) (C a') := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using h
  · simp [coeff_C, hk.ne']

private theorem linear_factor_approximates {c : Ω} {c' : L} (h : b (c - algebraMap L Ω c') < 1) :
    reduction_data_structure_perturbed_var_map_bounds b (X - C c) (X - C c') := by
  intro k
  rcases k with _ | _ | k
  · rw [← b.map_neg]
    convert h using 2
    simp [coeff_X_zero]
    ring
  · simp [coeff_X]
  · simp [coeff_X]

private theorem unit_approximates_one {d : Ω} (h : b d < 1) : reduction_data_structure_perturbed_var_map_bounds b (1 - C d * X) (1 : Polynomial L) := by
  intro k
  simp only [coeff_sub, coeff_one, coeff_C_mul_X]
  rcases k with _ | _ | k
  · simp
  · simpa using h
  · simp

private theorem approximation_factor_lift (hK : gauss_valuation_axioms L b) {p u q : Polynomial Ω} {p' u' : Polynomial L} (hpu : p = u * q)
    (hp : reduction_data_structure_perturbed_var_map_bounds b p p') (hp0 : p' ≠ 0) (hu : reduction_data_structure_perturbed_var_map_bounds b u u') (hu0 : u' ≠ 0) :
    ∃ q' : Polynomial L, reduction_data_structure_perturbed_var_map_bounds b q q' ∧ p' = u' * q' ∧ q' ≠ 0 := by
  have h1 : gauss_valuation_poly b u = 1 := le_antisymm (hK.size u u' hu).1 (not_lt.1 fun h => hu0 ((hK.size u u' hu).2.2 h))
  have h2 : gauss_valuation_poly b q ≤ 1 := by
    have := (hK.size p p' hp).1
    rwa [hpu, hK.mul, h1, one_mul] at this
  obtain ⟨q', hq⟩ := hK.red q h2
  have h3 : p' = u' * q' := hK.uniq p _ _ hp (hpu ▸ hK.cast_zmod_mul u q u' q' hu hq)
  exact ⟨q', hq, h3, fun h => hp0 (by simp [h3, h])⟩

private theorem approximation_implies_nonzero (hK : gauss_valuation_axioms L b) {p : Polynomial Ω} {p' : Polynomial L} (hp : reduction_data_structure_perturbed_var_map_bounds b p p')
    (hp0 : p' ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact hp0 ((hK.size 0 p' hp).2.2 (by simp [(hK.zero 0).2]))

private theorem valuation_root_multiplicity_degree_zero (hb : rank_one_valuation_extension L b) (hK : gauss_valuation_axioms L b) (l : L) {p : Polynomial Ω} {p' : Polynomial L}
    (hd : p.natDegree = 0) (hp : reduction_data_structure_perturbed_var_map_bounds b p p') :
    valuation_root_multiplicity_sum b l p = p'.rootMultiplicity l := by
  have hle : b (p.coeff 0) ≤ 1 := by
    have := (hK.size p p' hp).1
    exact (hK.coeff p 0).trans this
  obtain ⟨a', ha'⟩ := hb.residue _ hle
  have hC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
  have : p' = C a' := hK.uniq p _ _ hp (hC ▸ const_approximates_x ha')
  rw [hC, valuation_root_multiplicity_const, this, rootMultiplicity_C]
  rfl

private theorem valuation_root_multiplicity_eq_root_multiplicity (hb : rank_one_valuation_extension L b) (hK : gauss_valuation_axioms L b) (l : L) (n : ℕ) :
    ∀ (p : Polynomial Ω) (p' : Polynomial L), p.natDegree = n → reduction_data_structure_perturbed_var_map_bounds b p p' → p' ≠ 0 →
      valuation_root_multiplicity_sum b l p = p'.rootMultiplicity l := by
  have := hb.closed
  induction n with
  | zero => exact fun p p' hd hp hp0 => valuation_root_multiplicity_degree_zero hb hK l hd hp
  | succ n ih =>
    intro p p' hd hp hp0
    have hpne := approximation_implies_nonzero hK hp hp0
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hpne, hd]; exact_mod_cast Nat.succ_ne_zero n)
    set q := p /ₘ (X - C c) with hq_def
    have hpq : p = (X - C c) * q := ((mul_divByMonic_eq_iff_isRoot).2 hc).symm
    have h_fourth_component_3 : q.natDegree = n := by
      rw [hq_def, natDegree_divByMonic _ (monic_X_sub_C c), hd, natDegree_X_sub_C]; rfl
    have h_q_ne_zero_2 : q ≠ 0 := fun h => hpne (by rw [hpq, h, mul_zero])
    have pushforward_nonzero : (X - C c : Polynomial Ω) ≠ 0 := X_sub_C_ne_zero c
    by_cases hcb : b c ≤ 1
    · obtain ⟨c', hc'⟩ := hb.residue c hcb
      have h_sum_bound : (X - C c' : Polynomial L) ≠ 0 := X_sub_C_ne_zero c'
      obtain ⟨q', hq, hpq', zero_character_bounded_denominator⟩ := approximation_factor_lift hK hpq hp hp0 (linear_factor_approximates hc') h_sum_bound
      rw [hpq, valuation_root_multiplicity_mul l pushforward_nonzero h_q_ne_zero_2, valuation_root_multiplicity_linear, ih q q' h_fourth_component_3 hq zero_character_bounded_denominator, hpq',
        rootMultiplicity_mul (mul_ne_zero h_sum_bound zero_character_bounded_denominator), rootMultiplicity_X_sub_C]
      have key : b (c - algebraMap L Ω l) < 1 ↔ l = c' :=
        ⟨fun h => hb.ultrametric_separation h hc', fun h => h ▸ hc'⟩
      by_cases hl : l = c'
      · subst hl
        simp [hc']
      · simp [hl, key]
    · have hc0 : c ≠ 0 := by rintro rfl; simp at hcb
      have moller_column_decomposition : b c⁻¹ < 1 := by
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ (not_le.1 hcb)
      set u : Polynomial Ω := 1 - C c⁻¹ * X
      set q₂ : Polynomial Ω := C (-c) * q
      have h_linear_map_2 : X - C c = C (-c) * u := by
        simp only [u, mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ hc0, C_neg, C_1]
        ring
      have hpu : p = u * q₂ := by rw [hpq, h_linear_map_2]; simp only [q₂]; ring
      have u_ne_zero : u ≠ 0 := fun h => pushforward_nonzero (by rw [h_linear_map_2, h, mul_zero])
      have h_q2_ne_zero : q₂ ≠ 0 := mul_ne_zero (by simpa using hc0) h_q_ne_zero_2
      have h_q2_nat_degree : q₂.natDegree = n := by rw [natDegree_C_mul (neg_ne_zero.2 hc0), h_fourth_component_3]
      obtain ⟨q', hq, hpq', zero_character_bounded_denominator⟩ := approximation_factor_lift hK hpu hp hp0 (unit_approximates_one moller_column_decomposition) one_ne_zero
      have h_integrable_9 : ¬b (c - algebraMap L Ω l) < 1 := fun h => hcb (hb.le_of_tendsto_const h)
      have hu : valuation_root_multiplicity_sum b     l u = 0 := by
        have h1 : valuation_root_multiplicity_sum     b l (X - C c) = valuation_root_multiplicity_sum b l (C (-c)) + valuation_root_multiplicity_sum b l u := by
          rw [h_linear_map_2, valuation_root_multiplicity_mul l (by simpa using hc0) u_ne_zero]
        have h2 : (if b (c - algebraMap L Ω l) < 1 then (1 : ℤ) else 0) = 0 := by simp [h_integrable_9]
        rw [valuation_root_multiplicity_linear, h2,      valuation_root_multiplicity_const, zero_add] at h1
        exact h1.symm
      rw [hpu, valuation_root_multiplicity_mul        l u_ne_zero h_q2_ne_zero, hu, zero_add, ih q₂ q' h_q2_nat_degree hq zero_character_bounded_denominator, hpq', one_mul]

theorem valuation_root_multiplicity_implication_valuation_residue_field_approximation_2 : valuation_root_multiplicity_implication_valuation_residue_field_approximation_3 := by
  intro hPL L Ω _ _ _ b hb p p' l hp hp0
  exact valuation_root_multiplicity_eq_root_multiplicity hb (hPL L Ω b hb) l _ p p' rfl hp hp0

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
