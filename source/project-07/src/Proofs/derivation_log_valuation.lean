module
public import Proofs.derivation_valuation_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.main_implication_framework
open Polynomial bounded_height_framework.V.derivation_logarithmic_matrix

namespace field_lifting_and_implicit_function

variable {M : Type} [Field M]

section derivation_valuation_inequality_height_bound_transcendence
variable [CharZero M] (D : Derivation ℚ M M)

theorem derivation_log_product {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a * b) / (a * b) = D a / a + D b / b := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem derivation_log_quotient {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a / b) / (a / b) = D a / a - D b / b := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem derivation_log_multiset_prod (s : Multiset M) (hs : ∀ a ∈ s, a ≠ 0) :
    D s.prod / s.prod = (s.map fun a => D a / a).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs' : ∀ c ∈ s, c ≠ 0 := fun c hc => hs c (Multiset.mem_cons_of_mem hc)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      derivation_log_product D (hs a (Multiset.mem_cons_self a s)) (Multiset.prod_ne_zero fun h => hs' 0 h rfl), ih hs']

end derivation_valuation_inequality_height_bound_transcendence

section Valuation
variable {O : ValuationSubring M}

theorem valuation_quotient_lt_one_derivation_valuation_logarithmic {y z : M} (h : O.valuation y < O.valuation z) : O.valuation (y / z) < 1 := by
  rw [map_div₀, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
  exact h

theorem valuation_div_le_one_derivation_valuation_logarithmic {y z : M} (hz : z ≠ 0) (h : O.valuation y ≤ O.valuation z) :
    O.valuation (y / z) ≤ 1 := by
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz))]
  exact h

theorem valuation_sum_le_one_derivation_valuation_logarithmic (s : Multiset M) (f : M → M) (h : ∀ a ∈ s, O.valuation (f a) ≤ 1) :
    O.valuation (s.map f).sum ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact Valuation.map_add_le _ (h a (Multiset.mem_cons_self a s))
      (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))

theorem valuation_sum_lt_one_derivation_valuation_logarithmic (s : Multiset M) (f : M → M) (h : ∀ a ∈ s, O.valuation (f a) < 1) :
    O.valuation (s.map f).sum < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact Valuation.map_add_lt _ (h a (Multiset.mem_cons_self a s))
      (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))

end Valuation

section Comparison
variable (O : ValuationSubring M) (x a₀ b : M)

def replace_element (a : M) : M :=
  if O.valuation (x - a₀) < O.valuation (a₀ - a) then a₀ - a else b

variable {O x a₀ b}

theorem replace_element_eq_sub {a : M} (h : O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    replace_element O x a₀ b a = a₀ - a := by
  simp [replace_element, h]

theorem replace_element_eq_b {a : M} (h : ¬ O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    replace_element O x a₀ b a = b := by
  simp [replace_element, h]

theorem replace_element_ne_zero (hb : b ≠ 0) (a : M) : replace_element O x a₀ b a ≠ 0 := by
  unfold replace_element
  split_ifs with h
  · intro h0
    rw [h0, map_zero] at h
    exact not_lt_zero h
  · exact hb

theorem valuation_sub_eq_when_strict {a : M} (h : O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    O.valuation (x - a) = O.valuation (a₀ - a) := by
  have : x - a = (x - a₀) + (a₀ - a) := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ h]

theorem valuation_sub_eq_when_not_strict {a : M} (box_extension_bound : O.valuation (x - a₀) ≤ O.valuation (x - a))
    (h : ¬ O.valuation (x - a₀) < O.valuation (a₀ - a)) : O.valuation (x - a) = O.valuation (x - a₀) := by
  refine le_antisymm ?_ box_extension_bound
  have : x - a = (x - a₀) + (a₀ - a) := by ring
  rw [this]
  exact Valuation.map_add_le _ le_rfl (not_lt.1 h)

theorem valuation_prod_eq_under_replace (hvb : O.valuation b = O.valuation (x - a₀)) (s : Multiset M)
    (box_extension_bound : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    O.valuation (s.map (x - ·)).prod = O.valuation (s.map (replace_element O x a₀ b)).prod := by
  rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a ha => ?_
  simp only [Function.comp_apply]
  by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
  · rw [replace_element_eq_sub h, valuation_sub_eq_when_strict h]
  · rw [replace_element_eq_b h, valuation_sub_eq_when_not_strict (box_extension_bound a ha) h, hvb]

theorem valuation_prod_diff_power (hb1 : O.valuation b = 1) (s : Multiset M)
    (box_extension_bound : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    ∃ n : ℕ, O.valuation (s.map (x - ·)).prod =
      O.valuation (s.map (replace_element O x a₀ b)).prod * O.valuation (x - a₀) ^ n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨n, hn⟩ := ih fun c hc => box_extension_bound c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, hn]
    by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
    · refine ⟨n, ?_⟩
      rw [replace_element_eq_sub h, valuation_sub_eq_when_strict h]
      ac_rfl
    · refine ⟨n + 1, ?_⟩
      rw [replace_element_eq_b h, valuation_sub_eq_when_not_strict (box_extension_bound a (Multiset.mem_cons_self a s)) h, hb1, one_mul,
        pow_succ]
      ac_rfl

section auxiliary_system_monotonicity
variable [CharZero M]

theorem derivation_sub_decomposition (D : Derivation ℚ M M) (hb : b ≠ 0) (hx : D x = D a₀ + (x - a₀) * (D b / b)) (a : M) :
    D (x - a) = (x - a) * (D b / b) + (a₀ - a) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
  by_cases hu : a₀ - a = 0
  · obtain rfl : a = a₀ := (sub_eq_zero.1 hu).symm
    rw [map_sub, hx]
    ring
  · have h1 : D ((a₀ - a) / b) = (b * D (a₀ - a) - (a₀ - a) * D b) / b ^ 2 := by
      rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [map_sub D x a, hx, h1, map_sub D a₀ a]
    field_simp
    ring

theorem derivation_log_ratio_bound (strict : Prop) (D : Derivation ℚ M M) (hb : b ≠ 0)
    (hx : D x = D a₀ + (x - a₀) * (D b / b)) {a : M} (hxa : x - a ≠ 0)
    (box_extension_bound : O.valuation (x - a₀) ≤ O.valuation (x - a))
    (hbound : valuation_condition_on_derivation O strict D ((a₀ - a) / b))
    (h_c_prime : O.valuation (a₀ - a) = O.valuation (x - a₀) → O.valuation ((a₀ - a) / b) = 1) :
    O.valuation (D (x - a) / (x - a) - D (replace_element O x a₀ b a) / replace_element O x a₀ b a) ≤ 1 ∧
      (strict → O.valuation
        (D (x - a) / (x - a) - D (replace_element O x a₀ b a) / replace_element O x a₀ b a) < 1) := by
  have key : D (x - a) / (x - a) =
      D b / b + (a₀ - a) / (x - a) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
    rw [derivation_sub_decomposition D hb hx a, add_div, mul_div_cancel_left₀ _ hxa]
    ring
  have hr := hbound.1
  unfold replace_element
  split_ifs with h_integrable_4
  · have hu : a₀ - a ≠ 0 := by
      intro h
      rw [h, map_zero] at h_integrable_4
      exact not_lt_zero h_integrable_4
    have hw : D (a₀ - a) / (a₀ - a) = D b / b + D ((a₀ - a) / b) / ((a₀ - a) / b) := by
      rw [derivation_log_quotient D hu hb]
      ring
    have h1 : (a₀ - a) / (x - a) - 1 = -((x - a₀) / (x - a)) := by
      field_simp
      ring
    have he : D (x - a) / (x - a) - D (a₀ - a) / (a₀ - a) =
        -((x - a₀) / (x - a)) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
      rw [key, hw]
      linear_combination (D ((a₀ - a) / b) / ((a₀ - a) / b)) * h1
    have h_j_bound_2 : O.valuation ((x - a₀) / (x - a)) < 1 :=
      valuation_quotient_lt_one_derivation_valuation_logarithmic (by rw [valuation_sub_eq_when_strict h_integrable_4]; exact h_integrable_4)
    have hlt : O.valuation (-((x - a₀) / (x - a)) * (D ((a₀ - a) / b) / ((a₀ - a) / b))) < 1 := by
      rw [map_mul, Valuation.map_neg]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) h_j_bound_2
    rw [he]
    exact ⟨hlt.le, fun _ => hlt⟩
  · have he : D (x - a) / (x - a) - D b / b =
        (a₀ - a) / (x - a) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
      rw [key]
      ring
    have hle : O.valuation (a₀ - a) ≤ O.valuation (x - a₀) := not_lt.1 h_integrable_4
    have hint : O.valuation ((a₀ - a) / (x - a)) ≤ 1 := valuation_div_le_one_derivation_valuation_logarithmic hxa (hle.trans box_extension_bound)
    rw [he, map_mul]
    refine ⟨mul_le_one' hint hr, fun hs => ?_⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) (valuation_quotient_lt_one_derivation_valuation_logarithmic (hlt.trans_le box_extension_bound))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' hint) (hbound.2 hs (h_c_prime heq))

theorem derivation_prod_ratio_transfer (strict : Prop) (D : Derivation ℚ M M) {c : M} {P Q : Multiset M}
    (hb : b ≠ 0) (hc : c ≠ 0) (hx : D x = D a₀ + (x - a₀) * (D b / b))
    (hxa : ∀ a ∈ P + Q, x - a ≠ 0) (box_extension_bound : ∀ a ∈ P + Q, O.valuation (x - a₀) ≤ O.valuation (x - a))
    (hbound : ∀ a ∈ P + Q, valuation_condition_on_derivation O strict D ((a₀ - a) / b))
    (h_c_prime : ∀ a ∈ P + Q, O.valuation (a₀ - a) = O.valuation (x - a₀) → O.valuation ((a₀ - a) / b) = 1)
    (complex_sign_to_zmod2 : O.valuation (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) = 1 →
      O.valuation (c * (P.map (replace_element O x a₀ b)).prod / (Q.map (replace_element O x a₀ b)).prod) = 1)
    (hcomp : valuation_condition_on_derivation O strict D
      (c * (P.map (replace_element O x a₀ b)).prod / (Q.map (replace_element O x a₀ b)).prod)) :
    valuation_condition_on_derivation O strict D (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) := by
  have hP : ∀ a ∈ P, a ∈ P + Q := fun a ha => Multiset.mem_add.2 (Or.inl ha)
  have hQ : ∀ a ∈ Q, a ∈ P + Q := fun a ha => Multiset.mem_add.2 (Or.inr ha)
  have hw0 : ∀ a ∈ P + Q, replace_element O x a₀ b a ≠ 0 := fun a _ => replace_element_ne_zero hb a
  have H_product_rule : ∀ (f : M → M) (s : Multiset M), (∀ a ∈ s, f a ≠ 0) → (s.map f).prod ≠ 0 := by
    intro f s hs h
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    exact hs a ha h0
  have hmem : ∀ (f : M → M) (s : Multiset M), (∀ a ∈ s, f a ≠ 0) → ∀ y ∈ s.map f, y ≠ 0 := by
    intro f s hs y hy
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    exact hs a ha
  have hsplit : ∀ f : M → M, (∀ a ∈ P + Q, f a ≠ 0) →
      D (c * (P.map f).prod / (Q.map f).prod) / (c * (P.map f).prod / (Q.map f).prod) =
        D c / c + (P.map fun a => D (f a) / f a).sum - (Q.map fun a => D (f a) / f a).sum := by
    intro f hf
    have hfP : ∀ a ∈ P, f a ≠ 0 := fun a ha => hf a (hP a ha)
    have lin_indep : ∀ a ∈ Q, f a ≠ 0 := fun a ha => hf a (hQ a ha)
    rw [derivation_log_quotient D (mul_ne_zero hc (H_product_rule f P hfP)) (H_product_rule f Q lin_indep), derivation_log_product D hc (H_product_rule f P hfP),
      derivation_log_multiset_prod D _ (hmem f P hfP), derivation_log_multiset_prod D _ (hmem f Q lin_indep), Multiset.map_map, Multiset.map_map]
    rfl
  have hdiff : D (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) / (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) =
      D (c * (P.map (replace_element O x a₀ b)).prod / (Q.map (replace_element O x a₀ b)).prod) /
          (c * (P.map (replace_element O x a₀ b)).prod / (Q.map (replace_element O x a₀ b)).prod) +
        ((P.map fun a => D (x - a) / (x - a) - D (replace_element O x a₀ b a) / replace_element O x a₀ b a).sum -
          (Q.map fun a => D (x - a) / (x - a) - D (replace_element O x a₀ b a) / replace_element O x a₀ b a).sum) := by
    rw [hsplit (fun a => x - a) hxa, hsplit (replace_element O x a₀ b) hw0, Multiset.sum_map_sub, Multiset.sum_map_sub]
    ring
  have h_sum_bound_3 := fun a (ha : a ∈ P + Q) =>
    derivation_log_ratio_bound strict D hb hx (hxa a ha) (box_extension_bound a ha) (hbound a ha) (h_c_prime a ha)
  refine ⟨?_, fun hs boolean_component_weight => ?_⟩
  · rw [hdiff]
    exact Valuation.map_add_le _ hcomp.1 (Valuation.map_sub_le _
      (valuation_sum_le_one_derivation_valuation_logarithmic P _ fun a ha => (h_sum_bound_3 a (hP a ha)).1)
      (valuation_sum_le_one_derivation_valuation_logarithmic Q _ fun a ha => (h_sum_bound_3 a (hQ a ha)).1))
  · rw [hdiff]
    exact Valuation.map_add_lt _ (hcomp.2 hs (complex_sign_to_zmod2 boolean_component_weight)) (Valuation.map_sub_lt _
      (valuation_sum_lt_one_derivation_valuation_logarithmic P _ fun a ha => (h_sum_bound_3 a (hP a ha)).2 hs)
      (valuation_sum_lt_one_derivation_valuation_logarithmic Q _ fun a ha => (h_sum_bound_3 a (hQ a ha)).2 hs))

end auxiliary_system_monotonicity

end Comparison

variable [CharZero M]

theorem power_eq_implies_unit {Γ : Type*} [CommGroupWithZero Γ] {y δ : Γ} {n m : ℕ} (hδ : δ ≠ 0)
    (h : y * δ ^ n = δ ^ m) (kernel_nonzero : ∀ k : ℕ, 0 < k → δ ^ k ≠ y ∧ δ ^ k ≠ y⁻¹) : y = 1 := by
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_comm (δ ^ n)] at h
    have hy : y = δ ^ k := mul_right_cancel₀ (pow_ne_zero n hδ) h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hy, hk, pow_zero]
    · exact absurd hy.symm (kernel_nonzero k hk).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h' : y * δ ^ (k + 1) * δ ^ m = 1 * δ ^ m := by
      rw [one_mul, mul_assoc, ← pow_add]
      convert h using 3
      omega
    have h1 : y * δ ^ (k + 1) = 1 := mul_right_cancel₀ (pow_ne_zero m hδ) h'
    exact absurd (eq_inv_of_mul_eq_one_right h1) (kernel_nonzero (k + 1) k.succ_pos).2

theorem valuation_root_exists (O : ValuationSubring M) (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] {h : M}
    (hh : h ∈ K₀) {γ : O.ValueGroup} {k : ℕ} (hk : 0 < k) (boolean_component_weight : O.valuation h = γ ^ k) :
    ∃ w ∈ K₀, O.valuation w = γ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨h, hh⟩ : K₀) hk
  refine ⟨z, z.2, ?_⟩
  have hz' : (z : M) ^ k = h := by simpa using congrArg (fun t : K₀ => (t : M)) hz
  have : O.valuation (z : M) ^ k = γ ^ k := by rw [← map_pow, hz', boolean_component_weight]
  exact (pow_left_inj₀ zero_le zero_le hk.ne').1 this

theorem rational_function_decomposition_over_alg_closed (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] (x : M) {g : M}
    (hg : g ∈ K₀ ⊔ IntermediateField.adjoin ℚ {x}) :
    ∃ (c : M) (P Q : Multiset M), c ∈ K₀ ∧ (∀ a ∈ P + Q, a ∈ K₀) ∧
      g = c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod := by
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.mem_restrictScalars,
    IntermediateField.mem_adjoin_simple_iff] at hg
  obtain ⟨r, s, rfl⟩ := hg
  have key : ∀ p : K₀[X],
      aeval x p = (p.leadingCoeff : M) * ((p.roots.map fun a : K₀ => (a : M)).map (x - ·)).prod := by
    intro p
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    simp [map_multiset_prod, Multiset.map_map]
  refine ⟨(r.leadingCoeff : M) / s.leadingCoeff, r.roots.map fun a : K₀ => (a : M),
    s.roots.map fun a : K₀ => (a : M), div_mem r.leadingCoeff.2 s.leadingCoeff.2, ?_, ?_⟩
  · intro a ha
    rcases Multiset.mem_add.1 ha with ha | ha <;>
    · obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 ha
      exact y.2
  · rw [key r, key s]
    ring

theorem alg_closed_algebraic_implies_in_field (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] {x : M} (h : IsAlgebraic K₀ x) :
    x ∈ K₀ := by
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible K₀ (minpoly.irreducible h.isIntegral)
  obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 (natDegree_eq_of_degree_eq_some h1)
  rw [← hy]
  exact y.2

theorem transcendental_derivation_exists (dual : existence_dual_derivations) (K₀ : IntermediateField ℚ M) {x : M}
    (hx : Transcendental K₀ x) : ∃ E : Derivation ℚ M M, (∀ y ∈ K₀, E y = 0) ∧ E x = 1 := by
  have hind : AlgebraicIndepOn K₀ id ({x} : Set M) :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set M))).2 hx
  obtain ⟨t, hxt, ht⟩ := exists_isTranscendenceBasis_superset hind
  classical
  obtain ⟨E, h_e_eq_zero, fourier_parity⟩ := dual M K₀ t ((↑) : t → M) ht
  refine ⟨E ⟨x, hxt rfl⟩, h_e_eq_zero _, ?_⟩
  simpa using fourier_parity ⟨x, hxt rfl⟩ ⟨x, hxt rfl⟩

end field_lifting_and_implicit_function

open field_lifting_and_implicit_function

theorem opaque_theorem_derivation_valuation_extension : dual_derivations_implication := by
  intro dual M _ _ O K₀ hK₀ x
  by_cases hxK : x ∈ K₀
  · have hsup : K₀ ⊔ IntermediateField.adjoin ℚ {x} = K₀ :=
      sup_eq_left.2 (IntermediateField.adjoin_simple_le_iff.2 hxK)
    intro Ξ h_stabilizer_3
    exact ⟨Ξ, fun g hg => hsup ▸ h_stabilizer_3 g hg, fun strict D hD => ⟨D, fun _ _ => rfl, hD⟩⟩
  classical
  have pred_trace : Transcendental K₀ x := fun h => hxK (alg_closed_algebraic_implies_in_field K₀ h)
  obtain ⟨E, h_e_eq_zero, fourier_parity⟩ := transcendental_derivation_exists dual K₀ pred_trace
  have hxa : ∀ a ∈ K₀, x - a ≠ 0 := fun a ha h => hxK (sub_eq_zero.1 h ▸ ha)
  intro Ξ h_stabilizer_3
  choose c P Q h_alg_map_in_e hPQ hfac using fun g : Ξ => rational_function_decomposition_over_alg_closed K₀ x (h_stabilizer_3 g g.2)
  let A : Finset M := insert 0 (Ξ.attach.biUnion fun g => (P g + Q g).toFinset)
  have hA : ∀ a ∈ A, a ∈ K₀ := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact zero_mem _
    · obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.1 ha
      exact hPQ g a (Multiset.mem_toFinset.1 hg)
  have h_mem_a : ∀ (g : Ξ), ∀ a ∈ P g + Q g, a ∈ A := fun g a ha =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨g, Finset.mem_attach _ _, Multiset.mem_toFinset.2 ha⟩)
  obtain ⟨a₀, min_image_exists, ha₀⟩ := A.exists_min_image (fun a => O.valuation (x - a)) ⟨0, Finset.mem_insert_self _ _⟩
  have hδ : x - a₀ ≠ 0 := hxa a₀ (hA a₀ min_image_exists)
  have h_delta_v_le : O.valuation (x - a₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hδ
  obtain ⟨b, h_derivative_bound_4, corollary_Q, h_val_cond⟩ : ∃ b ∈ K₀, b ≠ 0 ∧ (O.valuation b = O.valuation (x - a₀) ∨
      (b = 1 ∧ ∀ h ∈ K₀, O.valuation h ≠ O.valuation (x - a₀))) := by
    by_cases hex : ∃ h ∈ K₀, O.valuation h = O.valuation (x - a₀)
    · obtain ⟨h, hK, boolean_component_weight⟩ := hex
      refine ⟨h, hK, fun h0 => ?_, Or.inl boolean_component_weight⟩
      rw [h0, map_zero] at boolean_component_weight
      exact h_delta_v_le boolean_component_weight.symm
    · simp only [not_exists, not_and] at hex
      exact ⟨1, one_mem _, one_ne_zero, Or.inr ⟨rfl, hex⟩⟩
  have hwK : ∀ a ∈ K₀, replace_element O x a₀ b a ∈ K₀ := by
    intro a ha
    unfold replace_element
    split_ifs
    · exact sub_mem (hA a₀ min_image_exists) ha
    · exact h_derivative_bound_4
  have h_prod_in_k0 : ∀ s : Multiset M, (∀ a ∈ s, a ∈ K₀) → (s.map (replace_element O x a₀ b)).prod ∈ K₀ := by
    intro s hs
    refine multiset_prod_mem _ fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    exact hwK a (hs a ha)
  have forall_g_product_bound : ∀ g : Ξ, c g * ((P g).map (replace_element O x a₀ b)).prod /
      ((Q g).map (replace_element O x a₀ b)).prod ∈ K₀ := fun g =>
    div_mem (mul_mem (h_alg_map_in_e g) (h_prod_in_k0 _ fun a ha => hPQ g a (Multiset.mem_add.2 (Or.inl ha))))
      (h_prod_in_k0 _ fun a ha => hPQ g a (Multiset.mem_add.2 (Or.inr ha)))
  let finite_subset_k0 : Finset M := A.image (fun a => (a₀ - a) / b) ∪ Ξ.attach.image fun g =>
    c g * ((P g).map (replace_element O x a₀ b)).prod / ((Q g).map (replace_element O x a₀ b)).prod
  have h_all_in_k0_2 : ∀ y ∈ finite_subset_k0, y ∈ K₀ := by
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      exact div_mem (sub_mem (hA a₀ min_image_exists) (hA a ha)) h_derivative_bound_4
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
      exact forall_g_product_bound g
  refine ⟨finite_subset_k0, h_all_in_k0_2, fun strict D hD => ?_⟩
  obtain ⟨D', h_derivation_ext, h_d_le_iterate⟩ : ∃ D' : Derivation ℚ M M, (∀ y ∈ K₀, D' y = D y) ∧
      D' x = D a₀ + (x - a₀) * (D b / b) :=
    ⟨D + (D a₀ + (x - a₀) * (D b / b) - D x) • E, fun y hy => by simp [h_e_eq_zero y hy], by simp [fourier_parity]⟩
  rw [← h_derivation_ext a₀ (hA a₀ min_image_exists), ← h_derivation_ext b h_derivative_bound_4] at h_d_le_iterate
  have hbound : ∀ y ∈ finite_subset_k0, valuation_condition_on_derivation O strict D' y := by
    intro y hy
    unfold valuation_condition_on_derivation
    rw [h_derivation_ext y (h_all_in_k0_2 y hy)]
    exact hD y hy
  refine ⟨D', h_derivation_ext, fun g hg => ?_⟩
  by_cases hg0 : g = 0
  · subst hg0
    simp [valuation_condition_on_derivation]
  have hfg : g = c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (x - ·)).prod / ((Q ⟨g, hg⟩).map (x - ·)).prod :=
    hfac ⟨g, hg⟩
  have hc0 : c ⟨g, hg⟩ ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_div] at hfg
    exact hg0 hfg
  have box_extension_bound : ∀ a ∈ P ⟨g, hg⟩ + Q ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => ha₀ a (h_mem_a _ a ha)
  have h_remaining_assumption : ∀ a ∈ P ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => box_extension_bound a (Multiset.mem_add.2 (Or.inl ha))
  have n_lt_q : ∀ a ∈ Q ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => box_extension_bound a (Multiset.mem_add.2 (Or.inr ha))
  rw [hfg]
  refine derivation_prod_ratio_transfer strict D' corollary_Q hc0 h_d_le_iterate (fun a ha => hxa a (hA a (h_mem_a _ a ha))) box_extension_bound
    (fun a ha => hbound _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (h_mem_a _ a ha)))) ?_ ?_
    (hbound _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))))
  · intro a ha heq
    rcases h_val_cond with hvb | ⟨-, hnone⟩
    · rw [map_div₀, heq, hvb, div_self h_delta_v_le]
    · exact absurd heq (hnone _ (sub_mem (hA a₀ min_image_exists) (hA a (h_mem_a _ a ha))))
  · rcases h_val_cond with hvb | ⟨rfl, hnone⟩
    · have boolean_component_weight : O.valuation (c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (x - ·)).prod / ((Q ⟨g, hg⟩).map (x - ·)).prod) =
          O.valuation (c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (replace_element O x a₀ b)).prod /
            ((Q ⟨g, hg⟩).map (replace_element O x a₀ b)).prod) := by
        rw [map_div₀, map_mul, map_div₀, map_mul, valuation_prod_eq_under_replace hvb _ h_remaining_assumption, valuation_prod_eq_under_replace hvb _ n_lt_q]
      exact fun h1 => boolean_component_weight ▸ h1
    · intro h1
      obtain ⟨n, hn⟩ := valuation_prod_diff_power (b := 1) (map_one _) (P ⟨g, hg⟩) h_remaining_assumption
      obtain ⟨m, hm⟩ := valuation_prod_diff_power (b := 1) (map_one _) (Q ⟨g, hg⟩) n_lt_q
      have subgroup_le : O.valuation ((Q ⟨g, hg⟩).map (replace_element O x a₀ 1)).prod ≠ 0 := by
        refine (Valuation.ne_zero_iff _).2 fun h => ?_
        obtain ⟨a, -, h0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
        exact replace_element_ne_zero one_ne_zero a h0
      refine power_eq_implies_unit (n := n) (m := m) h_delta_v_le ?_ fun k hk => ⟨fun heq => ?_, fun heq => ?_⟩
      · rw [map_div₀, map_mul, hn, hm, div_eq_one_iff_eq (mul_ne_zero subgroup_le (pow_ne_zero _ h_delta_v_le))] at h1
        rw [map_div₀, map_mul, div_mul_eq_mul_div, div_eq_iff subgroup_le, mul_assoc, h1, mul_comm]
      · obtain ⟨w, hwK, hw⟩ := valuation_root_exists O K₀ (forall_g_product_bound ⟨g, hg⟩) hk heq.symm
        exact hnone w hwK hw
      · obtain ⟨w, hwK, hw⟩ := valuation_root_exists O K₀ (inv_mem (forall_g_product_bound ⟨g, hg⟩)) hk
          (by rw [map_inv₀]; exact heq.symm)
        exact hnone w hwK hw

end bounded_height_framework.V.main_implication_framework
