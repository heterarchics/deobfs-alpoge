import Proofs.valuation_scaling_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : galois_frame_structure L} {t : Ω}

variable (Ω) in
def valuation_reduction_data_reduced_basis_valuation.o (V : valuation_reduction_data_reduced_basis_valuation F S) (i : S.ι) (P : valuation_subring_data_reduced_basis_valuation L (S.K i)) (a : F) : ℤ :=
  P.to_fin_conversion (V.red i (Classical.epsilon (fun c : Ω => V.v i (c • a) = 1) • a))

namespace compatible_valuation_axioms
variable {b : ring_hom_data L t} {V : valuation_reduction_data_reduced_basis_valuation F S} (h : compatible_valuation_axioms b.1 V) (hC : conjecture_bundle_reduced_basis_valuation) (hR : integral_valuation_structure L t)
include h

include hR in
theorem reduction_scaling_existence {i : S.ι} {e : Ω} (he : b.1 e = 1) {a : F} (ha : V.v i a ≤ 1) :
    ∃ l : L, l ≠ 0 ∧ b.1 (e - algebraMap L Ω l) < 1 ∧ V.red i (e • a) = algebraMap L (S.K i) l * V.red i a := by
  obtain ⟨l, hl⟩ := hR.residue b e he.le
  refine ⟨l, ?_, hl, ?_⟩
  · rintro rfl
    simp [he] at hl
  · rw [Algebra.smul_def, h.cast_zmod_mul i _ _ ((h.ext i e).trans he).le ha, h.red_algebraMap_omega (b.b_algebraMap_le_one l) hl]

theorem unique_threshold_index {i : S.ι} (hg : ∀ f, ∃ c, V.v i f = b.1 c) {a : F} (ha : a ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ V.v i (c • a) = 1 := by
  obtain ⟨c, hc⟩ := hg a
  have h0 : b.1 c ≠ 0 := hc ▸ (map_ne_zero _).mpr ha
  exact ⟨c⁻¹, inv_ne_zero ((map_ne_zero _).mp h0), by rw [h.val_smul_valuation_order_reduction, hc, map_inv₀, inv_mul_cancel₀ h0]⟩

include hC hR

theorem order_well_defined_valuation_order_reduction {i : S.ι} (P : valuation_subring_data_reduced_basis_valuation L (S.K i)) {a : F} {c c' : Ω} (hc : V.v i (c • a) = 1)
    (hc' : V.v i (c' • a) = 1) : P.to_fin_conversion (V.red i (c • a)) = P.to_fin_conversion (V.red i (c' • a)) := by
  have h0 : c' ≠ 0 := by
    rintro rfl
    simp at hc'
  have e : c • a = (c / c') • c' • a := by rw [smul_smul, div_mul_cancel₀ _ h0]
  have he : b.1 (c / c') = 1 := by rwa [e, h.val_smul_valuation_order_reduction, hc', mul_one] at hc
  obtain ⟨l, hl, -, hr⟩ := h.reduction_scaling_existence hR he hc'.le
  rw [e, hr, P.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base hl]

theorem order_unfold {i : S.ι} (P : valuation_subring_data_reduced_basis_valuation L (S.K i)) {a : F} {c : Ω} (hc : V.v i (c • a) = 1) :
    V.o Ω i P a = P.to_fin_conversion (V.red i (c • a)) :=
  h.order_well_defined_valuation_order_reduction hC hR P (Classical.epsilon_spec (p := fun c : Ω => V.v i (c • a) = 1) ⟨c, hc⟩) hc

theorem order_unit_valuation {i : S.ι} (P : valuation_subring_data_reduced_basis_valuation L (S.K i)) {a : F} (ha : V.v i a = 1) : V.o Ω i P a = P.to_fin_conversion (V.red i a) := by
  simpa using h.order_unfold hC hR P (c := 1) (by simpa using ha)

theorem order_algebra_map_zero {i : S.ι} (P : valuation_subring_data_reduced_basis_valuation L (S.K i)) {e : Ω} (he : e ≠ 0) : V.o Ω i P (algebraMap Ω F e) = 0 := by
  have e1 : e⁻¹ • algebraMap Ω F e = 1 := by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ he, map_one]
  rw [h.order_unfold hC hR P (c := e⁻¹) (by rw [e1, map_one]), e1, h.red_one_eq_one, P.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio]

variable {i : S.ι} (hg : ∀ f, ∃ c, V.v i f = b.1 c) (P : valuation_subring_data_reduced_basis_valuation L (S.K i))
include hg

theorem order_multiplicative_valuation_order_reduction {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) : V.o Ω i P (a * a') = V.o Ω i P a + V.o Ω i P a' := by
  obtain ⟨c, -, hc⟩ := h.unique_threshold_index hg ha
  obtain ⟨c', -, hc'⟩ := h.unique_threshold_index hg ha'
  have e : (c * c') • (a * a') = (c • a) * (c' • a') := by rw [smul_mul_smul_comm]
  rw [h.order_unfold hC hR P (c := c * c') (by rw [e, map_mul, hc, hc', mul_one]), h.order_unfold hC hR P hc, h.order_unfold hC hR P hc', e,
    h.cast_zmod_mul i _ _ hc.le hc'.le,
    hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ P _ _ ((h.red_ne_zero_iff_val_eq_one hc.le).mp hc) ((h.red_ne_zero_iff_val_eq_one hc'.le).mp hc')]

theorem order_inverse_negation {a : F} (ha : a ≠ 0) : V.o Ω i P a⁻¹ = -V.o Ω i P a := by
  have h1 := h.order_multiplicative_valuation_order_reduction hC hR hg P ha (inv_ne_zero ha)
  have h2 := h.order_algebra_map_zero hC hR P (one_ne_zero (α := Ω))
  rw [map_one] at h2
  rw [mul_inv_cancel₀ ha, h2] at h1
  omega

theorem valuation_of_smul_eq_valuation {e : Ω} (he : e ≠ 0) {a : F} (ha : a ≠ 0) : V.o Ω i P (e • a) = V.o Ω i P a := by
  rw [Algebra.smul_def, h.order_multiplicative_valuation_order_reduction hC hR hg P ((map_ne_zero _).mpr he) ha, h.order_algebra_map_zero hC hR P he, zero_add]

theorem valuation_of_perturbation_eq {a a' : F} (hlt : V.v i (a' - a) < V.v i a) : V.o Ω i P a' = V.o Ω i P a := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hlt
  obtain ⟨c, hc0, hc⟩ := h.unique_threshold_index hg ha
  have h1 : V.v i (c • a' - c • a) < 1 := by
    rw [← smul_sub, ← hc, h.val_smul_valuation_order_reduction, h.val_smul_valuation_order_reduction]
    exact mul_lt_mul_of_pos_left hlt (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hc0))
  have h2 : V.v i (c • a') = 1 := by
    rw [← hc]
    exact Valuation.map_eq_of_sub_lt _ (hc ▸ h1)
  rw [h.order_unfold hC hR P hc, h.order_unfold hC hR P h2, (h.cast_zmod_eq_iff_dvd h2.le hc.le).mpr h1]

end compatible_valuation_axioms

theorem good_model.fiber_weight_equals_sum {b : ring_hom_data L t} {M : reduction_problem_data Ω F S} (h : good_model b.1 M) (hC : conjecture_bundle_reduced_basis_valuation) (hR : integral_valuation_structure L t)
    (hg : ∀ i f, ∃ c, M.v i f = b.1 c) (β : S.dependent_pair_type) {a : F} (ha : a ≠ 0) : M.haar_measure_def β a =
      M.tovaluation_reduction_data_reduced_basis_valuation.o Ω β.1 β.2 a + if β ∈ S.count_in_N then M.tovaluation_reduction_data_reduced_basis_valuation.o Ω (S.H_dominates_image β).1 (S.H_dominates_image β).2 a else 0 := by
  obtain ⟨c, -, hc⟩ := h.tocompatible_valuation_axioms.unique_threshold_index (hg β.1) ha
  obtain ⟨c', -, hc'⟩ := h.tocompatible_valuation_axioms.unique_threshold_index (hg (S.H_dominates_image β).1) ha
  rw [h.tocompatible_valuation_axioms.order_unfold hC hR _ hc, h.tocompatible_valuation_axioms.order_unfold hC hR _ hc']
  exact h.slope β a c c' hc hc'

def root_set_of_polynomial (p : valuation_subring_data_reduced_basis_valuation Ω F → Prop) (a : F) : ℤ := ∑ᶠ (x) (_ : p x), x.to_fin_conversion a

theorem finitely_supported_sum_as_finset_sum (p : valuation_subring_data_reduced_basis_valuation Ω F → Prop) (a : F) (s : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) (hs : ∀ x, p x → x.to_fin_conversion a ≠ 0 → x ∈ s) :
    root_set_of_polynomial p a = ∑ x ∈ s, if p x then x.to_fin_conversion a else 0 := by
  have e : (fun x => ∑ᶠ (_ : p x), x.to_fin_conversion a) = fun x => if p x then x.to_fin_conversion a else 0 := funext fun x => finsum_eq_if
  unfold root_set_of_polynomial
  rw [e]
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  by_cases hp : p x
  · exact hs x hp (by simpa [hp] using hx)
  · simp [hp] at hx

theorem finitely_supported_sum_vanishes {p : valuation_subring_data_reduced_basis_valuation Ω F → Prop} {a : F} (h : ∀ x, p x → x.to_fin_conversion a = 0) : root_set_of_polynomial p a = 0 := by
  rw [finitely_supported_sum_as_finset_sum p a ∅ fun x hp hx => (hx (h x hp)).elim, Finset.sum_empty]

theorem finitely_supported_sum_multiplicative [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (p : valuation_subring_data_reduced_basis_valuation Ω F → Prop) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    root_set_of_polynomial p (a * a') = root_set_of_polynomial p a + root_set_of_polynomial p a' := by
  let s := (hC.valuation_finite_support_3 Ω F a ha).toFinset ∪ (hC.valuation_finite_support_3 Ω F a' ha').toFinset
  have h1 : ∀ x, x.to_fin_conversion a ≠ 0 → x ∈ s := fun x hx => Finset.mem_union_left _ (by simpa using hx)
  have h2 : ∀ x, x.to_fin_conversion a' ≠ 0 → x ∈ s := fun x hx => Finset.mem_union_right _ (by simpa using hx)
  rw [finitely_supported_sum_as_finset_sum p a s fun x _ => h1 x, finitely_supported_sum_as_finset_sum p a' s fun x _ => h2 x, finitely_supported_sum_as_finset_sum p _ s fun x _ hx => ?_,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ x _ _ ha ha']
    split_ifs <;> simp
  · rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ x _ _ ha ha'] at hx
    by_cases h0 : x.to_fin_conversion a = 0
    · exact h2 x (by omega)
    · exact h1 x h0

theorem valuation_vanishes_on_polynomial_expression (φ : F → ℤ) (hφ : ∀ a a', a ≠ 0 → a' ≠ 0 → φ (a * a') = φ a + φ a') {e : Ω} (he : e ≠ 0)
    {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) (m : Ω →₀ ℤ) (h0 : φ (algebraMap Ω F e) = 0) (h1 : k = 0 ∨ φ x = 0)
    (h2 : φ u = 0) (h3 : ∀ ξ ∈ m.support, x - algebraMap Ω F ξ ≠ 0 ∧ φ (x - algebraMap Ω F ξ) = 0) :
    φ (e • (x ^ k * m.prod (fun ξ j => (x - algebraMap Ω F ξ) ^ j) * u)) = 0 := by
  have one : φ 1 = 0 := by
    have := hφ 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    omega
  let A : Submonoid F :=
    { carrier := {a | a ≠ 0 ∧ φ a = 0}
      mul_mem' := fun ha ha' => ⟨mul_ne_zero ha.1 ha'.1, by rw [hφ _ _ ha.1 ha'.1, ha.2, ha'.2, add_zero]⟩
      one_mem' := ⟨one_ne_zero, one⟩ }
  have zp : ∀ a ∈ A, ∀ j : ℤ, a ^ j ∈ A := by
    intro a ha j
    have hi : a⁻¹ ∈ A := ⟨inv_ne_zero ha.1, by
      have := hφ a a⁻¹ ha.1 (inv_ne_zero ha.1)
      rw [mul_inv_cancel₀ ha.1, one, ha.2] at this
      omega⟩
    rcases j with j | j
    · simpa using A.pow_mem ha j
    · simpa [zpow_negSucc, inv_pow] using A.pow_mem hi (j + 1)
  have hk : x ^ k ∈ A := by
    rcases h1 with rfl | h1
    · simpa using A.one_mem
    · exact zp x ⟨hx, h1⟩ k
  rw [Algebra.smul_def]
  exact (A.mul_mem ⟨(map_ne_zero _).mpr he, h0⟩ (A.mul_mem (A.mul_mem hk
    (A.prod_mem fun ξ hξ => zp _ (h3 ξ hξ) _)) ⟨hu, h2⟩)).2

end bounded_height_framework.reduced_basis_valuation
