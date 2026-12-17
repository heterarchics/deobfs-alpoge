import Proofs.valuation_approximation_classification
import Proofs.valuation_reduction_map_2

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open scoped NNReal Classical

theorem tsum_finite_support_eq_finset_sum {α : Type} (C : α → Prop) (φ : α → ℤ) (s : Finset α) (hs : ∀ x, C x → φ x ≠ 0 → x ∈ s) :
    ∑ᶠ (x) (_ : C x), φ x = ∑ x ∈ s with C x, φ x := by
  refine finsum_cond_eq_sum_of_cond_iff φ fun {x} hx => ?_
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨hs x h hx, h⟩, fun h => h.2⟩

theorem tsum_congr_conditions {α : Type} {C C' : α → Prop} {φ ψ : α → ℤ} (h : ∀ x, φ x ≠ 0 ∨ ψ x ≠ 0 → (C x ↔ C' x))
    (h' : ∀ x, C x → C' x → φ x = ψ x) : ∑ᶠ (x) (_ : C x), φ x = ∑ᶠ (x) (_ : C' x), ψ x := by
  refine finsum_congr fun x => ?_
  by_cases h1 : C x <;> by_cases h2 : C' x
  · simp [h1, h2, h' x h1 h2]
  · have : φ x = 0 := by by_contra h0; exact h2 ((h x (Or.inl h0)).1 h1)
    simp [h2, this]
  · have : ψ x = 0 := by by_contra h0; exact h1 ((h x (Or.inr h0)).2 h2)
    simp [h1, this]
  · simp [h1, h2]

theorem tsum_add_finitely_supported {α : Type} (C : α → Prop) {φ ψ : α → ℤ} (h : {x | C x ∧ φ x ≠ 0}.Finite)
    (h' : {x | C x ∧ ψ x ≠ 0}.Finite) :
    ∑ᶠ (x) (_ : C x), (φ x + ψ x) = ∑ᶠ (x) (_ : C x), φ x + ∑ᶠ (x) (_ : C x), ψ x :=
  finsum_mem_add_distrib' (s := {x | C x}) h h'

section Count
variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (hC : conjecture_bundle_reduced_basis_valuation) (C : valuation_subring_data_reduced_basis_valuation k F → Prop)
include hC

theorem valuation_finitely_supported {a : F} (ha : a ≠ 0) : {x | C x ∧ x.to_fin_conversion a ≠ 0}.Finite :=
  (hC.valuation_finite_support_3 k F a ha).subset fun _ h => h.2

theorem haar_measure_mul {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    ∑ᶠ (x) (_ : C x), x.to_fin_conversion (a * a') = ∑ᶠ (x) (_ : C x), x.to_fin_conversion a + ∑ᶠ (x) (_ : C x), x.to_fin_conversion a' := by
  rw [← tsum_add_finitely_supported C (valuation_finitely_supported hC C ha) (valuation_finitely_supported hC C ha')]
  simp only [hC.valuation_log_index_multiplicative_height_valuation_decompositio k F _ a a' ha ha']

theorem valuation_sum_algebraMap_zero {c : k} (hc : c ≠ 0) : ∑ᶠ (x) (_ : C x), x.to_fin_conversion (algebraMap k F c) = 0 := by
  simp [hC.trivial_on_base k F _ c hc]

theorem valuation_le_multiplicity {a : F} (ha : a ≠ 0) (hp : ∀ x, C x → x.upper_tail_sup 0 a) {y : valuation_subring_data_reduced_basis_valuation k F} (hy : C y) :
    y.to_fin_conversion a ≤ ∑ᶠ (x) (_ : C x), x.to_fin_conversion a := by
  rw [tsum_finite_support_eq_finset_sum C _ (insert y (valuation_finitely_supported hC C ha).toFinset) fun x h1 h2 => by simp [h1, h2]]
  refine Finset.single_le_sum (f := fun x : valuation_subring_data_reduced_basis_valuation k F => x.to_fin_conversion a) (fun x hx => ?_) (by simp [hy])
  exact (x.iff_le_valuation ha).1 (hp x (Finset.mem_filter.1 hx).2)

theorem multiplicity_nonneg {a : F} (ha : a ≠ 0) (hp : ∀ x, C x → x.upper_tail_sup 0 a) : 0 ≤ ∑ᶠ (x) (_ : C x), x.to_fin_conversion a := by
  rw [tsum_finite_support_eq_finset_sum C _ (valuation_finitely_supported hC C ha).toFinset fun x h1 h2 => by simp [h1, h2]]
  exact Finset.sum_nonneg fun x hx => (x.iff_le_valuation ha).1 (hp x (Finset.mem_filter.1 hx).2)

theorem torsion_point_exponential {a : F} (ha : ∀ c : k, a ≠ algebraMap k F c) : ∃ x : valuation_subring_data_reduced_basis_valuation k F, ¬x.upper_tail_sup 0 a := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := hC.valuation_ring_implies_base_2 k F a h
  exact ha c hc

omit hC in
theorem not_in_base_field_implies_transcendental {a : F} (ha : ∀ c : k, a ≠ algebraMap k F c) : Transcendental k a := by
  intro h
  have := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (k := k) (F := F)
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)
  obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.1 h1
  exact ha c hc.symm

end Count

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem _root_.bounded_height_framework.reduced_basis_valuation.rank_one_valuation_extension.sum_log_terms_bounded (h : rank_one_valuation_extension L b) (l : L) : b (algebraMap L Ω l) ≤ 1 := by
  by_cases hl : l = 0
  · simp [hl]
  · exact (h.const l hl).le

theorem _root_.bounded_height_framework.reduced_basis_valuation.rank_one_valuation_extension.le_of_tendsto_const (h : rank_one_valuation_extension L b) {c : Ω} {l : L} (hc : b (c - algebraMap L Ω l) < 1) :
    b c ≤ 1 := by
  simpa using b.map_add_le hc.le (h.sum_log_terms_bounded l)

theorem _root_.bounded_height_framework.reduced_basis_valuation.rank_one_valuation_extension.ultrametric_separation (h : rank_one_valuation_extension L b) {c : Ω} {l l' : L}
    (hc : b (c - algebraMap L Ω l) < 1) (hc' : b (c - algebraMap L Ω l') < 1) : l = l' := by
  by_contra kernel_nonzero
  have := b.map_sub_lt hc' hc
  rw [sub_sub_sub_cancel_left, ← map_sub, h.const _ (sub_ne_zero.2 kernel_nonzero)] at this
  exact lt_irrefl _ this

theorem _root_.bounded_height_framework.reduced_basis_valuation.rank_one_valuation_extension.valuation_eq_one_iff_nonzero (h : rank_one_valuation_extension L b) {c : Ω} {l : L}
    (hc : b (c - algebraMap L Ω l) < 1) : b c = 1 ↔ l ≠ 0 := by
  constructor
  · rintro h1 rfl
    simp [h1] at hc
  · intro hl
    have := b.map_add_eq_of_lt_right (x := c - algebraMap L Ω l) (y := algebraMap L Ω l) (by rwa [h.const l hl])
    simpa [h.const l hl] using this

theorem _root_.bounded_height_framework.reduced_basis_valuation.rank_one_valuation_extension.valuation_field_infinite (h : rank_one_valuation_extension L b) : Infinite L := by
  have := h.char
  infer_instance

theorem max_valuation_le_iff_all_le {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0} {a : F} {s : ℝ≥0} :
    sup_valuation_family v a ≤ s ↔ ∀ i, v i a ≤ s := by simp [sup_valuation_family]

theorem valuation_le_max_valuation_valuation_residue_field_approximation {ι : Type} [Fintype ι] (v : ι → Valuation F ℝ≥0) (a : F) (i : ι) : v i a ≤ sup_valuation_family v a :=
  max_valuation_le_iff_all_le.1 le_rfl i

theorem max_valuation_lt_iff_all_lt {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0} {a : F} {s : ℝ≥0} (hs : 0 < s) :
    sup_valuation_family v a < s ↔ ∀ i, v i a < s := by simp [sup_valuation_family, Finset.sup_lt_iff (show (⊥ : ℝ≥0) < s from hs)]

variable {S : galois_frame_structure L} (V : valuation_reduction_data_reduced_basis_valuation F S)

theorem loc_invariance_under_shift (β : S.dependent_pair_type) (C : valuation_subring_data_reduced_basis_valuation Ω F → Prop) : V.Loc (S.H_dominates_image β) C = V.Loc β C := by
  ext a
  simp only [valuation_reduction_data_reduced_basis_valuation.Loc, Set.mem_setOf_eq, S.involution_is_identity β]
  tauto

theorem germ_reflexive {f : F} {β : S.dependent_pair_type} (h : V.is_wth_power_form f β) : V.affine_line_cover_data Ω f β β := ⟨h, h, fun _ _ => rfl⟩

variable {V} in
theorem germ_symmetric {f : F} {β β' : S.dependent_pair_type} (h : V.affine_line_cover_data Ω f β β') : V.affine_line_cover_data Ω f β' β :=
  ⟨h.2.1, h.1, fun a ha => (h.2.2 a ha).symm⟩

variable {V} in
theorem germ_transitive {f : F} {β β' β'' : S.dependent_pair_type} (h : V.affine_line_cover_data Ω f β β') (h' : V.affine_line_cover_data Ω f β' β'') :
    V.affine_line_cover_data Ω f β β'' := ⟨h.1, h'.2.1, fun a ha => (h.2.2 a ha).trans (h'.2.2 a ha)⟩

def loc_is_subring [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) (C : valuation_subring_data_reduced_basis_valuation Ω F → Prop) : Subring F where
  carrier := V.Loc β C
  mul_mem' ha hb := ⟨fun x hx => by simpa using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (ha.1 x hx) (hb.1 x hx),
    by rw [map_mul]; exact mul_le_one' ha.2.1 hb.2.1, by rw [map_mul]; exact mul_le_one' ha.2.2 hb.2.2⟩
  one_mem' := ⟨fun x _ => by simpa using x.zero_algebraMap hC.trivial_on_base 1, by simp, by simp⟩
  add_mem' ha hb := ⟨fun x hx => hC.multiplicative_to_additive_valuation _ _ x 0 _ _ (ha.1 x hx) (hb.1 x hx),
    Valuation.map_add_le _ ha.2.1 hb.2.1, Valuation.map_add_le _ ha.2.2 hb.2.2⟩
  zero_mem' := ⟨fun _ _ => Or.inl rfl, by simp, by simp⟩
  neg_mem' ha := ⟨fun x hx => x.val_neg_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio (ha.1 x hx), by simpa using ha.2.1, by simpa using ha.2.2⟩

theorem algebraMap_mem_2 [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (hV : compatible_valuation_axioms b V) (β : S.dependent_pair_type) (C : valuation_subring_data_reduced_basis_valuation Ω F → Prop) {c : Ω}
    (hc : b c ≤ 1) : algebraMap Ω F c ∈ V.Loc β C :=
  ⟨fun x _ => x.zero_algebraMap hC.trivial_on_base c, by rwa [hV.ext], by rwa [hV.ext]⟩

variable {V} in
theorem ev_agree_on_loc (hb : rank_one_valuation_extension L b) {β : S.dependent_pair_type} {C : valuation_subring_data_reduced_basis_valuation Ω F → Prop} (h : V.Germ b β C)
    (h' : V.Germ b (S.H_dominates_image β) C) {a : F} (ha : a ∈ V.Loc β C) : V.ev β a = V.ev (S.H_dominates_image β) a := by
  obtain ⟨x, hx⟩ := h.is_match_at
  exact hb.ultrametric_separation ((h.value a ha).2 x hx) ((h'.value a (by rwa [loc_invariance_under_shift])).2 x hx)

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
