import Proofs.indexed_family_valuation
import Proofs.laurent_series_valuation_3
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open Module
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem valuation_mul_pow (a : ℝ≥0) (n : ℤ) : neg_log (a ^ n) = n * neg_log a := by
  unfold neg_log
  rw [NNReal.coe_zpow, Real.log_zpow]
  ring

theorem valuation_antitone_reduced_basis_valuation_3 {a a' : ℝ≥0} (ha : a ≠ 0) (ha' : a' ≠ 0) : neg_log a ≤ neg_log a' ↔ a' ≤ a := by
  unfold neg_log
  rw [neg_le_neg_iff, Real.log_le_log_iff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha'))
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
  exact NNReal.coe_le_coe

theorem valuation_pos_iff_lt_one_reduced_basis_valuation {a : ℝ≥0} (ha : a ≠ 0) : 0 < neg_log a ↔ a < 1 := by
  unfold neg_log
  rw [neg_pos, Real.log_neg_iff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
  exact NNReal.coe_lt_one

theorem one_power_lt_one {a : ℝ≥0} (h : neg_log a = 1) : a ≠ 0 ∧ a < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [neg_log] at h
  exact ⟨ha, (valuation_pos_iff_lt_one_reduced_basis_valuation ha).mp (by rw [h]; exact one_pos)⟩

section valuation_reduction_data_reduced_basis_valuation

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {b : Valuation Ω ℝ≥0} {S : galois_frame_structure L} {M : valuation_reduction_data_reduced_basis_valuation F S}

namespace compatible_valuation_axioms
variable (h : compatible_valuation_axioms b M)
include h

theorem red_zero_eq_zero (i : S.ι) : M.red i 0 = 0 :=
  (h.extend_valuation_zero i 0 (by simp)).mpr (by simp)

theorem red_one_eq_one (i : S.ι) : M.red i 1 = 1 := by
  simpa using h.extend_valuation_algebra_map i 1

theorem red_neg {i : S.ι} {f : F} (hf : M.v i f ≤ 1) : M.red i (-f) = -M.red i f := by
  have h1 := h.cast_zmod_add i f (-f) hf (by rwa [Valuation.map_neg])
  rw [add_neg_cancel, h.red_zero_eq_zero i] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

theorem red_sub {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) :
    M.red i (f - f') = M.red i f - M.red i f' := by
  rw [sub_eq_add_neg, h.cast_zmod_add i f (-f') hf (by rwa [Valuation.map_neg]), h.red_neg hf', sub_eq_add_neg]

theorem v_sub_le_one {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f - f') ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le hf hf')

theorem v_add_le_one {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f + f') ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le hf hf')

theorem val_mul_le_one {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f * f') ≤ 1 := by
  rw [Valuation.map_mul]
  exact mul_le_one' hf hf'

theorem red_pow_nat {i : S.ι} {f : F} (hf : M.v i f ≤ 1) (n : ℕ) : M.red i (f ^ n) = M.red i f ^ n := by
  induction n with
  | zero => simpa using h.red_one_eq_one i
  | succ n ih =>
    rw [pow_succ, h.cast_zmod_mul i _ _ (by rw [Valuation.map_pow]; exact pow_le_one₀ (by simp) hf) hf, ih, pow_succ]

theorem red_sum_integral {i : S.ι} {ι : Type} (s : Finset ι) (g : ι → F) (hg : ∀ j ∈ s, M.v i (g j) ≤ 1) :
    M.red i (∑ j ∈ s, g j) = ∑ j ∈ s, M.red i (g j) ∧ M.v i (∑ j ∈ s, g j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h.red_zero_eq_zero i, by simp⟩
  | insert a s ha ih =>
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h.cast_zmod_add i _ _ hga ih'.2, ih'.1]
    exact ⟨rfl, h.v_add_le_one hga ih'.2⟩

theorem red_prod_integral {i : S.ι} {ι : Type} (s : Finset ι) (g : ι → F) (hg : ∀ j ∈ s, M.v i (g j) ≤ 1) :
    M.red i (∏ j ∈ s, g j) = ∏ j ∈ s, M.red i (g j) ∧ M.v i (∏ j ∈ s, g j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h.red_one_eq_one i, by simp⟩
  | insert a s ha ih =>
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h.cast_zmod_mul i _ _ hga ih'.2, ih'.1]
    exact ⟨rfl, h.val_mul_le_one hga ih'.2⟩

theorem red_ne_zero_iff_val_eq_one {i : S.ι} {f : F} (hf : M.v i f ≤ 1) : M.v i f = 1 ↔ M.red i f ≠ 0 := by
  rw [Ne, h.extend_valuation_zero i f hf, not_lt]
  exact ⟨fun e => e.ge, fun e => le_antisymm hf e⟩

theorem red_inv_val_eq_one {i : S.ι} {f : F} (hf : M.v i f = 1) : M.red i f⁻¹ = (M.red i f)⁻¹ := by
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hi : M.v i f⁻¹ = 1 := by rw [map_inv₀, hf, inv_one]
  have h1 := h.cast_zmod_mul i f f⁻¹ hf.le hi.le
  rw [mul_inv_cancel₀ rational_in_zmultiples_implies_zero, h.red_one_eq_one i] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

theorem red_div {i : S.ι} {f g : F} (hf : M.v i f ≤ 1) (hg : M.v i g = 1) :
    M.red i (f / g) = M.red i f / M.red i g := by
  have hi : M.v i g⁻¹ = 1 := by rw [map_inv₀, hg, inv_one]
  rw [div_eq_mul_inv, h.cast_zmod_mul i _ _ hf hi.le, h.red_inv_val_eq_one hg, div_eq_mul_inv]

theorem valuation_pow_unit {i : S.ι} {f : F} (hf : M.v i f = 1) (n : ℤ) : M.red i (f ^ n) = M.red i f ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, h.red_pow_nat hf.le]
  · have hm : M.v i (f ^ m) = 1 := by rw [Valuation.map_pow, hf, one_pow]
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, h.red_inv_val_eq_one hm, h.red_pow_nat hf.le]

theorem cast_zmod_eq_iff_dvd {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) :
    M.red i f = M.red i f' ↔ M.v i (f - f') < 1 := by
  rw [← sub_eq_zero, ← h.red_sub hf hf']
  exact h.extend_valuation_zero i _ (h.v_sub_le_one hf hf')

theorem val_smul_valuation_order_reduction (i : S.ι) (c : Ω) (f : F) : M.v i (c • f) = b c * M.v i f := by
  rw [Algebra.smul_def, Valuation.map_mul, h.ext]

theorem red_algebraMap_smul {i : S.ι} {c : L} (hc : b (algebraMap L Ω c) ≤ 1) {f : F} (hf : M.v i f ≤ 1) :
    M.red i (algebraMap L Ω c • f) = algebraMap L (S.K i) c * M.red i f := by
  rw [Algebra.smul_def, h.cast_zmod_mul i _ _ (by rw [h.ext]; exact hc) hf, h.extend_valuation_algebra_map]

theorem red_algebraMap_omega {i : S.ι} {c : Ω} {c0 : L} (hc0 : b (algebraMap L Ω c0) ≤ 1)
    (hc : b (c - algebraMap L Ω c0) < 1) : M.red i (algebraMap Ω F c) = algebraMap L (S.K i) c0 := by
  rw [← h.extend_valuation_algebra_map i c0]
  have h0 : M.v i (algebraMap Ω F (algebraMap L Ω c0)) ≤ 1 := by rw [h.ext]; exact hc0
  have h1 : M.v i (algebraMap Ω F c) ≤ 1 := by
    rw [h.ext]
    calc b c = b ((c - algebraMap L Ω c0) + algebraMap L Ω c0) := by rw [sub_add_cancel]
      _ ≤ max (b (c - algebraMap L Ω c0)) (b (algebraMap L Ω c0)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hc.le hc0
  rw [h.cast_zmod_eq_iff_dvd h1 h0, ← map_sub, h.ext]
  exact hc

end compatible_valuation_axioms

end valuation_reduction_data_reduced_basis_valuation

section valuation_resultant_size
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem ring_hom_data.b_algebraMap_ne_zero (b : ring_hom_data L t) {a : L} (ha : a ≠ 0) : b.1 (algebraMap L Ω a) = 1 := b.2.1 a ha

theorem ring_hom_data.b_algebraMap_le_one (b : ring_hom_data L t) (a : L) : b.1 (algebraMap L Ω a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (b.b_algebraMap_ne_zero ha).le

theorem ring_hom_data.b_exists_lt_one (b : ring_hom_data L t) : ∃ c : Ω, c ≠ 0 ∧ b.1 c < 1 := by
  rcases b.2.2 with h | ⟨c, h⟩
  · have h' : neg_log (b.1 t⁻¹) = 1 := by rw [map_inv₀, valuation_inv_reduced_basis_valuation, h]; norm_num
    obtain ⟨h1, h2⟩ := one_power_lt_one             h'
    exact ⟨t⁻¹, fun e => h1 (by rw [e,     map_zero]), h2⟩
  · obtain ⟨h1, h2⟩ := one_power_lt_one h
    exact ⟨_, fun e => h1 (by rw [e, map_zero]), h2⟩

theorem ring_hom_data.b_pow_arbitrarily_small (b : ring_hom_data L t) {r : ℝ≥0} (hr : 0 < r) {c : Ω} (hc : b.1 c < 1) :
    ∃ N : ℕ, b.1 (c ^ N) < r := by
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hr hc
  exact ⟨N, by rwa [map_pow]⟩

theorem transcendental_extension_setup.exists_rational_root (hB : transcendental_extension_setup L t) (c : Ω) {k : ℕ} (hk : 0 < k) : ∃ ξ : Ω, ξ ^ k = c := by
  haveI := hB.closed
  exact IsAlgClosed.exists_pow_nat_eq c hk

theorem transcendental_extension_setup.valuation_field_infinite (hB : transcendental_extension_setup L t) : Infinite L := by
  haveI := hB.l_alg_closed
  infer_instance

end valuation_resultant_size

namespace galois_frame_structure
variable {L : Type} [Field L] (S : galois_frame_structure L)

theorem mem_onepoint_image_iff {β : S.dependent_pair_type} : β ∈ S.count_in_N ↔ S.H_dominates_image β ≠ β := by
  unfold count_in_N
  rw [Set.Finite.mem_toFinset]
  rfl

theorem not_mem_ramification_iff_fixed {β : S.dependent_pair_type} : β ∉ S.count_in_N ↔ S.H_dominates_image β = β := by
  rw [S.mem_onepoint_image_iff, not_not]

theorem conjugation_involutive_indexed_field_family_involution : Function.Involutive S.H_dominates_image := S.involution_is_identity

theorem conjugation_injective : Function.Injective S.H_dominates_image := S.conjugation_involutive_indexed_field_family_involution.injective

theorem conjugation_bijective : Function.Bijective S.H_dominates_image := S.conjugation_involutive_indexed_field_family_involution.bijective

theorem action_membership_equiv {β : S.dependent_pair_type} : S.H_dominates_image β ∈ S.count_in_N ↔ β ∈ S.count_in_N := by
  rw [S.mem_onepoint_image_iff, S.mem_onepoint_image_iff, S.involution_is_identity, ne_comm]

theorem non_ramified_polynomials_infinite (hI : infinitely_many_valuations) (i : S.ι) :
    {P : valuation_subring_data_reduced_basis_valuation L (S.K i) | (⟨i, P⟩ : S.dependent_pair_type) ∉ S.count_in_N}.Infinite := by
  haveI := hI L (S.K i)
  have hfin : {P : valuation_subring_data_reduced_basis_valuation L (S.K i) | (⟨i, P⟩ : S.dependent_pair_type) ∈ S.count_in_N}.Finite :=
    Set.Finite.preimage sigma_mk_injective.injOn S.count_in_N.finite_toSet
  have h2 := (Set.infinite_univ (α := valuation_subring_data_reduced_basis_valuation L (S.K i))).diff hfin
  convert h2 using 1
  ext P
  simp

end galois_frame_structure

namespace reduction_problem_data
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : galois_frame_structure L} (M : reduction_problem_data Ω F S)

theorem over_sp_valuation (x : valuation_subring_data_reduced_basis_valuation Ω F) : M.Over x (M.sp x) := Or.inl rfl

theorem over_iff_conjugation_over {x : valuation_subring_data_reduced_basis_valuation Ω F} {β : S.dependent_pair_type} : M.Over x (S.H_dominates_image β) ↔ M.Over x β := by
  unfold Over
  rw [S.involution_is_identity]
  exact Or.comm

theorem over_number_unique {x : valuation_subring_data_reduced_basis_valuation Ω F} {β γ : S.dependent_pair_type} (hβ : M.Over x β) (hγ : M.Over x γ) :
    γ = β ∨ γ = S.H_dominates_image β := by
  rcases hβ with h1 | h1 <;> rcases hγ with h2 | h2
  · left
    rw [← h2, h1]
  · right
    calc γ = S.H_dominates_image (S.H_dominates_image γ) := (S.involution_is_identity γ).symm
      _ = S.H_dominates_image β := by rw [← h2, h1]
  · right
    rw [← h2, h1]
  · left
    exact S.conjugation_injective (h2.symm.trans h1)

theorem module_map_invariance (β : S.dependent_pair_type) : M.computable_with_exp_bound (S.H_dominates_image β) = M.computable_with_exp_bound β := by
  ext a
  simp only [computable_with_exp_bound, Set.mem_setOf_eq, M.over_iff_conjugation_over, S.involution_is_identity]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩

variable [alg_closed_char_zero_with_transcendental_ext Ω F]

def ring (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) : Subring F where
  carrier := M.computable_with_exp_bound β
  zero_mem' := ⟨fun x _ => x.zero_base_valuation_arithmetic_laurent_series 0, by simp, by simp⟩
  one_mem' := ⟨fun x _ => by simpa using x.zero_algebraMap hC.trivial_on_base (1 : Ω), by simp, by simp⟩
  add_mem' := fun {a a'} ha ha' => ⟨fun x hx => hC.multiplicative_to_additive_valuation Ω F x 0 a a' (ha.1 x hx) (ha'.1 x hx),
    le_trans (Valuation.map_add _ _ _) (max_le ha.2.1 ha'.2.1),
    le_trans (Valuation.map_add _ _ _) (max_le ha.2.2 ha'.2.2)⟩
  mul_mem' := fun {a a'} ha ha' => ⟨fun x hx => by simpa using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (ha.1 x hx) (ha'.1 x hx),
    by rw [Valuation.map_mul]; exact mul_le_one' ha.2.1 ha'.2.1,
    by rw [Valuation.map_mul]; exact mul_le_one' ha.2.2 ha'.2.2⟩
  neg_mem' := fun {a} ha => ⟨fun x hx => x.val_neg_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio (ha.1 x hx),
    by rw [Valuation.map_neg]; exact ha.2.1, by rw [Valuation.map_neg]; exact ha.2.2⟩

theorem valuation_ring_subring_carrier_eq (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) : (M.ring hC β : Set F) = M.computable_with_exp_bound β := rfl

theorem mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) {a : F} : a ∈ M.ring hC β ↔ a ∈ M.computable_with_exp_bound β := Iff.rfl

theorem alg_map_mem_valuation_ideal (hC : conjecture_bundle_reduced_basis_valuation) {b : Valuation Ω ℝ≥0} (h : compatible_valuation_axioms b M.tovaluation_reduction_data_reduced_basis_valuation) (β : S.dependent_pair_type) {c : Ω}
    (hc : b c ≤ 1) : algebraMap Ω F c ∈ M.computable_with_exp_bound β :=
  ⟨fun x _ => x.zero_algebraMap hC.trivial_on_base c, by rw [h.ext]; exact hc, by rw [h.ext]; exact hc⟩

theorem valuation_ideal_pow_mem (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) {a : F} (ha : a ∈ M.computable_with_exp_bound β) (n : ℕ) : a ^ n ∈ M.computable_with_exp_bound β :=
  (M.ring hC β).pow_mem ha n

theorem valuation_ideal_finset_sum (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ j ∈ s, g j ∈ M.computable_with_exp_bound β) : ∑ j ∈ s, g j ∈ M.computable_with_exp_bound β :=
  (M.ring hC β).sum_mem hg

theorem valuation_ideal_finset_prod (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ j ∈ s, g j ∈ M.computable_with_exp_bound β) : ∏ j ∈ s, g j ∈ M.computable_with_exp_bound β :=
  (M.ring hC β).prod_mem hg

end reduction_problem_data


section Values
variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F)

namespace valuation_subring_data_reduced_basis_valuation

theorem val_reduction_step (hC : conjecture_bundle_reduced_basis_valuation) {a : F} (ha : P.upper_tail_sup 0 a) : P.upper_tail_sup 1 (a - algebraMap k F (P.val a)) :=
  P.val_residue_exists hC.val_residue_approx ha

theorem ring_hom_preserves_one_discriminant_height_main (hC : conjecture_bundle_reduced_basis_valuation) : P.val (1 : F) = 1 := by
  simpa using P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (1 : k)

theorem val_neg_height_bound_valuation_framework (hC : conjecture_bundle_reduced_basis_valuation) {a : F} (ha : P.upper_tail_sup 0 a) : P.val (-a) = -P.val a := by
  apply P.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
  have h : -a - algebraMap k F (-P.val a) = -(a - algebraMap k F (P.val a)) := by rw [map_neg]; ring
  rw [h]
  exact P.val_neg_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio (P.val_reduction_step hC ha)

theorem val_subtraction (hC : conjecture_bundle_reduced_basis_valuation) {a a' : F} (ha : P.upper_tail_sup 0 a) (ha' : P.upper_tail_sup 0 a') :
    P.val (a - a') = P.val a - P.val a' := by
  rw [sub_eq_add_neg, P.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx ha (P.val_neg_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio ha'),
    P.val_neg_height_bound_valuation_framework hC ha', sub_eq_add_neg]

theorem place_vanishes_at_power (hC : conjecture_bundle_reduced_basis_valuation) {a : F} (ha : P.upper_tail_sup 0 a) (n : ℕ) : P.upper_tail_sup 0 (a ^ n) := by
  induction n with
  | zero => simpa using P.zero_algebraMap hC.trivial_on_base (1 : k)
  | succ n ih => simpa [pow_succ] using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ih ha

theorem ring_hom_preserves_pow_discriminant_height_main (hC : conjecture_bundle_reduced_basis_valuation) {a : F} (ha : P.upper_tail_sup 0 a) (n : ℕ) : P.val (a ^ n) = P.val a ^ n := by
  induction n with
  | zero => simpa using P.ring_hom_preserves_one_discriminant_height_main hC
  | succ n ih =>
    rw [pow_succ, P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (P.place_vanishes_at_power hC ha n) ha, ih,
      pow_succ]

theorem val_eq_zero_iff_nonunit (hC : conjecture_bundle_reduced_basis_valuation) {a : F} (ha : P.upper_tail_sup 0 a) : P.val a = 0 ↔ P.upper_tail_sup 1 a := by
  constructor
  · intro h
    simpa [h] using P.val_reduction_step hC ha
  · intro h
    exact P.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (by simpa using h)

theorem val_ne_zero_iff_unit_valuation_arithmetic_laurent_series (hC : conjecture_bundle_reduced_basis_valuation) {a : F} (ha0 : a ≠ 0) (ha : P.upper_tail_sup 0 a) : P.val a ≠ 0 ↔ P.to_fin_conversion a = 0 := by
  rw [Ne, P.val_eq_zero_iff_nonunit hC ha, P.iff_le_valuation ha0]
  have := (P.iff_le_valuation ha0).mp ha
  omega

theorem integral_inv_of_unit_residue (hC : conjecture_bundle_reduced_basis_valuation) {a : F} (ha0 : a ≠ 0) (ha : P.to_fin_conversion a = 0) : P.upper_tail_sup 0 a⁻¹ :=
  Or.inr (by rw [P.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio ha0, ha]; rfl)

theorem val_inverse (hC : conjecture_bundle_reduced_basis_valuation) {a : F} (ha0 : a ≠ 0) (ha : P.to_fin_conversion a = 0) : P.val a⁻¹ = (P.val a)⁻¹ := by
  have h1 := P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (Or.inr ha.ge) (P.integral_inv_of_unit_residue hC ha0 ha)
  rw [mul_inv_cancel₀ ha0, P.ring_hom_preserves_one_discriminant_height_main hC] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

theorem embedding_commutes_with_rational_function (hC : conjecture_bundle_reduced_basis_valuation) {a a' : F} (ha : P.upper_tail_sup 0 a) (ha0 : a' ≠ 0) (ha' : P.to_fin_conversion a' = 0) :
    P.val (a / a') = P.val a / P.val a' := by
  rw [div_eq_mul_inv, P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx ha (P.integral_inv_of_unit_residue hC ha0 ha'),
    P.val_inverse hC ha0 ha', div_eq_mul_inv]

theorem valuation_of_power_valuation_power_properties (hC : conjecture_bundle_reduced_basis_valuation) {a : F} (ha0 : a ≠ 0) (ha : P.to_fin_conversion a = 0) (n : ℤ) :
    P.val (a ^ n) = P.val a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, P.ring_hom_preserves_pow_discriminant_height_main hC (Or.inr ha.ge)]
  · have hm : P.to_fin_conversion (a ^ m) = 0 := by rw [P.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio ha0, ha, mul_zero]
    rw [zpow_neg, zpow_neg, zpow_natCast,  zpow_natCast, P.val_inverse hC (pow_ne_zero m ha0) hm,
      P.ring_hom_preserves_pow_discriminant_height_main hC (Or.inr ha.ge)]

theorem smul_fst_commutes (hC : conjecture_bundle_reduced_basis_valuation) (c : k) {a : F} (ha : P.upper_tail_sup 0 a) : P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (P.zero_algebraMap hC.trivial_on_base c) ha,
    P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]

theorem valuation_of_sum_dominated (hC : conjecture_bundle_reduced_basis_valuation) {a a' : F} (ha : a ≠ 0) (h : P.to_fin_conversion a < P.to_fin_conversion a') :
    P.to_fin_conversion (a + a') = P.to_fin_conversion a := by
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := hC.multiplicative_to_additive_valuation
  have h1 : P.upper_tail_sup (P.to_fin_conversion a) (a + a') := hA k F P _ a a' (Or.inr le_rfl) (Or.inr h.le)
  have hs : a + a' ≠ 0 := by
    intro e
    have e2 : a = -a' := eq_neg_of_add_eq_zero_left e
    rw [e2, P.valuation_neg_symmetry hM] at h
    exact lt_irrefl _ h
  rcases h1 with e | h1
  · exact absurd e hs
  by_contra kernel_nonzero
  have h2 : P.upper_tail_sup (P.to_fin_conversion a + 1) (a + a') := Or.inr (by omega)
  have h3 : P.upper_tail_sup (P.to_fin_conversion a + 1) a' := Or.inr (by omega)
  have h4 := P.val_sub_valuation_algebraic_properties_3 hM hA h2 h3
  rw [add_sub_cancel_right] at h4
  rcases h4 with e | e
  · exact ha e
  · omega

theorem valuation_add_eq_min_distinct (hC : conjecture_bundle_reduced_basis_valuation) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) (h : P.to_fin_conversion a ≠ P.to_fin_conversion a') :
    P.to_fin_conversion (a + a') = min (P.to_fin_conversion a) (P.to_fin_conversion a') := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [P.valuation_of_sum_dominated hC ha h', min_eq_left h'.le]
  · rw [add_comm, P.valuation_of_sum_dominated hC ha' h', min_eq_right h'.le]

end valuation_subring_data_reduced_basis_valuation

end Values

section Transport
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem valuation_subring_data_reduced_basis_valuation.valuation_ext_of_ring_equiv {P Q : valuation_subring_data_reduced_basis_valuation k F} (h : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

def FieldIsomorphism.symm (φ : FieldIsomorphism k F F') : FieldIsomorphism k F' F where
  σ := φ.σ.symm
  τ := φ.τ.symm
  comm c := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]

theorem valuation_subring_data_reduced_basis_valuation.valuation_map_map_symm_id (φ : FieldIsomorphism k F F') (P : valuation_subring_data_reduced_basis_valuation k F) : (P.map_3 φ).map_3 φ.symm = P := by
  apply valuation_subring_data_reduced_basis_valuation.valuation_ext_of_ring_equiv
  ext a
  simp [valuation_subring_data_reduced_basis_valuation.map_3, FieldIsomorphism.symm, ValuationSubring.mem_comap]

theorem valuation_subring_data_reduced_basis_valuation.valuation_map_map_symm_id_rev (φ : FieldIsomorphism k F F') (Q : valuation_subring_data_reduced_basis_valuation k F') : (Q.map_3 φ.symm).map_3 φ = Q := by
  apply valuation_subring_data_reduced_basis_valuation.valuation_ext_of_ring_equiv
  ext a
  simp [valuation_subring_data_reduced_basis_valuation.map_3, FieldIsomorphism.symm, ValuationSubring.mem_comap]

theorem valuation_subring_data_reduced_basis_valuation.valuation_map_bijective_reduced_basis_valuation (φ : FieldIsomorphism k F F') : Function.Bijective (valuation_subring_data_reduced_basis_valuation.map_3 (k := k) φ) :=
  Function.bijective_iff_has_inverse.mpr ⟨valuation_subring_data_reduced_basis_valuation.map_3 φ.symm, valuation_subring_data_reduced_basis_valuation.valuation_map_map_symm_id φ, valuation_subring_data_reduced_basis_valuation.valuation_map_map_symm_id_rev φ⟩

end Transport

namespace reduction_problem_data
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : galois_frame_structure L} (M : reduction_problem_data Ω F S)

def haar_measure_def (β : S.dependent_pair_type) (a : F) : ℤ := ∑ᶠ (x) (_ : M.Over x β), x.to_fin_conversion a

theorem haar_measure_finset_sum (β : S.dependent_pair_type) (a : F) (s : Finset (valuation_subring_data_reduced_basis_valuation Ω F))
    (hs : ∀ x, M.Over x β → x.to_fin_conversion a ≠ 0 → x ∈ s) :
    M.haar_measure_def β a = ∑ x ∈ s, if M.Over x β then x.to_fin_conversion a else 0 := by
  unfold haar_measure_def
  have e : (fun x => ∑ᶠ (_ : M.Over x β), x.to_fin_conversion a) = fun x => if M.Over x β then x.to_fin_conversion a else 0 :=
    funext fun x => finsum_eq_if
  rw [e]
  apply finsum_eq_sum_of_support_subset
  intro x hx
  rw [Function.mem_support] at hx
  split_ifs at hx with h
  · exact hs x h hx
  · exact absurd rfl hx

variable [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem haar_measure_mul (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    M.haar_measure_def β (a * a') = M.haar_measure_def β a + M.haar_measure_def β a' := by
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  let s := (hC.valuation_finite_support_3 Ω F a ha).toFinset ∪ (hC.valuation_finite_support_3 Ω F a' ha').toFinset
  have h1 : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, M.Over x β → x.to_fin_conversion (a * a') ≠ 0 → x ∈ s := by
    intro x _ hx
    rw [hM Ω F x a a' ha ha'] at hx
    simp only [s, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    omega
  have h2 : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, M.Over x β → x.to_fin_conversion a ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  have h3 : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, M.Over x β → x.to_fin_conversion a' ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  rw [M.haar_measure_finset_sum β _ s h1, M.haar_measure_finset_sum β _ s h2, M.haar_measure_finset_sum β _ s h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · exact hM Ω F x a a' ha ha'
  · rfl

theorem haar_measure_inv (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) {a : F} (ha : a ≠ 0) : M.haar_measure_def β a⁻¹ = -M.haar_measure_def β a := by
  let s := (hC.valuation_finite_support_3 Ω F a ha).toFinset
  have h1 : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, M.Over x β → x.to_fin_conversion a⁻¹ ≠ 0 → x ∈ s := by
    intro x _ hx
    rw [x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio ha] at hx
    simp only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    omega
  have h2 : ∀ x : valuation_subring_data_reduced_basis_valuation Ω F, M.Over x β → x.to_fin_conversion a ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  rw [M.haar_measure_finset_sum β _ s h1, M.haar_measure_finset_sum β _ s h2, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · exact x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio ha
  · rfl

theorem valuation_sum_algebraMap_zero (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) {c : Ω} (hc : c ≠ 0) : M.haar_measure_def β (algebraMap Ω F c) = 0 := by
  rw [M.haar_measure_finset_sum β _ ∅ fun x _ hx => absurd (hC.trivial_on_base Ω F x c hc) hx]
  simp

theorem haar_measure_smul (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) {c : Ω} (hc : c ≠ 0) (a : F) : M.haar_measure_def β (c • a) = M.haar_measure_def β a := by
  unfold haar_measure_def
  rw [Algebra.smul_def]
  congr 1
  funext x
  rw [x.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base hc]

theorem haar_measure_pow_nat (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) {a : F} (ha : a ≠ 0) (n : ℕ) : M.haar_measure_def β (a ^ n) = n * M.haar_measure_def β a := by
  induction n with
  | zero => simpa using M.valuation_sum_algebraMap_zero hC β (one_ne_zero (α := Ω))
  | succ n ih =>
    rw [pow_succ, M.haar_measure_mul hC β (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem haar_measure_pow_int (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) {a : F} (ha : a ≠ 0) (n : ℤ) : M.haar_measure_def β (a ^ n) = n * M.haar_measure_def β a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, M.haar_measure_pow_nat hC β ha]
  · rw [zpow_neg, zpow_natCast, M.haar_measure_inv hC β (pow_ne_zero m ha), M.haar_measure_pow_nat hC β ha]
    ring

end reduction_problem_data

namespace reduction_problem_data
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
variable {S : galois_frame_structure L} (M : reduction_problem_data Ω F S)

theorem multiplicity_eq_sum_over_terms (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) {a : F} (ha : a ≠ 0) :
    M.haar_measure_def β a = ∑ x ∈ (hC.valuation_finite_support_3 Ω F a ha).toFinset, if M.Over x β then x.to_fin_conversion a else 0 :=
  M.haar_measure_finset_sum β a _ fun x _ hx => by simp [hx]

theorem over_term_nonneg {β : S.dependent_pair_type} {a : F} (hp : ∀ x, M.Over x β → x.upper_tail_sup 0 a) (ha : a ≠ 0) (x : valuation_subring_data_reduced_basis_valuation Ω F) :
    0 ≤ if M.Over x β then x.to_fin_conversion a else 0 := by
  split_ifs with h
  · exact (x.iff_le_valuation ha).mp (hp x h)
  · exact le_rfl

theorem multiplicity_nonneg (hC : conjecture_bundle_reduced_basis_valuation) {β : S.dependent_pair_type} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.upper_tail_sup 0 a) :
    0 ≤ M.haar_measure_def β a := by
  rw [M.multiplicity_eq_sum_over_terms hC β ha]
  exact Finset.sum_nonneg fun x _ => M.over_term_nonneg hp ha x

theorem valuation_le_multiplicity (hC : conjecture_bundle_reduced_basis_valuation) {β : S.dependent_pair_type} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.upper_tail_sup 0 a)
    {x : valuation_subring_data_reduced_basis_valuation Ω F} (hx : M.Over x β) : x.to_fin_conversion a ≤ M.haar_measure_def β a := by
  by_cases h0 : x.to_fin_conversion a = 0
  · rw [h0]
    exact M.multiplicity_nonneg hC ha hp
  rw [M.multiplicity_eq_sum_over_terms hC β ha]
  have hmem : x ∈ (hC.valuation_finite_support_3 Ω F a ha).toFinset := by simp [h0]
  have := Finset.single_le_sum (fun y _ => M.over_term_nonneg hp ha y) hmem
  simpa [hx] using this

theorem multiplicity_eq_zero_iff (hC : conjecture_bundle_reduced_basis_valuation) {β : S.dependent_pair_type} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.upper_tail_sup 0 a) :
    M.haar_measure_def β a = 0 ↔ ∀ x, M.Over x β → x.to_fin_conversion a = 0 := by
  rw [M.multiplicity_eq_sum_over_terms hC β ha, Finset.sum_eq_zero_iff_of_nonneg fun x _ => M.over_term_nonneg hp ha x]
  constructor
  · intro h x hx
    by_contra h0
    have := h x (by simp [h0])
    simp [hx, h0] at this
  · intro h x _
    split_ifs with hx
    · exact h x hx
    · rfl

end reduction_problem_data

end bounded_height_framework.reduced_basis_valuation
