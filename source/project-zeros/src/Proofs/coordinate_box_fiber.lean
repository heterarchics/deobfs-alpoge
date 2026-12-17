module
public import Proofs.ideal_box_counting

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace additive_combinatorics_sieve.Field
namespace encoding_decoding_and_field_inequality

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

def basis_linear_combination_diff (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) {q is_clearable_by_scaling : ℕ} (x : vec_mod_q D q) (y : vec_mod_q D is_clearable_by_scaling) : 𝓞 L :=
  lift_vec_to_O b x - π * lift_vec_to_O b y

def x_implies_M (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q is_clearable_by_scaling : ℕ} (x : vec_mod_q D q)
    (y : vec_mod_q D is_clearable_by_scaling) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j => b.repr (basis_linear_combination_diff b π x y) j / Ω, Ideal.Quotient.mk 𝔫 (basis_linear_combination_diff b π x y))

def approximation_condition_encoding_decoding_and_field_inequality (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω is_clearable_by_scaling t : ℕ) {q : ℕ} (x : vec_mod_q D q)
    (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : Prop :=
  (∀ z : 𝓞 L, Ideal.Quotient.mk 𝔫 z = l.2 → lift_vec_to_O b x - z ∈ Ideal.span {π}) ∧
    ∀ z w : 𝓞 L, (∀ j, (Ω : ℤ) * l.1 j - t ≤ b.repr z j ∧ b.repr z j < (Ω : ℤ) * l.1 j + Ω + t) →
      lift_vec_to_O b x - z = π * w → ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < is_clearable_by_scaling

namespace box_membership_and_fiber_counting

theorem mem_box_iff_coord_bounds {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) (z : O) :
    z ∈ box_finset b v Ω ↔ ∀ j, v j ≤ b.repr z j ∧ b.repr z j < v j + Ω := by
  unfold box_finset
  simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Ico, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩ j
    have h : b.repr (b.equivFun.symm f) j = f j := by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [h]
    exact hf j
  · intro h
    refine ⟨b.equivFun z, fun j => ?_, b.equivFun.symm_apply_apply z⟩
    rw [Module.Basis.equivFun_apply]
    exact h j

theorem int_div_characterization {r v Ω : ℤ} (sym_implies : 0 < Ω) : r / Ω = v ↔ Ω * v ≤ r ∧ r < Ω * v + Ω := by
  constructor
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := (Int.ediv_emod_unique (a := r) (q := r / Ω) (r := r % Ω) sym_implies).mp ⟨rfl, rfl⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have hr : r = (r - Ω * v) + v * Ω := by ring
    rw [hr, Int.add_mul_ediv_right _ _ sym_implies.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]

theorem coord_abs_le_max_abs {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (j : D) :
    |((b.repr u j : ℤ) : ℝ)| ≤ basis_repr_max_nat_abs b u := by
  have h : (b.repr u j).natAbs ≤ basis_repr_max_nat_abs b u :=
    Finset.le_sup (f := fun j => (b.repr u j).natAbs) (Finset.mem_univ j)
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

theorem max_abs_le_coord_bound {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (n : ℕ)
    (h : ∀ j, |b.repr u j| ≤ n) : basis_repr_max_nat_abs b u ≤ n := by
  refine Finset.sup_le fun j _ => ?_
  have hj := h j
  rw [Int.abs_eq_natAbs] at hj
  exact_mod_cast hj

theorem round_trip_identity_box_membership_and_fiber_counting {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {is_clearable_by_scaling : ℕ} [NeZero is_clearable_by_scaling] (w : O)
    (h : ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < is_clearable_by_scaling) : lift_vec_to_O b (basis_repr_to_zmod b is_clearable_by_scaling w) = w := by
  refine b.ext_elem fun j => ?_
  rw [basis_repr_rounding]
  simp only [basis_repr_to_zmod]
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (h j).1 (h j).2

theorem fiber_cardinality_identity_zmod_equidistribution_main {is_clearable_by_scaling : ℕ} [NeZero is_clearable_by_scaling] (j : D) (S : Finset (ZMod is_clearable_by_scaling)) :
    (Finset.univ.filter fun y : vec_mod_q D is_clearable_by_scaling => y j ∈ S).card * is_clearable_by_scaling = S.card * is_clearable_by_scaling ^ Fintype.card D := by
  have e : (Finset.univ.filter fun y : vec_mod_q D is_clearable_by_scaling => y j ∈ S) =
      Fintype.piFinset (Function.update (fun _ : D => (Finset.univ : Finset (ZMod is_clearable_by_scaling))) j S) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h k
      rw [Function.update_apply]
      split_ifs with hk
      · subst hk
        exact h
      · exact Finset.mem_univ _
    · intro h
      simpa using h j
  have h2 : ∀ k, (Function.update (fun _ : D => (Finset.univ : Finset (ZMod is_clearable_by_scaling))) j S k).card =
      if k = j then S.card else is_clearable_by_scaling := by
    intro k
    rw [Function.update_apply]
    split_ifs
    · rfl
    · rw [Finset.card_univ, ZMod.card]
  rw [e, Fintype.card_piFinset, Finset.prod_congr rfl (fun k _ => h2 k), Finset.prod_ite,
    Finset.prod_const, Finset.prod_const]
  have hf1 : (Finset.univ.filter fun k : D => k = j) = {j} := by
    ext k
    simp
  have hf2 : (Finset.univ.filter fun k : D => ¬ k = j).card = Fintype.card D - 1 := by
    rw [Finset.filter_not, hf1, Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Finset.card_singleton]
  rw [hf1, hf2, Finset.card_singleton, pow_one]
  have hd : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]

theorem circular_interval_card_bound (is_clearable_by_scaling : ℕ) [NeZero is_clearable_by_scaling] {r : ℝ} (hr : 0 ≤ r) :
    (((Finset.univ : Finset (ZMod is_clearable_by_scaling)).filter fun k => (k.val : ℝ) < r ∨ (is_clearable_by_scaling : ℝ) - r ≤ k.val).card : ℝ) ≤
      2 * r + 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈r⌉₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) < r + 1 := hm ▸ Nat.ceil_lt_add_one hr
  have exponential_inverse_for_level_two : r ≤ (m : ℝ) := hm ▸ Nat.le_ceil r
  have hsub : ((Finset.univ : Finset (ZMod is_clearable_by_scaling)).filter
      fun k => (k.val : ℝ) < r ∨ (is_clearable_by_scaling : ℝ) - r ≤ k.val).image ZMod.val ⊆
      Finset.range m ∪ Finset.Ico (is_clearable_by_scaling - m) is_clearable_by_scaling := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have hkv := ZMod.val_lt k
    rcases hk with h | h
    · left
      have : (k.val : ℝ) < m := lt_of_lt_of_le h exponential_inverse_for_level_two
      exact_mod_cast this
    · right
      have h' : (is_clearable_by_scaling : ℝ) ≤ k.val + m := by linarith
      have h'' : is_clearable_by_scaling ≤ k.val + m := by exact_mod_cast h'
      omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (ZMod.val_injective is_clearable_by_scaling)] at h1
  have h2 := Finset.card_union_le (Finset.range m) (Finset.Ico (is_clearable_by_scaling - m) is_clearable_by_scaling)
  rw [Finset.card_range, Nat.card_Ico] at h2
  have h3 : ((Finset.univ : Finset (ZMod is_clearable_by_scaling)).filter
      fun k => (k.val : ℝ) < r ∨ (is_clearable_by_scaling : ℝ) - r ≤ k.val).card ≤ 2 * m := by omega
  have h4 : (((Finset.univ : Finset (ZMod is_clearable_by_scaling)).filter
      fun k => (k.val : ℝ) < r ∨ (is_clearable_by_scaling : ℝ) - r ≤ k.val).card : ℝ) ≤ 2 * m := by exact_mod_cast h3
  linarith

end box_membership_and_fiber_counting

theorem approximation_existence_encoding_decoding_and_field_inequality {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : field_good_constant b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (eval_le : 𝔫 ≠ ⊥) (h_ideal_le_span : 𝔫 ≤ Ideal.span {π}) {auxiliary_structure_analytic_functions_and_graded_rings : ℝ}
    (h_integrally_closed : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ auxiliary_structure_analytic_functions_and_graded_rings) (h_one_le_aux : 1 ≤ auxiliary_structure_analytic_functions_and_graded_rings) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (inv_pos_r : NumberField.house ((π : L)⁻¹) ≤ R) {Ω t : ℕ}
    (ht : c * auxiliary_structure_analytic_functions_and_graded_rings ≤ t) (h_card_eq_7 : 2 * t < Ω) {q is_clearable_by_scaling : ℕ} [NeZero is_clearable_by_scaling] (x : vec_mod_q D q) :
    let s : ℕ := ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊
    let omega_scaled : ℝ := ((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫
    1 ≤ s ∧ (s : ℝ) ≤ omega_scaled ∧
      (∀ l, approximation_condition_encoding_decoding_and_field_inequality b π 𝔫 Ω is_clearable_by_scaling t x l →
        s ≤ (Finset.univ.filter fun y : vec_mod_q D is_clearable_by_scaling => x_implies_M b π 𝔫 Ω x y = l).card ∧
        (((Finset.univ.filter fun y : vec_mod_q D is_clearable_by_scaling => x_implies_M b π 𝔫 Ω x y = l).card : ℕ) : ℝ) ≤ omega_scaled) ∧
      (((Finset.univ.filter fun y : vec_mod_q D is_clearable_by_scaling =>
          ¬ approximation_condition_encoding_decoding_and_field_inequality b π 𝔫 Ω is_clearable_by_scaling t x (x_implies_M b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        2 * c ^ 4 * R * (Ω + t + 1) / is_clearable_by_scaling * (is_clearable_by_scaling : ℝ) ^ Fintype.card D := by
  intro s omega_scaled
  have hc1 : 1 ≤ c := hb.one_le
  have hdc : (Fintype.card D : ℝ) ≤ c := hb.card_le
  haveI : Nonempty D := b.index_nonempty
  have hd : 0 < Fintype.card D := Fintype.card_pos
  have hdR : (0 : ℝ) < Fintype.card D := by exact_mod_cast hd
  have valuation_bound_submodule_2 : Ideal.absNorm 𝔫 ≠ 0 := fun h => eval_le (Ideal.absNorm_eq_zero_iff.mp h)
  have hN : (0 : ℝ) < Ideal.absNorm 𝔫 := by exact_mod_cast Nat.pos_of_ne_zero valuation_bound_submodule_2
  have sym_implies : 0 < Ω := by omega
  have omega_pos_x : (0 : ℤ) < Ω := by exact_mod_cast sym_implies
  have h_two_t_lt_omega : (2 : ℝ) * t < Ω := by exact_mod_cast h_card_eq_7
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h_le_t_7 : auxiliary_structure_analytic_functions_and_graded_rings ≤ t := by nlinarith
  have hct : c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_left h_integrally_closed (by linarith)) ht
  have hR1 : 1 ≤ R := le_trans (NumberField.one_le_house_of_isIntegral
    (NumberField.RingOfIntegers.isIntegral_coe π)
    (fun h => hπ (NumberField.RingOfIntegers.coe_eq_zero_iff.mp h))) hR
  have hB0 : (0 : ℝ) ≤ (Ω : ℝ) - 2 * t := by linarith
  have aeval_cone_gen_resultant : (Ideal.absNorm 𝔫 : ℝ) ≤ (t : ℝ) ^ Fintype.card D := by
    have h0 : (0 : ℝ) ≤ (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc (Ideal.absNorm 𝔫 : ℝ)
        = ((Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D)) ^ Fintype.card D := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div,
            inv_mul_cancel₀ hdR.ne', Real.rpow_one]
      _ ≤ (t : ℝ) ^ Fintype.card D := pow_le_pow_left₀ h0 (by linarith) _
  have hAB : (t : ℝ) ^ Fintype.card D + ((Ω : ℝ) - 2 * t) ^ Fintype.card D ≤
      ((Ω : ℝ) + 2 * t) ^ Fintype.card D := by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card D = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hd).symm⟩
    rw [hk, pow_succ, pow_succ, pow_succ]
    have p1 : ((Ω : ℝ) - 2 * t) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ hB0 (by linarith) k
    have p2 : (t : ℝ) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ height_of_finite_family_nonneg (by linarith) k
    have integral_sq_bound : 0 ≤ ((Ω : ℝ) + 2 * t) ^ k := by positivity
    have q_bracket_bound := mul_le_mul_of_nonneg_right p2 height_of_finite_family_nonneg
    have pm_identity := mul_le_mul_of_nonneg_right p1 hB0
    have ev_negation_identity : ((Ω : ℝ) + 2 * t) ^ k * ((t : ℝ) + ((Ω : ℝ) - 2 * t)) ≤
        ((Ω : ℝ) + 2 * t) ^ k * ((Ω : ℝ) + 2 * t) := mul_le_mul_of_nonneg_left (by linarith) integral_sq_bound
    nlinarith
  have hs1 : 1 ≤ s := Nat.ceil_pos.mpr (div_pos (pow_pos (by linarith) _) hN)
  have hsa : (s : ℝ) ≤ omega_scaled := by
    have s_lt_bound : (s : ℝ) < ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (pow_nonneg hB0 _) hN.le)
    have h2 : ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 ≤ omega_scaled := by
      rw [div_add_one hN.ne']
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    linarith
  refine ⟨hs1, hsa, ?_, ?_⟩
  · rintro ⟨v, a⟩ hl
    unfold approximation_condition_encoding_decoding_and_field_inequality at hl
    dsimp only at hl
    obtain ⟨hg1, hg2⟩ := hl
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective a
    have key : (Finset.univ.filter fun y : vec_mod_q D is_clearable_by_scaling => x_implies_M b π 𝔫 Ω x y = (v, a)).card =
        ((box_finset b (fun j => (Ω : ℤ) * v j) Ω).filter fun z => z - a' ∈ 𝔫).card := by
      refine Finset.card_nbij (fun y => basis_linear_combination_diff b π x y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simp only [x_implies_M, Prod.mk.injEq] at hy
        obtain ⟨h1, h2⟩ := hy
        refine ⟨(box_membership_and_fiber_counting.mem_box_iff_coord_bounds b _ Ω _).mpr fun j => ?_, ?_⟩
        · have h3 := congrFun h1 j
          exact (box_membership_and_fiber_counting.int_div_characterization omega_pos_x).mp h3
        · exact Ideal.Quotient.eq.mp (h2.trans ha'.symm)
      · intro one_le_y_x _ y2 _ h
        simp only [basis_linear_combination_diff] at h
        have h' : π * lift_vec_to_O b one_le_y_x = π * lift_vec_to_O b y2 := by linear_combination -h
        exact repr_map_injective b (mul_left_cancel₀ hπ h')
      · intro z hz
        have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        have height_product_bound_height_invariance_and_dependence := (box_membership_and_fiber_counting.mem_box_iff_coord_bounds b _ Ω z).mp hz'.1
        beta_reduce at height_product_bound_height_invariance_and_dependence
        have main_conjunction_third_group_holds : Ideal.Quotient.mk 𝔫 z = a := (Ideal.Quotient.eq.mpr hz'.2).trans ha'
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hg1 z main_conjunction_third_group_holds)
        have hw' : lift_vec_to_O b x - z = π * w := by rw [← hw]; ring
        have hwb := hg2 z w (fun j => ⟨by linarith [(height_product_bound_height_invariance_and_dependence j).1], by linarith [(height_product_bound_height_invariance_and_dependence j).2]⟩) hw'
        have det_nonzero : basis_linear_combination_diff b π x (basis_repr_to_zmod b is_clearable_by_scaling w) = z := by
          rw [basis_linear_combination_diff, box_membership_and_fiber_counting.round_trip_identity_box_membership_and_fiber_counting b w hwb]
          linear_combination hw'
        refine ⟨basis_repr_to_zmod b is_clearable_by_scaling w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), det_nonzero⟩
        simp only [x_implies_M, det_nonzero]
        refine Prod.ext (funext fun j => (box_membership_and_fiber_counting.int_div_characterization omega_pos_x).mpr (height_product_bound_height_invariance_and_dependence j)) main_conjunction_third_group_holds
    rw [key]
    have bound_monotone_exponent := hb.ideal_box_count_bound eval_le a' (fun j => (Ω : ℤ) * v j) Ω t hct
    have hlo := hb.ideal_filter_card_lower_bound eval_le a' (fun j => (Ω : ℤ) * v j) Ω t hct h_card_eq_7.le
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hN).mpr hlo), (le_div_iff₀ hN).mpr bound_monotone_exponent⟩
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = c ^ 3 * R * (Ω + t) := ⟨_, rfl⟩
    have one_le_c3r : 1 ≤ c ^ 3 * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) hR1
    have hr0 : 0 ≤ r := by rw [hr]; positivity
    obtain ⟨index_type_sum_product, h_exists_bound_2⟩ : ∃ index_type_sum_product : Finset (ZMod is_clearable_by_scaling), index_type_sum_product = (Finset.univ : Finset (ZMod is_clearable_by_scaling)).filter
        fun k => (k.val : ℝ) < r ∨ (is_clearable_by_scaling : ℝ) - r ≤ k.val := ⟨_, rfl⟩
    have ht_result : ∀ y : vec_mod_q D is_clearable_by_scaling, ¬ approximation_condition_encoding_decoding_and_field_inequality b π 𝔫 Ω is_clearable_by_scaling t x (x_implies_M b π 𝔫 Ω x y) → ∃ j, y j ∈ index_type_sum_product := by
      intro y hy
      by_contra hno
      push_neg at hno
      apply hy
      unfold approximation_condition_encoding_decoding_and_field_inequality
      refine ⟨fun z hz => ?_, fun z w hz hw j => ?_⟩
      · simp only [x_implies_M] at hz
        have h2 := h_ideal_le_span (Ideal.Quotient.eq.mp hz)
        have e : lift_vec_to_O b x - z = π * lift_vec_to_O b y - (z - basis_linear_combination_diff b π x y) := by simp only [basis_linear_combination_diff]; ring
        rw [e]
        exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)) h2
      · simp only [x_implies_M] at hz
        have hmul : π * (w - lift_vec_to_O b y) = basis_linear_combination_diff b π x y - z := by
          simp only [basis_linear_combination_diff]
          linear_combination -hw
        have derivation_valuation_transfer_from_hypotheses := hb.field_height_div_bound hπ inv_pos_r hmul
        have norm_nonneg_z : basis_repr_max_nat_abs b (basis_linear_combination_diff b π x y - z) ≤ Ω + t := by
          refine box_membership_and_fiber_counting.max_abs_le_coord_bound b _ _ fun k => ?_
          have from_membership := (box_membership_and_fiber_counting.int_div_characterization omega_pos_x (r := b.repr (basis_linear_combination_diff b π x y) k)).mp rfl
          have transfer_prop_a := hz k
          rw [map_sub, Finsupp.sub_apply, abs_le]
          push_cast
          constructor <;> linarith [from_membership.1, from_membership.2, transfer_prop_a.1, transfer_prop_a.2]
        have h_z_ne_zero : (basis_repr_max_nat_abs b (basis_linear_combination_diff b π x y - z) : ℝ) ≤ Ω + t := by exact_mod_cast norm_nonneg_z
        have h_c_n_le_pow : (basis_repr_max_nat_abs b (w - lift_vec_to_O b y) : ℝ) ≤ r := by
          rw [hr]
          calc (basis_repr_max_nat_abs b (w - lift_vec_to_O b y) : ℝ) ≤ c ^ 3 * R * basis_repr_max_nat_abs b (basis_linear_combination_diff b π x y - z) := derivation_valuation_transfer_from_hypotheses
            _ ≤ c ^ 3 * R * (Ω + t) := mul_le_mul_of_nonneg_left h_z_ne_zero (by positivity)
        have hj := (box_membership_and_fiber_counting.coord_abs_le_max_abs b (w - lift_vec_to_O b y) j).trans h_c_n_le_pow
        rw [map_sub, Finsupp.sub_apply, basis_repr_rounding] at hj
        push_cast at hj
        rw [abs_le] at hj
        have hnj := hno j
        rw [h_exists_bound_2, Finset.mem_filter] at hnj
        simp only [Finset.mem_univ, true_and, not_or, not_lt, not_le] at hnj
        constructor
        · have h0 : (0 : ℝ) ≤ (b.repr w j : ℝ) := by linarith [hj.1, hnj.1]
          exact_mod_cast h0
        · have h0 : (b.repr w j : ℝ) < (is_clearable_by_scaling : ℝ) := by linarith [hj.2, hnj.2]
          exact_mod_cast h0
    have hsub : (Finset.univ.filter fun y : vec_mod_q D is_clearable_by_scaling =>
        ¬ approximation_condition_encoding_decoding_and_field_inequality b π 𝔫 Ω is_clearable_by_scaling t x (x_implies_M b π 𝔫 Ω x y)) ⊆
        Finset.univ.biUnion fun j => Finset.univ.filter fun y : vec_mod_q D is_clearable_by_scaling => y j ∈ index_type_sum_product := by
      intro y hy
      obtain ⟨j, hj⟩ := ht_result y (Finset.mem_filter.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h_clearable_product : (0 : ℝ) < is_clearable_by_scaling := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne is_clearable_by_scaling)
    have hcol : ∀ j, ((Finset.univ.filter fun y : vec_mod_q D is_clearable_by_scaling => y j ∈ index_type_sum_product).card : ℝ) =
        index_type_sum_product.card * (is_clearable_by_scaling : ℝ) ^ Fintype.card D / is_clearable_by_scaling := by
      intro j
      rw [eq_div_iff h_clearable_product.ne']
      exact_mod_cast box_membership_and_fiber_counting.fiber_cardinality_identity_zmod_equidistribution_main j index_type_sum_product
    have hSc : (index_type_sum_product.card : ℝ) ≤ 2 * r + 2 := by
      rw [h_exists_bound_2]
      exact box_membership_and_fiber_counting.circular_interval_card_bound is_clearable_by_scaling hr0
    have hsum : (((Finset.univ.filter fun y : vec_mod_q D is_clearable_by_scaling =>
        ¬ approximation_condition_encoding_decoding_and_field_inequality b π 𝔫 Ω is_clearable_by_scaling t x (x_implies_M b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        Fintype.card D * (index_type_sum_product.card * (is_clearable_by_scaling : ℝ) ^ Fintype.card D / is_clearable_by_scaling) := by
      calc (((Finset.univ.filter fun y : vec_mod_q D is_clearable_by_scaling =>
            ¬ approximation_condition_encoding_decoding_and_field_inequality b π 𝔫 Ω is_clearable_by_scaling t x (x_implies_M b π 𝔫 Ω x y)).card : ℕ) : ℝ)
          ≤ ((∑ j, (Finset.univ.filter fun y : vec_mod_q D is_clearable_by_scaling => y j ∈ index_type_sum_product).card : ℕ) : ℝ) := by
            exact_mod_cast hcard
        _ = ∑ j : D, (index_type_sum_product.card * (is_clearable_by_scaling : ℝ) ^ Fintype.card D / is_clearable_by_scaling) := by
            push_cast
            exact Finset.sum_congr rfl fun j _ => hcol j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hX : 0 ≤ (is_clearable_by_scaling : ℝ) ^ Fintype.card D / is_clearable_by_scaling := by positivity
    have h_c_sq_bound : c ≤ c ^ 4 * R := by
      calc c = c * 1 := (mul_one c).symm
        _ ≤ c * (c ^ 3 * R) := mul_le_mul_of_nonneg_left one_le_c3r (by linarith)
        _ = c ^ 4 * R := by ring
    have hK : (Fintype.card D : ℝ) * index_type_sum_product.card ≤ 2 * c ^ 4 * R * (Ω + t + 1) := by
      have h1 : (Fintype.card D : ℝ) * index_type_sum_product.card ≤ c * (2 * r + 2) :=
        mul_le_mul hdc hSc (Nat.cast_nonneg _) (by linarith)
      have h2 : c * (2 * r + 2) = 2 * c ^ 4 * R * (Ω + t) + 2 * c := by rw [hr]; ring
      nlinarith
    calc (((Finset.univ.filter fun y : vec_mod_q D is_clearable_by_scaling =>
          ¬ approximation_condition_encoding_decoding_and_field_inequality b π 𝔫 Ω is_clearable_by_scaling t x (x_implies_M b π 𝔫 Ω x y)).card : ℕ) : ℝ)
        ≤ Fintype.card D * (index_type_sum_product.card * (is_clearable_by_scaling : ℝ) ^ Fintype.card D / is_clearable_by_scaling) := hsum
      _ = (Fintype.card D * index_type_sum_product.card) * ((is_clearable_by_scaling : ℝ) ^ Fintype.card D / is_clearable_by_scaling) := by ring
      _ ≤ (2 * c ^ 4 * R * (Ω + t + 1)) * ((is_clearable_by_scaling : ℝ) ^ Fintype.card D / is_clearable_by_scaling) :=
          mul_le_mul_of_nonneg_right hK hX
      _ = 2 * c ^ 4 * R * (Ω + t + 1) / is_clearable_by_scaling * (is_clearable_by_scaling : ℝ) ^ Fintype.card D := by ring

end encoding_decoding_and_field_inequality
end additive_combinatorics_sieve.Field
