import Proofs.valuation_reduction_map_2
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open scoped NNReal Classical

section Dense
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem ring_hom_data.measure_density_intermediate_value (hB : transcendental_extension_setup L t) (b : ring_hom_data L t) {s s' : ℝ≥0} (h : s < s') :
    ∃ c : Ω, c ≠ 0 ∧ s < b.1 c ∧ b.1 c < s' := by
  obtain ⟨c0, hc0, hlt⟩ := b.b_exists_lt_one
  have hr0 : b.1 c0 ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hlr : 0 < neg_log (b.1 c0) := (valuation_pos_iff_lt_one_reduced_basis_valuation hr0).mpr hlt
  have hs' : 0 < s' := lt_of_le_of_lt zero_le h
  have hs1 : 0 < max s (s' / 2) := lt_of_lt_of_le (half_pos hs') (le_max_right _ _)
  have h_s1_ne_zero : max s (s' / 2) < s' := max_lt h (half_lt_self hs')
  have hlg : neg_log s' < neg_log (max s (s' / 2)) :=
    not_le.mp fun hh => absurd ((valuation_antitone_reduced_basis_valuation_3 hs1.ne' hs'.ne').mp hh) (not_le.mpr h_s1_ne_zero)
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := exists_rat_btwn (div_lt_div_of_pos_right hlg hlr)
  rw [div_lt_iff₀ hlr] at integral_valued_implies_bounded_denominator
  rw [lt_div_iff₀ hlr] at norm_inv_two_rat_le_one
  obtain ⟨ξ, hξ⟩ := hB.exists_rational_root (c0 ^ q.num) q.den_pos
  have xi_ne_zero : ξ ≠ 0 := by
    rintro rfl
    rw [zero_pow q.den_pos.ne'] at hξ
    exact zpow_ne_zero _ hc0 hξ.symm
  have cons_le_sum_pairs : b.1 ξ ≠ 0 := (Valuation.ne_zero_iff _).mpr xi_ne_zero
  have key : neg_log (b.1 ξ) = q * neg_log (b.1 c0) := by
    have e := congrArg (fun y => neg_log (b.1 y)) hξ
    simp only [map_pow, map_zpow₀, log_pow_nonneg, valuation_mul_pow] at e
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd.ne']
    linarith
  refine ⟨ξ, xi_ne_zero, ?_, ?_⟩
  · refine lt_of_le_of_lt (le_max_left s (s' / 2)) ?_
    by_contra hh
    push_neg at hh
    have := (valuation_antitone_reduced_basis_valuation_3 hs1.ne' cons_le_sum_pairs).mpr hh
    linarith
  · by_contra hh
    push_neg at hh
    have := (valuation_antitone_reduced_basis_valuation_3 cons_le_sum_pairs hs'.ne').mpr hh
    linarith

end Dense

theorem group_weight_difference {α : Type} (f : α → α) (s : Finset α) (hs : ∀ a ∈ s, f a ∈ s) (hf : ∀ a ∈ s, f (f a) = a)
    (kernel_nonzero : ∀ a ∈ s, f a ≠ a) (p : α → Prop) (hp : ∀ a ∈ s, p a ∨ p (f a)) :
    ∃ t ⊆ s, (∀ a ∈ s, a ∈ t ↔ f a ∉ t) ∧ (∀ a ∈ t, p a) ∧ 2 * t.card = s.card := by
  letI : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  have key : ∀ a ∈ s, a ∈ s.filter (fun a => p a ∧ (p (f a) → a < f a)) ↔
      f a ∉ s.filter (fun a => p a ∧ (p (f a) → a < f a)) := by
    intro a ha
    have bilinear_form_add_left_pointwise_product_bilinear_shift := hs a ha
    have h1 : a ≠ f a := (kernel_nonzero a ha).symm
    have triangular_map := lt_trichotomy a (f a)
    have tendsto_diff : a < f a → ¬ f a < a := fun h2 => lt_asymm h2
    have hpa := hp a ha
    simp only [Finset.mem_filter, hf a ha, ha, bilinear_form_add_left_pointwise_product_bilinear_shift, true_and]
    tauto
  refine ⟨s.filter (fun a => p a ∧ (p (f a) → a < f a)), Finset.filter_subset _ _, key,
    fun a ha => (Finset.mem_filter.mp ha).2.1, ?_⟩
  set t := s.filter (fun a => p a ∧ (p (f a) → a < f a)) with ht
  have height_one_spectrum_of_maximal : t ⊆ s := Finset.filter_subset _ _
  have theorem_aux : s \ t = t.image f := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hx, hxt⟩
      refine ⟨f x, ?_, hf x hx⟩
      by_contra h
      exact hxt ((key x hx).mpr h)
    · rintro ⟨a, hat, rfl⟩
      exact ⟨hs a (height_one_spectrum_of_maximal hat), (key a (height_one_spectrum_of_maximal hat)).mp hat⟩
  have hinj : Set.InjOn f t := fun a ha a' ha' h => by
    rw [← hf a (height_one_spectrum_of_maximal ha), ← hf a' (height_one_spectrum_of_maximal ha'), h]
  have hc := Finset.card_sdiff_add_card_eq_card height_one_spectrum_of_maximal
  rw [theorem_aux, Finset.card_image_of_injOn hinj] at hc
  omega

namespace valuation_subring_condition_Frame
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} {z : F}

theorem unit_determinant (h : valuation_subring_condition_Frame b w z) : w z = 1 := by
  have := (h 0).2
  simp only [map_zero, sub_zero] at this
  rw [this]
  exact max_eq_left zero_le

theorem val_eq_b_on_algebra_map (h : valuation_subring_condition_Frame b w z) (c : Ω) : w (algebraMap Ω F c) = b c := (h c).1

theorem val_smul_eq_b_mul (h : valuation_subring_condition_Frame b w z) (c : Ω) (f : F) : w (c • f) = b c * w f := by
  rw [Algebra.smul_def, map_mul, h.val_eq_b_on_algebra_map]

theorem map_ne_zero_2 (h : valuation_subring_condition_Frame b w z) : z ≠ 0 := by
  intro hz
  have := h.unit_determinant
  rw [hz, map_zero] at this
  exact zero_ne_one this

theorem one_inv_x (h : valuation_subring_condition_Frame b w z) : valuation_subring_condition_Frame b w z⁻¹ := by
  intro c
  refine ⟨(h c).1, ?_⟩
  have hz := h.map_ne_zero_2
  by_cases hc : c = 0
  · subst hc
    simp only [map_zero, sub_zero, map_inv₀, h.unit_determinant, inv_one]
    exact (max_eq_left zero_le).symm
  · have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
    have hbc : b c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
    have e : z⁻¹ - algebraMap Ω F c = -(algebraMap Ω F c) * (z - algebraMap Ω F c⁻¹) * z⁻¹ := by
      rw [map_inv₀]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, map_inv₀ w z, h.unit_determinant, inv_one, mul_one, (h c).1, (h c⁻¹).2,
      mul_max_of_nonneg _ _ zero_le, mul_one, map_inv₀, mul_inv_cancel₀ hbc, max_comm]

theorem val_unit_scaling_preserves_h (h : valuation_subring_condition_Frame b w z) {e : Ω} (he : b e = 1) : valuation_subring_condition_Frame b w (e • z) := by
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero] at he
    exact zero_ne_one he
  intro c
  refine ⟨(h c).1, ?_⟩
  have hm : e * (c / e) = c := by field_simp
  have eq : e • z - algebraMap Ω F c = e • (z - algebraMap Ω F (c / e)) := by
    rw [smul_sub, Algebra.smul_def e (algebraMap Ω F (c / e)), ← map_mul, hm]
  rw [eq, h.val_smul_eq_b_mul, he, one_mul, (h _).2, map_div₀, he, div_one]

theorem approximable_implies_cauchy (h : valuation_subring_condition_Frame b w z) {z' : F} (hz : w (z' - z) < 1) : valuation_subring_condition_Frame b w z' := by
  intro c
  refine ⟨(h c).1, ?_⟩
  have e : z' - algebraMap Ω F c = (z - algebraMap Ω F c) + (z' - z) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left, (h c).2]
  rw [(h c).2]
  exact lt_of_lt_of_le hz (le_max_left _ _)

theorem val_quotient_sub_eq_max {x : F} {c : Ω} (hc : c ≠ 0) (h : valuation_subring_condition_Frame b w (x / algebraMap Ω F c)) (ξ : Ω) :
    w (x - algebraMap Ω F ξ) = max (b c) (b ξ) := by
  have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
  have hbc : b c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc
  have e : x - algebraMap Ω F ξ =
      algebraMap Ω F c * (x / algebraMap Ω F c - algebraMap Ω F (ξ / c)) := by
    rw [map_div₀]
    field_simp
  rw [e, map_mul, (h c).1, (h _).2, mul_max_of_nonneg _ _ zero_le, mul_one, map_div₀]
  congr 1
  field_simp

end valuation_subring_condition_Frame

namespace galois_frame_structure
variable {L : Type} [Field L] (S : galois_frame_structure L)

theorem sum_vals_eq_card : ∑ i, S.val i = S.count_in_N.card := by
  unfold galois_frame_structure.val
  exact (Finset.card_eq_sum_card_fiberwise fun β _ => Finset.mem_univ β.1).symm

theorem sum_reindex_eq {N : Type} [AddCommMonoid N] (g : S.dependent_pair_type → N) :
    ∑ β ∈ S.count_in_N, g (S.H_dominates_image β) = ∑ β ∈ S.count_in_N, g β :=
  Finset.sum_nbij' S.H_dominates_image S.H_dominates_image (fun _ h => S.action_membership_equiv.mpr h) (fun _ h => S.action_membership_equiv.mpr h)
    (fun β _ => S.involution_is_identity β) (fun β _ => S.involution_is_identity β) (fun _ _ => rfl)

theorem sum_support_eq_finset_sum (E : ∀ i, divisor_data L (S.K i)) (T : Finset S.dependent_pair_type)
    (hT : ∀ i P, E i P ≠ 0 → (⟨i, P⟩ : S.dependent_pair_type) ∈ T) :
    ∑ i, (E i).degree_2 = ∑ β ∈ T, E β.1 β.2 := by
  have h1 : ∀ i, (E i).degree_2 = ∑ P ∈ T.preimage (Sigma.mk i) sigma_mk_injective.injOn, E i P := by
    intro i
    unfold divisor_data.degree_2
    refine Finsupp.sum_of_support_subset _ ?_ _ fun _ _ => rfl
    intro P hP
    rw [Finset.mem_preimage]
    exact hT i P (Finsupp.mem_support_iff.mp hP)
  have hT' : T = Finset.univ.sigma fun i => T.preimage (Sigma.mk i) sigma_mk_injective.injOn := by
    ext ⟨i, P⟩
    simp
  rw [hT', Finset.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => h1 i

end galois_frame_structure

namespace reduction_problem_data
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : galois_frame_structure L} (M : reduction_problem_data Ω F S)

def ef (β : S.dependent_pair_type) (D : divisor_data Ω F) : ℤ := D.sum fun x k => if M.sp x = β then k else 0

theorem component_sum_zero_off_support {β : S.dependent_pair_type} {D : divisor_data Ω F} (h : ∀ x ∈ D.support, M.sp x ≠ β) : M.ef β D = 0 :=
  Finset.sum_eq_zero fun x hx => if_neg (h x hx)

theorem total_degree_eq_sum_components (D : divisor_data Ω F) (T : Finset S.dependent_pair_type) (hT : ∀ x ∈ D.support, M.sp x ∈ T) :
    D.degree_2 = ∑ β ∈ T, M.ef β D := by
  unfold ef divisor_data.degree_2 Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_ite_eq, if_pos (hT x hx)]

theorem over_sum_eq_components (D : divisor_data Ω F) (β : S.dependent_pair_type) :
    ∑ᶠ (x) (_ : M.Over x β), D x = M.ef β D + if β ∈ S.count_in_N then M.ef (S.H_dominates_image β) D else 0 := by
  have e : (fun x => ∑ᶠ (_ : M.Over x β), D x) = fun x => if M.Over x β then D x else 0 :=
    funext fun x => finsum_eq_if
  have hsub : (Function.support fun x => if M.Over x β then D x else 0) ⊆ ↑D.support := by
    intro x hx
    rw [Function.mem_support] at hx
    split_ifs at hx with h
    · exact Finsupp.mem_support_iff.mpr hx
    · exact absurd rfl hx
  rw [e, finsum_eq_sum_of_support_subset _ hsub]
  unfold ef Finsupp.sum
  split_ifs with hn
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have kernel_nonzero : S.H_dominates_image β ≠ β := S.mem_onepoint_image_iff.mp hn
    unfold Over
    by_cases h1 : M.sp x = β
    · simp [h1, Ne.symm kernel_nonzero]
    · by_cases h2 : M.sp x = S.H_dominates_image β <;> simp [h1, h2, kernel_nonzero]
  · have ho : S.H_dominates_image β = β := S.not_mem_ramification_iff_fixed.mp hn
    rw [add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : M.sp x = β <;> simp [Over, h1, ho]

theorem push_eval_at_pair (E : divisor_data Ω F) (i : S.ι) (P : valuation_subring_data_reduced_basis_valuation L (S.K i)) : M.push E i P = M.ef ⟨i, P⟩ E := by
  have hfin : (Function.support fun P : valuation_subring_data_reduced_basis_valuation L (S.K i) =>
      E.sum fun x k => if M.sp x = ⟨i, P⟩ then k else 0).Finite := by
    apply Set.Finite.subset (Set.Finite.preimage sigma_mk_injective.injOn (E.support.image M.sp).finite_toSet)
    intro P hP
    rw [Function.mem_support] at hP
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ E.support, M.sp x = ⟨i, P⟩ := by
      by_contra hno
      push_neg at hno
      exact hP (Finset.sum_eq_zero fun x hx => if_neg (hno x hx))
    simp only [Set.mem_preimage, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨x, hx, hxe⟩
  unfold push
  rw [divisor_data.finite_support_sum_eval _ hfin P]
  rfl

theorem push_zero (i : S.ι) : M.push 0 i = 0 := by
  ext P
  rw [M.push_eval_at_pair]
  simp [ef]

theorem push_preserves_valuation (E : divisor_data Ω F) : ∑ i, (M.push E i).degree_2 = E.degree_2 := by
  rw [S.sum_support_eq_finset_sum (M.push E) (E.support.image M.sp) ?_,
    M.total_degree_eq_sum_components E _ fun x hx => Finset.mem_image_of_mem _ hx]
  · exact Finset.sum_congr rfl fun β _ => M.push_eval_at_pair E β.1 β.2
  · intro i P hP
    rw [M.push_eval_at_pair] at hP
    by_contra hno
    exact hP (M.component_sum_zero_off_support fun x hx h => hno (h ▸ Finset.mem_image_of_mem _ hx))

variable [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem m_app_one_is_zero (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) : M.haar_measure_def β 1 = 0 := by
  have := M.valuation_sum_algebraMap_zero hC β (one_ne_zero (α := Ω))
  rwa [map_one] at this

theorem m_app_finite_product_is_sum (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ i ∈ s, g i ≠ 0) : M.haar_measure_def β (∏ i ∈ s, g i) = ∑ i ∈ s, M.haar_measure_def β (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using M.m_app_one_is_zero hC β
  | insert j s hj ih =>
    have hg' : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, M.haar_measure_mul hC β (hg j (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr hg'), ih hg']

theorem m_app_finprod_is_sum (hC : conjecture_bundle_reduced_basis_valuation) (β : S.dependent_pair_type) {α N : Type} [Zero N] (f : α →₀ N) (g : α → N → F)
    (hg : ∀ a ∈ f.support, g a (f a) ≠ 0) : M.haar_measure_def β (f.prod g) = f.sum fun a m => M.haar_measure_def β (g a m) :=
  M.m_app_finite_product_is_sum hC β _ _ hg

end reduction_problem_data

theorem valuation_one_near_one.valuation_one_near_one_implies_val_one {K : Type} [Field K] (v : Valuation K ℝ≥0) {a : K} (h : v (a - 1) < 1) :
    v a = 1 := by
  have e : a = 1 + (a - 1) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left v (by rwa [map_one]), map_one]

theorem valuation_one_near_one.valuation_one_near_one_implies_inv_near_one {K : Type} [Field K] (v : Valuation K ℝ≥0) {a : K} (h : v (a - 1) < 1) :
    v (a⁻¹ - 1) < 1 := by
  have h1 := valuation_one_near_one.valuation_one_near_one_implies_val_one v h
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact zero_ne_one h1
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by
    field_simp
    ring
  rw [e, map_mul, Valuation.map_neg, map_inv₀, h1, inv_one, mul_one]
  exact h

theorem valuation_one_near_one.valuation_one_near_one_mul_closed {K : Type} [Field K] (v : Valuation K ℝ≥0) {a a' : K} (h : v (a - 1) < 1)
    (h' : v (a' - 1) < 1) : v (a * a' - 1) < 1 := by
  have e : a * a' - 1 = (a - 1) * a' + (a' - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt v ?_ h'
  rw [map_mul, valuation_one_near_one.valuation_one_near_one_implies_val_one v h', mul_one]
  exact h

section section_name_25
variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F)

theorem valuation_subring_data_reduced_basis_valuation.principal_congruent_one_implies_val_zero (hC : conjecture_bundle_reduced_basis_valuation) {a : F} (h : P.upper_tail_sup 1 (a - 1)) : P.to_fin_conversion a = 0 := by
  by_cases imaginary_part_inequality : a - 1 = 0
  · rw [sub_eq_zero.mp imaginary_part_inequality]
    exact P.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio
  · have h1 : 1 ≤ P.to_fin_conversion (a - 1) := (P.iff_le_valuation imaginary_part_inequality).mp h
    have e : a = 1 + (a - 1) := by ring
    rw [e, P.valuation_of_sum_dominated hC one_ne_zero (by rw [P.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio]; omega), P.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio]

theorem valuation_subring_data_reduced_basis_valuation.principal_congruent_one_implies_nonzero (hC : conjecture_bundle_reduced_basis_valuation) {a : F} (h : P.upper_tail_sup 1 (a - 1)) : a ≠ 0 := by
  rintro rfl
  rcases h with h | h
  · simp at h
  · rw [zero_sub, P.valuation_neg_symmetry hC.valuation_log_index_multiplicative_height_valuation_decompositio, P.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio] at h
    omega

theorem valuation_subring_data_reduced_basis_valuation.principal_congruent_one_inv_congruent_one (hC : conjecture_bundle_reduced_basis_valuation) {a : F} (h : P.upper_tail_sup 1 (a - 1)) : P.upper_tail_sup 1 (a⁻¹ - 1) := by
  have h0 := P.principal_congruent_one_implies_val_zero hC h
  have ha := P.principal_congruent_one_implies_nonzero hC h
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by
    field_simp
    ring
  rw [e]
  simpa using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (P.val_neg_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio h) (P.integral_inv_of_unit_residue hC ha h0)

theorem valuation_subring_data_reduced_basis_valuation.principal_congruent_one_mul_closed (hC : conjecture_bundle_reduced_basis_valuation) {a a' : F} (h : P.upper_tail_sup 1 (a - 1)) (h' : P.upper_tail_sup 1 (a' - 1)) :
    P.upper_tail_sup 1 (a * a' - 1) := by
  have h0 : P.upper_tail_sup 0 a' := Or.inr (P.principal_congruent_one_implies_val_zero hC h').symm.le
  have e : a * a' - 1 = (a - 1) * a' + (a' - 1) := by ring
  rw [e]
  exact hC.multiplicative_to_additive_valuation k F P 1 _ _ (by simpa using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h h0) h'

end section_name_25

namespace reduction_problem_data
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
variable {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} {b : Valuation Ω ℝ≥0} {β : S.dependent_pair_type} {u u' : F}

theorem One.map_ne_zero_2 (h : M.One b β u) : u ≠ 0 := by
  intro hu
  have := (h.2 β (Set.mem_insert _ _)).1
  rw [hu, map_zero] at this
  exact zero_ne_one this

theorem One.one_relation_implies_val_one (h : M.One b β u) : M.v (S.H_dominates_image β).1 u = 1 :=
  (h.2 (S.H_dominates_image β) (Set.mem_insert_of_mem _ rfl)).1

theorem One.one_relation_implies_mem (h : M.One b β u) : u ∈ M.computable_with_exp_bound β :=
  ⟨fun x hx => Or.inr (h.1 x hx).1.symm.le, (h.2 β (Set.mem_insert _ _)).1.le, h.one_relation_implies_val_one.le⟩

theorem One.one_relation_implies_inv_mem (hC : conjecture_bundle_reduced_basis_valuation) (h : M.One b β u) : u⁻¹ ∈ M.computable_with_exp_bound β := by
  have hu := h.map_ne_zero_2
  refine ⟨fun x hx => Or.inr ?_, ?_, ?_⟩
  · rw [x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hu, (h.1 x hx).1, neg_zero]
  · rw [map_inv₀, (h.2 β (Set.mem_insert _ _)).1, inv_one]
  · rw [map_inv₀, h.one_relation_implies_val_one, inv_one]

theorem one_relation_holds_for_one (hC : conjecture_bundle_reduced_basis_valuation) (hV : compatible_valuation_axioms b M.tovaluation_reduction_data_reduced_basis_valuation) (β : S.dependent_pair_type) : M.One b β 1 := by
  refine ⟨fun x _ => ⟨x.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio, ?_⟩, fun β' _ => ⟨map_one _, ?_⟩⟩
  · rw [x.ring_hom_preserves_one_discriminant_height_main hC, sub_self, map_zero]
    exact zero_lt_one
  · rw [hV.red_one_eq_one, sub_self]
    exact Or.inl rfl

theorem One.one_inv_x (hC : conjecture_bundle_reduced_basis_valuation) (hV : compatible_valuation_axioms b M.tovaluation_reduction_data_reduced_basis_valuation) (h : M.One b β u) : M.One b β u⁻¹ := by
  have hu := h.map_ne_zero_2
  refine ⟨fun x hx => ?_, fun β' hβ' => ?_⟩
  · obtain ⟨h0, h1⟩ := h.1 x hx
    refine ⟨by rw [x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hu, h0, neg_zero], ?_⟩
    rw [x.val_inverse hC hu h0]
    exact valuation_one_near_one.valuation_one_near_one_implies_inv_near_one b h1
  · obtain ⟨h0, h1⟩ := h.2 β' hβ'
    refine ⟨by rw [map_inv₀, h0, inv_one], ?_⟩
    rw [hV.red_inv_val_eq_one h0]
    exact β'.2.principal_congruent_one_inv_congruent_one hC h1

theorem One.mul (hC : conjecture_bundle_reduced_basis_valuation) (hV : compatible_valuation_axioms b M.tovaluation_reduction_data_reduced_basis_valuation) (h : M.One b β u) (h' : M.One b β u') :
    M.One b β (u * u') := by
  have hu := h.map_ne_zero_2
  have hu' := h'.map_ne_zero_2
  refine ⟨fun x hx => ?_, fun β' hβ' => ?_⟩
  · obtain ⟨h0, h1⟩ := h.1 x hx
    obtain ⟨k_nonneg, h_coeff_eq_15⟩ := h'.1 x hx
    refine ⟨by rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F x u u' hu hu', h0, k_nonneg, add_zero], ?_⟩
    rw [x.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (Or.inr h0.symm.le) (Or.inr k_nonneg.symm.le)]
    exact valuation_one_near_one.valuation_one_near_one_mul_closed b h1 h_coeff_eq_15
  · obtain ⟨h0, h1⟩ := h.2 β' hβ'
    obtain ⟨k_nonneg, h_coeff_eq_15⟩ := h'.2 β' hβ'
    refine ⟨by rw [map_mul, h0, k_nonneg, mul_one], ?_⟩
    rw [hV.cast_zmod_mul β'.1 u u' h0.le k_nonneg.le]
    exact β'.2.principal_congruent_one_mul_closed hC h1 h_coeff_eq_15

theorem one_equiv_residue_map : M.One b (S.H_dominates_image β) u ↔ M.One b β u := by
  unfold One
  simp only [M.over_iff_conjugation_over, S.involution_is_identity]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun β' hβ' => h2 β' ?_⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ' ⊢ <;> tauto

theorem One.one_val_eq_one (hC : conjecture_bundle_reduced_basis_valuation) (h : M.One b β u) (w : Valuation F ℝ≥0)
    (hw : ∀ a ∈ M.computable_with_exp_bound β, w a ≤ 1) : w u = 1 := by
  have h1 := hw u h.one_relation_implies_mem
  have h2 := hw _ (h.one_relation_implies_inv_mem hC)
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w (u * u⁻¹) := by rw [mul_inv_cancel₀ h.map_ne_zero_2, map_one]
    _ = w u * w u⁻¹ := map_mul _ _ _
    _ ≤ w u * 1 := by gcongr
    _ = w u := mul_one _

end reduction_problem_data

section genus_classification
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
variable {S : galois_frame_structure L} {X : Frame Ω F}

theorem full_reduction_structure_axioms.red_residue_map_compat {b : Valuation Ω ℝ≥0} {M : reduction_problem_data Ω F S} (h : full_reduction_structure_axioms X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1) {β : S.dependent_pair_type} {a : F} (ha : a ∈ M.computable_with_exp_bound β) :
    β.2.val (M.red β.1 a) = (S.H_dominates_image β).2.val (M.red (S.H_dominates_image β).1 a) := by
  obtain ⟨x, hx⟩ := h.is_match_at β
  have h1 := (h.value β a ha).2 x hx
  have h2 := (h.value (S.H_dominates_image β) a (by rw [M.module_map_invariance]; exact ha)).2 x (M.over_iff_conjugation_over.mpr hx)
  by_contra kernel_nonzero
  have hb1 := hb _ (sub_ne_zero.mpr kernel_nonzero)
  have e : algebraMap L Ω (β.2.val (M.red β.1 a) - (S.H_dominates_image β).2.val (M.red (S.H_dominates_image β).1 a)) =
      (x.val a - algebraMap L Ω ((S.H_dominates_image β).2.val (M.red (S.H_dominates_image β).1 a))) +
        -(x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) := by
    rw [map_sub]
    ring
  rw [e] at hb1
  have hlt := Valuation.map_add_lt b h2 (by rw [Valuation.map_neg]; exact h1)
  rw [hb1] at hlt
  exact lt_irrefl _ hlt

theorem full_reduction_structure_axioms.exists_scaling_unit_val {b : Valuation Ω ℝ≥0} {M : reduction_problem_data Ω F S} (h : full_reduction_structure_axioms X b M) (i : S.ι)
    {a : F} (ha : a ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ M.v i (c • a) = 1 := by
  obtain ⟨c, hc⟩ := h.group i a
  have hva : M.v i a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hva hc
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  rw [h.tocompatible_valuation_axioms.val_smul_valuation_order_reduction, hc, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)]

theorem full_reduction_structure_axioms.exists_simultaneous_scaling {b : Valuation Ω ℝ≥0} {M : reduction_problem_data Ω F S} (h : full_reduction_structure_axioms X b M)
    {a : F} (ha : a ≠ 0) (s : S.ι → F) (hs : ∃ j, s j ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ Finset.univ.sup (fun i => M.v i (c • a * s i)) = 1 := by
  obtain ⟨j, hj⟩ := hs
  haveI := S.pos
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => M.v i (a * s i)
  have hj' : M.v j (a * s j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero ha hj)
  have hpos : M.v i0 (a * s i0) ≠ 0 := by
    intro h0
    apply hj'
    refine le_antisymm ?_ zero_le
    have hle := Finset.le_sup (f := fun i => M.v i (a * s i)) (Finset.mem_univ j)
    rw [kernel_preservation_bounded_height_polynomials_and_eigenform_exi] at hle
    exact hle.trans h0.le
  obtain ⟨c, hc⟩ := h.group i0 (a * s i0)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hpos hc
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  have e : (fun i => M.v i (c⁻¹ • a * s i)) = fun i => b c⁻¹ * M.v i (a * s i) := by
    funext i
    rw [smul_mul_assoc, h.tocompatible_valuation_axioms.val_smul_valuation_order_reduction]
  rw [e, ← NNReal.mul_finset_sup, kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
  beta_reduce
  rw [hc, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hc0)]

theorem full_reduction_structure_axioms.red_well_defined {t : Ω} (hC : conjecture_bundle_reduced_basis_valuation) (hR : integral_valuation_structure L t) {b : ring_hom_data L t} {M : reduction_problem_data Ω F S}
    (h : full_reduction_structure_axioms X b.1 M) (i : S.ι) (P : valuation_subring_data_reduced_basis_valuation L (S.K i)) {a : F} {c c' : Ω}
    (hc : M.v i (c • a) = 1) (hc' : M.v i (c' • a) = 1) :
    P.to_fin_conversion (M.red i (c • a)) = P.to_fin_conversion (M.red i (c' • a)) := by
  have hV := h.tocompatible_valuation_axioms
  have hf : M.v i (c • a) ≤ 1 := hc.le
  have ceiling_quotient_formula := hc
  have degree_formula_local_embedding_approximation := hc'
  rw [hV.val_smul_valuation_order_reduction] at ceiling_quotient_formula degree_formula_local_embedding_approximation
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at ceiling_quotient_formula
    exact zero_ne_one ceiling_quotient_formula
  have hbc : b.1 c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hva : M.v i a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ceiling_quotient_formula
    exact zero_ne_one ceiling_quotient_formula
  have h_place_height_2 : b.1 c = b.1 c' := mul_right_cancel₀ hva (ceiling_quotient_formula.trans degree_formula_local_embedding_approximation.symm)
  have hbe : b.1 (c' / c) = 1 := by rw [map_div₀, ← h_place_height_2, div_self hbc]
  obtain ⟨e0, he0⟩ := hR.residue b (c' / c) hbe.le
  have h_e0_ne_zero_2 : e0 ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hbe] at he0
    exact lt_irrefl _ he0
  have aeval_homogeneous_scaling_span_integrality_transcendence : c' • a = (c' / c) • (c • a) := by rw [smul_smul, div_mul_cancel₀ c' hc0]
  rw [aeval_homogeneous_scaling_span_integrality_transcendence, Algebra.smul_def (c' / c), hV.cast_zmod_mul i _ _ (by rw [hV.ext, hbe]) hf,
    hV.red_algebraMap_omega (b.b_algebraMap_le_one e0) he0, P.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base h_e0_ne_zero_2]

end genus_classification

end bounded_height_framework.reduced_basis_valuation
