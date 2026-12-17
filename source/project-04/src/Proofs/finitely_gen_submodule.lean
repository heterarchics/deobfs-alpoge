module
public import Proofs.submodule_index_structure
import Proofs.zmod_prime_pow_divisibility

@[expose] public section
open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open probabilistic_independence_bounds
variable {p m : ℕ}

def low (p m d : ℕ) : cost_structure p m := Finsupp.supported _ _ (Set.Iio d)

def is_initial_value (a : localization_at_prime_derivation_existence_localization p m) : Prop := ∃ g : transfer_structure_congruence p m, probabilistic_independence_bounds.derivation_wronskian_property_transfer g 0 = a

variable [Fact p.Prime] {A A' N N' C C' : cost_structure p m} {g g' : transfer_structure_congruence p m} {d : ℕ} {j : Fin d → ℕ}

theorem fg_iff_finite_x : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem fg_iff_bounded_support : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => ?_⟩
  · refine ⟨s.sup (fun a => a.support.sup id) + 1, hs ▸ Submodule.span_le.2 fun a ha l hl => ?_⟩
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := fun a => a.support.sup id) ha))
  · have : Finite (low p m d) := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp (Set.Iio d)).symm.toEquiv
    exact fg_iff_finite_x.2 (Finite.of_injective _ (Submodule.inclusion_injective le))

theorem eventually_in_submodule.eventually_in_submodule_implies_not_fg (h : eventually_in_submodule N) : ¬ N.FG := fun fg => by
  obtain ⟨d, le⟩ := fg_iff_bounded_support.1 fg
  obtain ⟨l, mem, sigma_tendsto_at_top⟩ := (Eventually.and h (eventually_ge_atTop d)).exists
  have : l ∈ (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m).support := by simpa using box_submodule_divisibility.one_ne_zero'
  exact absurd (le mem this) (not_lt.2 sigma_tendsto_at_top)

theorem eventually_in_submodule.mono (h : eventually_in_submodule N) (le : N ≤ N') : eventually_in_submodule N' := Eventually.mono h fun _ hl => le hl
theorem eventually_in_submodule.combine_x (h : eventually_in_submodule N) (h' : eventually_in_submodule N') : eventually_in_submodule (N ⊓ N') := h.and h'
theorem top_submodule_contains_eventually_all_single_finsupp : eventually_in_submodule (⊤ : cost_structure p m) := .of_forall fun _ => trivial
theorem shift_d_preserves_fg (g : transfer_structure_congruence p m) (d : ℕ) : eventually_in_submodule (tail_span g d) := by
  filter_upwards [g.2, eventually_ge_atTop d] with l fixed sigma_tendsto_at_top
  exact Submodule.subset_span ⟨l, sigma_tendsto_at_top, fixed⟩

theorem hyp_preserves_fg (g : transfer_structure_congruence p m) (l : ℕ) : eventually_in_submodule (hyp g l) := by
  filter_upwards [g.2, eventually_ne_atTop l] with k fixed ne
  exact Submodule.subset_span ⟨k, ne, fixed⟩

theorem component_is_fg (a : localization_at_prime_derivation_existence_localization p m) (i : ℕ) : (span_scaled_element a i).FG := Submodule.fg_span_singleton _
theorem is_fg_module_map_teichmuller_2 (g : transfer_structure_congruence p m) (j : Fin d → ℕ) : (const_map_witt_vector_valuation_filtration_2 g j).FG := Submodule.fg_iSup _ fun _ => component_is_fg _ _
theorem low_is_fg (d : ℕ) : (low p m d).FG := fg_iff_bounded_support.2 ⟨d, le_rfl⟩
theorem fg_downward_closed (h : N'.FG) (le : N ≤ N') : N.FG := by
  obtain ⟨d, le'⟩ := fg_iff_bounded_support.1 h
  exact fg_iff_bounded_support.2 ⟨d, le.trans le'⟩

theorem fg_or_eventually.sup_2 (h : fg_or_eventually N) (h' : fg_or_eventually N') : fg_or_eventually (N ⊔ N') := by
  rcases h with h | h
  · exact h'.imp h.sup fun h' => h'.mono le_sup_right
  · exact .inr (h.mono le_sup_left)

theorem fg_or_eventually.combine_x (h : fg_or_eventually N) (h' : fg_or_eventually N') : fg_or_eventually (N ⊓ N') := by
  rcases h with h | h
  · exact .inl (fg_downward_closed h inf_le_left)
  · exact h'.imp (fun h' => fg_downward_closed h' inf_le_right) h.combine_x

theorem matrix_split_data.implies_module_map_teichmuller_3 (h : matrix_split_data g N) : fg_or_eventually N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact .inl (is_fg_module_map_teichmuller_2 g j)
  · exact .inr ((shift_d_preserves_fg g d).mono le_sup_right)

theorem condition_at_index.implies_module_map_teichmuller_3 {l : ℕ} (h : condition_at_index g l N) : fg_or_eventually N := h.imp And.left And.left
private theorem low_equals (d : ℕ) : low p m d = const_map_witt_vector_valuation_filtration_2 1 fun _ : Fin d => m + 1 := by
  rw [box_submodule_divisibility.constant_map_eq_span_Iio, low, Finsupp.supported_eq_span_single]
  rfl

private theorem compl_shift (g : transfer_structure_congruence p m) (d : ℕ) : IsCompl (const_map_witt_vector_valuation_filtration_2 g fun _ : Fin d => m + 1) (tail_span g d) := by
  simpa only [box_submodule_divisibility.constant_map_eq_span_Iio, tail_span, Set.compl_Iio] using box_submodule_divisibility.span_image_compl_isCompl g (Set.Iio d)

private theorem low_compl_shift_private (d : ℕ) : IsCompl (low p m d) (tail_span 1 d) := low_equals (p := p) (m := m) d ▸ compl_shift 1 d

theorem decomposition_via_low_shift (h : ∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ C) : C = C ⊓ low p m d ⊔ tail_span 1 d := by
  have le : tail_span 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  rw [inf_sup_assoc_of_le _ le, (low_compl_shift_private d).sup_eq_top, inf_top_eq]

theorem low_compl_shift (d : ℕ) : IsCompl (low p m d) (tail_span 1 d) :=
  low_compl_shift_private d

theorem span_compl_hyp (g : transfer_structure_congruence p m) (l : ℕ) : IsCompl (.span _ {probabilistic_independence_bounds.derivation_wronskian_property_transfer g l}) (hyp g l) := by
  simpa only [hyp, Set.image_singleton] using box_submodule_divisibility.span_image_compl_isCompl g {l}

theorem compl_shifted_by_constant_map (g : transfer_structure_congruence p m) (d : ℕ) : IsCompl (const_map_witt_vector_valuation_filtration_2 g fun _ : Fin d => m + 1) (tail_span g d) :=
  compl_shift g d

theorem one_smul_2 (N : cost_structure p m) : to_mv_poly_unit 1 N = N :=
  Submodule.map_id N

theorem mul_smul_2 (g g' : transfer_structure_congruence p m) (N : cost_structure p m) : to_mv_poly_unit (g * g') N = to_mv_poly_unit g (to_mv_poly_unit g' N) :=
  Submodule.map_comp _ _ N

theorem map_preserves_sup_module_map_teichmuller : to_mv_poly_unit g (N ⊔ N') = to_mv_poly_unit g N ⊔ to_mv_poly_unit g N' := Submodule.map_sup _ _ _
theorem map_preserves_inf_module_map_teichmuller : to_mv_poly_unit g (N ⊓ N') = to_mv_poly_unit g N ⊓ to_mv_poly_unit g N' := Submodule.map_inf _ g.1.injective
theorem map_preserves_bot_module_map_teichmuller : to_mv_poly_unit g (⊥ : cost_structure p m) = ⊥ := Submodule.map_bot _

theorem map_preserves_span_module_map_teichmuller (s : Set (localization_at_prime_derivation_existence_localization p m)) : to_mv_poly_unit g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ s

theorem map_commutes_with_generator (a : localization_at_prime_derivation_existence_localization p m) (i : ℕ) : to_mv_poly_unit g (span_scaled_element a i) = span_scaled_element (g.1 a) i := by
  rw [span_scaled_element, map_preserves_span_module_map_teichmuller, Set.image_singleton, map_smul, span_scaled_element]

theorem map_of_shifted_submodule : to_mv_poly_unit g (const_map_witt_vector_valuation_filtration_2 g' j) = const_map_witt_vector_valuation_filtration_2 (g * g') j := by
  rw [const_map_witt_vector_valuation_filtration_2, to_mv_poly_unit, Submodule.map_iSup]
  exact iSup_congr fun l => map_commutes_with_generator _ _

theorem map_of_hyp_submodule (l : ℕ) : to_mv_poly_unit g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, map_preserves_span_module_map_teichmuller, ← Set.image_comp]
  rfl

theorem map_preserves_fg : (to_mv_poly_unit g N).FG ↔ N.FG := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  rw [← one_smul_2 N, ← inv_mul_cancel g, mul_smul_2]
  exact h.map _

theorem map_preserves_property_module_map_teichmuller_2 : eventually_in_submodule (to_mv_poly_unit g N) ↔ eventually_in_submodule N := by
  refine eventually_congr (Eventually.mono g.2 fun l fixed => ⟨?_, fun h => ⟨_, h, fixed⟩⟩)
  rintro ⟨a, ha, e⟩
  obtain rfl : a = single_finsupp_probabilistic_independence_bounds l := g.1.injective (e.trans fixed.symm)
  exact ha

theorem fg_or_eventually.to_mv_poly_unit (h : fg_or_eventually N) (g : transfer_structure_congruence p m) : fg_or_eventually (to_mv_poly_unit g N) := h.imp map_preserves_fg.2 map_preserves_property_module_map_teichmuller_2.2

theorem condition_at_index.to_mv_poly_unit {l : ℕ} (h : condition_at_index g' l N) (g : transfer_structure_congruence p m) : condition_at_index (g * g') l (to_mv_poly_unit g N) := by
  refine h.imp (fun h => ⟨map_preserves_fg.2 h.1, ?_⟩) fun h => ⟨map_preserves_property_module_map_teichmuller_2.2 h.1, _, h.2, rfl⟩
  rw [← map_of_hyp_submodule]
  exact Submodule.map_mono h.2

private theorem map_low_le_low_module_map_teichmuller_2 (h : eventually_stabilizing_equiv.stabilized_up_to_n g d) : to_mv_poly_unit g (low p m d) ≤ low p m d := by
  conv_lhs => rw [low, Finsupp.supported_eq_span_single, map_preserves_span_module_map_teichmuller]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ k hk
  exact Finset.mem_range.1 (h.2 l hl hk)

theorem eventually_map_low_eq_low_module_map_teichmuller_2 (g : transfer_structure_congruence p m) : ∀ᶠ d in atTop,
    to_mv_poly_unit g (low p m d) = low p m d ∧ tail_span g d = tail_span 1 d ∧ (const_map_witt_vector_valuation_filtration_2 g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [eventually_stabilizing_equiv.stabilized_up_to_eventually g, eventually_stabilizing_equiv.stabilized_up_to_eventually g⁻¹] with d h h'
  have step_bound_transfer : to_mv_poly_unit g (low p m d) = low p m d := by
    refine le_antisymm (map_low_le_low_module_map_teichmuller_2 h) ?_
    conv_lhs => rw [← one_smul_2 (low p m d), ← mul_inv_cancel g, mul_smul_2]
    exact Submodule.map_mono (map_low_le_low_module_map_teichmuller_2 h')
  refine ⟨step_bound_transfer, congrArg (Submodule.span _) (Set.image_congr h.1), ?_⟩
  rw [← step_bound_transfer, low_equals, map_of_shifted_submodule, mul_one]

theorem succ_eq_span_singleton_module_map_teichmuller_2 (a : localization_at_prime_derivation_existence_localization p m) : span_scaled_element a (m + 1) = .span _ {a} := by simp [span_scaled_element]
theorem zero_eq_bot_module_map_teichmuller (a : localization_at_prime_derivation_existence_localization p m) : span_scaled_element a 0 = ⊥ := by
  rw [span_scaled_element, box_submodule_divisibility.prime_pow_exceeds_modulus_is_zero (Nat.sub_zero _).ge, zero_smul, Submodule.span_zero_singleton]

theorem monotone_module_map_teichmuller (a : localization_at_prime_derivation_existence_localization p m) {i i' : ℕ} (h : i ≤ i') : span_scaled_element a i ≤ span_scaled_element a i' := by
  obtain ⟨c, hc⟩ := pow_dvd_pow (p : ZMod (p ^ (m + 1))) (Nat.sub_le_sub_left h (m + 1))
  rw [span_scaled_element, Submodule.span_singleton_le_iff_mem, hc, mul_comm, mul_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

private theorem ne_zero_module_map_teichmuller (g : transfer_structure_congruence p m) (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_2 (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) ≠ 0 := fun zero => by
  have sandwich_submodule : (p : ZMod (p ^ (m + 1))) ^ m • probabilistic_independence_bounds.derivation_wronskian_property_transfer g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := box_submodule_divisibility.padicValNat_zero_iff_dvd.1 (DFunLike.congr_fun zero k)
    rw [Finsupp.smul_apply, hc, smul_eq_mul, ← mul_assoc, ← pow_succ, box_submodule_divisibility.prime_pow_exceeds_modulus_is_zero le_rfl, zero_mul]
    rfl
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at sandwich_submodule
  exact box_submodule_divisibility.prime_pow_below_modulus_nonzero le_rfl sandwich_submodule

theorem iff_ne_zero_x {a : localization_at_prime_derivation_existence_localization p m} : is_initial_value a ↔ reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0 := by
  refine ⟨fun ⟨g, e⟩ => e ▸ ne_zero_module_map_teichmuller g 0, fun h => ?_⟩
  obtain ⟨g, hg⟩ := chain_factorization (fun _ : Fin 1 => a) (linearIndependent_unique_iff.2 h) Fin.valEmbedding
  exact ⟨g, hg 0⟩

theorem unnamed_module_map_teichmuller (g : transfer_structure_congruence p m) (l : ℕ) : is_initial_value (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) :=
  iff_ne_zero_x.2 (ne_zero_module_map_teichmuller g l)

set_option linter.unusedVariables false in
theorem mem_iff_divisibility (hj : ∀ l, j l ≤ m + 1) {a : localization_at_prime_derivation_existence_localization p m} : a ∈ const_map_witt_vector_valuation_filtration_2 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧ ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [box_submodule_divisibility.witt_vector_eq_box_finite, box_submodule_divisibility.box_mem_iff]
  refine ⟨fun h => ⟨fun l => ?_, fun l hl => ?_⟩, fun h l => ?_⟩
  · simpa only [dite_eq_left l.2] using h l
  · simpa only [dite_eq_right (not_lt.2 hl), box_submodule_divisibility.prime_pow_modulus_divides_iff_zero] using h l
  · by_cases hl : l < d
    · simpa only [dite_eq_left hl] using h.1 ⟨l, hl⟩
    · simpa only [dite_eq_right hl, box_submodule_divisibility.prime_pow_modulus_divides_iff_zero] using h.2 l (not_lt.1 hl)

theorem le_iff_divisibility (hj : ∀ l, j l ≤ m + 1) {a : localization_at_prime_derivation_existence_localization p m} {i : ℕ} (hi : i ≤ m + 1) : span_scaled_element a i ≤ const_map_witt_vector_valuation_filtration_2 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [span_scaled_element, Submodule.span_singleton_le_iff_mem, mem_iff_divisibility hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · have := hj l
    rw [box_submodule_divisibility.dvd_prime_pow_mul_cancel (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by omega]
  · rw [← box_submodule_divisibility.prime_pow_modulus_divides_iff_zero, box_submodule_divisibility.dvd_prime_pow_mul_cancel le_rfl, Nat.sub_sub_self hi]

theorem extend_index {d' : ℕ} (h : d ≤ d') :
    const_map_witt_vector_valuation_filtration_2 g j = const_map_witt_vector_valuation_filtration_2 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [box_submodule_divisibility.witt_vector_eq_box_finite, box_submodule_divisibility.witt_vector_eq_box_finite]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · simp [hl]

theorem sup_extend {d' : ℕ} (h : d ≤ d') : const_map_witt_vector_valuation_filtration_2 g j ⊔ tail_span g d =
    (const_map_witt_vector_valuation_filtration_2 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ tail_span g d' := by
  rw [box_submodule_divisibility.witt_vector_eq_box_finite, box_submodule_divisibility.witt_vector_eq_box_finite, box_submodule_divisibility.witt_pol_eq_box_threshold, box_submodule_divisibility.witt_pol_eq_box_threshold, box_submodule_divisibility.box_sup_eq_box_min_box_submodule_divisibility_2, box_submodule_divisibility.box_sup_eq_box_min_box_submodule_divisibility_2]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · by_cases hl' : l < d' <;> simp [hl, hl']

theorem sup_meet_cancel (hj : ∀ l, j l ≤ m + 1) :
    (const_map_witt_vector_valuation_filtration_2 g j ⊔ tail_span g d) ⊓ (const_map_witt_vector_valuation_filtration_2 g fun _ : Fin d => m + 1) = const_map_witt_vector_valuation_filtration_2 g j := by
  have le : const_map_witt_vector_valuation_filtration_2 g j ≤ const_map_witt_vector_valuation_filtration_2 g fun _ : Fin d => m + 1 := iSup_mono fun l => monotone_module_map_teichmuller _ (hj l)
  rw [sup_inf_assoc_of_le _ le, (compl_shift g d).symm.inf_eq_bot, sup_bot_eq]

private theorem succ_decompose (j : Fin (d + 1) → ℕ) :
    const_map_witt_vector_valuation_filtration_2 g j = (const_map_witt_vector_valuation_filtration_2 g fun l : Fin d => j l.castSucc) ⊔ span_scaled_element (probabilistic_independence_bounds.derivation_wronskian_property_transfer g d) (j (Fin.last d)) := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (iSup_le fun l => ?_) ?_)
  · induction l using Fin.lastCases with
    | last => exact le_sup_right
    | cast l => exact le_sup_of_le_left (le_iSup (fun l : Fin d => span_scaled_element (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) (j l.castSucc)) l)
  · exact le_iSup (fun l : Fin (d + 1) => span_scaled_element (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) (j l)) l.castSucc
  · exact le_iSup (fun l : Fin (d + 1) => span_scaled_element (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) (j l)) (Fin.last d)

private theorem pair_decompose_module_map_teichmuller (i i' : ℕ) : const_map_witt_vector_valuation_filtration_2 g ![i, i'] = span_scaled_element (probabilistic_independence_bounds.derivation_wronskian_property_transfer g 0) i ⊔ span_scaled_element (probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  induction l using Fin.cases with
  | zero => exact le_sup_left
  | succ l => exact Subsingleton.elim 0 l ▸ le_sup_right

theorem exists_row_operation (g : transfer_structure_congruence p m) (s) : ∃ g' : transfer_structure_congruence p m, probabilistic_independence_bounds.derivation_wronskian_property_transfer g' 0 = probabilistic_independence_bounds.derivation_wronskian_property_transfer g 0 + s • probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1 ∧
    (∀ l, l ≠ 0 → probabilistic_independence_bounds.derivation_wronskian_property_transfer g' l = probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) ∧ span_two_element_submodule g s = const_map_witt_vector_valuation_filtration_2 g' ![m + 1, m] := by
  obtain ⟨t, zero, off⟩ := box_submodule_divisibility.weighted_commutes_with_renaming (p := p) (m := m) s
  have zero' : probabilistic_independence_bounds.derivation_wronskian_property_transfer (g * t) 0 = probabilistic_independence_bounds.derivation_wronskian_property_transfer g 0 + s • probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1 := by
    rw [← map_smul, ← map_add, ← zero]
    rfl
  have character_orthogonality_2 : ∀ l, l ≠ 0 → probabilistic_independence_bounds.derivation_wronskian_property_transfer (g * t) l = probabilistic_independence_bounds.derivation_wronskian_property_transfer g l := fun l hl => congrArg g.1 (off l hl)
  refine ⟨g * t, zero', character_orthogonality_2, ?_⟩
  rw [pair_decompose_module_map_teichmuller, succ_eq_span_singleton_module_map_teichmuller_2, zero', character_orthogonality_2 1 one_ne_zero, span_scaled_element, Nat.add_sub_cancel_left, pow_one, span_two_element_submodule, Submodule.span_insert]

theorem span_pair_eq (g : transfer_structure_congruence p m) : (.span _ {probabilistic_independence_bounds.derivation_wronskian_property_transfer g 0, probabilistic_independence_bounds.derivation_wronskian_property_transfer g 1} : cost_structure p m) = const_map_witt_vector_valuation_filtration_2 g ![m + 1, m + 1] := by
  rw [pair_decompose_module_map_teichmuller, succ_eq_span_singleton_module_map_teichmuller_2, succ_eq_span_singleton_module_map_teichmuller_2, Submodule.span_insert]

theorem relIndex_ne_zero_x (h : A.FG ∨ eventually_in_submodule N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have fin : ∀ A : cost_structure p m, A.FG → N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := fun A hA =>
    have : Finite A.toAddSubgroup := fg_iff_finite_x.1 hA
    AddSubgroup.index_ne_zero_of_finite
  rcases h with h | h
  · exact fin A h
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    have le : tail_span 1 d ≤ N := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hd l hl)
    have top : low p m d ⊔ N = ⊤ := top_unique ((low_compl_shift_private d).sup_eq_top.ge.trans (sup_le_sup_left le _))
    refine fun zero => fin _ (low_is_fg d) ?_
    rw [← AddSubgroup.relIndex_sup_right, ← Submodule.sup_toAddSubgroup, top]
    exact AddSubgroup.relIndex_eq_zero_of_le_right le_top zero

theorem distance_le_zero (h : A ≤ N) : log_relative_index A N = 0 := by
  rw [log_relative_index, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem distance_meet_right (A N : cost_structure p m) : log_relative_index A (A ⊓ N) = log_relative_index A N := by
  rw [log_relative_index, log_relative_index, ← AddSubgroup.inf_relIndex_left A.toAddSubgroup N.toAddSubgroup]
  rfl

theorem distance_join_left (A N : cost_structure p m) : log_relative_index (A ⊔ N) N = log_relative_index A N := by
  rw [log_relative_index, log_relative_index, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]

theorem distance_additive_chain {N'' : cost_structure p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ eventually_in_submodule N'') :
    log_relative_index N N'' = log_relative_index N N' + log_relative_index N' N'' := by
  have mul := AddSubgroup.relIndex_mul_relIndex N''.toAddSubgroup N'.toAddSubgroup N.toAddSubgroup h₁ h₂
  have ne := relIndex_ne_zero_x h
  rw [← mul, mul_ne_zero_iff] at ne
  rw [log_relative_index, ← mul, Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.2 ne.1) (Nat.cast_ne_zero.2 ne.2), add_comm]
  rfl

theorem distance_modular_law (h : N.FG) (h' : N'.FG) : log_relative_index (N ⊔ N') ⊥ + log_relative_index (N ⊓ N') ⊥ = log_relative_index N ⊥ + log_relative_index N' ⊥ := by
  rw [distance_additive_chain bot_le le_sup_right (.inl (h.sup h')), distance_additive_chain (N := N) bot_le inf_le_left (.inl h), distance_join_left,
    distance_meet_right]
  ring

private theorem distance_of_flag_step (g : transfer_structure_congruence p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) : log_relative_index (span_scaled_element (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) i) ⊥ = i := by
  have aux_element_construction : ∀ x : localization_at_prime_derivation_existence_localization p m, (Submodule.span (ZMod (p ^ (m + 1))) {x}).toAddSubgroup = .zmultiples x := fun x => by
    refine le_antisymm (fun y hy => ?_) (AddSubgroup.zmultiples_le_of_mem (Submodule.mem_span_singleton_self x))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem_zmultiples x k
  have inj : Function.Injective (LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) _ (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l)) := fun c c' e => by
    have : g.1 (c • single_finsupp_probabilistic_independence_bounds l) = g.1 (c' • single_finsupp_probabilistic_independence_bounds l) := by simpa only [map_smul, LinearMap.toSpanSingleton_apply] using e
    simpa using DFunLike.congr_fun (g.1.injective this) l
  have order := addOrderOf_injective (LinearMap.toSpanSingleton _ _ (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l)).toAddMonoidHom inj
    ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))
  rw [box_submodule_divisibility.addOrderOf_prime_pow hi] at order
  have one_lt : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [log_relative_index, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left, span_scaled_element, aux_element_construction, Nat.card_zmultiples]
  erw [order]
  rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one one_lt, mul_one]

theorem distance_of_flag_sum (hj : ∀ l, j l ≤ m + 1) : log_relative_index (const_map_witt_vector_valuation_filtration_2 g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [distance_le_zero (A := const_map_witt_vector_valuation_filtration_2 g j) (iSup_le fun l : Fin 0 => l.elim0), Finset.univ_eq_empty, Finset.sum_empty]
  | succ d ih =>
    have low : (const_map_witt_vector_valuation_filtration_2 g fun l : Fin d => j l.castSucc) ≤ const_map_witt_vector_valuation_filtration_2 g fun _ : Fin d => m + 1 :=
      iSup_mono fun l => monotone_module_map_teichmuller _ (hj _)
    have high : span_scaled_element (probabilistic_independence_bounds.derivation_wronskian_property_transfer g d) (j (Fin.last d)) ≤ tail_span g d :=
      ((monotone_module_map_teichmuller _ (hj _)).trans (succ_eq_span_singleton_module_map_teichmuller_2 _).le).trans (Submodule.span_mono (by simpa using ⟨d, le_rfl, rfl⟩))
    have val_add_lattice := distance_modular_law (is_fg_module_map_teichmuller_2 g fun l : Fin d => j l.castSucc) (component_is_fg (probabilistic_independence_bounds.derivation_wronskian_property_transfer g d) (j (Fin.last d)))
    rw [((compl_shift g d).disjoint.mono low high).eq_bot, distance_le_zero le_rfl, add_zero, ← succ_decompose,
      ih fun l => hj _, distance_of_flag_step g d (hj _)] at val_add_lattice
    rw [val_add_lattice, Fin.sum_univ_castSucc]

theorem distance_of_chain_step {a : localization_at_prime_derivation_existence_localization p m} (ha : is_initial_value a) {i : ℕ} (hi : i ≤ m + 1) : log_relative_index (span_scaled_element a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact distance_of_flag_step g 0 hi

theorem distance_complement_decomposition (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    log_relative_index N A' = log_relative_index (N ⊓ A) ⊥ ∧ log_relative_index ⊤ (N ⊔ A') = log_relative_index A N := by
  constructor
  · have disjoint_spans_preserved : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
    rw [← distance_meet_right N A']
    conv_lhs => enter [1]; rw [hN]
    rw [distance_join_left, ← distance_meet_right, disjoint_spans_preserved]
  · have top : A ⊔ (N ⊔ A') = ⊤ := top_unique (h.sup_eq_top.ge.trans (sup_le_sup_left le_sup_right _))
    have part : N ⊔ A' = N ⊓ A ⊔ A' := by
      conv_lhs => rw [hN]
      rw [sup_assoc, sup_eq_right.2 (inf_le_right : N ⊓ A' ≤ A')]
    have meet : A ⊓ (N ⊔ A') = A ⊓ N := by
      rw [part, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
    rw [← top, distance_join_left, ← distance_meet_right, meet, distance_meet_right]

end entropy_decomposition_determinant.module_map_teichmuller
