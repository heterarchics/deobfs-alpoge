module
public import Proofs.submodule_index_structure
import Proofs.zmod_prime_power_divisibility

@[expose] public section
open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open probabilistic_independence_bounds
variable {p m : ℕ}

def low (p m d : ℕ) : theta_function_properties_trace_identities_and_valuation_bounds p m := Finsupp.supported _ _ (Set.Iio d)

def is_initial_value (a : localization_at_prime_derivation_existence_localization p m) : Prop := ∃ g : transfer_structure_congruence p m, probabilistic_independence_bounds.apply_group_element_at_index g 0 = a

variable [Fact p.Prime] {A A' N N' C C' : theta_function_properties_trace_identities_and_valuation_bounds p m} {g g' : transfer_structure_congruence p m} {d : ℕ} {j : Fin d → ℕ}

private theorem low_eq_span_image (d : ℕ) : low p m d = .span _ (single_finsupp_probabilistic_independence_bounds '' Set.Iio d) :=
  Finsupp.supported_eq_span_single (ZMod (p ^ (m + 1))) (Set.Iio d)

private theorem low_eq_constant_vector (d : ℕ) : low p m d = sup_of_scaled_elements 1 fun _ : Fin d => m + 1 := by
  rw [box_submodule_divisibility.constant_eq_span_image, low_eq_span_image]
  rfl

theorem low_is_finitely_generated (d : ℕ) : (low p m d).FG := by
  rw [low_eq_span_image]
  exact Submodule.fg_span ((Set.finite_Iio d).image _)

theorem submodule_fg_of_le_fg (h : N'.FG) (le : N ≤ N') : N.FG := h.of_le le

theorem fg_iff_finite_x : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem fg_iff_exists_le_low : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => submodule_fg_of_le_fg (low_is_finitely_generated d) le⟩
  refine ⟨(s.biUnion fun a => a.support).sup id + 1, hs ▸ Submodule.span_le.2 fun a ha => ?_⟩
  refine (Finsupp.mem_supported _ _).2 fun l hl => Set.mem_Iio.2 (Nat.lt_succ_of_le ?_)
  exact Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨a, ha, hl⟩)

theorem admissible_subgroup_condition.not_fg_of_property (h : admissible_subgroup_condition N) : ¬ N.FG := fun hN => by
  obtain ⟨d, le⟩ := fg_iff_exists_le_low.1 hN
  obtain ⟨l, hl, hd⟩ := (h.and (eventually_ge_atTop d)).exists
  have := (Finsupp.mem_supported _ _).1 (le hl)
    (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 (show (single_finsupp_probabilistic_independence_bounds l : localization_at_prime_derivation_existence_localization p m) l ≠ 0 by
      simpa using box_submodule_divisibility.one_ne_zero' (p := p) (m := m))))
  exact absurd this (by simpa using hd)

theorem admissible_subgroup_condition.mono (h : admissible_subgroup_condition N) (le : N ≤ N') : admissible_subgroup_condition N' := Eventually.mono h fun _ hl => le hl

theorem admissible_subgroup_condition.good_map_inter (h : admissible_subgroup_condition N) (h' : admissible_subgroup_condition N') : admissible_subgroup_condition (N ⊓ N') := (h.and h').mono fun _ hl => hl

theorem top_satisfies_property_module_map_teichmuller : admissible_subgroup_condition (⊤ : theta_function_properties_trace_identities_and_valuation_bounds p m) := Eventually.of_forall fun _ => Submodule.mem_top

private theorem eventually_eq_2 (g : transfer_structure_congruence p m) : ∀ᶠ l in atTop, probabilistic_independence_bounds.apply_group_element_at_index g l = single_finsupp_probabilistic_independence_bounds l := g.2

theorem satisfies_property_module_map_teichmuller (g : transfer_structure_congruence p m) (d : ℕ) : admissible_subgroup_condition (tail_span g d) := by
  filter_upwards [eventually_eq_2 g, eventually_ge_atTop d] with l h hl
  exact h ▸ Submodule.subset_span ⟨l, hl, rfl⟩

theorem hyp_satisfies_property (g : transfer_structure_congruence p m) (l : ℕ) : admissible_subgroup_condition (hyp g l) := by
  filter_upwards [eventually_eq_2 g, eventually_ne_atTop l] with k h hk
  exact h ▸ Submodule.subset_span ⟨k, hk, rfl⟩

theorem is_fg_module_map_teichmuller_3 (a : localization_at_prime_derivation_existence_localization p m) (i : ℕ) : (height_inv_real_le_two a i).FG := Submodule.fg_span_singleton _

theorem is_fg_module_map_teichmuller_4 (g : transfer_structure_congruence p m) (j : Fin d → ℕ) : (sup_of_scaled_elements g j).FG :=
  Submodule.fg_iSup _ fun _ => is_fg_module_map_teichmuller_3 _ _

theorem fg_or_eventually.height_sup_le_bounded_arithmetic_instances_3 (h : fg_or_eventually N) (h' : fg_or_eventually N') : fg_or_eventually (N ⊔ N') := by
  rcases h with h | h
  · rcases h' with h' | h'
    · exact Or.inl (h.sup h')
    · exact Or.inr (h'.mono le_sup_right)
  · exact Or.inr (h.mono le_sup_left)

theorem fg_or_eventually.good_map_inter (h : fg_or_eventually N) (h' : fg_or_eventually N') : fg_or_eventually (N ⊓ N') := by
  rcases h with h | h
  · exact Or.inl (submodule_fg_of_le_fg h inf_le_left)
  · rcases h' with h' | h'
    · exact Or.inl (submodule_fg_of_le_fg h' inf_le_right)
    · exact Or.inr (h.good_map_inter h')

theorem matrix_split_data.implies_module_map_teichmuller_5 (h : matrix_split_data g N) : fg_or_eventually N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact Or.inl (is_fg_module_map_teichmuller_4 g j)
  · exact Or.inr ((satisfies_property_module_map_teichmuller g d).mono le_sup_right)

theorem condition_at_index.implies_module_map_teichmuller_5 {l : ℕ} (h : condition_at_index g l N) : fg_or_eventually N := h.imp And.left And.left

theorem compl_2 (g : transfer_structure_congruence p m) (d : ℕ) :
    IsCompl (sup_of_scaled_elements g fun _ : Fin d => m + 1) (tail_span g d) := by
  rw [box_submodule_divisibility.constant_eq_span_image, tail_span, ← Set.compl_Iio]
  exact box_submodule_divisibility.span_basis_compl_isCompl g _

theorem low_compl (d : ℕ) : IsCompl (low p m d) (tail_span 1 d) := by
  rw [low_eq_constant_vector]
  exact compl_2 1 d

theorem eq_compl_low_join_of_forall_mem (h : ∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ C) : C = C ⊓ low p m d ⊔ tail_span 1 d := by
  have le : tail_span 1 d ≤ C := Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl
  rw [inf_sup_assoc_of_le _ le, (low_compl d).sup_eq_top, inf_top_eq]

theorem isCompl_span_singleton_hyp (g : transfer_structure_congruence p m) (l : ℕ) :
    IsCompl (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g l}) (hyp g l) := by
  simpa [Set.image_singleton, hyp] using box_submodule_divisibility.span_basis_compl_isCompl g {l}

theorem one_one_id (N : theta_function_properties_trace_identities_and_valuation_bounds p m) : map_submodule_by_linear 1 N = N := Submodule.map_id N

theorem transitivity_of (g g' : transfer_structure_congruence p m) (N : theta_function_properties_trace_identities_and_valuation_bounds p m) : map_submodule_by_linear (g * g') N = map_submodule_by_linear g (map_submodule_by_linear g' N) :=
  Submodule.map_comp _ _ N

theorem map_sup_distributes_module_map_teichmuller : map_submodule_by_linear g (N ⊔ N') = map_submodule_by_linear g N ⊔ map_submodule_by_linear g N' := Submodule.map_sup _ _ _

theorem map_inf_distributes : map_submodule_by_linear g (N ⊓ N') = map_submodule_by_linear g N ⊓ map_submodule_by_linear g N' := Submodule.map_inf _ g.1.injective

theorem map_preserves_bot_module_map_teichmuller : map_submodule_by_linear g (⊥ : theta_function_properties_trace_identities_and_valuation_bounds p m) = ⊥ := Submodule.map_bot _

theorem map_span_eq_span_image (s : Set (localization_at_prime_derivation_existence_localization p m)) : map_submodule_by_linear g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ _

theorem g_fixes_shifted_a (a : localization_at_prime_derivation_existence_localization p m) (i : ℕ) : map_submodule_by_linear g (height_inv_real_le_two a i) = height_inv_real_le_two (g.1 a) i := by
  rw [height_inv_real_le_two, map_span_eq_span_image, Set.image_singleton, height_inv_real_le_two, map_smul]

theorem map_mul_module_map_teichmuller_2 : map_submodule_by_linear g (sup_of_scaled_elements g' j) = sup_of_scaled_elements (g * g') j := by
  rw [map_submodule_by_linear, sup_of_scaled_elements, Submodule.map_iSup]
  exact iSup_congr fun l => g_fixes_shifted_a _ _

theorem map_hyp_mul (l : ℕ) : map_submodule_by_linear g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, map_span_eq_span_image, Set.image_image]
  rfl

private theorem inverse_cancels (N : theta_function_properties_trace_identities_and_valuation_bounds p m) : map_submodule_by_linear g⁻¹ (map_submodule_by_linear g N) = N := by
  rw [← transitivity_of, inv_mul_cancel, one_one_id]

theorem map_fg_iff_fg : (map_submodule_by_linear g N).FG ↔ N.FG :=
  ⟨fun h => inverse_cancels (g := g) N ▸ h.map _, fun h => h.map _⟩

theorem map_iff_module_map_teichmuller : admissible_subgroup_condition (map_submodule_by_linear g N) ↔ admissible_subgroup_condition N := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, eventually_eq_2 g] with l hl hg
    have := (Submodule.mem_map_equiv _).1 hl
    rwa [g.1.symm_apply_eq.2 hg.symm] at this
  · filter_upwards [h, eventually_eq_2 g] with l hl hg
    exact hg ▸ Submodule.mem_map_of_mem hl

theorem fg_or_eventually.map_submodule_by_linear (h : fg_or_eventually N) (g : transfer_structure_congruence p m) : fg_or_eventually (map_submodule_by_linear g N) := h.imp map_fg_iff_fg.2 map_iff_module_map_teichmuller.2

theorem condition_at_index.map_submodule_by_linear {l : ℕ} (h : condition_at_index g' l N) (g : transfer_structure_congruence p m) : condition_at_index (g * g') l (map_submodule_by_linear g N) := by
  rcases h with ⟨hf, le⟩ | ⟨hc, mem⟩
  · exact Or.inl ⟨map_fg_iff_fg.2 hf, map_hyp_mul (g := g) l ▸ Submodule.map_mono le⟩
  · exact Or.inr ⟨map_iff_module_map_teichmuller.2 hc, Submodule.mem_map_of_mem mem⟩

private theorem map_low_le_low_module_map_teichmuller_3 (h : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) : map_submodule_by_linear g (low p m d) ≤ low p m d := by
  rw [low_eq_span_image, map_span_eq_span_image, Submodule.span_le, Set.image_image, ← low_eq_span_image]
  rintro _ ⟨l, hl, rfl⟩
  exact (Finsupp.mem_supported (ZMod (p ^ (m + 1))) _).2 fun k hk =>
    Set.mem_Iio.2 (Finset.mem_range.1 (h.2 l hl (by simpa using hk)))

theorem eventually_map_low_eq_low_module_map_teichmuller_3 (g : transfer_structure_congruence p m) : ∀ᶠ d in atTop,
    map_submodule_by_linear g (low p m d) = low p m d ∧ tail_span g d = tail_span 1 d ∧
      (sup_of_scaled_elements g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g, eventually_identity_linear_equiv_subgroup.eventually_identity_stabilized_eventually g⁻¹] with d h h'
  have keep : map_submodule_by_linear g (low p m d) = low p m d := le_antisymm (map_low_le_low_module_map_teichmuller_3 h) <| calc
    low p m d = map_submodule_by_linear g (map_submodule_by_linear g⁻¹ (low p m d)) := by rw [← transitivity_of, mul_inv_cancel, one_one_id]
    _ ≤ map_submodule_by_linear g (low p m d) := Submodule.map_mono (map_low_le_low_module_map_teichmuller_3 h')
  refine ⟨keep, ?_, ?_⟩
  · rw [tail_span, tail_span]
    refine congrArg _ (Set.image_congr fun l hl => ?_)
    exact (h.1 l hl).trans rfl
  · rw [box_submodule_divisibility.constant_eq_span_image, ← keep, low_eq_span_image, map_span_eq_span_image, Set.image_image]

theorem succ_eq_span_singleton_module_map_teichmuller_3 (a : localization_at_prime_derivation_existence_localization p m) : height_inv_real_le_two a (m + 1) = .span _ {a} := by simp [height_inv_real_le_two]

theorem valuation_at_zero_is_bot_module_map_teichmuller (a : localization_at_prime_derivation_existence_localization p m) : height_inv_real_le_two a 0 = ⊥ := by
  rw [height_inv_real_le_two, Nat.sub_zero, box_submodule_divisibility.prime_pow_exceeds_modulus_is_zero le_rfl, zero_smul, Submodule.span_singleton_eq_bot.2 rfl]

theorem divisibility_property_implication (a : localization_at_prime_derivation_existence_localization p m) {i i' : ℕ} (h : i ≤ i') : height_inv_real_le_two a i ≤ height_inv_real_le_two a i' := by
  rw [height_inv_real_le_two, height_inv_real_le_two, Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  exact ⟨(p : ZMod (p ^ (m + 1))) ^ (m + 1 - i - (m + 1 - i')), by
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel (by omega)]⟩

private theorem reduce_mod_p_of_basis_vector_nonzero (g : transfer_structure_congruence p m) (l : ℕ) : reduce_mod_p_probabilistic_independence_bounds_3 (probabilistic_independence_bounds.apply_group_element_at_index g l) ≠ 0 := fun h => by
  have hz : (p : ZMod (p ^ (m + 1))) ^ m • probabilistic_independence_bounds.apply_group_element_at_index g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := box_submodule_divisibility.valuation_zero_iff_dvd.1 (by simpa [reduce_mod_p_probabilistic_independence_bounds_3] using congrArg (· k) h)
    rw [Finsupp.smul_apply, smul_eq_mul, hc, ← mul_assoc, ← pow_succ, box_submodule_divisibility.prime_pow_exceeds_modulus_is_zero le_rfl,
      zero_mul, Finsupp.zero_apply]
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at hz
  exact box_submodule_divisibility.pow_ne_zero_in_zmod le_rfl hz

theorem is_unit_iff_nonzero_invariant {a : localization_at_prime_derivation_existence_localization p m} : is_initial_value a ↔ reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0 :=
  ⟨fun ⟨g, e⟩ => e ▸ reduce_mod_p_of_basis_vector_nonzero g 0, fun ha => (exists_extension_mod_p_pow ![a]
    (linearIndependent_unique_iff.2 (by simpa using ha)) Fin.valEmbedding).imp fun _ h => h 0⟩

theorem basis_vector_is_unit (g : transfer_structure_congruence p m) (l : ℕ) : is_initial_value (probabilistic_independence_bounds.apply_group_element_at_index g l) := is_unit_iff_nonzero_invariant.2 (reduce_mod_p_of_basis_vector_nonzero g l)

set_option linter.unusedVariables false in
theorem mem_span_iff_divisibility (hj : ∀ l, j l ≤ m + 1) {a : localization_at_prime_derivation_existence_localization p m} : a ∈ sup_of_scaled_elements g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [box_submodule_divisibility.eq_box_with_truncated_j, box_submodule_divisibility.mem_box_iff_abs_le_exp]
  refine ⟨fun h => ⟨fun l => by simpa [l.2] using h l, fun l hl => ?_⟩, fun ⟨h, h'⟩ l => ?_⟩
  · exact box_submodule_divisibility.p_pow_divides_iff_zero.1 (by simpa [not_lt.2 hl] using h l)
  · by_cases hl : l < d
    · simpa [hl] using h ⟨l, hl⟩
    · simp [hl, h' l (not_lt.1 hl)]

theorem valuation_le_span_iff_divisibility (hj : ∀ l, j l ≤ m + 1) {a : localization_at_prime_derivation_existence_localization p m} {i : ℕ} (hi : i ≤ m + 1) :
    height_inv_real_le_two a i ≤ sup_of_scaled_elements g j ↔
      (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
        ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [height_inv_real_le_two, Submodule.span_singleton_le_iff_mem, mem_span_iff_divisibility hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · rw [box_submodule_divisibility.pow_dvd_mul_iff_pow_sub_dvd (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by
      have := hj l; omega]
  · rw [← box_submodule_divisibility.p_pow_divides_iff_zero, box_submodule_divisibility.pow_dvd_mul_iff_pow_sub_dvd le_rfl, show m + 1 - (m + 1 - i) = i by omega]

theorem span_extend_index {d' : ℕ} (h : d ≤ d') :
    sup_of_scaled_elements g j = sup_of_scaled_elements g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [box_submodule_divisibility.eq_box_with_truncated_j, box_submodule_divisibility.eq_box_with_truncated_j]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d
  · simp [h1, show l < d' by omega]
  · by_cases h2 : l < d' <;> simp [h1, h2]

theorem span_join_extend_index {d' : ℕ} (h : d ≤ d') : sup_of_scaled_elements g j ⊔ tail_span g d =
    (sup_of_scaled_elements g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ tail_span g d' := by
  rw [box_submodule_divisibility.eq_box_with_truncated_j, box_submodule_divisibility.eq_box_with_truncated_j, box_submodule_divisibility.trunc_eq_box, box_submodule_divisibility.trunc_eq_box,
    box_submodule_divisibility.box_sup_eq_box_min_box_submodule_divisibility_3, box_submodule_divisibility.box_sup_eq_box_min_box_submodule_divisibility_3]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d
  · simp [h1, show l < d' by omega]
  · by_cases h2 : l < d' <;> simp [h1, h2]

set_option linter.unusedVariables false in
theorem span_meet_const_is_span (hj : ∀ l, j l ≤ m + 1) :
    (sup_of_scaled_elements g j ⊔ tail_span g d) ⊓ (sup_of_scaled_elements g fun _ : Fin d => m + 1) = sup_of_scaled_elements g j := by
  rw [box_submodule_divisibility.eq_box_with_truncated_j, box_submodule_divisibility.eq_box_with_truncated_j, box_submodule_divisibility.trunc_eq_box, box_submodule_divisibility.box_sup_eq_box_min_box_submodule_divisibility_3, box_submodule_divisibility.box_inf_eq_box_max_box_submodule_divisibility_3]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d <;> simp [h1]

private theorem span_pair_equals_valuation_join (i i' : ℕ) :
    sup_of_scaled_elements g ![i, i'] = height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g 0) i ⊔ height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_)
    (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  fin_cases l
  · exact le_sup_left
  · exact le_sup_right

theorem exists_basis_modification (g : transfer_structure_congruence p m) (s) : ∃ g' : transfer_structure_congruence p m,
    probabilistic_independence_bounds.apply_group_element_at_index g' 0 = probabilistic_independence_bounds.apply_group_element_at_index g 0 + s • probabilistic_independence_bounds.apply_group_element_at_index g 1 ∧
      (∀ l, l ≠ 0 → probabilistic_independence_bounds.apply_group_element_at_index g' l = probabilistic_independence_bounds.apply_group_element_at_index g l) ∧ span_two_element_submodule g s = sup_of_scaled_elements g' ![m + 1, m] := by
  obtain ⟨t, h0, ht⟩ := box_submodule_divisibility.exists_gamma_property (p := p) (m := m) s
  have e0 : probabilistic_independence_bounds.apply_group_element_at_index (g * t) 0 = probabilistic_independence_bounds.apply_group_element_at_index g 0 + s • probabilistic_independence_bounds.apply_group_element_at_index g 1 := by
    change g.1 (probabilistic_independence_bounds.apply_group_element_at_index t 0) = _
    rw [h0, map_add, map_smul]
  refine ⟨g * t, e0, fun l hl => congrArg g.1 (ht l hl), ?_⟩
  rw [span_pair_equals_valuation_join, succ_eq_span_singleton_module_map_teichmuller_3, height_inv_real_le_two, e0,
    show probabilistic_independence_bounds.apply_group_element_at_index (g * t) 1 = _ from congrArg g.1 (ht 1 one_ne_zero),
    span_two_element_submodule, Submodule.span_insert,
    show m + 1 - m = 1 by omega, pow_one]

theorem span_two_basis_is_max (g : transfer_structure_congruence p m) :
    (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g 0, probabilistic_independence_bounds.apply_group_element_at_index g 1} : theta_function_properties_trace_identities_and_valuation_bounds p m) = sup_of_scaled_elements g ![m + 1, m + 1] := by
  rw [span_pair_equals_valuation_join, succ_eq_span_singleton_module_map_teichmuller_3, succ_eq_span_singleton_module_map_teichmuller_3, Submodule.span_insert]

private theorem meet_to_add_subgroup (A N : theta_function_properties_trace_identities_and_valuation_bounds p m) :
    (A ⊓ N).toAddSubgroup = A.toAddSubgroup ⊓ N.toAddSubgroup := rfl

private theorem rel_index_nonzero_fg (h : A.FG) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have : Finite A.toAddSubgroup := fg_iff_finite_x.1 h
  exact AddSubgroup.index_ne_zero_of_finite (H := N.toAddSubgroup.addSubgroupOf A.toAddSubgroup)

theorem rel_index_nonzero_fg_or_trivial (h : A.FG ∨ admissible_subgroup_condition N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  rcases h with h | h
  · exact rel_index_nonzero_fg h
  obtain ⟨d, hd⟩ := eventually_atTop.1 h
  have le : tail_span (1 : transfer_structure_congruence p m) d ≤ N := Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ hd l hl
  have top : ⊤ ≤ N ⊔ low p m d := by
    rw [← (low_compl d).sup_eq_top, sup_comm N]
    exact sup_le_sup_left le _
  have : N.toAddSubgroup.IsFiniteRelIndex (N ⊔ low p m d).toAddSubgroup := ⟨by
    rw [Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left]
    exact rel_index_nonzero_fg (low_is_finitely_generated d)⟩
  exact (AddSubgroup.isFiniteRelIndex_of_le_right _ (K := A.toAddSubgroup)
    (L := (N ⊔ low p m d).toAddSubgroup) (le_top.trans top)).relIndex_ne_zero

theorem distance_le_zero (h : A ≤ N) : log_relative_index A N = 0 := by
  rw [log_relative_index, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem entropy_meet_right_absorb (A N : theta_function_properties_trace_identities_and_valuation_bounds p m) : log_relative_index A (A ⊓ N) = log_relative_index A N := by
  rw [log_relative_index, log_relative_index, meet_to_add_subgroup, AddSubgroup.inf_relIndex_left]

theorem entropy_join_left_absorb (A N : theta_function_properties_trace_identities_and_valuation_bounds p m) : log_relative_index (A ⊔ N) N = log_relative_index A N := by
  rw [log_relative_index, log_relative_index, Submodule.sup_toAddSubgroup, sup_comm, AddSubgroup.relIndex_sup_left]

private theorem small_nats_distinct_mod_p {n : ℕ} (h : n ≠ 0) : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h

theorem entropy_additive_chain {N'' : theta_function_properties_trace_identities_and_valuation_bounds p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ admissible_subgroup_condition N'') :
    log_relative_index N N'' = log_relative_index N N' + log_relative_index N' N'' := by
  have a := rel_index_nonzero_fg_or_trivial (A := N') (N := N'') (h.imp (submodule_fg_of_le_fg · h₂) id)
  have b := rel_index_nonzero_fg_or_trivial (A := N) (N := N') (h.imp id (·.mono h₁))
  have e := AddSubgroup.relIndex_mul_relIndex (H := N''.toAddSubgroup) (K := N'.toAddSubgroup)
    (L := N.toAddSubgroup) h₁ h₂
  rw [log_relative_index, log_relative_index, log_relative_index, ← e, Nat.cast_mul,
    Real.logb_mul (small_nats_distinct_mod_p a) (small_nats_distinct_mod_p b), add_comm]

private theorem entropy_bottom_equals_log_card (A : theta_function_properties_trace_identities_and_valuation_bounds p m) : log_relative_index A ⊥ = Real.logb p (Nat.card A) := by
  rw [log_relative_index, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left]
  rfl

theorem entropy_inclusion_exclusion_fg (h : N.FG) (h' : N'.FG) :
    log_relative_index (N ⊔ N') ⊥ + log_relative_index (N ⊓ N') ⊥ = log_relative_index N ⊥ + log_relative_index N' ⊥ := by
  rw [entropy_additive_chain (N := N ⊔ N') bot_le le_sup_left (Or.inl (h.sup h')),
    entropy_additive_chain (N := N') (N' := N ⊓ N') bot_le inf_le_right (Or.inl h'), sup_comm N N', entropy_join_left_absorb,
    inf_comm N N', entropy_meet_right_absorb]
  ring

private theorem entropy_of_component_equals_index (g : transfer_structure_congruence p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) :
    log_relative_index (height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) i) ⊥ = i := by
  have e : (height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) i).toAddSubgroup =
      AddSubgroup.zmultiples ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • probabilistic_independence_bounds.apply_group_element_at_index g l) := by
    refine le_antisymm (fun y hy => ?_)
      (AddSubgroup.zmultiples_le.2 (Submodule.mem_span_singleton_self _))
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨r.val, ?_⟩
    change ((r.val : ℕ) : ℤ) • _ = r • _
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ZMod.natCast_zmod_val]
  have o : addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • probabilistic_independence_bounds.apply_group_element_at_index g l) = p ^ i := by
    rw [← box_submodule_divisibility.addOrderOf_pow_zmod (p := p) hi]
    have ex : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • probabilistic_independence_bounds.apply_group_element_at_index g l =
        g.1.toLinearMap.toAddMonoidHom
          (Finsupp.singleAddHom l ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))) := by
      change _ = g.1 (Finsupp.single l _)
      rw [← Finsupp.smul_single_one, map_smul]
    rw [ex, addOrderOf_injective _ g.1.injective,
      addOrderOf_injective _ (Finsupp.single_injective l)]
  rw [entropy_bottom_equals_log_card]
  change Real.logb p (Nat.card (height_inv_real_le_two _ i).toAddSubgroup) = _
  rw [e, Nat.card_zmultiples, o, Nat.cast_pow,
    Real.logb_pow, Real.logb_self_eq_one (by exact_mod_cast (Fact.out : p.Prime).one_lt), mul_one]

theorem entropy_of_direct_sum_equals_sum_indices (hj : ∀ l, j l ≤ m + 1) : log_relative_index (sup_of_scaled_elements g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [show sup_of_scaled_elements g j = ⊥ from iSup_of_empty _, distance_le_zero le_rfl]; simp
  | succ d ih =>
    set A := sup_of_scaled_elements g fun l : Fin d => j l.castSucc
    set B := height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g d) (j (Fin.last d))
    have e : sup_of_scaled_elements g j = A ⊔ B := by
      refine le_antisymm (iSup_le fun l => ?_)
        (sup_le (iSup_le fun l => le_iSup_of_le l.castSucc le_rfl)
          (le_iSup_of_le (Fin.last d) le_rfl))
      refine Fin.lastCases le_sup_right (fun l => le_sup_left.trans' (le_iSup_of_le l le_rfl)) l
    have hA : A ≤ sup_of_scaled_elements g fun _ : Fin d => m + 1 := by
      change sup_of_scaled_elements g (fun l : Fin d => j l.castSucc) ≤ _
      rw [box_submodule_divisibility.eq_box_with_truncated_j, box_submodule_divisibility.eq_box_with_truncated_j]
      exact box_submodule_divisibility.box_antitone fun l => by split_ifs <;> omega
    have disjoint_spans_preserved : A ⊓ B = ⊥ := eq_bot_iff.2 <| (compl_2 g d).inf_eq_bot ▸ inf_le_inf hA
      ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨d, Set.mem_Ici.2 le_rfl, rfl⟩)))
    have := entropy_inclusion_exclusion_fg (N := A) (N' := B) (is_fg_module_map_teichmuller_4 g _) (is_fg_module_map_teichmuller_3 _ _)
    rw [← e, disjoint_spans_preserved, distance_le_zero le_rfl, add_zero] at this
    rw [this, Fin.sum_univ_castSucc, ← ih fun l => hj _, ← entropy_of_component_equals_index g d (hj _)]

theorem distance_of_chain_step {a : localization_at_prime_derivation_existence_localization p m} (ha : is_initial_value a) {i : ℕ} (hi : i ≤ m + 1) : log_relative_index (height_inv_real_le_two a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact entropy_of_component_equals_index g 0 hi

theorem entropy_complement_decomposition (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    log_relative_index N A' = log_relative_index (N ⊓ A) ⊥ ∧ log_relative_index ⊤ (N ⊔ A') = log_relative_index A N := by
  have disjoint_spans_preserved : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
  have key : A ⊓ (N ⊔ A') = A ⊓ N := by
    have e : N ⊔ A' = N ⊓ A ⊔ A' := le_antisymm
      (sup_le (hN.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right)
      (sup_le_sup_right inf_le_left _)
    rw [e, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
  refine ⟨?_, ?_⟩
  · rw [← entropy_meet_right_absorb N A']
    nth_rw 1 [hN]
    rw [entropy_join_left_absorb, ← entropy_meet_right_absorb, disjoint_spans_preserved]
  · rw [← show A ⊔ (N ⊔ A') = ⊤ from top_unique (h.sup_eq_top ▸ sup_le_sup_left le_sup_right A),
      entropy_join_left_absorb, ← entropy_meet_right_absorb, key, entropy_meet_right_absorb]

end entropy_decomposition_determinant.module_map_teichmuller
