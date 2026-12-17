import Proofs.valuation_log_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section h_section_7

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] [Fintype ι]
  [Fintype κ] {t : Ω}

theorem valuation_level_set_finite (s : ι → F) (P : valuation_subring_data_reduced_basis_valuation Ω F) : {n | ∃ i, s i ≠ 0 ∧ P.to_fin_conversion (s i) = n}.Finite :=
  (Set.finite_range fun i => P.to_fin_conversion (s i)).subset fun n ⟨i, _, hi⟩ => ⟨i, hi⟩

theorem valuation_attains_minimum {s : ι → F} (hs : s ≠ 0) (P : valuation_subring_data_reduced_basis_valuation Ω F) : ∃ i, s i ≠ 0 ∧ P.to_fin_conversion (s i) = low s P := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h := Int.csInf_mem (s := {n | ∃ i, s i ≠ 0 ∧ P.to_fin_conversion (s i) = n}) ⟨_, i, hi, rfl⟩ (valuation_level_set_finite s P).bddBelow
  exact h

theorem low_le {s : ι → F} (P : valuation_subring_data_reduced_basis_valuation Ω F) {i : ι} (hi : s i ≠ 0) : low s P ≤ P.to_fin_conversion (s i) :=
  csInf_le (valuation_level_set_finite s P).bddBelow ⟨i, hi, rfl⟩

theorem low_s_P (s : ι → F) (P : valuation_subring_data_reduced_basis_valuation Ω F) (i : ι) : P.upper_tail_sup (low s P) (s i) := by
  by_cases hi : s i = 0
  · exact Or.inl hi
  · exact Or.inr (low_le P hi)

theorem support_neg_low_finite (hC : conjecture_bundle_reduced_basis_valuation) {s : ι → F} (hs : s ≠ 0) :
    (Function.support fun P : valuation_subring_data_reduced_basis_valuation Ω F => -low s P).Finite := by
  have hfin : ∀ i, {P : valuation_subring_data_reduced_basis_valuation Ω F | s i ≠ 0 ∧ P.to_fin_conversion (s i) ≠ 0}.Finite := by
    intro i
    by_cases hi : s i = 0
    · simp [hi]
    · exact (hC.valuation_finite_support_3 Ω F (s i) hi).subset fun P hP => hP.2
  refine (Set.finite_iUnion hfin).subset ?_
  intro P hP
  rw [Function.mem_support] at hP
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  by_contra hn
  simp only [not_exists, not_and, not_not] at hn
  obtain ⟨i, hi, e⟩ := valuation_attains_minimum hs P
  exact hP (by rw [← e, hn i hi, neg_zero])

theorem eq_neg_low (hC : conjecture_bundle_reduced_basis_valuation) {s : ι → F} (hs : s ≠ 0) (P : valuation_subring_data_reduced_basis_valuation Ω F) : neg_low_s Ω s P = -low s P := by
  unfold neg_low_s
  rw [reduced_basis_valuation.divisor_data.finite_support_sum_eval _ (support_neg_low_finite hC hs)]

theorem never_zero (hC : conjecture_bundle_reduced_basis_valuation) {s : ι → F} (hs : s ≠ 0) (P : valuation_subring_data_reduced_basis_valuation Ω F) (b : Valuation Ω ℝ≥0) :
    center_subring s P b ≠ 0 := by
  obtain ⟨i, hi, e⟩ := valuation_attains_minimum hs P
  obtain ⟨-, -, h3⟩ := normalized_element_properties hC P hi
  rw [e] at h3
  have h4 : 0 < b (P.val (s i / P.frame_K_of_other_place ^ low s P)) := pos_iff_ne_zero.2 ((map_ne_zero b).2 h3)
  exact (h4.trans_le (Finset.le_sup (f := fun i => b (P.val (s i / P.frame_K_of_other_place ^ low s P))) (Finset.mem_univ i))).ne'

theorem sup_eq_min_valuation_implication_chains {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : neg_log (x ⊔ y) = min (neg_log x) (neg_log y) := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.2 h, min_eq_right (valuation_antitone_reduced_basis_valuation_2 hx h)]
  · rw [sup_eq_left.2 h, min_eq_left (valuation_antitone_reduced_basis_valuation_2 hy h)]

theorem of_finset_sup (hm : integral_valuation_structure L t) {J : Type} (c : J → Ω) :
    ∀ T : Finset J, T.Nonempty → (∀ j ∈ T, c j ≠ 0) → finite_dg_structure (fun b : ring_hom_data L t => neg_log (T.sup fun j => b.1 (c j))) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a T ha ih =>
    intro _ hc
    have h1 := (hm.product (c a) (hc a (Finset.mem_insert_self a T))).1
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simpa using h1
    · have h2 := ih hT fun j hj => hc j (Finset.mem_insert_of_mem hj)
      have h3 := finite_dg_structure.map₂ hm.both (fun u v => min u v) (by simp) h1 h2
      refine (congrArg finite_dg_structure (funext fun b => ?_)).mpr h3
      obtain ⟨j, hj⟩ := hT
      have hp : 0 < T.sup fun j => b.1 (c j) :=
        (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 (hc j (Finset.mem_insert_of_mem hj)))).trans_le
          (Finset.le_sup (f := fun j => b.1 (c j)) hj)
      rw [Finset.sup_insert]
      exact sup_eq_min_valuation_implication_chains (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 (hc a (Finset.mem_insert_self a T)))) hp

theorem sup_valuation_filter_eq {J : Type} [Fintype J] (b : Valuation Ω ℝ≥0) (c : J → Ω) :
    (Finset.univ.sup fun j => b (c j)) = (Finset.univ.filter fun j => c j ≠ 0).sup fun j => b (c j) := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases hj : c j = 0
    · simp [hj]
    · exact Finset.le_sup (f := fun j => b (c j)) (by simp [hj])
  · exact Finset.sup_mono (Finset.filter_subset _ _)

theorem unnamed_valuation_implication_chains (k : main_prop_structure) (ht : transcendental_extension_setup L t) {s : ι → F} (hs : s ≠ 0) (P : valuation_subring_data_reduced_basis_valuation Ω F) :
    finite_dg_structure (fun b : ring_hom_data L t => neg_log (center_subring s P b.1)) := by
  obtain ⟨i, hi, e⟩ := valuation_attains_minimum hs P
  obtain ⟨-, -, h3⟩ := normalized_element_properties k.def_X P hi
  rw [e] at h3
  have h := of_finset_sup (k.local_existence_main ht) (fun i => P.val (s i / P.frame_K_of_other_place ^ low s P))
    (Finset.univ.filter fun j => P.val (s j / P.frame_K_of_other_place ^ low s P) ≠ 0) ⟨i, by simp [h3]⟩
    (fun j hj => (Finset.mem_filter.1 hj).2)
  refine (congrArg finite_dg_structure (funext fun b => ?_)).mpr h
  exact congrArg neg_log (sup_valuation_filter_eq b.1 (fun i => P.val (s i / P.frame_K_of_other_place ^ low s P)))

theorem nonneg_valuation_implication_chains_2 (k : main_prop_structure) (ht : transcendental_extension_setup L t) {s : ι → F} (hs : s ≠ 0) (P : valuation_subring_data_reduced_basis_valuation Ω F) :
    0 ≤ weighted_sum_sieve_parameters_and_approximation L s t P := by
  obtain ⟨i, hi, e⟩ := valuation_attains_minimum hs P
  obtain ⟨-, -, h3⟩ := normalized_element_properties k.def_X P hi
  rw [e] at h3
  have hm := k.local_existence_main ht
  have hp := hm.product _ h3
  have hle := hm.integral_axioms_2.mono hm.both (unnamed_valuation_implication_chains k ht hs P) hp.1 fun b => valuation_antitone_reduced_basis_valuation_2
    (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 h3))
    (Finset.le_sup (f := fun i => b.1 (P.val (s i / P.frame_K_of_other_place ^ low s P))) (Finset.mem_univ i))
  unfold weighted_sum_sieve_parameters_and_approximation
  linarith [hp.2]

theorem nonneg_valuation_implication_chains_3 (k : main_prop_structure) {s : ι → F} (hs : s ≠ 0) : 0 ≤ (neg_low_s Ω s).degree_2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h : 0 ≤ (property_closed_under_division Ω (s i) + neg_low_s Ω s).degree_2 := Finsupp.sum_nonneg fun P _ => by
    show 0 ≤ (property_closed_under_division Ω (s i) + neg_low_s Ω s) P
    rw [Finsupp.add_apply, reduced_basis_valuation.valuation_agrees_with k.def_X.valuation_finite_support_3 hi, eq_neg_low k.def_X hs]
    linarith [low_le P hi]
  rw [divisor_data.add_is_additive, k.def_X.valuation_sep Ω F (s i) hi] at h
  linarith

theorem mem_valuation_implication_chains (k : main_prop_structure) {s : ι → F} (hs : s ≠ 0) (l : ι → L) : linear_combination_valuation_implication_chains Ω s l ∈ bounded_element_submodule Ω (neg_low_s Ω s) := by
  rw [k.def_X.valuation_ring_membership Ω F (neg_low_s Ω s) (linear_combination_valuation_implication_chains Ω s l)]
  intro P
  rw [eq_neg_low k.def_X hs, neg_neg]
  unfold linear_combination_valuation_implication_chains
  refine P.valuation_sum_of_each_ge k.def_X.multiplicative_to_additive_valuation _ _ _ fun i _ => ?_
  by_cases hl : algebraMap L Ω (l i) = 0
  · exact Or.inl (by simp [card_le_pow_self, hl])
  · by_cases hi : s i = 0
    · exact Or.inl (by simp [hi])
    · refine Or.inr ?_
      rw [card_le_pow_self, P.valuation_algebra_map_smul k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio k.def_X.trivial_on_base hl (s i)]
      exact low_le P hi

theorem eq_valuation_implication_chains (k : main_prop_structure) (s : ι → F) {σ : F} (hσ : σ ≠ 0) : (valuation_sum_construction Ω s σ).degree_2 = (neg_low_s Ω s).degree_2 := by
  rw [valuation_sum_construction, divisor_data.add_is_additive, k.def_X.valuation_sep Ω F σ hσ, zero_add]

theorem mem_iff_nonneg (k : main_prop_structure) {s : ι → F} (hs : s ≠ 0) {σ : F} (hσ : σ ≠ 0) :
    σ ∈ bounded_element_submodule Ω (neg_low_s Ω s) ↔ 0 ≤ valuation_sum_construction Ω s σ := by
  rw [k.def_X.valuation_ring_membership Ω F (neg_low_s Ω s) σ, Finsupp.le_def]
  refine forall_congr' fun P => ?_
  rw [P.iff_le_valuation hσ]
  simp only [valuation_sum_construction, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply,
    reduced_basis_valuation.valuation_agrees_with k.def_X.valuation_finite_support_3 hσ, eq_neg_low k.def_X hs]
  constructor <;> intro h <;> linarith

section Range

variable {s : ι → F} {s' : κ → F}

theorem range_eq_exists_preimage (h : Set.range s' = Set.range s) (i : κ) : ∃ j, s j = s' i := by
  have : s' i ∈ Set.range s := by rw [← h]; exact Set.mem_range_self i
  exact this

theorem range_eq_exists_preimage_rev (h : Set.range s' = Set.range s) (i : ι) : ∃ j, s' j = s i := by
  have : s i ∈ Set.range s' := by rw [h]; exact Set.mem_range_self i
  exact this

theorem low_eq_of_range_eq (h : Set.range s' = Set.range s) (P : valuation_subring_data_reduced_basis_valuation Ω F) : low s' P = low s P := by
  unfold low
  congr 1
  ext n
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := range_eq_exists_preimage h i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := range_eq_exists_preimage_rev h i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]⟩

theorem finset_sup_eq_of_range_eq {M : Type} [SemilatticeSup M] [OrderBot M] (h : Set.range s' = Set.range s) (f : F → M) :
    (Finset.univ.sup fun i => f (s' i)) = Finset.univ.sup fun i => f (s i) := by
  have e : Finset.univ.image s' = Finset.univ.image s := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.1 h a
  calc (Finset.univ.sup fun i => f (s' i)) = (Finset.univ.image s').sup f := (Finset.sup_image _ _ _).symm
    _ = (Finset.univ.image s).sup f := by rw [e]
    _ = _ := Finset.sup_image _ _ _

theorem neg_low_s_invariant_under_range_equality (h : Set.range s' = Set.range s) : neg_low_s Ω s' = neg_low_s Ω s := by
  simp only [neg_low_s, low_eq_of_range_eq h]

theorem valuation_eq_of_range_eq (h : Set.range s' = Set.range s) (P : valuation_subring_data_reduced_basis_valuation Ω F) (b : Valuation Ω ℝ≥0) :
    center_subring s' P b = center_subring s P b := by
  unfold center_subring
  rw [low_eq_of_range_eq h P]
  exact finset_sup_eq_of_range_eq h fun a => b (P.val (a / P.frame_K_of_other_place ^ low s P))

theorem eq_of_range_eq_x (h : Set.range s' = Set.range s) (n : ℕ) (b : Valuation Ω ℝ≥0) (φ : F) :
    inf_coefficient_bound s' n b φ = inf_coefficient_bound s n b φ := by
  unfold inf_coefficient_bound
  have key : ∀ (V : ValuationSubring F) (c : Ω),
      (∃ i, ∃ a ∈ V, φ = c • (a * s' i ^ n)) ↔ ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n) := by
    intro V c
    constructor
    · rintro ⟨i, a, ha, e⟩
      obtain ⟨j, hj⟩ := range_eq_exists_preimage h i
      exact ⟨j, a, ha, by rw [hj]; exact e⟩
    · rintro ⟨i, a, ha, e⟩
      obtain ⟨j, hj⟩ := range_eq_exists_preimage_rev h i
      exact ⟨j, a, ha, by rw [hj]; exact e⟩
  simp only [key]

theorem preserved_under_range_eq_valuation_implication_chains_2 (h : Set.range s' = Set.range s) {Φ : Finset F} (hc : ratio_set_condition Φ s) : ratio_set_condition Φ s' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc.1
  obtain ⟨j, hj⟩ := range_eq_exists_preimage_rev h i
  refine ⟨Function.ne_iff.2 ⟨j, by rw [hj]; exact hi⟩, fun a c => ?_⟩
  obtain ⟨a', ha⟩ := range_eq_exists_preimage h a
  obtain ⟨c', hc'⟩ := range_eq_exists_preimage h c
  rw [← ha, ← hc']
  exact hc.2 a' c'

theorem preserved_under_range_eq_valuation_implication_chains_3 (h : Set.range s' = Set.range s) {Φ : Finset F} {σ : F} (hg : good_function_structure_probabilistic_independence_bounds L t Φ s σ) :
    good_function_structure_probabilistic_independence_bounds L t Φ s' σ := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨h1, by rw [neg_low_s_invariant_under_range_equality h]; exact h2, fun b => ?_⟩
  obtain ⟨S, M, r, hM, hF, frame_derivative_formula⟩ := h3 b
  refine ⟨S, M, r, hM, hF, fun i => ?_⟩
  rw [frame_derivative_formula i]
  congr 1
  exact (finset_sup_eq_of_range_eq h fun a => M.v i a).symm

end Range

end h_section_7

theorem inter_implication_a_holds : inter_implication_extended_scheme_good_family := by
  intro k L Ω F _ _ _ _ _ _ t ht ι _ s hs
  refine ⟨fun P => ⟨eq_neg_low k.def_X hs P, low_s_P s P, valuation_attains_minimum hs P,
    fun b => never_zero k.def_X hs P b.1, unnamed_valuation_implication_chains k ht hs P, nonneg_valuation_implication_chains_2 k ht hs P⟩,
    nonneg_valuation_implication_chains_3 k hs, mem_valuation_implication_chains k hs, fun σ hσ => ⟨eq_valuation_implication_chains k s hσ, mem_iff_nonneg k hs hσ⟩,
    fun κ _ s' h => ⟨neg_low_s_invariant_under_range_equality h, funext fun P => by simp only [weighted_sum_sieve_parameters_and_approximation, valuation_eq_of_range_eq h],
      fun n b => funext (eq_of_range_eq_x h n b), fun Φ => ⟨preserved_under_range_eq_valuation_implication_chains_2 h, fun σ hσ => preserved_under_range_eq_valuation_implication_chains_3 h hσ⟩⟩⟩

end bounded_height_framework.scheme_height_bounds.Inter
