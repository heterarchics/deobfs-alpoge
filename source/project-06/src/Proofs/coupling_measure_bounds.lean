module

public import Proofs.lattice_val_measure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
variable {L : Type*} [valued_complete_lattice L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι] [Nonempty ι]
  [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem measure_of_union_of_monotone_sequences (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hs)
  exact tendsto_nhds_unique (lim.congr h) (valued_complete_lattice.val_monotone_tendsto_iSup hu)

theorem measure_of_intersection_of_antitone_sequences (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) := by
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) hs ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)
  exact tendsto_nhds_unique (lim.congr h) (valued_complete_lattice.val_antitone_tendsto_iInf hu)
end Limits

def product_upper_set (x y : step_function_structure_entropy_decomposition_determinant L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : step_function_structure_entropy_decomposition_determinant L)

theorem coupling_step_inf_antitone : Antitone (product_upper_set x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem eval_on_basic_set (p : ℝ × ℝ) : (joint_step_measure x y).real (Ici p) = val (product_upper_set x y p) := by
  rw [product_upper_set, ← pair_measure_quadrant_formula, Ici_prod_Ici]

theorem coupling_step_inf_sup_distributes {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    product_upper_set x y p ⊓ s.sup (fun i => product_upper_set x y (f i)) = s.sup fun i => product_upper_set x y (p ⊔ f i) := by
  classical
  have h := antitone_sup_inf_product_identity x.anti y.anti {p} (s.image f)
  rw [Finset.sup_singleton, Finset.sup_image, Finset.singleton_product, Finset.sup_map, Finset.sup_image] at h
  exact h

theorem coupling_measure_finite_union_Ici {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (joint_step_measure x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => product_upper_set x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [valued_complete_lattice.val_bot]
  | insert j s _ ih =>
    have lp_element_measurable := measureReal_union_add_inter (μ := joint_step_measure x y) (s := Ici (f j)) (t := ⋃ i ∈ s, Ici (f i))
      (s.measurableSet_biUnion fun i _ => measurableSet_Ici) (measure_ne_top _ _) (measure_ne_top _ _)
    have val_add_lattice := valued_lattice.val_add_lattice (product_upper_set x y (f j)) (s.sup fun i => product_upper_set x y (f i))
    simp only [inter_iUnion, Ici_inter_Ici] at lp_element_measurable
    rw [coupling_step_inf_sup_distributes] at val_add_lattice
    rw [ih, ih, eval_on_basic_set] at lp_element_measurable
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem coupling_measure_countable_union_Ici {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (joint_step_measure x y).real (⋃ i, Ici (f i)) = val (⨆ i, product_upper_set x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  refine measure_of_union_of_monotone_sequences (fun s t h => biUnion_subset_biUnion_left h) (fun s t h => biSup_mono h) fun s => ?_
  rw [coupling_measure_finite_union_Ici, Finset.sup_eq_iSup]

theorem coupling_measure_intersection_countable_unions {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ) (g : κ → ℝ × ℝ) :
    (joint_step_measure x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) = val ((⨆ i, product_upper_set x y (f i)) ⊓ ⨆ k, product_upper_set x y (g k)) := by
  have lp_element_measurable := measureReal_union_add_inter (μ := joint_step_measure x y) (s := ⋃ i, Ici (f i)) (t := ⋃ k, Ici (g k))
    (.iUnion fun _ => measurableSet_Ici)
  have val_add_lattice := valued_lattice.val_add_lattice (⨆ i, product_upper_set x y (f i)) (⨆ k, product_upper_set x y (g k))
  have both := coupling_measure_countable_union_Ici x y (Sum.elim f g)
  rw [iUnion_sum, iSup_sum] at both
  simp only [Sum.elim_inl, Sum.elim_inr] at both
  rw [both, coupling_measure_countable_union_Ici, coupling_measure_countable_union_Ici] at lp_element_measurable
  linarith

theorem coupling_step_inf_limit_first_coord (a : ℝ) : ⨆ n : ℕ, product_upper_set x y (a, -n) = x.step a := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  have top : ⨆ n : ℕ, y.step (-n) = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun b => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    exact le_iSup_of_le n (y.anti (by linarith))
  simp only [product_upper_set]
  rw [← valued_complete_lattice.inf_iSup_distrib mono.directed_le, top, inf_top_eq]

theorem union_Ici_vertical_stripes_is_halfplane (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-p.2)
  exact ⟨n, h, by linarith⟩

def weighted_homogeneous_support_condition (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (weighted_homogeneous_support_condition c) := Subtype.countable

def weighted_homogeneous_support_condition.scaled_y0 {c : ℝ} (q : weighted_homogeneous_support_condition c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem rational_pair_above_threshold_dense {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : weighted_homogeneous_support_condition c, q.scaled_y0 ≤ p := by
  obtain ⟨q₁, l₁, r₁⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 h)
  obtain ⟨q₂, l₂, r₂⟩ := exists_rat_btwn (show c - q₁ < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by linarith⟩, r₁.le, r₂.le⟩

theorem union_icIci_eq_open_halfplane (c : ℝ) : ⋃ q : weighted_homogeneous_support_condition c, Ici q.scaled_y0 = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, h⟩ => q.2.trans_le (add_le_add h.1 h.2), rational_pair_above_threshold_dense⟩

def sup_icIci_family (c : ℝ) : L := ⨆ q : weighted_homogeneous_support_condition c, product_upper_set x y q.scaled_y0

theorem icIci_family_le_sup {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : product_upper_set x y p ≤ sup_icIci_family x y c :=
  (rational_pair_above_threshold_dense h).elim fun q hq => le_iSup_of_le q (coupling_step_inf_antitone x y hq)

theorem sup_icIci_antitone : Antitone (sup_icIci_family x y) := fun _ _ h => iSup_le fun q => icIci_family_le_sup x y (h.trans_lt q.2)

theorem real_of_intersection_step_sup (a c : ℝ) :
    (joint_step_measure x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ sup_icIci_family x y c) := by
  rw [← union_Ici_vertical_stripes_is_halfplane, ← union_icIci_eq_open_halfplane, coupling_measure_intersection_countable_unions, coupling_step_inf_limit_first_coord, sup_icIci_family]

theorem step_eq_iInf_sup (c : ℝ) : (eval_finset_sum_valuation_height_bounds_5 x y).step c = ⨅ c' : Iio c, sup_icIci_family x y c' := by
  rw [sum_decomposition_fintype, iInf_subtype']
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun c' => iInf_le_of_le c' (iSup_le fun q => ?_))
  · obtain ⟨d, l, r⟩ := exists_between (mem_Iio.1 c'.2)
    exact iInf_le_of_le ⟨d, r⟩ (iSup_le fun a => icIci_family_le_sup x y (p := (a, d - a)) (by simpa using l))
  · exact le_iSup_of_le q.scaled_y0.1 (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 q.2.le)))

theorem map_sum_coordinates : joint_step_measure x (eval_finset_sum_valuation_height_bounds_5 x y) = (joint_step_measure x y).map fun p => (p.1, p.1 + p.2) :=
  pair_measure_unique _ _ fun a c => by
    have : Nonempty (Iio c) := nonempty_Iio.to_subtype
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), step_eq_iInf_sup, inf_iInf,
      ← measure_of_intersection_of_antitone_sequences (s := fun c' : Iio c => {p : ℝ × ℝ | a ≤ p.1} ∩ {p : ℝ × ℝ | c' < p.1 + p.2})
        (fun _ => by measurability)
        (fun c₁ c₂ l => inter_subset_inter_right _ fun p hp => (Subtype.coe_le_coe.2 l).trans_lt hp)
        (fun c₁ c₂ l => inf_le_inf_left _ (sup_icIci_antitone x y (Subtype.coe_le_coe.2 l))) fun c' => real_of_intersection_step_sup x y a c',
      ← inter_iInter]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, mem_inter_iff, mem_ofPred_eq, mem_iInter, Subtype.forall, mem_Iio]
    exact and_congr_right fun _ => ⟨fun h b hb => hb.trans_le h, le_of_forall_lt⟩

theorem eq_map_sum : (eval_finset_sum_valuation_height_bounds_5 x y).C_measure_equals = (joint_step_measure x y).map fun p => p.1 + p.2 := by
  rw [← coupling_snd_map_eq x (eval_finset_sum_valuation_height_bounds_5 x y), map_sum_coordinates, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
