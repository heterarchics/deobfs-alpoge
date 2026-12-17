module

public import Proofs.lattice_valuation_measure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
variable {L : Type*} [valued_complete_lattice L]

section Limits
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SemilatticeSup ι]
  [Nonempty ι] [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set Ω} {u : ι → L}

theorem measure_of_monotone_union (hs : Monotone s) (hu : Monotone u) (h : ∀ i, μ.real (s i) = val (u i)) :
    μ.real (⋃ i, s i) = val (⨆ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop hs)).congr h) (valued_complete_lattice.monotone_val_tendsto_iSup hu)

theorem measure_of_antitone_intersection (hm : ∀ i, MeasurableSet (s i)) (hs : Antitone s) (hu : Antitone u)
    (h : ∀ i, μ.real (s i) = val (u i)) : μ.real (⋂ i, s i) = val (⨅ i, u i) :=
  tendsto_nhds_unique (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun i => (hm i).nullMeasurableSet) hs
      ⟨Classical.arbitrary ι, measure_ne_top _ _⟩)).congr h) (valued_complete_lattice.antitone_val_tendsto_iInf hu)
end Limits

def product_upper_set (x y : step_function_structure_entropy_decomposition_determinant L) (p : ℝ × ℝ) : L := x.step p.1 ⊓ y.step p.2

variable (x y : step_function_structure_entropy_decomposition_determinant L)

theorem coupling_step_inf_antitone : Antitone (product_upper_set x y) := fun _ _ h => inf_le_inf (x.anti h.1) (y.anti h.2)

theorem real_part_eq_val (p : ℝ × ℝ) : (joint_step_measure x y).real (Ici p) = val (product_upper_set x y p) :=
  Ici_prod_eq p ▸ joint_cdf_quadrant_formula x y p.1 p.2

theorem val_inf_sup_distributes {ι : Type*} (p : ℝ × ℝ) (s : Finset ι) (f : ι → ℝ × ℝ) :
    product_upper_set x y p ⊓ s.sup (fun i => product_upper_set x y (f i)) = s.sup fun i => product_upper_set x y (p ⊔ f i) := by
  classical
  simpa [product_upper_set, Finset.sup_image, Function.comp_def] using modular_lattice_sup_inf_identity x.anti y.anti {p} (s.image f)

theorem measure_of_finite_union_of_Ici {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ) :
    (joint_step_measure x y).real (⋃ i ∈ s, Ici (f i)) = val (s.sup fun i => product_upper_set x y (f i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [valued_complete_lattice.val_bot]
  | insert j s hj ih =>
    have e1 := measureReal_union_add_inter (μ := joint_step_measure x y) (s := Ici (f j))
      (Finset.measurableSet_biUnion s fun i _ => measurableSet_Ici (a := f i))
      (measure_ne_top _ _) (measure_ne_top _ _)
    have e2 := valued_lattice.val_add_modular (product_upper_set x y (f j)) (s.sup fun i => product_upper_set x y (f i))
    simp only [inter_iUnion₂, Ici_inter_Ici, ih, real_part_eq_val] at e1
    rw [val_inf_sup_distributes] at e2
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    linarith

theorem measure_of_countable_union_of_Ici {ι : Type*} [Countable ι] (f : ι → ℝ × ℝ) :
    (joint_step_measure x y).real (⋃ i, Ici (f i)) = val (⨆ i, product_upper_set x y (f i)) := by
  classical
  rw [iUnion_eq_iUnion_finset, iSup_eq_iSup_finset]
  exact measure_of_monotone_union
    (fun _ _ h => iUnion₂_mono' fun i hi => ⟨i, Finset.mem_of_subset h hi, le_rfl⟩)
    (fun _ _ h => biSup_mono fun _ => Finset.mem_of_subset h)
    fun t => by rw [measure_of_finite_union_of_Ici, Finset.sup_eq_iSup]

theorem measure_of_intersection_countable_quadrant_unions {ι κ : Type*} [Countable ι] [Countable κ] (f : ι → ℝ × ℝ)
    (g : κ → ℝ × ℝ) :
    (joint_step_measure x y).real ((⋃ i, Ici (f i)) ∩ ⋃ k, Ici (g k)) =
      val ((⨆ i, product_upper_set x y (f i)) ⊓ ⨆ k, product_upper_set x y (g k)) := by
  have e1 := measureReal_union_add_inter (μ := joint_step_measure x y) (s := ⋃ i, Ici (f i))
    (MeasurableSet.iUnion fun k => measurableSet_Ici (a := g k))
  have eval_rename_sum_inr_eq_aeval_map := measure_of_countable_union_of_Ici x y (Sum.elim f g)
  simp only [iUnion_sum, iSup_sum, Sum.elim_inl, Sum.elim_inr] at eval_rename_sum_inr_eq_aeval_map
  rw [measure_of_countable_union_of_Ici x y f, measure_of_countable_union_of_Ici x y g] at e1
  linarith [valued_lattice.val_add_modular (⨆ i, product_upper_set x y (f i)) (⨆ k, product_upper_set x y (g k))]

theorem sup_val_at_negative_naturals (a : ℝ) : ⨆ n : ℕ, product_upper_set x y (a, -n) = x.step a := by
  have hm : Monotone fun n : ℕ => y.step (-n) := fun _ _ h => y.anti (by simpa)
  have htop : ⨆ n : ℕ, y.step (-n) = ⊤ := top_unique <| y.top ▸ iSup_le fun b =>
    (exists_nat_ge (-b)).elim fun n hn =>
      (y.anti (neg_le.1 hn)).trans (le_iSup (fun n : ℕ => y.step (-n)) n)
  exact (valued_complete_lattice.inf_distrib_iSup_directed hm.directed_le (x.step a)).symm.trans (by rw [htop, inf_top_eq])

theorem union_Ici_negative_naturals (a : ℝ) : ⋃ n : ℕ, Ici (a, (-n : ℝ)) = {p : ℝ × ℝ | a ≤ p.1} := by
  ext p
  simp only [mem_iUnion, mem_Ici, Prod.le_def, mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => (exists_nat_ge (-p.2)).imp fun n hn => ⟨h, neg_le.1 hn⟩⟩

def rational_pair_above_threshold (c : ℝ) : Type := {q : ℚ × ℚ // c < q.1 + q.2}

instance (c : ℝ) : Countable (rational_pair_above_threshold c) := inferInstanceAs (Countable {q : ℚ × ℚ // c < q.1 + q.2})

def rational_pair_above_threshold.def_height_bounds_and_constructions_3 {c : ℝ} (q : rational_pair_above_threshold c) : ℝ × ℝ := (q.1.1, q.1.2)

theorem exists_rational_point_below {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : ∃ q : rational_pair_above_threshold c, q.def_height_bounds_and_constructions_3 ≤ p := by
  obtain ⟨q₁, h₁, h₁'⟩ := exists_rat_btwn (show p.1 - (p.1 + p.2 - c) / 2 < p.1 by linarith)
  obtain ⟨q₂, h₂, h₂'⟩ := exists_rat_btwn (show p.2 - (p.1 + p.2 - c) / 2 < p.2 by linarith)
  exact ⟨⟨(q₁, q₂), by push_cast; linarith⟩, h₁'.le, h₂'.le⟩

theorem union_icieq_open_halfplane (c : ℝ) : ⋃ q : rational_pair_above_threshold c, Ici q.def_height_bounds_and_constructions_3 = {p : ℝ × ℝ | c < p.1 + p.2} := by
  ext p
  simp only [mem_iUnion, mem_Ici, mem_ofPred_eq]
  exact ⟨fun ⟨q, hq⟩ => (show c < q.def_height_bounds_and_constructions_3.1 + q.def_height_bounds_and_constructions_3.2 from q.2).trans_le (add_le_add hq.1 hq.2),
    exists_rational_point_below⟩

def sup_icIci_family (c : ℝ) : L := ⨆ q : rational_pair_above_threshold c, product_upper_set x y q.def_height_bounds_and_constructions_3

theorem bound_monotone_in_c {c : ℝ} {p : ℝ × ℝ} (h : c < p.1 + p.2) : product_upper_set x y p ≤ sup_icIci_family x y c := by
  obtain ⟨q, hq⟩ := exists_rational_point_below h
  exact (coupling_step_inf_antitone x y hq).trans (le_iSup (fun q : rational_pair_above_threshold c => product_upper_set x y q.def_height_bounds_and_constructions_3) q)

theorem bound_antitone : Antitone (sup_icIci_family x y) := fun _ _ h =>
  iSup_le fun q => bound_monotone_in_c x y (h.trans_lt (show _ < q.def_height_bounds_and_constructions_3.1 + q.def_height_bounds_and_constructions_3.2 from q.2))

theorem measure_intersection_formula (a c : ℝ) :
    (joint_step_measure x y).real ({p | a ≤ p.1} ∩ {p | c < p.1 + p.2}) = val (x.step a ⊓ sup_icIci_family x y c) := by
  simpa only [union_Ici_negative_naturals, union_icieq_open_halfplane, sup_val_at_negative_naturals, sup_icIci_family] using
    measure_of_intersection_countable_quadrant_unions x y (fun n : ℕ => (a, (-n : ℝ))) (fun q : rational_pair_above_threshold c => q.def_height_bounds_and_constructions_3)

theorem step_as_infimum (c : ℝ) : (marginalize x y).step c = ⨅ c' : Iio c, sup_icIci_family x y c' := by
  rw [sum_decomposition_sum_elim]
  apply le_antisymm
  · refine le_iInf fun c' => ?_
    obtain ⟨m, h1, h2⟩ := exists_between c'.2
    exact (iInf₂_le m h2).trans (iSup_le fun a => bound_monotone_in_c x y (p := (a, m - a)) (by simpa))
  · refine le_iInf₂ fun c' hc' => (iInf_le _ ⟨c', hc'⟩).trans (iSup_le fun q => ?_)
    have hle : ((q.def_height_bounds_and_constructions_3.1, c' - q.def_height_bounds_and_constructions_3.1) : ℝ × ℝ) ≤ q.def_height_bounds_and_constructions_3 :=
      ⟨le_rfl, sub_le_iff_le_add'.2 (show c' < q.def_height_bounds_and_constructions_3.1 + q.def_height_bounds_and_constructions_3.2 from q.2).le⟩
    exact (coupling_step_inf_antitone x y hle).trans (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) q.def_height_bounds_and_constructions_3.1)

theorem measure_map_sum_coordinates : joint_step_measure x (marginalize x y) = (joint_step_measure x y).map fun p => (p.1, p.1 + p.2) := by
  refine joint_measure_uniqueness x (marginalize x y) fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  obtain ⟨d, hd, hdb, hdt⟩ := exists_seq_strictMono_tendsto b
  have hpre : (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) ⁻¹' (Ici a ×ˢ Ici b) =
      ⋂ n, ({p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2}) :=
    ext fun p => ⟨fun h => mem_iInter.2 fun n => ⟨h.1, (hdb n).trans_le h.2⟩,
      fun h => ⟨(mem_iInter.1 h 0).1, le_of_tendsto' hdt fun n => (mem_iInter.1 h n).2.le⟩⟩
  rw [hpre, measure_of_antitone_intersection (s := fun n => {p : ℝ × ℝ | a ≤ p.1} ∩ {p | d n < p.1 + p.2})
    (u := fun n => x.step a ⊓ sup_icIci_family x y (d n)) (fun _ => by measurability)
    (fun _ _ h => inter_subset_inter_right _ fun _ hp => (hd.monotone h).trans_lt hp)
    (fun _ _ h => inf_le_inf_left _ (bound_antitone x y (hd.monotone h)))
    (fun n => measure_intersection_formula x y a (d n)), ← inf_iInf, step_as_infimum]
  congr 2
  refine le_antisymm (le_iInf fun c' => ?_) (le_iInf fun n => iInf_le_of_le ⟨d n, hdb n⟩ le_rfl)
  obtain ⟨n, hn⟩ := (hdt.eventually (lt_mem_nhds c'.2)).exists
  exact iInf_le_of_le n (bound_antitone x y hn.le)

theorem eq_map_sum : (marginalize x y).pushforward_measure = (joint_step_measure x y).map fun p => p.1 + p.2 := by
  rw [← product_measure_snd_eq_second x (marginalize x y), measure_map_sum_coordinates, Measure.map_map measurable_snd (by fun_prop)]
  rfl

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
