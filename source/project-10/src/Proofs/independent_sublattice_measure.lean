module

public import Proofs.step_function_properties
public import Proofs.step_function_infimum

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice step_function_structure_entropy_decomposition_determinant

theorem measure_intersection_bound {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (lp_element_measurable : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (lp_element_measurable n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)) h

theorem countable_union_measure_bound {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  have mono : Monotone fun s : Finset J => ⋃ j ∈ s, A j := fun s t hst => biUnion_subset_biUnion_left hst
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop mono)) h

theorem measure_equality_from_marginals_and_quadrant_bounds_entropy_decomposition_determinant_2 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  refine measure_eq_of_quadrant_eq fun c c' => ?_
  let ε : ℕ → ℝ := fun n => 1 / (n + 1)
  have pos : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have anti : ∀ a, Antitone fun n => Ici (a - ε n) := fun a m n hmn =>
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have sub : ∀ a n, Ici a ⊆ Ioi (a - ε n) := fun a n => Ici_subset_Ioi.2 (sub_lt_self a (pos n))
  have small : ∀ {a a' b b' : ℝ}, b < a → b' < a' → ∃ n, b < a - ε n ∧ b' < a' - ε n := fun h h' => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h) (sub_pos.2 h'))
    exact ⟨n, lt_sub_comm.1 (hn.trans_le (min_le_left _ _)), lt_sub_comm.1 (hn.trans_le (min_le_right _ _))⟩
  have lim : ∀ {a b : ℝ}, (∀ n, a - ε n ≤ b) → a ≤ b := fun h => not_lt.1 fun l =>
    (small l l).elim fun n hn => hn.1.not_ge (h n)
  have inter : ν.real (Ici c ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ Ici c') :=
    (measure_intersection_bound (C := fun n => Ici (c - ε n) ×ˢ Ici (c' - ε n))
      (fun m n hmn => prod_mono (anti c hmn) (anti c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (sub c n) (sub c' n))).trans (hi _ _)).trans
    (measureReal_mono fun p hp => ⟨lim fun n => (mem_iInter.1 hp n).1, lim fun n => (mem_iInter.1 hp n).2⟩)
  have union : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
    refine (measure_intersection_bound (C := fun n => Ici (c - ε n) ×ˢ univ ∪ univ ×ˢ Ici (c' - ε n))
      (fun m n hmn => union_subset_union (prod_mono (anti c hmn) le_rfl) (prod_mono le_rfl (anti c' hmn)))
      (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
      fun n => (measureReal_mono (union_subset_union (prod_mono (sub c n) le_rfl)
        (prod_mono le_rfl (sub c' n)))).trans (hs _ _)).trans (measureReal_mono fun p hp => ?_)
    by_contra hn
    simp only [mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, not_or, not_le, mem_iInter] at hn hp
    obtain ⟨n, h₁, h₂⟩ := small hn.1 hn.2
    exact (hp n).elim h₁.not_ge h₂.not_ge
  have val_add_lattice : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
      ρ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') + ρ.real (Ici c ×ˢ Ici c') =
        (ρ.map Prod.fst).real (Ici c) + (ρ.map Prod.snd).real (Ici c') := fun ρ _ => by
    rw [map_measureReal_apply measurable_fst measurableSet_Ici, map_measureReal_apply measurable_snd measurableSet_Ici,
      ← prod_univ, ← univ_prod, ← measureReal_union_add_inter (MeasurableSet.univ.prod measurableSet_Ici),
      prod_inter_prod, inter_univ, univ_inter]
  have h₁ := val_add_lattice μ
  have h₂ := val_add_lattice ν
  rw [fst, snd] at h₁
  linarith

structure independent_sublattice_pair {L : Type*} [valued_complete_lattice L] (𝒜 ℬ : Sublattice L) : Prop where
  bot : ⊥ ∈ 𝒜
  top : ⊤ ∈ 𝒜
  bot' : ⊥ ∈ ℬ
  top' : ⊤ ∈ ℬ
  mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V

namespace independent_sublattice_pair
variable {L : Type*} [valued_complete_lattice L] {𝒜 ℬ : Sublattice L} (h : independent_sublattice_pair 𝒜 ℬ)
include h

theorem meet_distributes_over_join_inequality {U U' V : L} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜) (hV : V ∈ ℬ) : (U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (val_antisymm (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).ge
  have h₁ := val_add_lattice (U ⊓ V) (U' ⊓ V)
  rw [← inf_inf_distrib_right, h.mul _ hU _ hV, h.mul _ hU' _ hV, h.mul _ (𝒜.inf_mem hU hU') _ hV] at h₁
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (val_add_lattice U U')]
  exact le_of_eq (by ring)

variable {y y' z z' : step_function_structure_entropy_decomposition_determinant L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem product_measure_of_product_measure : joint_step_measure y z = y.C_measure_equals.prod z.C_measure_equals :=
  pair_measure_unique y z fun a b => by rw [measureReal_prod_prod, real_icI_eq_val_step, real_icI_eq_val_step, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem finite_union_measure_bound_independent {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, tree_structure_parametric_polynomial_construction_2 y y' (U j) (A j))
    (hV : ∀ j, tree_structure_parametric_polynomial_construction_2 z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ kernel_vector_condition adjoin_element_lifting : L}
    {A₀ positive_dot_set homogeneous_approximation : Set (ℝ × ℝ)} (h₀ : tree_structure_parametric_polynomial_construction_2 y y' U₀ A₀) (hp : tree_structure_parametric_polynomial_construction_2 z z' kernel_vector_condition positive_dot_set) (hm : tree_structure_parametric_polynomial_construction_2 z z' adjoin_element_lifting homogeneous_approximation)
    (h_min_model : U₀ ⊓ kernel_vector_condition ≤ W) :
    ((joint_step_measure y y').prod (joint_step_measure z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (positive_dot_set \ homogeneous_approximation)) ≤
      rel (W ⊓ kernel_vector_condition) adjoin_element_lifting := by
  classical
  have intermediate_field_element_is_algebraic : ∀ {U A}, tree_structure_parametric_polynomial_construction_2 y y' U A → U ∈ 𝒜 := fun k => k.mem_2 h.bot h.top hy hy'
  have h_teichmuller_lift : ∀ {V B}, tree_structure_parametric_polynomial_construction_2 z z' V B → V ∈ ℬ := fun k => k.mem_2 h.bot' h.top' hz hz'
  induction s using Finset.induction_on generalizing U₀ kernel_vector_condition adjoin_element_lifting A₀ positive_dot_set homogeneous_approximation with
  | empty =>
    refine le_trans (le_of_eq ?_) (rel_mono_left_modular_lattice_metric_2 (le_inf h_min_model inf_le_right) adjoin_element_lifting)
    have split := measureReal_inter_add_sdiff (μ := joint_step_measure z z') (s := positive_dot_set) hm.basic_pair_measurable (measure_ne_top _ _)
    rw [rel, inf_assoc, h.mul _ (intermediate_field_element_is_algebraic h₀) _ (h_teichmuller_lift hp), h.mul _ (intermediate_field_element_is_algebraic h₀) _ (h_teichmuller_lift (hp.combine_x hm)), h₀.maps_to_val_eq,
      hp.maps_to_val_eq, (hp.combine_x hm).maps_to_val_eq, ← split]
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod]
    ring
  | insert j s _ ih =>
    have hW' : ∀ i ∈ s, U i ⊓ V i ≤ W := fun i hi => hW i (Finset.mem_insert_of_mem hi)
    have inside := ih hW' (h₀.sup_2 (hU j)) (hp.combine_x (hV j)) hm
      ((h.meet_distributes_over_join_inequality (intermediate_field_element_is_algebraic h₀) (intermediate_field_element_is_algebraic (hU j)) (h_teichmuller_lift (hp.combine_x (hV j)))).trans (sup_le
        ((inf_le_inf_left _ inf_le_left).trans h_min_model)
        ((inf_le_inf_left _ inf_le_right).trans (hW j (Finset.mem_insert_self j s)))))
    have outward_set := ih hW' h₀ hp (hm.sup_2 (hV j)) h_min_model
    have classified_sets_in := val_meet_sum_ineq (W ⊓ kernel_vector_condition) adjoin_element_lifting (V j)
    refine le_trans (le_trans (measureReal_mono ?_) (measureReal_union_le _ _)) ((add_le_add inside outward_set).trans ?_)
    · rintro ⟨p, q⟩
      rw [Finset.set_biUnion_insert]
      simp only [mem_inter_iff, mem_union, mem_prod, mem_univ, Set.mem_sdiff, true_and, and_true]
      tauto
    · simp only [rel]
      rw [show W ⊓ (kernel_vector_condition ⊓ V j) ⊓ adjoin_element_lifting = W ⊓ kernel_vector_condition ⊓ (adjoin_element_lifting ⊓ V j) by ac_rfl, ← inf_assoc W kernel_vector_condition (V j)]
      linarith

theorem countable_union_bound_independent {J : Type*} [Countable J] (p q : J → pair_withbot) {W : L}
    (hW : ∀ j, corner_pair y y' (p j) ⊓ corner_pair z z' (q j) ≤ W) :
    ((joint_step_measure y y').prod (joint_step_measure z z')).real (⋃ j, product_upper_set (p j) ×ˢ product_upper_set (q j)) ≤ val W :=
  countable_union_measure_bound fun s => by
    have := h.finite_union_measure_bound_independent hy hz hy' hz' s (fun j => .basic_pair_single_basic (p j)) (fun j => .basic_pair_single_basic (q j)) (fun j _ => hW j)
      .app_bot .top .app_bot (inf_le_left.trans bot_le)
    simpa [rel, valued_complete_lattice.val_bot] using this

theorem sum_measure_bound_strict_quadrant (c c' : ℝ) :
    ((joint_step_measure y y').prod (joint_step_measure z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.countable_union_bound_independent hy hz hy' hz' (J := ℚ × ℚ)
    (fun a => (((a.1 : ℝ) : WithBot ℝ), ((a.2 : ℝ) : WithBot ℝ)))
    (fun a => (((c - a.1 : ℝ) : WithBot ℝ), ((c' - a.2 : ℝ) : WithBot ℝ))) fun a => ?_)
  · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
    refine mem_iUnion.2 ⟨(a, b), ?_⟩
    simp only [product_upper_set, upper_set_coe_eq_icI, mem_prod, mem_Ici]
    exact ⟨⟨ha'.le, hb'.le⟩, by linarith, by linarith⟩
  · simp only [corner_pair, step_at_coe_eq_step]
    rw [inf_inf_inf_comm]
    exact inf_le_inf (by simpa using step_infimum_bounded_by_sum_step y z a.1 (c - a.1))
      (by simpa using step_infimum_bounded_by_sum_step y' z' a.2 (c' - a.2))

theorem sum_measure_bound_union_quadrant (c c' : ℝ) :
    ((joint_step_measure y y').prod (joint_step_measure z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.countable_union_bound_independent hy hz hy' hz' (J := ℚ ⊕ ℚ)
    (Sum.elim (fun a => (((a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((a : ℝ) : WithBot ℝ)))
    (Sum.elim (fun a => (((c - a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((c' - a : ℝ) : WithBot ℝ))) ?_)
  · rcases hr with hr | hr
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
      refine mem_iUnion.2 ⟨.inl a, ?_⟩
      simp only [Sum.elim_inl, product_upper_set, upper_set_coe_eq_icI, upper_set_bot_eq_univ, mem_prod, mem_Ici, mem_univ, and_true]
      exact ⟨ha'.le, by linarith⟩
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
      refine mem_iUnion.2 ⟨.inr a, ?_⟩
      simp only [Sum.elim_inr, product_upper_set, upper_set_coe_eq_icI, upper_set_bot_eq_univ, mem_prod, mem_Ici, mem_univ, true_and]
      exact ⟨ha'.le, by linarith⟩
  · rintro (a | a)
    · exact le_sup_of_le_left (by simpa [corner_pair] using step_infimum_bounded_by_sum_step y z a (c - a))
    · exact le_sup_of_le_right (by simpa [corner_pair] using step_infimum_bounded_by_sum_step y' z' a (c' - a))

theorem indep_pairing_additive : joint_step_measure (y ⊞₂ z) (y' ⊞₂ z') = ((joint_step_measure y y').prod (joint_step_measure z z')).map fun r => r.1 + r.2 := by
  have add : Measurable fun r : (ℝ × ℝ) × ℝ × ℝ => r.1 + r.2 := measurable_add
  refine measure_equality_from_marginals_and_quadrant_bounds_entropy_decomposition_determinant_2 ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [coupling_fst_map_eq, sup_convolution_vdistribution_formula, h.product_measure_of_product_measure hy hz, ← coupling_fst_map_eq y y', ← coupling_fst_map_eq z z',
      Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map measurable_add (measurable_fst.prodMap measurable_fst), Measure.map_map measurable_fst add]
    rfl
  · rw [coupling_snd_map_eq, sup_convolution_vdistribution_formula, h.product_measure_of_product_measure hy' hz', ← coupling_snd_map_eq y y', ← coupling_snd_map_eq z z',
      Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map measurable_add (measurable_snd.prodMap measurable_snd), Measure.map_map measurable_snd add]
    rfl
  · rw [map_measureReal_apply add (measurableSet_Ioi.prod measurableSet_Ioi), pair_measure_quadrant_formula]
    exact h.sum_measure_bound_strict_quadrant hy hz hy' hz' c c'
  · have shape := ((tree_structure_parametric_polynomial_construction_2.basic_pair_single_basic (x := y ⊞₂ z) (y := y' ⊞₂ z') (c, ⊥)).sup_2 (.basic_pair_single_basic (⊥, c'))).maps_to_val_eq
    simp only [corner_pair, product_upper_set, step_at_coe_eq_step, step_at_bot_eq_top, inf_top_eq, top_inf_eq, upper_set_coe_eq_icI, upper_set_bot_eq_univ] at shape
    rw [map_measureReal_apply add ((measurableSet_Ioi.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ioi)),
      ← shape]
    exact h.sum_measure_bound_union_quadrant hy hz hy' hz' c c'

theorem indep_distance_pythagorean (hm : top_val L = 1) (h0 : y.step_mean = y'.step_mean) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have normalized_squared_norm : ∀ x x' : step_function_structure_entropy_decomposition_determinant L, IsProbabilityMeasure (joint_step_measure x x') := fun x x' =>
    isProbabilityMeasure_iff_real.2 (by rw [coupling_real_univ_eq_total, hm])
  have mem : ∀ x x' : step_function_structure_entropy_decomposition_determinant L, MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (joint_step_measure x x') := fun x x' =>
    (fst_memLp2_coupling x x').sub (snd_memLp2_coupling x x')
  have zero : ∫ p, (p.1 - p.2) ∂joint_step_measure y y' = 0 := by
    rw [integral_sub (pair_fst_integrable y y') (pair_snd_integrable y y'), ← x_mean_via_measure, ← y_mean_via_measure, h0, sub_self]
  have i₁ := (mem y y').integrable_sq.comp_fst (joint_step_measure z z')
  have i₂ := (mem z z').integrable_sq.comp_snd (joint_step_measure y y')
  have i₃ := (((mem y y').integrable one_le_two).mul_prod ((mem z z').integrable one_le_two)).const_mul 2
  rw [rep_distance_squared, rep_distance_squared, rep_distance_squared, h.indep_pairing_additive hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  calc _ = ∫ r, ((r.1.1 - r.1.2) ^ 2 + (r.2.1 - r.2.2) ^ 2 + 2 * ((r.1.1 - r.1.2) * (r.2.1 - r.2.2)))
        ∂(joint_step_measure y y').prod (joint_step_measure z z') :=
        integral_congr_ae (.of_forall fun r => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    _ = _ := by
      rw [integral_add (by exact i₁.add i₂) i₃, integral_add i₁ i₂, integral_const_mul,
        integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) fun p : ℝ × ℝ => p.1 - p.2, zero,
        integral_fun_fst fun p : ℝ × ℝ => (p.1 - p.2) ^ 2, integral_fun_snd fun p : ℝ × ℝ => (p.1 - p.2) ^ 2]
      simp
end independent_sublattice_pair

end entropy_decomposition_determinant
