module
public import Proofs.valuation_step_antitone
public import Proofs.step_function_convolution_3

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice step_function_structure_entropy_decomposition_determinant

private theorem le_all_inverse_succ_iff_nonpos {a : ℝ} : (∀ n : ℕ, a ≤ 1 / ((n : ℝ) + 1)) ↔ a ≤ 0 := by
  refine ⟨fun h => le_of_not_gt fun ha => ?_, fun h n => h.trans Nat.one_div_pos_of_nat.le⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ha
  linarith [h N]

private theorem exists_rational_approximation_of_sum {u v c : ℝ} (h : c < u + v) :
    ∃ a b : ℚ, (a : ℝ) ≤ u ∧ (b : ℝ) ≤ v ∧ c < a + b := by
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show u - (u + v - c) / 2 < u by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show v - (u + v - c) / 2 < v by linarith)
  exact ⟨a, b, ha'.le, hb'.le, by linarith⟩

private theorem step_sup_measure_identity {L : Type*} [valued_complete_lattice L] (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    (joint_step_measure x y).real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b) = val (x.step a ⊔ y.step b) := by
  have e := measureReal_union_add_inter (μ := joint_step_measure x y) (s := Ici a ×ˢ univ)
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, joint_cdf_quadrant_formula, joint_measure_marginal_fst, joint_measure_marginal_snd] at e
  linarith [valued_lattice.val_add_modular (x.step a) (y.step b)]

private theorem rel_decompose_sub {L : Type*} [valued_complete_lattice L] (a b c : L) : rel (a ⊓ b) c + rel a (c ⊔ b) ≤ rel a c := by
  have m := valued_lattice.val_add_modular (a ⊓ b) (a ⊓ c)
  have le : a ⊓ b ⊔ a ⊓ c ≤ a ⊓ (c ⊔ b) :=
    sup_le (inf_le_inf_left _ le_sup_right) (inf_le_inf_left _ le_sup_left)
  rw [← inf_inf_distrib_left] at m
  simp only [valued_lattice.rel, inf_assoc]
  linarith [valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 le]

theorem measure_le_of_antitone_sets {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (measurable_coe_x : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (measurable_coe_x n).nullMeasurableSet) anti
        ⟨0, measure_ne_top μ _⟩)) h

theorem measure_union_countable_bound {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop fun _ _ h => biUnion_subset_biUnion_left h)) h

theorem measure_equality_from_marginals_and_quadrant_bounds_entropy_decomposition_determinant_3 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  have m1 (a : ℝ) : μ.real (Ici a ×ˢ univ) = ν.real (Ici a ×ˢ univ) := by
    rw [prod_univ, ← map_measureReal_apply measurable_fst measurableSet_Ici, fst,
      map_measureReal_apply measurable_fst measurableSet_Ici]
  have double_poly_map (b : ℝ) : μ.real (univ ×ˢ Ici b) = ν.real (univ ×ˢ Ici b) := by
    rw [univ_prod, ← map_measureReal_apply measurable_snd measurableSet_Ici, snd,
      map_measureReal_apply measurable_snd measurableSet_Ici]
  have sh (a : ℝ) {m n : ℕ} (hmn : m ≤ n) : Ici (a - 1 / ((n : ℝ) + 1)) ⊆ Ici (a - 1 / ((m : ℝ) + 1)) :=
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have low (a : ℝ) (n : ℕ) : Ici a ⊆ Ioi (a - 1 / ((n : ℝ) + 1)) :=
    Ici_subset_Ioi.2 (sub_lt_self a Nat.one_div_pos_of_nat)
  refine step_function_structure_entropy_decomposition_determinant.Ici_determines_measure fun c c' => le_antisymm ?_ ?_
  · have U : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
      convert measure_le_of_antitone_sets (μ := μ)
        (C := fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ univ ∪ univ ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
        (fun m n hmn => union_subset_union (prod_mono (sh c hmn) subset_rfl) (prod_mono subset_rfl (sh c' hmn)))
        (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
        fun n => (measureReal_mono (union_subset_union (prod_mono (low c n) subset_rfl)
          (prod_mono subset_rfl (low c' n)))).trans (hs _ _) using 2
      ext p
      simp_rw [mem_iInter, mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, sub_le_iff_le_add,
        ← sub_le_iff_le_add', ← min_le_iff, le_all_inverse_succ_iff_nonpos, min_le_iff, sub_nonpos]
    have hB : MeasurableSet (univ ×ˢ Ici c' : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ici
    have h_mu_eq := measureReal_union_add_inter (μ := μ) (s := Ici c ×ˢ univ) hB
    have f_def := measureReal_union_add_inter (μ := ν) (s := Ici c ×ˢ univ) hB
    rw [prod_inter_prod, inter_univ, univ_inter] at h_mu_eq f_def
    linarith [m1 c, double_poly_map c']
  · convert measure_le_of_antitone_sets (μ := μ)
      (C := fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
      (fun m n hmn => prod_mono (sh c hmn) (sh c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (low c n) (low c' n))).trans (hi _ _) using 2
    ext p
    simp_rw [mem_iInter, mem_prod, mem_Ici, forall_and, sub_le_iff_le_add, ← sub_le_iff_le_add',
      le_all_inverse_succ_iff_nonpos, sub_nonpos]

structure independent_sublattice_pair {L : Type*} [valued_complete_lattice L] (𝒜 ℬ : Sublattice L) : Prop where
  bot : ⊥ ∈ 𝒜
  top : ⊤ ∈ 𝒜
  bot' : ⊥ ∈ ℬ
  top' : ⊤ ∈ ℬ
  mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V

namespace independent_sublattice_pair
variable {L : Type*} [valued_complete_lattice L] {𝒜 ℬ : Sublattice L} (h : independent_sublattice_pair 𝒜 ℬ)
include h

theorem distrib_lattice_ineq {U U' V : L} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜) (hV : V ∈ ℬ) : (U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (valued_lattice.antisymmetry_of_val (sup_le (inf_le_inf_right _ le_sup_left)
      (inf_le_inf_right _ le_sup_right)) ?_).ge
  have m1 := valued_lattice.val_add_modular (U ⊓ V) (U' ⊓ V)
  have double_poly_map := valued_lattice.val_add_modular U U'
  rw [← inf_inf_distrib_right, h.mul _ (𝒜.inf_mem hU hU') _ hV, h.mul _ hU _ hV, h.mul _ hU' _
      hV] at m1
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV]
  linear_combination val V * double_poly_map - m1

variable {y y' z z' : step_function_structure_entropy_decomposition_determinant L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem pair_measure_prod : joint_step_measure y z = y.measure_m_equals_opaque_constant.prod z.measure_m_equals_opaque_constant :=
  joint_measure_uniqueness y z (μ := y.measure_m_equals_opaque_constant.prod z.measure_m_equals_opaque_constant) fun a b => by
    rw [measureReal_prod_prod, real_icI_eq_val_step, real_icI_eq_val_step, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem product_measure_set_bound {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, CoefficientData y y' (U j) (A j))
    (hV : ∀ j, CoefficientData z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ kernel_vector_condition special_element_data : L}
    {A₀ positive_dot_set poly_bounded_at : Set (ℝ × ℝ)} (h₀ : CoefficientData y y' U₀ A₀) (hp : CoefficientData z z' kernel_vector_condition positive_dot_set) (hm : CoefficientData z z' special_element_data poly_bounded_at)
    (h_min_model : U₀ ⊓ kernel_vector_condition ≤ W) :
    ((joint_step_measure y y').prod (joint_step_measure z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (positive_dot_set \ poly_bounded_at)) ≤
      rel (W ⊓ kernel_vector_condition) special_element_data := by
  classical
  induction s using Finset.induction_on generalizing U₀ kernel_vector_condition special_element_data A₀ positive_dot_set poly_bounded_at with
  | empty =>
    have hU₀ := h₀.lift_zero_mem h.bot h.top hy hy'
    have d : (joint_step_measure z z').real (positive_dot_set \ poly_bounded_at) = val kernel_vector_condition - val (kernel_vector_condition ⊓ special_element_data) := by
      rw [hp.val_eq_real, (hp.good_map_inter hm).val_eq_real]
      linarith [measureReal_inter_add_sdiff (μ := joint_step_measure z z') (s := positive_dot_set) hm.measurable_set_of_relation]
    have r := valued_lattice.rel_mono_left_modular_lattice_metric_3 (le_inf h_min_model inf_le_right : U₀ ⊓ kernel_vector_condition ≤ W ⊓ kernel_vector_condition) special_element_data
    rw [valued_lattice.rel, inf_assoc, h.mul _ hU₀ _ (hp.lift_zero_mem h.bot' h.top' hz hz'),
      h.mul _ hU₀ _ ((hp.good_map_inter hm).lift_zero_mem h.bot' h.top' hz hz')] at r
    rw [show (⋃ j ∈ (∅ : Finset J), A j ×ˢ B j) = ∅ by simp, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod, d, ← h₀.val_eq_real, mul_sub]
    exact r
  | insert k s hk ih =>
    have hs : ∀ j ∈ s, U j ⊓ V j ≤ W := fun j hj => hW j (Finset.mem_insert_of_mem hj)
    have i_two_ge_one := ih (hW := hs) (h₀ := h₀.height_sup_le_bounded_arithmetic_instances_3 (hU k)) (hp := hp.good_map_inter (hV k)) (hm := hm)
      (h_min_model := (h.distrib_lattice_ineq (h₀.lift_zero_mem h.bot h.top hy hy') ((hU k).lift_zero_mem h.bot h.top hy hy')
        ((hp.good_map_inter (hV k)).lift_zero_mem h.bot' h.top' hz hz')).trans (sup_le
            ((inf_le_inf_left _ inf_le_left).trans h_min_model)
        ((inf_le_inf_left _ inf_le_right).trans (hW k (Finset.mem_insert_self k s)))))
    have inv_gamma_mul_eq_one := ih (hW := hs) (h₀ := h₀) (hp := hp) (hm := hm.height_sup_le_bounded_arithmetic_instances_3 (hV k)) (h_min_model := h_min_model)
    rw [← inf_assoc] at i_two_ge_one
    refine le_of_eq_of_le (measureReal_inter_add_sdiff (t := univ ×ˢ B k)
      (MeasurableSet.univ.prod (hV k).measurable_set_of_relation) (measure_ne_top _ _)).symm
      ((add_le_add (le_of_eq_of_le ?_ i_two_ge_one) (le_of_eq_of_le ?_ inv_gamma_mul_eq_one)).trans (rel_decompose_sub _ _ _))
    all_goals
      congr 1
      ext ⟨u, v⟩
      simp
      tauto

theorem countable_union_product_measure_bound {J : Type*} [Countable J] (p q : J → step_approximation_property_sieve_bilinear_intersection_axioms) {W : L}
    (hW : ∀ j, corner_pair y y' (p j) ⊓ corner_pair z z' (q j) ≤ W) :
    ((joint_step_measure y y').prod (joint_step_measure z z')).real (⋃ j, product_upper_set (p j) ×ˢ product_upper_set (q j)) ≤ val W := by
  refine measure_union_countable_bound fun s => ?_
  have := h.product_measure_set_bound hy hz hy' hz' s (A := fun j => product_upper_set (p j)) (B := fun j => product_upper_set (q j))
    (hU := fun j => CoefficientData.basic_pair_single_basic (p j)) (hV := fun j => CoefficientData.basic_pair_single_basic (q j))
        (hW := fun j _ => hW j)
    (h₀ := CoefficientData.bot_2) (hp := CoefficientData.top) (hm := CoefficientData.bot_2) (h_min_model := inf_le_left.trans bot_le)
  simpa [valued_lattice.rel, valued_complete_lattice.val_bot] using this

theorem sum_preimage_measure_step_inf_bound (c c' : ℝ) :
    ((joint_step_measure y y').prod (joint_step_measure z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.countable_union_product_measure_bound hy hz hy' hz'
    (J := {r : ℚ × ℚ × ℚ × ℚ // c < r.1 + r.2.2.1 ∧ c' < r.2.1 + r.2.2.2})
    (fun j => (((j.1.1 : ℝ) : WithBot ℝ), ((j.1.2.1 : ℝ) : WithBot ℝ)))
    (fun j => (((j.1.2.2.1 : ℝ) : WithBot ℝ), ((j.1.2.2.2 : ℝ) : WithBot ℝ))) fun j => ?_)
  · intro r hr
    simp at hr
    obtain ⟨a, b, ha, hb, hab⟩ := exists_rational_approximation_of_sum hr.1
    obtain ⟨a', b', ha', hb', hab'⟩ := exists_rational_approximation_of_sum hr.2
    exact mem_iUnion.2 ⟨⟨(a, a', b, b'), by exact_mod_cast hab, by exact_mod_cast hab'⟩,
      by simp [product_upper_set, Prod.le_def, ha, ha', hb, hb']⟩
  · obtain ⟨⟨a, a', b, b'⟩, hab, hab'⟩ := j
    simp only [corner_pair, step_at_coe_eq_step]
    exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans
        ((step_inf_le_join_step y z _ _).trans ((y ⊞₂ z).anti (by exact_mod_cast hab.le))))
      ((inf_le_inf inf_le_right inf_le_right).trans
        ((step_inf_le_join_step y' z' _ _).trans ((y' ⊞₂ z').anti (by exact_mod_cast hab'.le))))

theorem sum_preimage_measure_union_step_sup_bound (c c' : ℝ) :
    ((joint_step_measure y y').prod (joint_step_measure z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.countable_union_product_measure_bound hy hz hy' hz'
    (J := {r : ℚ × ℚ // c < r.1 + r.2} ⊕ {r : ℚ × ℚ // c' < r.1 + r.2})
    (Sum.elim (fun r => (((r.1.1 : ℝ) : WithBot ℝ), ⊥)) fun r => (⊥, ((r.1.1 : ℝ) : WithBot ℝ)))
    (Sum.elim (fun r => (((r.1.2 : ℝ) : WithBot ℝ), ⊥)) fun r => (⊥, ((r.1.2 : ℝ) : WithBot ℝ)))
    fun j => ?_)
  · intro r hr
    simp at hr
    rcases hr with hr | hr
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_rational_approximation_of_sum hr
      exact mem_iUnion.2 ⟨.inl ⟨(a, b), by exact_mod_cast hab⟩, by simp [product_upper_set, ha, hb]⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_rational_approximation_of_sum hr
      exact mem_iUnion.2 ⟨.inr ⟨(a, b), by exact_mod_cast hab⟩, by simp [product_upper_set, ha, hb]⟩
  · rcases j with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
    · simp [corner_pair]
      exact le_sup_of_le_left ((step_inf_le_join_step y z _ _).trans
          ((y ⊞₂ z).anti (by exact_mod_cast hab.le)))
    · simp [corner_pair]
      exact le_sup_of_le_right ((step_inf_le_join_step y' z' _ _).trans
          ((y' ⊞₂ z').anti (by exact_mod_cast hab.le)))

theorem coupling_with_convolution : joint_step_measure (y ⊞₂ z) (y' ⊞₂ z') = ((joint_step_measure y y').prod (joint_step_measure z z')).map fun r => r.1 + r.2 := by
  have hS : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1 + r.2 := by fun_prop
  have hA : Measurable fun r : ℝ × ℝ => r.1 + r.2 := by fun_prop
  refine measure_equality_from_marginals_and_quadrant_bounds_entropy_decomposition_determinant_3 ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [Measure.map_map measurable_fst hS, joint_measure_fst_marginal_eq, sup_convolution_marginal_sum, h.pair_measure_prod hy hz,
        ← joint_measure_fst_marginal_eq y y',
      ← joint_measure_fst_marginal_eq z z', Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map hA (measurable_fst.prodMap measurable_fst)]
    rfl
  · rw [Measure.map_map measurable_snd hS, product_measure_snd_eq_second, sup_convolution_marginal_sum, h.pair_measure_prod hy' hz',
        ← product_measure_snd_eq_second y y',
      ← product_measure_snd_eq_second z z', Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map hA (measurable_snd.prodMap measurable_snd)]
    rfl
  · rw [map_measureReal_apply hS (measurableSet_Ioi.prod measurableSet_Ioi), joint_cdf_quadrant_formula]
    exact h.sum_preimage_measure_step_inf_bound hy hz hy' hz' c c'
  · rw [map_measureReal_apply hS ((measurableSet_Ioi.prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod measurableSet_Ioi)), step_sup_measure_identity]
    exact h.sum_preimage_measure_union_step_sup_bound hy hz hy' hz' c c'

theorem indep_dist_pythagorean (hm : lift_sum_formula L = 1) (h0 : y.step_mean = y'.step_mean) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have one (x x' : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (joint_step_measure x x') :=
    ((fst_memLp_two_product_measure x x').sub (snd_memLp_two_product_measure x x')).integrable one_le_two
  have sq (x x' : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (joint_step_measure x x') :=
    ((fst_memLp_two_product_measure x x').sub (snd_memLp_two_product_measure x x')).integrable_sq
  have e (x : step_function_structure_entropy_decomposition_determinant L) (g : ℝ × ℝ → ℝ) (hg : Measurable g) (hx : (joint_step_measure y y').map g = x.measure_m_equals_opaque_constant) :
      ∫ p, g p ∂joint_step_measure y y' = x.step_mean := by
    rw [step_function_structure_entropy_decomposition_determinant.step_mean, ← hx, integral_map (f := fun a : ℝ => a) hg.aemeasurable
      continuous_id.aestronglyMeasurable]
  have zero : ∫ p : ℝ × ℝ, p.1 - p.2 ∂joint_step_measure y y' = 0 := by
    rw [integral_sub ((fst_memLp_two_product_measure y y').integrable one_le_two) ((snd_memLp_two_product_measure y y').integrable one_le_two),
      e y _ measurable_fst (joint_measure_fst_marginal_eq y y'), e y' _ measurable_snd (product_measure_snd_eq_second y y'), h0, sub_self]
  simp only [step_function_structure_entropy_decomposition_determinant.integral_distance_squared_formula]
  rw [h.coupling_with_convolution hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm, add_sq', mul_assoc]
  rw [integral_add ?_ (((one y y').mul_prod (one z z')).const_mul 2),
    integral_add ((sq y y').comp_fst _) ((sq z z').comp_snd _),
    integral_const_mul, integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) (fun p : ℝ × ℝ => p.1 - p.2), zero,
    integral_fun_fst (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2), integral_fun_snd (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2),
    product_measure_real_univ_eq_base, product_measure_real_univ_eq_base, hm]
  · simp
  · exact ((sq y y').comp_fst _).add ((sq z z').comp_snd _)
end independent_sublattice_pair

end entropy_decomposition_determinant
