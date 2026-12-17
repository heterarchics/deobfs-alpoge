module

public import Proofs.equidistribution_convolution

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (single_update_comb_eq)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l : ℝ}

theorem small_nats_distinct_mod_p (h : valid_params_probabilistic_independence_bounds p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) :
    (a : ZMod p) ≠ b := fun e =>
  hab (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le h.prime_bound_3)
    (hb.trans_le h.prime_bound_3))

private theorem small_nats_distinct_mod_p_private (h : valid_params_probabilistic_independence_bounds p η l) {a b : ℕ} (ha : a < 7 := by norm_num)
    (hb : b < 7 := by norm_num) (hab : a ≠ b := by norm_num) : (a : ZMod p) ≠ b :=
  small_nats_distinct_mod_p h ha hb hab

theorem special_set_card_three_modular_pair_constructions_3 (h : valid_params_probabilistic_independence_bounds p η l) : (small_primes_finset p).card = 3 := by
  rw [small_primes_finset, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3, by exact_mod_cast small_nats_distinct_mod_p_private h (a := 0) (b := 2),
    by exact_mod_cast small_nats_distinct_mod_p_private h (a := 0) (b := 3), by exact_mod_cast small_nats_distinct_mod_p_private h (a := 2) (b := 3), rfl⟩

theorem six_not_in_special_set_modular_pair_constructions_3 (h : valid_params_probabilistic_independence_bounds p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ small_primes_finset p := by
  simp only [small_primes_finset, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  rintro ⟨x, hx | hx | hx, pow_le_pow_3⟩ <;> subst hx <;> have := OnePoint.coe_injective pow_le_pow_3
  · exact (small_nats_distinct_mod_p_private h (a := 0) (b := 6)) (by exact_mod_cast this)
  · exact (small_nats_distinct_mod_p_private h (a := 2) (b := 6)) (by exact_mod_cast this)
  · exact (small_nats_distinct_mod_p_private h (a := 3) (b := 6)) (by exact_mod_cast this)

theorem four_ne_zero_mod_p (h : valid_params_probabilistic_independence_bounds p η l) : (4 : ZMod p) ≠ 0 := by exact_mod_cast small_nats_distinct_mod_p_private h (a := 4) (b := 0)

theorem single_independent {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : finsupp_zmod_p p), Finsupp.single b 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ha := DFunLike.congr_fun hst a
  have hb := DFunLike.congr_fun hst b
  simp [h, h.symm] at ha hb
  exact ⟨ha, hb⟩

def scaled_cardinality (p : ℕ) (l : ℝ) : ℝ≥0 := ((small_primes_finset p).card : ℝ≥0) * l.toNNReal

omit [Fact p.Prime] in
theorem formula_modular_pair_constructions_4 (h : valid_params_probabilistic_independence_bounds p η l) : (scaled_length η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.height_one_inv_le_two]) (by linarith [h.eta_lt_quarter]))

omit [Fact p.Prime] in
theorem formula_modular_pair_constructions_5 (h : valid_params_probabilistic_independence_bounds p η l) : (eigendecomposition_data η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.height_one_inv_le_two]) (by linarith [h.eta_pos]))

theorem scaled_card_decomposition (h : valid_params_probabilistic_independence_bounds p η l) : scaled_cardinality p l = eigendecomposition_data η l + scaled_length η l := by
  apply NNReal.eq
  rw [NNReal.coe_add, formula_modular_pair_constructions_4 h, formula_modular_pair_constructions_5 h, scaled_cardinality, special_set_card_three_modular_pair_constructions_3 h]
  push_cast
  rw [Real.coe_toNNReal _ (by linarith [h.height_one_inv_le_two])]
  ring

structure main_structural_condition (p : ℕ) [Fact p.Prime] (η l : ℝ) (modular_pair_construction h_pair_function : ℝ → ℝ≥0) : Prop where
  hp : measurable_bdd_above_on_Ico p modular_pair_construction
  hm : measurable_bdd_above_on_Ico p h_pair_function
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, h_pair_function μ ≤ scaled_length η l ∧ modular_pair_construction μ - scaled_length η l = min_gap_nnreal η l μ
  base_structure_exists : ∀ (M : finite_strict_complete_distance.{0} (positive_valuation_set p)) (B : admissible_data_probabilistic_independence_bounds p M) (d d' : finsupp_zmod_p p),
    LinearIndependent (ZMod p) ![d, d'] → ∀ S : Set ℝ, MeasurableSet S →
      fibonacci_map_zmod_p p (small_primes_finset p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (one_point_linear_evaluation p d d' v))
          (6 : ZMod p) =
        B.F (S.indicator modular_pair_construction) (one_point_linear_evaluation p d d' (6 : ZMod p)) ⊞₂
          B.F (S.indicator h_pair_function) (one_point_linear_evaluation p d d' (2 : ZMod p))

theorem existence_of_pair_satisfying_partition (h : valid_params_probabilistic_independence_bounds p η l) : ∃ modular_pair_construction h_pair_function, main_structural_condition p η l modular_pair_construction h_pair_function := by
  obtain ⟨modular_pair_construction, h_pair_function, hp, hm, boolean_component_weight, hc⟩ := existence_of_gamma_split_for h
  exact ⟨modular_pair_construction, h_pair_function, hp, hm, fun μ hμ => ⟨(boolean_component_weight μ hμ).1, (boolean_component_weight μ hμ).2.1⟩, hc⟩

theorem indicator_decomposition_by_set (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * interval_indicator_probabilistic_independence_bounds_3 η l = (S ∩ holds_for_small_eta η l).indicator γ ∧
      S.indicator γ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l) = (S \ holds_for_small_eta η l).indicator γ := by
  constructor <;> funext x <;> by_cases hS : x ∈ S <;> by_cases hW : x ∈ holds_for_small_eta η l <;>
    simp [interval_indicator_probabilistic_independence_bounds_3, hS, hW]

variable {modular_pair_construction h_pair_function : ℝ → ℝ≥0} {S : Set ℝ}

private theorem vanishes_outside (h : valid_params_probabilistic_independence_bounds p η l) {μ : ℝ} (hw : μ ∉ holds_for_small_eta η l) : min_gap_nnreal η l μ = 0 := by
  by_contra ne
  exact hw ((h.le_smul_product_mmf_pairing μ).2.1 (pos_iff_ne_zero.2 ne))

theorem main_structural_condition.to_nat_primrec (hb : main_structural_condition p η l modular_pair_construction h_pair_function) (h : valid_params_probabilistic_independence_bounds p η l) (hA : holds_for_small_eta η l ⊆ S)
    {i : ℕ} (hi : i < j + 1) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    piecewise_weight_coefficient η l j (scaled_cardinality p l) (S.indicator modular_pair_construction) i μ - scaled_length η l =
        piecewise_weight_coefficient η l j (eigendecomposition_data η l) (min_gap_nnreal η l) i μ ∧
      piecewise_weight_coefficient η l j (scaled_cardinality p l) (S.indicator h_pair_function) i μ - scaled_length η l =
        piecewise_weight_coefficient η l j (eigendecomposition_data η l) 0 i μ := by
  obtain ⟨hm, hp⟩ := hb.val μ hμ
  have h3 : scaled_cardinality p l - scaled_length η l = eigendecomposition_data η l := by rw [scaled_card_decomposition h, add_tsub_cancel_right]
  simp only [piecewise_weight_coefficient, Pi.add_apply]
  by_cases hw : μ ∈ holds_for_small_eta η l
  · have hS : μ ∈ S := hA hw
    have hm0 : h_pair_function μ - scaled_length η l = 0 := tsub_eq_zero_of_le hm
    have o : interval_indicator_probabilistic_independence_bounds_3 η l μ = 1 := by simp [interval_indicator_probabilistic_independence_bounds_3, hw]
    split_ifs <;> simp_all <;> omega
  · have embed_to_r_vector := vanishes_outside h hw
    have gp : modular_pair_construction μ ≤ scaled_length η l := by rw [← tsub_eq_zero_iff_le, hp, embed_to_r_vector]
    have ind : ∀ γ : ℝ → ℝ≥0, γ μ ≤ scaled_length η l → S.indicator γ μ - scaled_length η l = 0 := fun γ hγ =>
      tsub_eq_zero_of_le ((Set.indicator_le_self' (fun _ _ => bot_le) μ).trans hγ)
    have o : interval_indicator_probabilistic_independence_bounds_3 η l μ = 0 := by simp [interval_indicator_probabilistic_independence_bounds_3, hw]
    split_ifs <;> simp [o, ind _ gp, ind _ hm, embed_to_r_vector]

theorem main_structural_condition.indicator_times_expansion (hb : main_structural_condition p η l modular_pair_construction h_pair_function) (h : valid_params_probabilistic_independence_bounds p η l)
    (hA : holds_for_small_eta η l ⊆ S) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator modular_pair_construction μ * min_gap_nnreal η l μ : ℝ) = min_gap_nnreal η l μ * min_gap_nnreal η l μ + scaled_length η l * min_gap_nnreal η l μ := by
  obtain ⟨-, hp⟩ := hb.val μ hμ
  by_cases hw : μ ∈ holds_for_small_eta η l
  · have pos : 0 < min_gap_nnreal η l μ := (h.le_smul_product_mmf_pairing μ).2.2 hw
    have e : modular_pair_construction μ = min_gap_nnreal η l μ + scaled_length η l := by
      rw [← hp]
      exact (tsub_add_cancel_of_le (tsub_pos_iff_lt.1 (hp ▸ pos)).le).symm
    rw [Set.indicator_of_mem (hA hw), e]
    push_cast
    ring
  · simp [vanishes_outside h hw]

private theorem conditional_preserves_admissibility {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (c : Prop) [Decidable c] :
    measurable_bdd_above_on_Ico p (if c then γ else 0) := by
  split_ifs
  exacts [hγ, measurable_bdd_above_on_Ico.const 0]

variable [W.IsDense] (D : dense_data_structure W)

omit [W.IsDense] in
private theorem span_join_identity (D : dense_data_structure W) {e e' : saturation_set → ZMod p} (he : proper_analytic_action_data (pair_height_add e e')) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, ∀ γ, measurable_bdd_above_on_Ico p γ → ∀ v, D.convolution_decomposition_under_partition γ (one_point_linear_combo e e' v) =
      g • (D.B (.refl ℕ)).F γ (one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v) := by
  have hc : proper_analytic_action_data (pair_height_add (submodule_finite_support_basis p 0) (submodule_finite_support_basis p 1)) :=
    (slice_preserves_validity (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2))).comp
      (equiv_is_measurable (finTwoArrowEquiv (ZMod p)))
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : loc_action g (submodule_finite_support_basis p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : loc_action g (submodule_finite_support_basis p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, fun γ hγ v => ?_⟩
  have line : four_point_cayley_matrix p (.refl ℕ) (one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      one_point_linear_combo (submodule_finite_support_basis p 0) (submodule_finite_support_basis p 1) v := by
    cases v with
    | infty => exact eval_single_probabilistic_independence_bounds _ 1
    | coe s =>
      simp only [one_point_linear_evaluation, one_point_linear_combo, binary_form_additive, eval_smul_probabilistic_independence_bounds_3, eval_single_probabilistic_independence_bounds, ZMod.natCast_zmod_val]; rfl
  have ne : one_point_linear_evaluation p (Finsupp.single 0 1 : finsupp_zmod_p p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [one_point_linear_evaluation]
    | coe s => exact fun h => by simpa [one_point_linear_evaluation] using DFunLike.congr_fun h 0
  rw [D.link _ γ _ hγ ne, line, D.eqv γ hγ g _ (indep_pair_iff_probabilistic_independence_bounds_3.1 (single_update_comb_eq hc v).1).1]
  cases v <;> rfl

private theorem linear_map_formula_modular_pair_constructions {e e' : saturation_set → ZMod p} (c : ZMod p) :
    one_point_linear_combo e e' (c : OnePoint (ZMod p)) = fun ω => 1 * e ω + c * e' ω :=
  funext fun ω => by simp [one_point_linear_combo]

theorem main_structural_condition.convolution_decomposition_under_partition (hb : main_structural_condition p η l modular_pair_construction h_pair_function) (hS : MeasurableSet S)
    {e e' : saturation_set → ZMod p} (he : proper_analytic_action_data (pair_height_add e e')) :
    fibonacci_map_zmod_p p (small_primes_finset p) (fun v => D.convolution_decomposition_under_partition (S.indicator fun _ => l.toNNReal) (one_point_linear_combo e e' v))
        (6 : ZMod p) =
      D.convolution_decomposition_under_partition (S.indicator modular_pair_construction) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂
        D.convolution_decomposition_under_partition (S.indicator h_pair_function) fun ω => 1 * e ω + 2 * e' ω := by
  have hl : measurable_bdd_above_on_Ico p (S.indicator fun _ => l.toNNReal) := (measurable_bdd_above_on_Ico.const _).pred_dom_indicator hS
  obtain ⟨g, hg⟩ := span_join_identity D he
  have key := hb.base_structure_exists W.M (D.B (.refl ℕ)) _ _
    (single_independent (p := p) (a := 0) (b := 1) (by norm_num)) S hS
  rw [funext (hg _ hl), ← sum_map_equivariance, key, smul_add_distributive,
    ← hg _ (hb.hp.pred_dom_indicator hS), ← hg _ (hb.hm.pred_dom_indicator hS), linear_map_formula_modular_pair_constructions, linear_map_formula_modular_pair_constructions]

theorem main_structural_condition.scaled_convolution_partition_identity (hb : main_structural_condition p η l modular_pair_construction h_pair_function) (h : valid_params_probabilistic_independence_bounds p η l)
    (hS : MeasurableSet S) (c : ℝ≥0) {X Y : saturation_set → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data (pair_height_add X Y)) :
    c • lifted_quadratic_form_pairing D η l j X Y ⊞₂
        weighted_convolution_mf D η l j (S.indicator fun _ => l.toNNReal) (small_primes_finset p) X Y (6 : ZMod p) =
      digit_weighted_with_piecewise_gamma D η l j c (S.indicator modular_pair_construction) (filter_add_step 1 6 X Y) ⊞₂ digit_weighted_with_piecewise_gamma D η l j c (S.indicator h_pair_function) (filter_add_step 1 2 X Y) := by
  obtain ⟨hX, hY, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have h_sl3_instance : proper_analytic_action_data (pair_height_add (filter_add_step 1 2 X Y) Y) := linear_comb_independence one_ne_zero 2 hE
  have eA : filter_add_step 1 6 X Y = filter_add_step 4 1 Y (filter_add_step 1 2 X Y) := funext fun ω => by
    simp only [filter_add_step, Equiv.apply_symm_apply]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hAB : proper_analytic_action_data (pair_height_add (filter_add_step 1 6 X Y) (filter_add_step 1 2 X Y)) := eA ▸ linear_comb_independence (four_ne_zero_mod_p h) 1 (pairwise_indep_symm h_sl3_instance)
  obtain ⟨hA, hB, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hAB
  have unique_additive_map : measurable_bdd_above_on_Ico p (1 - interval_indicator_probabilistic_independence_bounds_3 η l) := (measurable_bdd_above_on_Ico.const 1).sub_2 (indicator_measure_property (p := p) η l).1
  set lo := fun i => if i < j then c • interval_indicator_probabilistic_independence_bounds_3 η l else 0 with hlo
  have low : ∀ i, measurable_bdd_above_on_Ico p (lo i) := fun i => conditional_preserves_admissibility ((indicator_measure_property η l).smul c) _
  have h_measurable_bdd_above_2 : ∀ i, measurable_bdd_above_on_Ico p (if i < j then interval_indicator_probabilistic_independence_bounds_3 η l else 0) := fun i =>
    conditional_preserves_admissibility (indicator_measure_property η l) _
  have convolution_eq : c • lifted_quadratic_form_pairing D η l j X Y =
      digit_weighted_sum D (j + 1) lo (filter_add_step 1 6 X Y) ⊞₂ digit_weighted_sum D (j + 1) lo (filter_add_step 1 2 X Y) := by
    rw [lifted_quadratic_form_pairing, constant_gamma_eta, distribution_up_truncation j.le_succ (fun _ => indicator_measure_property η l) hX,
      distribution_up_truncation j.le_succ (fun _ => indicator_measure_property η l) hY, box_equivariant,
      ← (weight_family_linearity (D := D) h_measurable_bdd_above_2 h_measurable_bdd_above_2 c hX).2.1, ← (weight_family_linearity (D := D) h_measurable_bdd_above_2 h_measurable_bdd_above_2 c hY).2.1]
    have e : (c • fun i => if i < j then interval_indicator_probabilistic_independence_bounds_3 η l else 0) = lo :=
      funext fun i => by by_cases hi : i < j <;> simp [hlo, hi]
    rw [e, eA, product_distribution_invariance_linear_combination D low low (fun _ _ _ => le_rfl) (pairwise_indep_symm h_sl3_instance) (four_ne_zero_mod_p h) 1,
      op_commutativity (digit_weighted_sum D (j + 1) lo Y),
      product_distribution_invariance_linear_combination D low low (fun _ _ _ => le_rfl) hE one_ne_zero 2]
  have q0 : ∀ {γ}, measurable_bdd_above_on_Ico p γ → ∀ i, measurable_bdd_above_on_Ico p (if i = 0 then γ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l) else 0) :=
    fun hγ _ => conditional_preserves_admissibility (hγ.mul unique_additive_map) _
  have q_form_on_scaled_imaginary_element : ∀ {γ}, measurable_bdd_above_on_Ico p γ → ∀ i, measurable_bdd_above_on_Ico p (if i = j then γ * interval_indicator_probabilistic_independence_bounds_3 η l else 0) :=
    fun hγ _ => conditional_preserves_admissibility (hγ.mul (indicator_measure_property η l)) _
  have e : ∀ γ, piecewise_weight_coefficient η l j c γ = lo + ((fun i => if i = 0 then γ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l) else 0) +
      fun i => if i = j then γ * interval_indicator_probabilistic_independence_bounds_3 η l else 0) := fun _ => add_assoc _ _ _
  have hp := hb.hp.pred_dom_indicator hS
  have hm := hb.hm.pred_dom_indicator hS
  have d : ∀ (c' : ZMod p) i, i < j + 1 →
      (fun ω => 1 * (distribution_concentration_property p i ∘ X) ω + c' * (distribution_concentration_property p i ∘ Y) ω) = distribution_concentration_property p i ∘ filter_add_step 1 c' X Y :=
    fun c' i hi => (digit_of_linear_combination 1 c' X Y hi).symm
  rw [digit_weighted_with_piecewise_gamma, digit_weighted_with_piecewise_gamma, e, e, (product_distribution_additive_split D (δ := _ + _) (δ' := _ + _) low low (fun i => (q0 hp i).add (q_form_on_scaled_imaginary_element hp i))
      (fun i => (q0 hm i).add (q_form_on_scaled_imaginary_element hm i)) hAB).1, (product_distribution_additive_split D (q0 hp) (q0 hm) (q_form_on_scaled_imaginary_element hp) (q_form_on_scaled_imaginary_element hm) hAB).1,
    product_distribution_single_index D j.succ_pos _ hA, product_distribution_single_index D j.succ_pos _ hB,
    product_distribution_single_index D j.lt_succ_self _ hA, product_distribution_single_index D j.lt_succ_self _ hB, convolution_eq, weighted_convolution_mf,
    (indicator_decomposition_by_set S _).1, (indicator_decomposition_by_set S _).2,
    hb.convolution_decomposition_under_partition D (S := S \ holds_for_small_eta η l) (hS.diff measurableSet_Ioo) (digit_preserves_equidistribution hE j.succ_pos),
    hb.convolution_decomposition_under_partition D (S := S ∩ holds_for_small_eta η l) (hS.inter measurableSet_Ioo) (digit_preserves_equidistribution hE j.lt_succ_self),
    d 6 0 j.succ_pos,
    d 2 0 j.succ_pos, d 6 j j.lt_succ_self, d 2 j j.lt_succ_self,
    (indicator_decomposition_by_set S modular_pair_construction).1, (indicator_decomposition_by_set S modular_pair_construction).2, (indicator_decomposition_by_set S h_pair_function).1,
    (indicator_decomposition_by_set S h_pair_function).2]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
