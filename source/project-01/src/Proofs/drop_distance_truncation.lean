module

public import Proofs.pairing_filtration_bounds

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.drop_distance_truncation
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {n : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit}

theorem integrable_on_antitone_vanishing {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have h₁ : IntegrableOn f (Icc 0 a) := (hf.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have h₂ : IntegrableOn f (Ici a) := (integrableOn_congr_fun h measurableSet_Ici).2 integrableOn_zero
  exact (h₁.union h₂).mono_set fun r hr => (le_total r a).imp (fun hra => ⟨le_of_lt hr, hra⟩) id

def drop (A B : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.power_sum_product_bound (-r) B)).toReal

theorem drop_nonneg_drop_distance_truncation (A B : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem drop_eq_rel_shift (A B : T.L Unit) (r : ℝ) : valued_lattice.rel A (shifted_valued_lattice.shift r B) = drop A.1 B.1 r := by
  have e : (shifted_valued_lattice.shift r B).1 = T.power_sum_product_bound (-r) B.1 := by rw [T.h_power_shift, neg_neg]; rfl
  rw [drop, ← e, ← T.rel_inf_eq_rel, ← pair_positive_when_ge inf_le_left]
  exact (as_difference_of_potential A.2 (A ⊓ shifted_valued_lattice.shift r B).2).symm

theorem dist_eq_drop (x x' : T.tonorm_structure_entropy_decomposition_determinant.X) (r : ℝ) : chain_of_boxes.cross_rel x x' r = drop x.pt.1 x'.pt.1 r := drop_eq_rel_shift _ _ r

theorem shift_base_is_origin : (shifted_valued_lattice.base : T.L Unit).1 = T.o := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id T.o

variable {A A' B B' : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit}

theorem drop_zero_eq_rel (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, shift_zero_eq_id_shift_lift_convexity (T.pointwise_bound _ hB)]

theorem drop_antitone_drop_distance_truncation_2 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r _ h =>
  ENNReal.toReal_mono (rank_relation_finite (T.pointwise_bound _ hA) (eval_of_le_member_in_le (-r) hB))
    (T.rel_antimono_right A (shift_antitone_in_t (neg_le_neg h) (T.pointwise_bound _ hB)))

theorem drop_vanishing (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.power_sum_product_bound (-a) T.o) (h' : T.power_sum_product_bound b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have ho := T.pointwise_bound _ (origin_in_lattice_drop_distance_truncation (T := T))
  have : A ≤ T.power_sum_product_bound (-r) B :=
    calc A ≤ T.power_sum_product_bound (-r + b) T.o := h.trans (shift_antitone_in_t (by linarith) ho)
      _ ≤ T.power_sum_product_bound (-r) B := by
        rw [sum_le_exp_ge_two _ _ ho]
        exact (shift_le_iff _ (T.power_in_span _ _ ho) (T.pointwise_bound _ hB)).2 h'
  rw [drop, T.rel_eq_zero_of_le_modular_lattice_metric this, ENNReal.toReal_zero]

def evaluation_2 (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.power_sum_product_bound φ T.o ≤ n) (h' : n ≤ T.power_sum_product_bound (-φ) T.o) : T.tonorm_structure_entropy_decomposition_determinant.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.h_power_shift (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((shift_zero_eq_id_shift_lift_convexity (T.pointwise_bound _ hn)).ge.trans (shift_antitone_in_t (neg_nonpos.2 hs) (T.pointwise_bound _ hn))).trans this.le
  vanishing_eventually := by
    simp only [drop_eq_rel_shift, shift_base_is_origin]
    exact integrable_on_antitone_vanishing (drop_antitone_drop_distance_truncation_2 hn origin_in_lattice_drop_distance_truncation) (a := φ + 0) fun r =>
      drop_vanishing origin_in_lattice_drop_distance_truncation h' (shift_zero_eq_id_shift_lift_convexity (T.pointwise_bound _ origin_in_lattice_drop_distance_truncation)).le
  h_nonzero_vanishing := by
    simp only [drop_eq_rel_shift, shift_base_is_origin]
    refine integrable_on_antitone_vanishing (drop_antitone_drop_distance_truncation_2 origin_in_lattice_drop_distance_truncation hn) (a := 0 + φ) fun r => drop_vanishing hn ?_ h
    rw [neg_zero, shift_zero_eq_id_shift_lift_convexity (T.pointwise_bound _ origin_in_lattice_drop_distance_truncation)]

theorem rel_bounded_by_dist (x x' : T.tonorm_structure_entropy_decomposition_determinant.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  rcases (dist_nonneg (x := x) (y := x')).eq_or_lt with h | h
  · rw [← h, dist_eq_zero.1 h.symm, T.rel_self_zero_submodule_relation_properties, ENNReal.toReal_zero]
  obtain ⟨μ, hμ, hell, -, hd⟩ := chain_of_boxes.exists_measure_from_step x x'
  have : IsProbabilityMeasure μ := ⟨hμ.trans (by change ENNReal.ofReal (Fintype.card Unit) = 1; simp)⟩
  have hint : Integrable (fun a => a ^ 2) μ := Integrable.of_integral_ne_zero (hd ▸ (pow_pos h 2).ne')
  set d := dist x x'
  calc (T.rel x.pt.1 x'.pt.1).toReal = ∫ a, max (a - 0) 0 ∂μ := by rw [← hell, dist_eq_drop, drop_zero_eq_rel x'.pt.2]
    _ ≤ ∫ a, (a ^ 2 / (2 * d) + d / 2) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun a => le_max_right _ _)
        ((hint.div_const _).add (integrable_const _)) (.of_forall fun a => max_le ?_ (by positivity))
      rw [sub_zero, ← sub_nonneg, show a ^ 2 / (2 * d) + d / 2 - a = (a - d) ^ 2 / (2 * d) by field_simp; ring]
      positivity
    _ = d := by
      rw [integral_add (hint.div_const _) (integrable_const _), integral_div, ← hd]
      simp only [integral_const, probReal_univ, one_smul]
      field_simp
      ring

theorem lift_dist_eq_dist (x x' : T.tonorm_structure_entropy_decomposition_determinant.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [chain_of_boxes.dist_integral_formula, dist_eq_drop]

theorem dist_xi_zeta_bound (x x' : T.tonorm_structure_entropy_decomposition_determinant.X) {φ : ℝ} (h₁ : T.power_sum_product_bound φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.power_sum_product_bound (-φ) T.o)
    (h₁' : T.power_sum_product_bound φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.power_sum_product_bound (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := truncation_comparison_implies_nonneg (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    add_nonneg (drop_nonneg_drop_distance_truncation _ _ r) (drop_nonneg_drop_distance_truncation _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤
      ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← drop_zero_eq_rel x'.pt.2, ← drop_zero_eq_rel x.pt.2]
        exact add_le_add (drop_antitone_drop_distance_truncation_2 x.pt.2 x'.pt.2 (le_of_lt hr)) (drop_antitone_drop_distance_truncation_2 x'.pt.2 x.pt.2 (le_of_lt hr))
      · have phi_sum_le_r : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem  (show r ∉ Iic (2 * φ) from hr'), drop_vanishing x'.pt.2 h₂ h₁' phi_sum_le_r,
          drop_vanishing x.pt.2 h₂' h₁         phi_sum_le_r, add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [lift_dist_eq_dist, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith

def trunc (x : T.tonorm_structure_entropy_decomposition_determinant.X) (φ : ℕ) : T.tonorm_structure_entropy_decomposition_determinant.X :=
  evaluation_2 (n := x.pt.1 ⊓ T.power_sum_product_bound (-(φ : ℝ)) T.o ⊔ T.power_sum_product_bound φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (eval_of_le_member_in_le _ origin_in_lattice_drop_distance_truncation)) (eval_of_le_member_in_le _ origin_in_lattice_drop_distance_truncation)) le_sup_right
    (sup_le inf_le_right (shift_antitone_in_t (neg_le_self φ.cast_nonneg) (T.pointwise_bound _ origin_in_lattice_drop_distance_truncation)))

theorem trunc_first_component (x : T.tonorm_structure_entropy_decomposition_determinant.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.power_sum_product_bound (-(φ : ℝ)) T.o ⊔ T.power_sum_product_bound φ T.o := rfl

theorem trunc_relation_tendsto_zero (x : T.tonorm_structure_entropy_decomposition_determinant.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have h := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun φ => ?_
  simp only [Function.comp, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id, trunc_first_component]
  rw [add_comm, T.rel_sup_left_simplify inf_le_left]
  exact add_le_add ((T.rel_antimono_right _ le_sup_left).trans_eq (T.rel_inf_eq_rel _ _)) le_rfl

theorem drop_trunc_le_drop_origin (x : T.tonorm_structure_entropy_decomposition_determinant.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have ho := T.pointwise_bound _ (origin_in_lattice_drop_distance_truncation (T := T))
  have hx := T.pointwise_bound _ x.pt.2
  have hxr : x.pt.1 ≤ T.power_sum_product_bound (-r) x.pt.1 := (shift_zero_eq_id_shift_lift_convexity hx).ge.trans (shift_antitone_in_t (neg_nonpos.2 hr) hx)
  refine add_le_add (ENNReal.toReal_mono (rank_relation_finite ho (eval_of_le_member_in_le _ x.pt.2)) ?_)
    (ENNReal.toReal_mono (rank_relation_finite hx (eval_of_le_member_in_le _ origin_in_lattice_drop_distance_truncation)) ?_)
  · rw [trunc_first_component, T.rel_sup_left_simplify (inf_le_left.trans hxr)]
    exact T.rel_mono_left_modular_lattice_metric_2 (T.pow_le_pow_of_le_exponent_algebraic_independence_heights_3 _ φ.cast_nonneg _ ho) _
  · rw [← T.rel_inf_eq_rel x.pt.1 (T.power_sum_product_bound (-r) T.o)]
    refine T.rel_antimono_right _ ?_
    rw [trunc_first_component, shift_sup_x _ ((T.C _).inf_mem hx (T.power_in_span _ _ ho)) (T.power_in_span _ _ ho), shift_inf _ hx (T.power_in_span _ _ ho),
      ← sum_le_exp_ge_two _ _ ho]
    exact le_sup_of_le_left (inf_le_inf hxr (shift_antitone_in_t (add_le_of_nonpos_right (neg_nonpos.2 φ.cast_nonneg)) ho))

theorem trunc_tendsto_x (x : T.tonorm_structure_entropy_decomposition_determinant.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hdom : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) := by
    have h₁ := x.vanishing_eventually
    have h₂ := x.h_nonzero_vanishing
    simp only [drop_eq_rel_shift, shift_base_is_origin] at h₁ h₂
    exact h₂.add h₁
  have hanti : ∀ φ, Antitone fun r => drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ =>
    (drop_antitone_drop_distance_truncation_2 (trunc x φ).pt.2 x.pt.2).add (drop_antitone_drop_distance_truncation_2 x.pt.2 (trunc x φ).pt.2)
  have hpos : ∀ φ r, 0 ≤ drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ r =>
    add_nonneg (drop_nonneg_drop_distance_truncation _ _ r) (drop_nonneg_drop_distance_truncation _ _ r)
  have house_zero_eq_zero_house_function_and_theta_polynomials : Tendsto (fun φ => drop (trunc x φ).pt.1 x.pt.1 0 + drop x.pt.1 (trunc x φ).pt.1 0) atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (trunc_relation_tendsto_zero x)).congr fun φ => ?_
    rw [drop_zero_eq_rel x.pt.2, drop_zero_eq_rel (trunc x φ).pt.2, Function.comp, ENNReal.toReal_add
      (rank_relation_finite (T.pointwise_bound _ (trunc x φ).pt.2) x.pt.2) (rank_relation_finite (T.pointwise_bound _ x.pt.2) (trunc x φ).pt.2)]
  have hint := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) _
    (fun φ => (hanti φ).measurable.aestronglyMeasurable) hdom
    (fun φ => (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => by
      rw [Real.norm_of_nonneg (hpos φ r)]
      exact drop_trunc_le_drop_origin x φ (le_of_lt hr)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr =>
      squeeze_zero (hpos · r) (fun φ => hanti φ (le_of_lt hr)) house_zero_eq_zero_house_function_and_theta_polynomials))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [lift_dist_eq_dist, integral_zero, mul_zero, Real.sqrt_zero] using (hint.const_mul 2).sqrt

end entropy_decomposition_determinant.drop_distance_truncation
