module
public import Proofs.step_function_lattice_metric
public import Proofs.lattice_eval_orthogonal

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.distance_integral_bounds
open normed_smul_metric_space valued_lattice step_function_structure_entropy_decomposition_determinant
variable {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L']

private theorem reduction_distance_bound_distance_integral_bounds {x y : step_function_structure_entropy_decomposition_determinant L} {x' y' : step_function_structure_entropy_decomposition_determinant L'} {R δ : ℝ} (hx : x.bounded_support_step R) (hy : y.bounded_support_step R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    cross_rel x y r ≤ cross_rel x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have out : ∀ a, a ∉ Ioc (-R) R → x.step a ≤ y.step (a - r) := fun a ha => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hy.low (a - r) (by linarith)]
      exact le_top
    · rw [hx.high a (not_le.1 fun h₂ => ha ⟨h₁, h₂⟩)]
      exact bot_le
  rcases le_or_gt r (2 * R) with hr' | hr'
  · rw [indicator_of_mem (mem_Ioc.2 ⟨hr, hr'⟩)]
    have hi : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    calc cross_rel x y r ≤ ∫ a, (rel (x'.step a) (y'.step (a - r)) + (Ioc (-R) R).indicator (fun _ => δ) a) := by
          refine integral_mono_of_nonneg (.of_forall fun a => rel_nonneg_modular_lattice_metric_3 _ _)
            ((integrable_rel_step x' y' r hr.le).add hi) (.of_forall fun a => ?_)
          dsimp only
          by_cases ha : a ∈ Ioc (-R) R
          · rw [indicator_of_mem ha]
            exact h a (a - r)
          · rw [indicator_of_notMem ha, add_zero, rel_zero_of_le (out a ha)]
            exact rel_nonneg_modular_lattice_metric_3 _ _
      _ = cross_rel x' y' r + 2 * R * δ := by
          rw [integral_add (integrable_rel_step x' y' r hr.le) hi,
            integral_indicator_const _ measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
          unfold step_function_structure_entropy_decomposition_determinant.cross_rel
          ring
  · rw [indicator_of_notMem fun h' => h'.2.not_gt hr', add_zero]
    have z : cross_rel x y r = 0 := integral_eq_zero_of_ae (.of_forall fun a => rel_zero_of_le (by
      by_cases ha : a ∈ Ioc (-R) R
      · rw [hy.low (a - r) (by linarith [ha.2])]
        exact le_top
      · exact out a ha))
    rw [z]
    exact nonneg_orthogonal_pair_lattice_steps_2 _ _ _

private theorem integrated_distance_bound {x y : step_function_structure_entropy_decomposition_determinant L} {x' y' : step_function_structure_entropy_decomposition_determinant L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.bounded_support_step R)
    (hy : y.bounded_support_step R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, cross_rel x y r ≤ (∫ r in Ioi 0, cross_rel x' y' r) + 4 * R ^ 2 * δ := by
  have hi : Integrable ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  calc ∫ r in Ioi 0, cross_rel x y r
      ≤ ∫ r in Ioi 0, (cross_rel x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r) :=
        setIntegral_mono_on (integrable_on x y) ((integrable_on x' y').add hi.integrableOn)
          measurableSet_Ioi fun r hr => reduction_distance_bound_distance_integral_bounds hx hy h (mem_Ioi.1 hr)
    _ = (∫ r in Ioi 0, cross_rel x' y' r) + 4 * R ^ 2 * δ := by
        rw [integral_add (integrable_on x' y') hi.integrableOn,
          integral_indicator_const _ measurableSet_Ioc,
          measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
          Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring

private theorem dist_squared_as_integral_distance_integral_bounds_3 {M : Type*} [valued_complete_lattice M] (x y : step_function_structure_entropy_decomposition_determinant M) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, cross_rel x y r) + ∫ r in Ioi 0, cross_rel y x r) := by
  rw [dist_eq_integral_sqrt, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (nonneg_orthogonal_pair_lattice_steps_2 _ _ _) (nonneg_orthogonal_pair_lattice_steps_2 _ _ _))),
    integral_add (integrable_on x y) (integrable_on y x)]

theorem dist_squared_perturbation_bound {x y : step_function_structure_entropy_decomposition_determinant L} {x' y' : step_function_structure_entropy_decomposition_determinant L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.bounded_support_step R)
    (hy : y.bounded_support_step R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [dist_squared_as_integral_distance_integral_bounds_3, dist_squared_as_integral_distance_integral_bounds_3]
  linarith [integrated_distance_bound hR hx hy h, integrated_distance_bound hR hy hx h']

theorem rel_truncation_bound (O S T : L) : rel S T ≤ rel (matrix_mod_hom O ⊤ S) (matrix_mod_hom O ⊤ T) + val O := by
  have e : rel (matrix_mod_hom O ⊤ S) (matrix_mod_hom O ⊤ T) = val (S ⊓ ⊤ ⊔ O) - val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) := by
    rw [valued_lattice.rel, valued_complete_lattice.interval_val_eq_sub, valued_complete_lattice.interval_val_eq_sub, sub_sub_sub_cancel_right]; rfl
  have k := rel_eq_val_join_sub_val_modular_lattice_metric_3 (S ⊔ O) (T ⊔ O)
  rw [valued_lattice.rel] at k
  rw [e, inf_top_eq, inf_top_eq, rel_eq_val_join_sub_val_modular_lattice_metric_3 S T]
  have m₁ : val (S ⊔ T) ≤ val (S ⊔ O ⊔ (T ⊔ O)) :=
    valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (sup_le_sup le_sup_left le_sup_left)
  linarith [valued_lattice.val_add_modular T O, valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 (T ⊓ O)]

theorem approx_truncation_distance (x y : step_function_structure_entropy_decomposition_determinant L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (lift_zmod_equidistribution_approximation O ⊤ x) (lift_zmod_equidistribution_approximation O ⊤ y) + ε := by
  obtain ⟨n, hxn, h_y_pow_ne_zero⟩ : ∃ n : ℕ, dist x (x.is_rat_trunc n) < ε / 8 ∧ dist y (y.is_rat_trunc n) < ε / 8 :=
    (((shift_approximates_x x).eventually (gt_mem_nhds (by positivity))).and
      ((shift_approximates_x y).eventually (gt_mem_nhds (by positivity)))).exists
  set R : ℝ := ((n : ℝ≥0) : ℝ) with r_def
  have hR : 0 ≤ R := NNReal.coe_nonneg _
  set η : ℝ := ε / (16 * (R + 1)) with hη
  refine ⟨η ^ 2, by positivity, fun O hO => ?_⟩
  have key := dist_squared_perturbation_bound (x' := lift_zmod_equidistribution_approximation O ⊤ (x.is_rat_trunc n)) (y' := lift_zmod_equidistribution_approximation O ⊤ (y.is_rat_trunc n)) hR
    (shift_preserves_orthogonal_pair_lattice_steps x n) (shift_preserves_orthogonal_pair_lattice_steps y n) (fun a b => rel_truncation_bound O _ _)
    (fun a b => rel_truncation_bound O _ _)
  have h_eta_nonneg : R * η ≤ ε / 16 := by
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have small : 16 * R ^ 2 * val O ≤ (ε / 4) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h_eta_nonneg 2, mul_le_mul_of_nonneg_left hO (sq_nonneg R)]
  have hc : dist (x.is_rat_trunc n) (y.is_rat_trunc n) ≤ dist (lift_zmod_equidistribution_approximation O ⊤ (x.is_rat_trunc n)) (lift_zmod_equidistribution_approximation O ⊤ (y.is_rat_trunc n)) + ε / 4 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    nlinarith [mul_nonneg (dist_nonneg (x := lift_zmod_equidistribution_approximation O ⊤ (x.is_rat_trunc n)) (y := lift_zmod_equidistribution_approximation O ⊤ (y.is_rat_trunc n))) hε.le]
  have lx : dist (lift_zmod_equidistribution_approximation O ⊤ x) (lift_zmod_equidistribution_approximation O ⊤ (x.is_rat_trunc n)) ≤ dist x (x.is_rat_trunc n) := by
    simpa using (interval_map_lipschitz_one_orthogonal_pair_lattice_steps_3 O ⊤).dist_le_mul x (x.is_rat_trunc n)
  have ly : dist (lift_zmod_equidistribution_approximation O ⊤ y) (lift_zmod_equidistribution_approximation O ⊤ (y.is_rat_trunc n)) ≤ dist y (y.is_rat_trunc n) := by
    simpa using (interval_map_lipschitz_one_orthogonal_pair_lattice_steps_3 O ⊤).dist_le_mul y (y.is_rat_trunc n)
  linarith [dist_triangle4 x (x.is_rat_trunc n) (y.is_rat_trunc n) y, dist_comm y (y.is_rat_trunc n),
    dist_triangle4 (lift_zmod_equidistribution_approximation O ⊤ (x.is_rat_trunc n)) (lift_zmod_equidistribution_approximation O ⊤ x) (lift_zmod_equidistribution_approximation O ⊤ y) (lift_zmod_equidistribution_approximation O ⊤ (y.is_rat_trunc n)),
    dist_comm (lift_zmod_equidistribution_approximation O ⊤ (x.is_rat_trunc n)) (lift_zmod_equidistribution_approximation O ⊤ x)]

theorem nonexpansive_map_bipyramid_inequality {X Y : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [MetricSpace Y] [normed_smul_metric_space Y]
    [katet_metric_space Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have unit_factor_two : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx : dist (f (katet_metric_space.mid x y)) (f x) ≤ dist x y / 2 := (hf _ _).trans (le_of_eq (by
    rw [dist_comm, katet_metric_space.mid, katet_metric_space.geodesic_distance_property x y unit_factor_two]; ring))
  have hy : dist (f (katet_metric_space.mid x y)) (f y) ≤ dist x y / 2 := (hf _ _).trans (le_of_eq (by
    rw [katet_metric_space.mid, katet_metric_space.geodesic_dist_to_endpoint x y unit_factor_two]; ring))
  have cn := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann (f x) (f y) (f (katet_metric_space.mid x y))
  have e : f (x ⊞₂ y) = (2 : ℝ≥0) • f (katet_metric_space.mid x y) := hs 2 _
  rw [e, show f x ⊞₂ f y = (2 : ℝ≥0) • katet_metric_space.mid (f x) (f y) from rfl, normed_smul_metric_space.dist_smul_eq_mul_dist_v2]
  push_cast
  nlinarith [pow_le_pow_left₀ dist_nonneg hx 2, pow_le_pow_left₀ dist_nonneg hy 2]

end entropy_decomposition_determinant.distance_integral_bounds
