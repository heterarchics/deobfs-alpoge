module

public import Proofs.coupling_measure_metric
public import Proofs.modular_lattice_metric_2

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant
namespace filtration_data_field_galois_approximation
open shifted_valued_lattice valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]

theorem nonneg_orthogonal_pair_lattice_steps_2 (F G : filtration_data_field_galois_approximation L) (r : ℝ) : 0 ≤ cross_rel F G r := rel_nonneg_modular_lattice_metric_3 _ _

theorem antitone_step_function_convergence_3 (F G : filtration_data_field_galois_approximation L) : Antitone (cross_rel F G) :=
  fun _ _ h => rel_antitone_right_submodule_relation_properties _ (G.filter_point_shift_monotone h)

theorem dist_squared_integral (F G : filtration_data_field_galois_approximation L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (cross_rel F G r + cross_rel G F r) := by
  rw [dist_eq_integral_sqrt, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (nonneg_orthogonal_pair_lattice_steps_2 F G r) (nonneg_orthogonal_pair_lattice_steps_2 G F r)))]

theorem shift_monotone_of_nonneg_shift {a : L} (ha : ∀ s, 0 ≤ s → a ≤ shifted_valued_lattice.shift s a) :
    Monotone fun s => shifted_valued_lattice.shift s a := fun s t h => by
  simpa [← shifted_valued_lattice.shift_add] using (shifted_valued_lattice.shift s).monotone (ha (t - s) (sub_nonneg.2 h))

theorem integrable_rel_shift_dominated (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ shifted_valued_lattice.shift s a)
    {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (shifted_valued_lattice.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (shifted_valued_lattice.shift r a)) (Ioi 0) :=
  hf.mono' (Antitone.measurable fun _ _ h =>
    rel_antitone_right_submodule_relation_properties x (shift_monotone_of_nonneg_shift ha h)).aestronglyMeasurable
    (.of_forall fun r => (Real.norm_of_nonneg (rel_nonneg_modular_lattice_metric_3 _ _)).trans_le (h r))

theorem inf_le_shift_inf (F G : filtration_data_field_galois_approximation L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊓ G.pt ≤ shifted_valued_lattice.shift s (F.pt ⊓ G.pt) :=
  (inf_le_inf (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_inf _ _ _).symm

theorem sup_le_shift_sup (F G : filtration_data_field_galois_approximation L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊔ G.pt ≤ shifted_valued_lattice.shift s (F.pt ⊔ G.pt) :=
  (sup_le_sup (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_sup _ _ _).symm

def inf_2 (F G : filtration_data_field_galois_approximation L) : filtration_data_field_galois_approximation L where
  pt := F.pt ⊓ G.pt
  chain := inf_le_shift_inf F G
  vanishing_eventually := integrable_rel_shift_dominated _ shifted_valued_lattice.shift_ge_base F.vanishing_eventually fun _ => rel_monotone_left inf_le_left _
  h_nonzero_vanishing := integrable_rel_shift_dominated _ (inf_le_shift_inf F G) (Integrable.add F.h_nonzero_vanishing G.h_nonzero_vanishing) fun _ =>
    (congrArg (rel _) (OrderIso.map_inf _ _ _)).trans_le (rel_meet_right_subadditive_modular_lattice_metric_3 _ _ _)

def sup_2 (F G : filtration_data_field_galois_approximation L) : filtration_data_field_galois_approximation L where
  pt := F.pt ⊔ G.pt
  chain := sup_le_shift_sup F G
  vanishing_eventually := integrable_rel_shift_dominated _ shifted_valued_lattice.shift_ge_base (Integrable.add F.vanishing_eventually G.vanishing_eventually)
    fun _ => rel_join_left_subadditive_modular_lattice_metric_3 _ _ _
  h_nonzero_vanishing := integrable_rel_shift_dominated _ (sup_le_shift_sup F G) F.h_nonzero_vanishing
    fun r => rel_antitone_right_submodule_relation_properties _ ((shifted_valued_lattice.shift r).monotone le_sup_left)

@[simp] theorem inf_pair_pt (F G : filtration_data_field_galois_approximation L) : (F.inf_2 G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem sup_pair_pt (F G : filtration_data_field_galois_approximation L) : (F.sup_2 G).pt = F.pt ⊔ G.pt := rfl

private theorem kernel_inequality_meet_join (H A B : filtration_data_field_galois_approximation L) (r : ℝ) :
    cross_rel H (A.sup_2 B) r + cross_rel (A.sup_2 B) H r + (cross_rel H (A.inf_2 B) r + cross_rel (A.inf_2 B) H r) ≤
      cross_rel H A r + cross_rel A H r + (cross_rel H B r + cross_rel B H r) := by
  simp only [cross_rel, rel, sup_pair_pt, inf_pair_pt, OrderIso.map_sup, OrderIso.map_inf,
    inf_comm _ (shifted_valued_lattice.shift r H.pt)]
  linarith [meet_sum_inequality H.pt (shifted_valued_lattice.shift r A.pt) (shifted_valued_lattice.shift r B.pt),
    meet_sum_inequality (shifted_valued_lattice.shift r H.pt) A.pt B.pt, valued_lattice.val_add_modular A.pt B.pt]

private theorem symmetric_kernel_integrable (F G : filtration_data_field_galois_approximation L) :
    IntegrableOn (fun r => cross_rel F G r + cross_rel G F r) (Ioi 0) :=
  Integrable.add (integrable_on F G) (integrable_on G F)

theorem dist_sq_meet_join_inequality (H A B : filtration_data_field_galois_approximation L) :
    dist H (A.sup_2 B) ^ 2 + dist H (A.inf_2 B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  simp only [dist_squared_integral, ← mul_add]
  rw [← integral_add (symmetric_kernel_integrable H _) (symmetric_kernel_integrable H _),
    ← integral_add (symmetric_kernel_integrable H _) (symmetric_kernel_integrable H _)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ((symmetric_kernel_integrable H _).add
    (symmetric_kernel_integrable H _)) ((symmetric_kernel_integrable H _).add (symmetric_kernel_integrable H _))
    measurableSet_Ioi fun r _ => kernel_inequality_meet_join H A B r) zero_le_two

theorem rel_shift_lipschitz (F : filtration_data_field_galois_approximation L) (s t : ℝ) :
    rel (shifted_valued_lattice.shift s F.pt) (shifted_valued_lattice.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · exact (rel_zero_of_le (F.filter_point_shift_monotone h)).trans_le (mul_nonneg (abs_nonneg _) shifted_valued_lattice.tau_r_product_nonneg)
  · rw [rel, inf_eq_right.2 (F.filter_point_shift_monotone h), shifted_valued_lattice.val_filter_pad_mult, shifted_valued_lattice.val_filter_pad_mult,
      abs_of_nonneg (sub_nonneg.2 h)]
    linarith

theorem meet_shift_lipschitz (F G : filtration_data_field_galois_approximation L) (s t : ℝ) :
    dist ((F.shift s).inf_2 G) ((F.shift t).inf_2 G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ,
      ((F.shift s).inf_2 G).pt ≤ shifted_valued_lattice.shift |s - t| ((F.shift t).inf_2 G).pt := fun s t => by
    simpa [← shifted_valued_lattice.shift_add] using inf_le_inf (F.filter_point_shift_monotone
      (by linarith [le_abs_self (s - t)] : s ≤ |s - t| + t)) (G.chain _ (abs_nonneg _))
  exact dist_bound_from_mutual_shift (abs_nonneg _) (key s t) (abs_sub_comm s t ▸ key t s)

theorem meet_shift_continuous (F G : filtration_data_field_galois_approximation L) : Continuous fun s => (F.shift s).inf_2 G :=
  (LipschitzWith.of_dist_le' fun s t =>
    (meet_shift_lipschitz F G s t).trans_eq (by rw [Real.dist_eq, mul_comm])).continuous

private theorem kernel_integral_shift_substitution (F G : filtration_data_field_galois_approximation L) (s : ℝ) :
    ∫ r in Ioi (0:ℝ), cross_rel G (F.shift s) r = ∫ u in Ioi s, cross_rel G F u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_add_right_eq_self _ s]
  congr 1 with r
  simp [Set.indicator, cross_rel, ← shifted_valued_lattice.shift_add]

theorem meet_shift_tendsto_G (F G : filtration_data_field_galois_approximation L) : Tendsto (fun s => (F.shift s).inf_2 G) atTop (𝓝 G) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hg := ((tendsto_setIntegral_of_antitone (μ := volume) (f := cross_rel G F)
    (fun _ => measurableSet_Ioi) (fun _ _ h => Ioi_subset_Ioi h)
    ⟨0, integrable_on G F⟩).const_mul 2).sqrt
  simp only [(iInter_eq_empty_iff (f := (Ioi : ℝ → Set ℝ))).2 fun x => ⟨x, lt_irrefl x⟩,
    Measure.restrict_empty, integral_zero_measure, mul_zero, Real.sqrt_zero] at hg
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) hg
  rw [← kernel_integral_shift_substitution F G s]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ((dist_squared_integral _ _).trans_le ?_))
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (symmetric_kernel_integrable _ _)
    (integrable_on _ _) measurableSet_Ioi fun r hr => ?_) zero_le_two
  have h := rel_meet_right_subadditive_modular_lattice_metric_3 G.pt (shifted_valued_lattice.shift r (F.shift s).pt) (shifted_valued_lattice.shift r G.pt)
  rw [rel_zero_of_le (G.chain r hr.le)] at h
  simp only [cross_rel, inf_pair_pt, OrderIso.map_inf, rel_zero_of_le (inf_le_right.trans (G.chain r hr.le))]
  linarith

end filtration_data_field_galois_approximation
end entropy_decomposition_determinant
