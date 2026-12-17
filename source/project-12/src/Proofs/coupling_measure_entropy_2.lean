module

public import Proofs.coupling_measure_metric_space
public import Proofs.lattice_val_pair_ineq

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant
namespace shift_admissible_point
open shifted_valued_lattice valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]

theorem distance_nonneg_orthogonal_pair_lattice_steps (F G : shift_admissible_point L) (r : ℝ) : 0 ≤ cross_rel F G r := rel_nonneg_modular_lattice_metric_2 ..

theorem pair_function_antitone (F G : shift_admissible_point L) : Antitone (cross_rel F G) := fun _ _ h => rel_antimono_right _ (G.shift_point_monotone h)

theorem rep_distance_squared (F G : shift_admissible_point L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (cross_rel F G r + cross_rel G F r) := by
  rw [dist_integral_formula, Real.sq_sqrt]
  exact mul_nonneg two_pos.le (integral_nonneg fun r => add_nonneg (distance_nonneg_orthogonal_pair_lattice_steps ..) (distance_nonneg_orthogonal_pair_lattice_steps ..))

theorem shift_monotone_coupling_measure_entropy {a : L} (ha : ∀ s, 0 ≤ s → a ≤ shifted_valued_lattice.shift s a) :
    Monotone fun s => shifted_valued_lattice.shift s a := fun s t h => by
  have := (shifted_valued_lattice.shift s).monotone (ha (t - s) (sub_nonneg.2 h))
  rwa [← shift_add, add_sub_cancel] at this

theorem integrable_on_rel_shift (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ shifted_valued_lattice.shift s a) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (shifted_valued_lattice.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (shifted_valued_lattice.shift r a)) (Ioi 0) := by
  have anti : Antitone fun r => rel x (shifted_valued_lattice.shift r a) := fun _ _ h => rel_antimono_right _ (shift_monotone_coupling_measure_entropy ha h)
  exact Integrable.mono' hf anti.measurable.aestronglyMeasurable
    (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (rel_nonneg_modular_lattice_metric_2 ..)]; exact h r)

theorem inf_le_shift (F G : shift_admissible_point L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊓ G.pt ≤ shifted_valued_lattice.shift s (F.pt ⊓ G.pt) := by
  rw [OrderIso.map_inf]; exact inf_le_inf (F.chain s hs) (G.chain s hs)

theorem sup_le_shift (F G : shift_admissible_point L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊔ G.pt ≤ shifted_valued_lattice.shift s (F.pt ⊔ G.pt) := by
  rw [OrderIso.map_sup]; exact sup_le_sup (F.chain s hs) (G.chain s hs)

def combine_x (F G : shift_admissible_point L) : shift_admissible_point L where
  pt := F.pt ⊓ G.pt
  chain := inf_le_shift F G
  vanishing_eventually := integrable_on_rel_shift _ shift_ge_base F.vanishing_eventually fun _ => rel_mono_left_modular_lattice_metric_2 inf_le_left _
  h_nonzero_vanishing := integrable_on_rel_shift _ (inf_le_shift F G) (F.h_nonzero_vanishing.add G.h_nonzero_vanishing) fun _ => by
    rw [OrderIso.map_inf]; exact rel_meet_inequality ..

def sup_2 (F G : shift_admissible_point L) : shift_admissible_point L where
  pt := F.pt ⊔ G.pt
  chain := sup_le_shift F G
  vanishing_eventually := integrable_on_rel_shift _ shift_ge_base (F.vanishing_eventually.add G.vanishing_eventually) fun _ => rel_join_left_subadditive_modular_lattice_metric_2 ..
  h_nonzero_vanishing := integrable_on_rel_shift _ (sup_le_shift F G) F.h_nonzero_vanishing fun r =>
    rel_antimono_right _ ((shifted_valued_lattice.shift r).monotone le_sup_left)

@[simp] theorem inf_pair_pt (F G : shift_admissible_point L) : (F.combine_x G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem sup_pair_pt (F G : shift_admissible_point L) : (F.sup_2 G).pt = F.pt ⊔ G.pt := rfl

theorem parallelogram_inequality_coupling_measure_entropy (H A B : shift_admissible_point L) :
    dist H (A.sup_2 B) ^ 2 + dist H (A.combine_x B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  have int : ∀ C : shift_admissible_point L, IntegrableOn (fun r => cross_rel H C r + cross_rel C H r) (Ioi 0) :=
    fun C => (integrable_on_positive_reals_of_pair_function H C).add (integrable_on_positive_reals_of_pair_function C H)
  simp only [rep_distance_squared, ← mul_add]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine mul_le_mul_of_nonneg_left (integral_mono ((int _).add (int _)) ((int _).add (int _)) fun r => ?_) two_pos.le
  have h₁ := val_meet_sum_ineq H.pt (shifted_valued_lattice.shift r A.pt) (shifted_valued_lattice.shift r B.pt)
  have h₂ := val_meet_sum_ineq (shifted_valued_lattice.shift r H.pt) A.pt B.pt
  have h₃ := val_add_lattice A.pt B.pt
  simp only [inf_comm (shifted_valued_lattice.shift r H.pt)] at h₂
  simp only [cross_rel, rel, sup_pair_pt, inf_pair_pt, OrderIso.map_inf, OrderIso.map_sup]
  linarith

theorem shift_lipschitz (F : shift_admissible_point L) (s t : ℝ) :
    rel (shifted_valued_lattice.shift s F.pt) (shifted_valued_lattice.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · rw [rel_eq_zero_of_le_modular_lattice_metric (F.shift_point_monotone h)]; exact mul_nonneg (abs_nonneg _) tau_r_product_nonneg
  · rw [rel, inf_eq_right.2 (F.shift_point_monotone h), val_filter_pad_mult, val_filter_pad_mult, abs_of_nonneg (sub_nonneg.2 h)]
    exact le_of_eq (by ring)

theorem inf_pair_shift_lipschitz (F G : shift_admissible_point L) (s t : ℝ) :
    dist ((F.shift s).combine_x G) ((F.shift t).combine_x G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ, ((F.shift s).combine_x G).pt ≤ shifted_valued_lattice.shift |s - t| ((F.shift t).combine_x G).pt := fun s t => by
    simp only [inf_pair_pt, shift_pt_simp, OrderIso.map_inf, ← shift_add]
    exact inf_le_inf (F.shift_point_monotone (by linarith [le_abs_self (s - t)])) (G.chain _ (abs_nonneg _))
  exact dist_bound_by_shift_gap (abs_nonneg _) (key s t) (by rw [abs_sub_comm]; exact key t s)

theorem inf_pair_continuous (F G : shift_admissible_point L) : Continuous fun s => (F.shift s).combine_x G :=
  (LipschitzWith.of_dist_le' (K := √(rank L)) fun s t => by
    rw [Real.dist_eq, mul_comm]; exact inf_pair_shift_lipschitz F G s t).continuous

theorem inf_pair_tendsto_at_top (F G : shift_admissible_point L) : Tendsto (fun s => (F.shift s).combine_x G) atTop (𝓝 G) := by
  have sq : ∀ s, dist ((F.shift s).combine_x G) G ^ 2 = 2 * ∫ r in Ioi s, cross_rel G F r := fun s => by
    have e : EqOn (fun r => cross_rel ((F.shift s).combine_x G) G r + cross_rel G ((F.shift s).combine_x G) r) (fun r => cross_rel G F (r + s))
        (Ioi 0) := fun r hr => by
      have le := G.chain r (le_of_lt hr)
      simp only [cross_rel, inf_pair_pt, shift_pt_simp, OrderIso.map_inf, ← shift_add]
      rw [rel_eq_zero_of_le_modular_lattice_metric (inf_le_right.trans le), zero_add, rel, rel, inf_left_comm, inf_eq_left.2 le, inf_comm]
    have move := (measurePreserving_add_right volume s).setIntegral_preimage_emb
      (measurableEmbedding_addRight s) (cross_rel G F) (Ioi s)
    rw [preimage_add_const_Ioi, sub_self] at move
    rw [rep_distance_squared, setIntegral_congr_fun measurableSet_Ioi e, move]
  have lim := ((tendsto_integral_Ioi_zero (f := cross_rel G F) (μ := volume) tendsto_id).const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at lim
  exact tendsto_iff_dist_tendsto_zero.2 (lim.congr fun s => by rw [id, ← sq, Real.sqrt_sq dist_nonneg])

end shift_admissible_point
end entropy_decomposition_determinant
