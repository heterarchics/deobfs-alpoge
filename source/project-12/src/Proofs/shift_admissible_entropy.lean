module

public import Proofs.modular_lattice_metric
public import Proofs.geodesic_convexity
import Proofs.antitone_integrability_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

@[ext] structure shift_admissible_point (L : Type*) [Lattice L] [shifted_valued_lattice L] where
  pt : L
  chain : ∀ s, 0 ≤ s → pt ≤ shifted_valued_lattice.shift s pt
  vanishing_eventually : IntegrableOn (fun r => valued_lattice.rel pt (shifted_valued_lattice.shift r shifted_valued_lattice.base)) (Set.Ioi 0)
  h_nonzero_vanishing : IntegrableOn (fun r => valued_lattice.rel shifted_valued_lattice.base (shifted_valued_lattice.shift r pt)) (Set.Ioi 0)
namespace shift_admissible_point
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]
def cross_rel (F G : shift_admissible_point L) (r : ℝ) : ℝ := valued_lattice.rel F.pt (shifted_valued_lattice.shift r G.pt)
def symmetric_distance_coupling_measure_entropy (F G : shift_admissible_point L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (cross_rel F G r + cross_rel G F r))
theorem base_self_integrability : IntegrableOn
    (fun r => valued_lattice.rel (shifted_valued_lattice.base : L) (shifted_valued_lattice.shift r shifted_valued_lattice.base)) (Set.Ioi 0) :=
  integrableOn_zero.congr_fun (fun r hr => (valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (shifted_valued_lattice.shift_ge_base r (le_of_lt hr))).symm)
    measurableSet_Ioi
def o : shift_admissible_point L := ⟨shifted_valued_lattice.base, shifted_valued_lattice.shift_ge_base, base_self_integrability, base_self_integrability⟩
def atom_2 (F : shift_admissible_point L) : ℝ := val F.pt
end shift_admissible_point
namespace shifted_valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]
theorem shift_zero_is_id (a : L) : shift 0 a = a := (shift 0).injective (by rw [← shift_add, add_zero])
theorem shift_neg_inverse (s : ℝ) (a : L) : shift (-s) (shift s a) = a := by rw [← shift_add, neg_add_cancel, shift_zero_is_id]
theorem shift_commute (s t : ℝ) (a : L) : shift s (shift t a) = shift t (shift s a) := by
  rw [← shift_add, ← shift_add, add_comm]
theorem rel_shift_invariant_shift_action_properties (s : ℝ) (a b : L) : valued_lattice.rel (shift s a) (shift s b) = valued_lattice.rel a b := by
  simp only [valued_lattice.rel, ← OrderIso.map_inf, val_filter_pad_mult]; ring
theorem tau_r_product_nonneg : 0 ≤ rank L := by
  have := valued_lattice.val_monotone_modular_lattice_metric_2 (shift_ge_base (L := L) 1 zero_le_one)
  rw [val_filter_pad_mult] at this; linarith
end shifted_valued_lattice
namespace shift_admissible_point
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]
theorem shift_point_monotone (F : shift_admissible_point L) : Monotone fun s => shifted_valued_lattice.shift s F.pt := fun s t h => by
  have := (shifted_valued_lattice.shift s).monotone (F.chain (t - s) (sub_nonneg.2 h))
  rwa [← shifted_valued_lattice.shift_add, add_sub_cancel] at this
private theorem rel_shift_antitone_coupling_measure_entropy_2 (a : L) (G : shift_admissible_point L) : Antitone fun r => valued_lattice.rel a (shifted_valued_lattice.shift r G.pt) :=
  fun _ _ h => valued_lattice.rel_antimono_right a (G.shift_point_monotone h)
theorem shift_integrable_on_Ioi (s : ℝ) (F : shift_admissible_point L) :
    IntegrableOn (fun r => valued_lattice.rel (shifted_valued_lattice.shift s F.pt) (shifted_valued_lattice.shift r shifted_valued_lattice.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => valued_lattice.rel shifted_valued_lattice.base (shifted_valued_lattice.shift r (shifted_valued_lattice.shift s F.pt))) (Set.Ioi 0) := by
  constructor
  · refine (antitone_shift_integrable (rel_shift_antitone_coupling_measure_entropy_2 F.pt o) F.vanishing_eventually (-s)).congr_fun (fun r _ => ?_)
      measurableSet_Ioi
    refine (shifted_valued_lattice.rel_shift_invariant_shift_action_properties s _ _).symm.trans ?_
    rw [← shifted_valued_lattice.shift_add, add_add_neg_cancel'_right]
    rfl
  · simpa only [← shifted_valued_lattice.shift_add] using antitone_shift_integrable (rel_shift_antitone_coupling_measure_entropy_2 _ F) F.h_nonzero_vanishing s
def shift (s : ℝ) (F : shift_admissible_point L) : shift_admissible_point L where
  pt := shifted_valued_lattice.shift s F.pt
  chain t ht := by rw [shifted_valued_lattice.shift_commute]; exact (shifted_valued_lattice.shift s).monotone (F.chain t ht)
  vanishing_eventually := (shift_integrable_on_Ioi s F).1
  h_nonzero_vanishing := (shift_integrable_on_Ioi s F).2
@[simp] theorem shift_pt_simp (s : ℝ) (F : shift_admissible_point L) : (F.shift s).pt = shifted_valued_lattice.shift s F.pt := rfl
@[simp] theorem zero_pt_eq_base : (o : shift_admissible_point L).pt = shifted_valued_lattice.base := rfl
theorem shift_weight_add (s : ℝ) (F : shift_admissible_point L) : (F.shift s).atom_2 = F.atom_2 + s * shifted_valued_lattice.rank L := shifted_valued_lattice.val_filter_pad_mult s F.pt
theorem rel_base_shift_integrable_coupling_measure_entropy {F G : shift_admissible_point L} {a : L} (h₁ : F.pt ≤ a) (h₂ : a ≤ G.pt) :
    IntegrableOn (fun r => valued_lattice.rel a (shifted_valued_lattice.shift r shifted_valued_lattice.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => valued_lattice.rel shifted_valued_lattice.base (shifted_valued_lattice.shift r a)) (Set.Ioi 0) := by
  have back : ∀ r, valued_lattice.rel shifted_valued_lattice.base (shifted_valued_lattice.shift r a) = valued_lattice.rel (shifted_valued_lattice.shift (-r) o.pt) a :=
    fun r => by rw [← shifted_valued_lattice.rel_shift_invariant_shift_action_properties (-r), shifted_valued_lattice.shift_neg_inverse, zero_pt_eq_base]
  have anti : Antitone fun r => valued_lattice.rel shifted_valued_lattice.base (shifted_valued_lattice.shift r a) := fun r r' h => by
    simpa only [back] using valued_lattice.rel_mono_left_modular_lattice_metric_2 (o.shift_point_monotone (neg_le_neg h)) a
  exact ⟨G.vanishing_eventually.mono_nonneg (rel_shift_antitone_coupling_measure_entropy_2 a o).measurable.aestronglyMeasurable
      (.of_forall fun _ => valued_lattice.rel_nonneg_modular_lattice_metric_2 _ _) (.of_forall fun _ => valued_lattice.rel_mono_left_modular_lattice_metric_2 h₂ _),
    F.h_nonzero_vanishing.mono_nonneg anti.measurable.aestronglyMeasurable (.of_forall fun _ => valued_lattice.rel_nonneg_modular_lattice_metric_2 _ _)
      (.of_forall fun r => valued_lattice.rel_antimono_right _ ((shifted_valued_lattice.shift r).monotone h₁))⟩
variable {L' : Type*} [Lattice L'] [shifted_valued_lattice L']
def map_chain (f : L → L') (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (boolean_component_weight : ∀ a, val (f a) = val a)
    (hs : ∀ s a, f (shifted_valued_lattice.shift s a) = shifted_valued_lattice.shift s (f a)) (hb : f shifted_valued_lattice.base = shifted_valued_lattice.base)
    (F : shift_admissible_point L) : shift_admissible_point L' where
  pt := f F.pt
  chain s h := by rw [← hs, ← inf_eq_left, ← hi, inf_eq_left.2 (F.chain s h)]
  vanishing_eventually := by simpa only [← hb, ← hs, valued_lattice.rel, ← hi, boolean_component_weight] using F.vanishing_eventually
  h_nonzero_vanishing := by simpa only [← hb, ← hs, valued_lattice.rel, ← hi, boolean_component_weight] using F.h_nonzero_vanishing
end shift_admissible_point

end entropy_decomposition_determinant
