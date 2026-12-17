module

public import Proofs.modular_lattice_metric
public import Proofs.geodesic_convexity_inequality
import Proofs.antitone_integrable_tendsto

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

@[ext] structure filtration_data_field_galois_approximation (L : Type*) [Lattice L] [shifted_valued_lattice L] where
  pt : L
  chain : ∀ s, 0 ≤ s → pt ≤ shifted_valued_lattice.shift s pt
  vanishing_eventually : IntegrableOn (fun r => valued_lattice.rel pt (shifted_valued_lattice.shift r shifted_valued_lattice.base)) (Set.Ioi 0)
  h_nonzero_vanishing : IntegrableOn (fun r => valued_lattice.rel shifted_valued_lattice.base (shifted_valued_lattice.shift r pt)) (Set.Ioi 0)
namespace filtration_data_field_galois_approximation
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]
def cross_rel (F G : filtration_data_field_galois_approximation L) (r : ℝ) : ℝ := valued_lattice.rel F.pt (shifted_valued_lattice.shift r G.pt)
def symmetric_distance_coupling_measure_entropy (F G : filtration_data_field_galois_approximation L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (cross_rel F G r + cross_rel G F r))
theorem shift_integrable : IntegrableOn
    (fun r => valued_lattice.rel (shifted_valued_lattice.base : L) (shifted_valued_lattice.shift r shifted_valued_lattice.base)) (Set.Ioi 0) := by
  exact integrableOn_zero.congr_fun
    (fun r hr => (valued_lattice.rel_zero_of_le (shifted_valued_lattice.shift_ge_base r (le_of_lt hr))).symm) measurableSet_Ioi
def o : filtration_data_field_galois_approximation L := ⟨shifted_valued_lattice.base, shifted_valued_lattice.shift_ge_base, shift_integrable, shift_integrable⟩
def lub_value (F : filtration_data_field_galois_approximation L) : ℝ := val F.pt
end filtration_data_field_galois_approximation
namespace shifted_valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]
theorem shift_zero_eq_id_lattice_rank_shift_3 (a : L) : shift 0 a = a :=
  (shift 0).injective (by rw [← shift_add, add_zero])
theorem shift_neg_shift_cancel (s : ℝ) (a : L) : shift (-s) (shift s a) = a := by
  rw [← shift_add, neg_add_cancel, shift_zero_eq_id_lattice_rank_shift_3]
theorem shift_commute (s t : ℝ) (a : L) : shift s (shift t a) = shift t (shift s a) := by
  rw [← shift_add, ← shift_add, add_comm]
theorem shift_preserves_relation_shift_action_properties (s : ℝ) (a b : L) : valued_lattice.rel (shift s a) (shift s b) = valued_lattice.rel a b := by
  simp only [valued_lattice.rel, ← OrderIso.map_inf, val_filter_pad_mult, add_sub_add_right_eq_sub]
theorem tau_r_product_nonneg : 0 ≤ rank L := by
  simpa [val_filter_pad_mult] using valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (shift_ge_base (L := L) 1 zero_le_one)
private theorem shift_monotone_of_nonneg_growth {a : L} (h : ∀ s, 0 ≤ s → a ≤ shift s a) :
    Monotone fun s => shift s a := fun s t hst => by
  simpa [← shift_add] using (shift s).monotone (h (t - s) (sub_nonneg.2 hst))
private theorem shift_rel_adjunction (s : ℝ) (a b : L) :
    valued_lattice.rel (shift s a) b = valued_lattice.rel a (shift (-s) b) := by
  rw [← shift_preserves_relation_shift_action_properties s a, ← shift_add, add_neg_cancel, shift_zero_eq_id_lattice_rank_shift_3]
end shifted_valued_lattice
namespace filtration_data_field_galois_approximation
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]
theorem filter_point_shift_monotone (F : filtration_data_field_galois_approximation L) : Monotone fun s => shifted_valued_lattice.shift s F.pt :=
  shifted_valued_lattice.shift_monotone_of_nonneg_growth F.chain
private theorem rel_shift_antitone_coupling_measure_entropy_3 (a : L) {b : L} (hb : ∀ s, 0 ≤ s → b ≤ shifted_valued_lattice.shift s b) :
    Antitone fun r => valued_lattice.rel a (shifted_valued_lattice.shift r b) :=
  fun _ _ h => valued_lattice.rel_antitone_right_submodule_relation_properties a (shifted_valued_lattice.shift_monotone_of_nonneg_growth hb h)
private theorem rel_base_shift_antitone (a : L) :
    Antitone fun r => valued_lattice.rel (shifted_valued_lattice.base : L) (shifted_valued_lattice.shift r a) := fun r r' h => by
  simpa [shifted_valued_lattice.shift_rel_adjunction] using
    valued_lattice.rel_monotone_left (shifted_valued_lattice.shift_monotone_of_nonneg_growth shifted_valued_lattice.shift_ge_base (neg_le_neg h)) a
theorem shift_rel_integrable_on_Ioi (s : ℝ) (F : filtration_data_field_galois_approximation L) :
    IntegrableOn (fun r => valued_lattice.rel (shifted_valued_lattice.shift s F.pt) (shifted_valued_lattice.shift r shifted_valued_lattice.base))
      (Set.Ioi 0) ∧
    IntegrableOn (fun r => valued_lattice.rel shifted_valued_lattice.base (shifted_valued_lattice.shift r (shifted_valued_lattice.shift s F.pt)))
      (Set.Ioi 0) := by
  refine ⟨?_, by simpa only [← shifted_valued_lattice.shift_add] using
    integrable_on_shift       (rel_base_shift_antitone F.pt) F.h_nonzero_vanishing s⟩
  simpa only [shifted_valued_lattice.shift_rel_adjunction, ← shifted_valued_lattice.shift_add, add_comm] using
    integrable_on_shift (rel_shift_antitone_coupling_measure_entropy_3 F.pt shifted_valued_lattice.shift_ge_base) F.vanishing_eventually (-s)
def shift (s : ℝ) (F : filtration_data_field_galois_approximation L) : filtration_data_field_galois_approximation L where
  pt := shifted_valued_lattice.shift s F.pt
  chain t ht := shifted_valued_lattice.shift_commute s t F.pt ▸ (shifted_valued_lattice.shift s).monotone (F.chain t ht)
  vanishing_eventually := (shift_rel_integrable_on_Ioi s F).1
  h_nonzero_vanishing := (shift_rel_integrable_on_Ioi s F).2
@[simp] theorem shift_pt_simp (s : ℝ) (F : filtration_data_field_galois_approximation L) : (F.shift s).pt = shifted_valued_lattice.shift s F.pt := rfl
@[simp] theorem zero_pt_eq_base : (o : filtration_data_field_galois_approximation L).pt = shifted_valued_lattice.base := rfl
theorem height_shift_all_s (s : ℝ) (F : filtration_data_field_galois_approximation L) : (F.shift s).lub_value = F.lub_value + s * shifted_valued_lattice.rank L :=
  shifted_valued_lattice.val_filter_pad_mult s F.pt
theorem rel_between_filters_integrable {F G : filtration_data_field_galois_approximation L} {a : L} (h₁ : F.pt ≤ a) (h₂ : a ≤ G.pt) :
    IntegrableOn (fun r => valued_lattice.rel a (shifted_valued_lattice.shift r shifted_valued_lattice.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => valued_lattice.rel shifted_valued_lattice.base (shifted_valued_lattice.shift r a)) (Set.Ioi 0) :=
  ⟨Integrable.mono' G.vanishing_eventually (rel_shift_antitone_coupling_measure_entropy_3 a shifted_valued_lattice.shift_ge_base).measurable.aestronglyMeasurable
      (ae_of_all _ fun _ => by
        simpa [abs_of_nonneg, valued_lattice.rel_nonneg_modular_lattice_metric_3] using valued_lattice.rel_monotone_left h₂ _),
    Integrable.mono' F.h_nonzero_vanishing (rel_base_shift_antitone a).measurable.aestronglyMeasurable
      (ae_of_all _ fun r => by
        simpa [abs_of_nonneg, valued_lattice.rel_nonneg_modular_lattice_metric_3] using
          valued_lattice.rel_antitone_right_submodule_relation_properties _ ((shifted_valued_lattice.shift r).monotone h₁))⟩
variable {L' : Type*} [Lattice L'] [shifted_valued_lattice L']
def filter_map_def (f : L → L') (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (boolean_component_weight : ∀ a, val (f a) = val a)
    (hs : ∀ s a, f (shifted_valued_lattice.shift s a) = shifted_valued_lattice.shift s (f a))
    (hb : f shifted_valued_lattice.base = shifted_valued_lattice.base)
    (F : filtration_data_field_galois_approximation L) : filtration_data_field_galois_approximation L' where
  pt := f F.pt
  chain s h := hs s F.pt ▸ inf_eq_left.1 (by rw [← hi, inf_eq_left.2 (F.chain s h)])
  vanishing_eventually := by simpa only [← hb, ← hs, valued_lattice.rel, ← hi, boolean_component_weight] using F.vanishing_eventually
  h_nonzero_vanishing := by simpa only [← hb, ← hs, valued_lattice.rel, ← hi, boolean_component_weight] using F.h_nonzero_vanishing
end filtration_data_field_galois_approximation

end entropy_decomposition_determinant
