module

public import Proofs.ergodic_average_convergence
public import Proofs.submodule_lattice_operations

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def succ_from_bound (z : M.F) (m : ℤ) : M.Sub Unit := z.step m

theorem step_at_integer_antitone (z : M.F) : Antitone (succ_from_bound z) := fun _ _ h => z.anti (Int.cast_le.2 h)

theorem step_real_eq_step_integer (z : M.F) {a : ℝ} {m : ℤ} (h : a = m) : z.step a = succ_from_bound z m := by rw [h, succ_from_bound]

theorem step_at_integer_eq_top_for_small_m {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) {m : ℤ} (hm : m ≤ -R) : succ_from_bound z m = ⊤ :=
  top_le_iff.1 (h.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem step_at_integer_eq_bot_for_large_m {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) {m : ℤ} (hm : (R : ℤ) < m) : succ_from_bound z m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans h.2.2.le)

variable (c : pair_with_step_bound M)

def swap : pair_with_step_bound M := ⟨c.z', c.z, c.R, (add2_comm _ _).trans c.H_dominates_image, c.pair_snd_has_int_bound⟩

def h_is_idempotent (m : ℤ) : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := c.idempotent_decomposition_from_equivalence.choose m

def probability_x (m : ℤ) : M.W →ₗ[K] M.W := (h_is_idempotent c m).1

theorem idempotent_apply_apply (m : ℤ) (w : M.W) : (h_is_idempotent c m).1 w = probability_x c m w := rfl

theorem component_map_idempotent (m : ℤ) (w : M.W) : probability_x c m (probability_x c m w) = probability_x c m w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.idempotent_decomposition_from_equivalence.choose_spec.1 m)) w

theorem component_map_orthogonal {l m : ℤ} (h : l ≠ m) (w : M.W) : probability_x c l (probability_x c m w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.idempotent_decomposition_from_equivalence.choose_spec.2.1 l m h)) w

theorem card_sum_equals_one (w : M.W) : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, probability_x c m w = w := by
  have h := LinearMap.congr_fun (congrArg Subtype.val c.idempotent_decomposition_from_equivalence.choose_spec.2.2.1) w
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  exact h

private theorem component_in_meet_of_steps (m : ℤ) (w : M.W) : probability_x c m w ∈ (c.z.step m ⊓ c.z'.step (-m)).sum_elim_preserves_family := by
  rw [← c.idempotent_decomposition_from_equivalence.choose_spec.2.2.2.1 m]
  exact mem_comap_image_iff.2 ⟨w, mem_top_iff_x w, rfl⟩

theorem component_in_z_filter (m : ℤ) (w : M.W) : probability_x c m w ∈ (succ_from_bound c.z m).sum_elim_preserves_family := (component_in_meet_of_steps c m w).1

theorem component_in_zprime_filter (m : ℤ) (w : M.W) : probability_x c m w ∈ (succ_from_bound c.z' (-m)).sum_elim_preserves_family := by
  rw [← step_real_eq_step_integer _ (Int.cast_neg m).symm]
  exact (component_in_meet_of_steps c m w).2

private theorem choose_m_disjoint_from_other_component {l m : ℤ} (h : l ≠ m) :
    Sub.map_algEndo (c.idempotent_decomposition_from_equivalence.choose m) (⊤ : M.Sub Unit) ≤ Sub.comap_algEndo (h_is_idempotent c l) ⊥ := submodule_le_imp_sub_le fun _ hw => by
  obtain ⟨v, -, rfl⟩ := mem_comap_image_iff.1 hw
  exact mem_comap_iff_submodule_lattice_operations_2.2 (mem_bot_sub_unit_to_submodule_iff.2 (component_map_orthogonal c h v))

variable {c} {m : ℤ} {w : M.W}

theorem z_filter_characterization : w ∈ (succ_from_bound c.z m).sum_elim_preserves_family ↔ ∀ l < m, probability_x c l w = 0 := by
  constructor
  · intro hw l hl
    have : succ_from_bound c.z m ≤ Sub.comap_algEndo (h_is_idempotent c l) ⊥ :=
      (c.idempotent_decomposition_from_equivalence.choose_spec.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => choose_m_disjoint_from_other_component c (hl.trans_le hi).ne)
    exact mem_bot_sub_unit_to_submodule_iff.1 (mem_comap_iff_submodule_lattice_operations_2.1 (sub_unit_le_implies_mem this hw))
  · intro h
    rw [← card_sum_equals_one c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge l m).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact sub_unit_le_implies_mem (step_at_integer_antitone _ hl) (component_in_z_filter c l w)

theorem zprime_filter_characterization : w ∈ (succ_from_bound c.z' (-m)).sum_elim_preserves_family ↔ ∀ l > m, probability_x c l w = 0 := by
  constructor
  · intro hw l hl
    have : succ_from_bound c.z' (-m) ≤ Sub.comap_algEndo (h_is_idempotent c l) ⊥ :=
      (step_real_eq_step_integer _ (Int.cast_neg m).symm).symm.trans_le <|
        (c.idempotent_decomposition_from_equivalence.choose_spec.2.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => choose_m_disjoint_from_other_component c (hi.trans_lt hl).ne')
    exact mem_bot_sub_unit_to_submodule_iff.1 (mem_comap_iff_submodule_lattice_operations_2.1 (sub_unit_le_implies_mem this hw))
  · intro h
    rw [← card_sum_equals_one c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge m l).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact sub_unit_le_implies_mem (step_at_integer_antitone _ (neg_le_neg hl)) (component_in_zprime_filter c l w)

theorem component_determines_element {w' : M.W} (h : ∀ l, -(c.R : ℤ) ≤ l → l ≤ c.R → probability_x c l w = probability_x c l w') : w = w' := by
  rw [← card_sum_equals_one c w, ← card_sum_equals_one c w']
  exact Finset.sum_congr rfl fun l hl => h l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2

theorem component_vanishes_above_R (h : (c.R : ℤ) < m) (w : M.W) : probability_x c m w = 0 := by
  simpa only [step_at_integer_eq_bot_for_large_m c.int h, mem_bot_sub_unit_to_submodule_iff] using component_in_z_filter c m w

theorem component_vanishes_below_neg_R (h : m < -(c.R : ℤ)) (w : M.W) : probability_x c m w = 0 := by
  simpa only [step_at_integer_eq_bot_for_large_m c.pair_snd_has_int_bound (lt_neg_of_lt_neg h), mem_bot_sub_unit_to_submodule_iff] using component_in_zprime_filter c m w

theorem intersecting_filters_implies_zero (h : w ∈ (succ_from_bound c.z (m + 1)).sum_elim_preserves_family) (h' : w ∈ (succ_from_bound c.z' (-m)).sum_elim_preserves_family) : w = 0 :=
  component_determines_element fun l _ _ => by
    rw [map_zero]
    exact (lt_or_ge m l).elim (zprime_filter_characterization.1 h' l) fun hl => z_filter_characterization.1 h l (by omega)

theorem subtract_component_advances_z_filter (h : w ∈ (succ_from_bound c.z m).sum_elim_preserves_family) : w - probability_x c m w ∈ (succ_from_bound c.z (m + 1)).sum_elim_preserves_family :=
  z_filter_characterization.2 fun l hl => by
    rcases eq_or_ne l m with rfl | kernel_nonzero
    · rw [map_sub, component_map_idempotent, sub_self]
    · rw [map_sub, component_map_orthogonal c kernel_nonzero, z_filter_characterization.1 h l (by omega), sub_self]

theorem subtract_component_advances_zprime_filter (h : w ∈ (succ_from_bound c.z' (-m)).sum_elim_preserves_family) : w - probability_x c m w ∈ (succ_from_bound c.z' (-(m - 1))).sum_elim_preserves_family :=
  zprime_filter_characterization.2 fun l hl => by
    rcases eq_or_ne l m with rfl | kernel_nonzero
    · rw [map_sub, component_map_idempotent, sub_self]
    · rw [map_sub, component_map_orthogonal c kernel_nonzero, zprime_filter_characterization.1 h l (by omega), sub_self]

theorem involution_fixes_common_element (h : w ∈ (succ_from_bound c.z m).sum_elim_preserves_family) (h' : w ∈ (succ_from_bound c.z' (-m)).sum_elim_preserves_family) : probability_x c m w = w :=
  (sub_eq_zero.1 (intersecting_filters_implies_zero (subtract_component_advances_z_filter h) (Submodule.sub_mem _ h' (component_in_zprime_filter c m w)))).symm

theorem swap_preserves_relation_shifted_submodule_hilbert_sieve {S : M.Sub Unit} : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (swap c).z (swap c).z' S ↔ step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, add_comm]; rfl

theorem decomposition_of_operator (c : pair_with_step_bound M) (S : M.Sub Unit) :
    c.pair_filter_map Unit S = ⨆ m : ℤ, ((S ⊓ succ_from_bound c.z m) ⊔ succ_from_bound c.z (m + 1)) ⊓ succ_from_bound c.z' (-m) := by
  have one : ∀ U : M.Sub Unit, (singletons_iInf fun _ : Unit => U) = U := fun U =>
    Sub.ext fun x => (pi_sub_mem_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩
  simp only [pair_with_step_bound.pair_filter_map, one, succ_from_bound, Int.cast_add, Int.cast_one, Int.cast_neg]

theorem involution_maps_into_operator_image {S : M.Sub Unit} (h : w ∈ S.sum_elim_preserves_family) (h' : w ∈ (succ_from_bound c.z m).sum_elim_preserves_family) : probability_x c m w ∈ (c.pair_filter_map Unit S).sum_elim_preserves_family := by
  rw [decomposition_of_operator]
  refine sub_unit_le_implies_mem (le_iSup (fun m => ((S ⊓ succ_from_bound c.z m) ⊔ succ_from_bound c.z (m + 1)) ⊓ succ_from_bound c.z' (-m)) m)
    (mem_inf_iff_mem_both.2 ⟨mem_sup_iff_exists_sub_submodule_lattice_operations_2.2 ⟨w, mem_inf_iff_mem_both.2 ⟨h, h'⟩, ?_⟩, component_in_zprime_filter c m w⟩)
  rw [← neg_sub]
  exact Submodule.neg_mem _ (subtract_component_advances_z_filter h')

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
