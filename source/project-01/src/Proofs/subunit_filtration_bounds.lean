module

public import Proofs.unit_subobject_action
public import Proofs.binomial_weighted_filtration
public import Proofs.submodule_map_lattice

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
open finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (G : orthogonal_decomposition_probabilistic_independence_bounds M)

theorem subunit_upper_bound_ge {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {i : ℤ} {S : M.Sub Unit} (h : ∀ l ≥ i, implies_of_pred (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ sum_elim_preserves_family (G.upper_tail_sup i)) : f.1 w ∈ sum_elim_preserves_family S :=
  (G.upper_filter_eval f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem subunit_upper_bound_lt {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {i : ℤ} {S : M.Sub Unit} (h : ∀ l < i, implies_of_pred (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ sum_elim_preserves_family (G.B_lt_C i)) : f.1 w ∈ sum_elim_preserves_family S :=
  (G.lower_filter_eval f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem zero_map_le_subunit (S : M.Sub Unit) : implies_of_pred (0 : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) ≤ S := by
  rintro _ ⟨x, -, rfl⟩
  exact S.1.zero_mem

theorem pi_l_le_upper_bound {i l : ℤ} (h : i ≤ l) : implies_of_pred (G.π l) ≤ G.upper_tail_sup i := le_iSup₂ (f := fun l (_ : l ≥ i) => implies_of_pred (G.π l)) l h
theorem pi_l_le_lower_bound {i l : ℤ} (h : l < i) : implies_of_pred (G.π l) ≤ G.B_lt_C i := le_iSup₂ (f := fun l (_ : l < i) => implies_of_pred (G.π l)) l h

theorem projection_image_in_step (i : ℤ) (w : M.W) : (G.π i).1 w ∈ sum_elim_preserves_family (G.upper_tail_sup i) := pi_l_le_upper_bound G le_rfl ⟨fun _ => w, trivial, rfl⟩

theorem pi_i_maps_into_subunit_via_next {i : ℤ} {w : M.W} (hw : w ∈ sum_elim_preserves_family (G.upper_tail_sup (i + 1))) (S : M.Sub Unit) : (G.π i).1 w ∈ sum_elim_preserves_family S :=
  subunit_upper_bound_ge G (fun l hl => by rw [G.greedy_orthogonal_outside i l (by omega)]; exact zero_map_le_subunit S) hw

theorem pi_i_maps_into_intermediate_subunit {i : ℤ} {S : M.Sub Unit} (h₁ : G.B_lt_C i ≤ S) (h₂ : S ≤ G.B_lt_C (i + 1)) {w : M.W}
    (hw : w ∈ sum_elim_preserves_family S) : (G.π i).1 w ∈ sum_elim_preserves_family S := by
  have : (1 - G.π i).1 w ∈ sum_elim_preserves_family S := subunit_upper_bound_lt G (fun l hl => by
    rcases eq_or_ne i l with rfl | kernel_nonzero
    · rw [sub_mul, one_mul, G.idem, sub_self]; exact zero_map_le_subunit S
    · rw [sub_mul, one_mul, G.greedy_orthogonal_outside i l kernel_nonzero, sub_zero]; exact (pi_l_le_lower_bound G (by omega)).trans h₁) (sub_unit_le_implies_mem h₂ hw)
  simpa using sub_mem hw this

theorem sum_pi_mul_pi_eq_ite (s : Finset ℤ) (l : ℤ) : (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  rw [Finset.sum_mul, ← Finset.sum_ite_eq' s l fun _ => G.π l]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h, G.idem]
  · exact G.greedy_orthogonal_outside i l h

theorem partial_sum_component_in_span (T : ℤ) (w : M.W) : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ sum_elim_preserves_family (G.upper_tail_sup T ⊔ G.B_lt_C (-T)) := by
  have : (fun _ => w) ∈ (G.upper_tail_sup T ⊔ G.B_lt_C T).1 := by rw [(G.ker_range_is_compl T).sup_eq_top]; trivial
  obtain ⟨u, hu, v, ratio_le_sum_cross, h⟩ := matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_sup_mem_iff.1 this
  rw [← show u () + v () = w from congrFun h (), map_add]
  refine add_mem (subunit_upper_bound_ge G (fun l hl => ?_) (mem_iff_eval_at_unit.1 hu))
    (subunit_upper_bound_lt G (fun l hl => ?_) (mem_iff_eval_at_unit.1 ratio_le_sum_cross))
  · rw [sub_mul, one_mul, sum_pi_mul_pi_eq_ite, ite_eq_right (by simp; omega), sub_zero]
    exact (pi_l_le_upper_bound G hl).trans le_sup_left
  · rw [sub_mul, one_mul, sum_pi_mul_pi_eq_ite]
    split_ifs with h
    · rw [sub_self]; exact zero_map_le_subunit _
    · rw [sub_zero]
      exact (pi_l_le_lower_bound G (by simp at h; omega)).trans le_sup_right

def bad_set_complement (ge_pow_two : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.upper_tail_sup T ⊔ G.B_lt_C (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.upper_tail_sup i ⊓ ge_pow_two i

variable {ge_pow_two : ℤ → M.Sub Unit} {T : ℤ}

theorem component_in_composite_submodule {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ sum_elim_preserves_family (ge_pow_two i)) : w ∈ sum_elim_preserves_family (bad_set_complement G ge_pow_two T) := by
  have h₁ : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ sum_elim_preserves_family (bad_set_complement G ge_pow_two T) := sub_unit_le_implies_mem le_sup_left (partial_sum_component_in_span G T w)
  have h₂ : ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ sum_elim_preserves_family (bad_set_complement G ge_pow_two T) := sum_mem fun i hi =>
    sub_unit_le_implies_mem ((Finset.le_sup (f := fun i => G.upper_tail_sup i ⊓ ge_pow_two i) hi).trans le_sup_right) ⟨projection_image_in_step G i w, h i hi⟩
  simpa using add_mem h₁ h₂

theorem weighted_sum_remainder_bound (h₁ : ∀ i, G.B_lt_C i ≤ ge_pow_two i) (h₂ : ∀ i, ge_pow_two i ≤ G.B_lt_C (i + 1)) {J : Type} [Fintype J]
    {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ sum_elim_preserves_family (G.upper_tail_sup (i + 1)) ∨ f j ∈ sum_elim_preserves_family (ge_pow_two i) ∨ b j = c i) :
    (G.fin_succ_is_type_fn c).1 (∑ j, f j) - ∑ j, b j • f j ∈ sum_elim_preserves_family (bad_set_complement G ge_pow_two T) := by
  refine component_in_composite_submodule G fun i hi => ?_
  have e : (G.π i).1 ((G.fin_succ_is_type_fn c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    LinearMap.congr_fun (congrArg Subtype.val (G.lift_left_action c i)) _
  rw [map_sub, e, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (pi_i_maps_into_subunit_via_next G hj _)
  · exact Submodule.smul_mem _ _ (pi_i_maps_into_intermediate_subunit G (h₁ i) (h₂ i) hj)
  · rw [hj, sub_self, zero_smul]; exact zero_mem _

theorem weight_sup_additive_bound {J : Type} (s : Finset J) (A : J → M.Sub Unit) : r_log_bound (s.sup A) ≤ ∑ j ∈ s, r_log_bound (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact val_bot_eq_zero_matroid_filtration_valuation.le
  | cons j s hj ih => rw [Finset.sup_cons, Finset.sum_cons]; exact (rank_sup_le_sum _ _).trans (add_le_add le_rfl ih)

theorem composite_submodule_weight_bound : r_log_bound (bad_set_complement G ge_pow_two T) ≤ r_log_bound (G.upper_tail_sup T) + r_log_bound (G.B_lt_C (-T)) + ∑ i ∈ Finset.Ico (-T) T, r_log_bound (G.upper_tail_sup i ⊓ ge_pow_two i) :=
  (rank_sup_le_sum _ _).trans (add_le_add (rank_sup_le_sum _ _) (weight_sup_additive_bound _ _))

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
