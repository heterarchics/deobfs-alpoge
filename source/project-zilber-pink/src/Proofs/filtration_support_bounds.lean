module
public import Proofs.unit_subobject_action
public import Proofs.binomial_weighted_submodule
public import Proofs.submodule_seminorm_lattice

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
open finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (G : orthogonal_decomposition_probabilistic_independence_bounds M)

private theorem sub_module_map_preserves_support {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {A : M.Sub Unit} {w : M.W} (hw : w ∈ submodule_of_sub A) :
    f.1 w ∈ submodule_of_sub (A.sub_map_by_endomorphism f) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_algEndo.2 ⟨fun _ => w, hw, rfl⟩

theorem upper_bound_tail_implies_support {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {i : ℤ} {S : M.Sub Unit}
    (h : ∀ l ≥ i, proj_first_component (f * G.π l) ≤ S) {w : M.W} (hw : w ∈ submodule_of_sub (G.upper_tail_sup i)) : f.1 w ∈ submodule_of_sub S :=
  sub_le_implies_sub_le ((G.action_formula_filtration_shift_and_stabilization_2 f i).trans_le (iSup₂_le h)) (sub_module_map_preserves_support hw)

theorem lower_bound_head_implies_support {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {i : ℤ} {S : M.Sub Unit}
    (h : ∀ l < i, proj_first_component (f * G.π l) ≤ S) {w : M.W} (hw : w ∈ submodule_of_sub (G.lower_tail_sup i)) : f.1 w ∈ submodule_of_sub S :=
  sub_le_implies_sub_le ((G.action_formula_filtration_shift_and_stabilization_3 f i).trans_le (iSup₂_le h)) (sub_module_map_preserves_support hw)

theorem zero_morphism_le_submodule (S : M.Sub Unit) : proj_first_component (0 : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) ≤ S :=
  (support_eq_bot_iff_x.2 rfl).trans_le bot_le

theorem projection_le_upper_bound {i l : ℤ} (h : i ≤ l) : proj_first_component (G.π l) ≤ G.upper_tail_sup i := G.pi_le_upper_tail h
theorem projection_le_lower_bound {i l : ℤ} (h : l < i) : proj_first_component (G.π l) ≤ G.lower_tail_sup i := G.pi_le h

theorem pi_maps_into_sub (i : ℤ) (w : M.W) : (G.π i).1 w ∈ submodule_of_sub (G.upper_tail_sup i) :=
  sub_le_implies_sub_le (G.pi_le_upper_tail le_rfl) (sub_module_map_preserves_support trivial)

theorem projection_maps_shifted_upper_support {i : ℤ} {w : M.W} (hw : w ∈ submodule_of_sub (G.upper_tail_sup (i + 1))) (S : M.Sub Unit) :
    (G.π i).1 w ∈ submodule_of_sub S :=
  upper_bound_tail_implies_support G (fun l hl => by rw [G.multidim_character_sum i l (by omega)]; exact zero_morphism_le_submodule S) hw

theorem sandwiched_submodule_projection_support {i : ℤ} {S : M.Sub Unit} (h₁ : G.lower_tail_sup i ≤ S) (h₂ : S ≤ G.lower_tail_sup (i + 1))
    {w : M.W} (hw : w ∈ submodule_of_sub S) : (G.π i).1 w ∈ submodule_of_sub S := by
  have def_complement_element : (1 - G.π i).1 w ∈ submodule_of_sub S := by
    refine sub_le_implies_sub_le h₁ (lower_bound_head_implies_support G (i := i + 1) (fun l hl => ?_) (sub_le_implies_sub_le h₂ hw))
    rw [sub_mul, one_mul]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [G.multidim_character_sum i l hl.ne', sub_zero]
      exact G.pi_le hl
    · rw [G.idem, sub_self]
      exact zero_morphism_le_submodule _
  exact sub_sub_cancel w ((G.π i).1 w) ▸ sub_mem hw def_complement_element

theorem sum_projection_times_single (s : Finset ℤ) (l : ℤ) :
    (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  simp [Finset.sum_mul, G.pi_mul_orthogonality_filtration_shift_and_stabilization_3]

theorem complement_projection_in_filtration_bound (T : ℤ) (w : M.W) :
    (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ submodule_of_sub (G.upper_tail_sup T ⊔ G.lower_tail_sup (-T)) := by
  refine sub_le_implies_sub_le (A := proj_first_component _) ?_ (sub_module_map_preserves_support trivial)
  rw [G.norm_sup_generators]
  refine iSup_le fun l => ?_
  rw [sub_mul, one_mul, sum_projection_times_single G]
  split_ifs with hl
  · rw [sub_self]
    exact zero_morphism_le_submodule _
  · rw [sub_zero]
    rcases lt_or_ge l (-T) with h | h
    · exact (G.pi_le h).trans le_sup_right
    · exact (G.pi_le_upper_tail (by simp_all)).trans le_sup_left

def diophantine_triple_conditions (covering_condition_weight_decomposition_proximity : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.upper_tail_sup T ⊔ G.lower_tail_sup (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.upper_tail_sup i ⊓ covering_condition_weight_decomposition_proximity i

variable {covering_condition_weight_decomposition_proximity : ℤ → M.Sub Unit} {T : ℤ}

theorem membership_in_telescoped_product {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ submodule_of_sub (covering_condition_weight_decomposition_proximity i)) :
    w ∈ submodule_of_sub (diophantine_triple_conditions G covering_condition_weight_decomposition_proximity T) := by
  have split : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w
      + ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w = w := by simp
  rw [← split]
  refine add_mem (sub_le_implies_sub_le le_sup_left (complement_projection_in_filtration_bound G T w))
    (sub_le_implies_sub_le le_sup_right (Submodule.sum_mem _ fun i hi => ?_))
  exact sub_le_implies_sub_le (Finset.le_sup (f := fun i => G.upper_tail_sup i ⊓ covering_condition_weight_decomposition_proximity i) hi) ⟨pi_maps_into_sub G i w, h i hi⟩

theorem telescoped_product_containment (h₁ : ∀ i, G.lower_tail_sup i ≤ covering_condition_weight_decomposition_proximity i) (h₂ : ∀ i, covering_condition_weight_decomposition_proximity i ≤ G.lower_tail_sup (i + 1))
    {J : Type} [Fintype J] {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ submodule_of_sub (G.upper_tail_sup (i + 1)) ∨ f j ∈ submodule_of_sub (covering_condition_weight_decomposition_proximity i) ∨ b j = c i) :
    (G.of_Over_pair c).1 (∑ j, f j) - ∑ j, b j • f j ∈ submodule_of_sub (diophantine_triple_conditions G covering_condition_weight_decomposition_proximity T) := by
  refine membership_in_telescoped_product G fun i hi => ?_
  have hπ : (G.π i).1 ((G.of_Over_pair c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    congrArg (fun g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra => g.1 (∑ j, f j)) (G.left_mul_pi_as_smul c i)
  rw [map_sub, hπ, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (projection_maps_shifted_upper_support G hj _)
  · exact Submodule.smul_mem _ _ (sandwiched_submodule_projection_support G (h₁ i) (h₂ i) hj)
  · simp [hj]

theorem sup_weight_subadditivity {J : Type} (s : Finset J) (A : J → M.Sub Unit) :
    theta_log_map (s.sup A) ≤ ∑ j ∈ s, theta_log_map (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rank_bot_zero]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (rank_sup_le_sum _ _).trans (by gcongr)

theorem telescoped_product_weight_bound :
    theta_log_map (diophantine_triple_conditions G covering_condition_weight_decomposition_proximity T) ≤
      theta_log_map (G.upper_tail_sup T) + theta_log_map (G.lower_tail_sup (-T)) + ∑ i ∈ Finset.Ico (-T) T, theta_log_map (G.upper_tail_sup i ⊓ covering_condition_weight_decomposition_proximity i) :=
  (rank_sup_le_sum _ _).trans (add_le_add (rank_sup_le_sum _ _) (sup_weight_subadditivity _ _))

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
