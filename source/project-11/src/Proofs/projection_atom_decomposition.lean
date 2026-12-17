module

public import Proofs.valuation_compatible_triple
public import Proofs.orthogonal_pair_congruence
public import Proofs.submodule_invariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (e : matrix_step_filtration_foundations.pair_with_step_bound M) {S T : M.Sub Unit}

def integer_interval_from_radius (e : matrix_step_filtration_foundations.pair_with_step_bound M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem sup_norm_bound (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).map_algEndo u ≤ T) : matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo u (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => S.map_algEndo u ≤ T) ?_ (fun a ha b hb => ?_) h
  · rintro _ ⟨x, hx, rfl⟩
    rw [show x = 0 from hx, map_zero]
    exact T.1.zero_mem
  · exact (Submodule.map_sup _ _ _).trans_le (sup_le ha hb)

private theorem projection_exists : ∃ π : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra,
    (∀ m (S : M.Sub Unit), S ⊓ meet_step_sub e m ≤ S.map_algEndo (π m)) ∧
    (∀ m (S : M.Sub Unit), S.map_algEndo (π m) ≤ meet_step_sub e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ meet_step_sub e m → S.map_algEndo (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ meet_step_sub e m' → S.map_algEndo (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (integer_interval_from_radius e).sup fun m => S.map_algEndo (π m)) ∧
    ∀ S : M.Sub Unit, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S ↔ ∀ m, S.map_algEndo (π m) ≤ S := by
  obtain ⟨π, idem, greedy_orthogonal_outside, sum, im, -, -, step_bound_transfer⟩ := e.idempotent_decomposition_from_equivalence
  have fix : ∀ m, ∀ x ∈ (meet_step_sub e m).1, (fun i => (π m).1 (x i)) = x := fun m x hx => by
    rw [meet_step_sub, ← im] at hx
    obtain ⟨y, -, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.Sub.mem_map_algEndo.1 hx
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (idem m)) (y i)
  refine ⟨π, fun m S x hx => ⟨x, hx.1, fix m x hx.2⟩, fun m S => ?_, fun m S h y hy => ?_,
    fun m m' S ne h y hy => ?_, fun S x hx => ?_, step_bound_transfer⟩
  · rw [meet_step_sub, ← im]
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le _ le_top
  · obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.Sub.mem_map_algEndo.1 hy
    rwa [fix m x (h hx)]
  · obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_2.Sub.mem_map_algEndo.1 hy
    rw [← fix m' x (h hx)]
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (greedy_orthogonal_outside m m' ne)) (x i)
  · have : x = ∑ m ∈ integer_interval_from_radius e, fun i => (π m).1 (x i) := funext fun i => by
      have := LinearMap.congr_fun (congrArg Subtype.val sum) (x i)
      simpa [integer_interval_from_radius] using this.symm
    rw [this]
    exact Submodule.sum_mem _ fun m hm => (Finset.le_sup (f := fun m => S.map_algEndo (π m)) hm :) ⟨x, hx, rfl⟩

variable {e}
theorem decompose_supported_element (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S) : S = (integer_interval_from_radius e).sup fun m => S ⊓ meet_step_sub e m := by
  obtain ⟨π, -, im, -, -, sum, step_bound_transfer⟩ := projection_exists e
  refine le_antisymm ((sum S).trans (Finset.sup_mono_fun fun m _ => le_inf ((step_bound_transfer S).1 hS m) (im m S))) ?_
  exact Finset.sup_le fun m _ => inf_le_left

section cone_module_product_expansion
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ meet_step_sub e m)
include hA
theorem meet_atom_isolate (m : ℤ) : s.sup A ⊓ meet_step_sub e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, le, -, fix, greedy_orthogonal_outside, -, -⟩ := projection_exists e
  refine le_antisymm ((le m _).trans (sup_norm_bound _ s fun m' hm' => ?_)) ?_
  · rcases eq_or_ne m m' with rfl | ne
    · rw [ite_eq_left hm']
      exact fix m _ (hA m)
    · exact (greedy_orthogonal_outside m m' _ ne (hA m')).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem atom_is_supported (m : ℤ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' (A m) := by
  obtain ⟨π, -, -, fix, greedy_orthogonal_outside, -, step_bound_transfer⟩ := projection_exists e
  refine (step_bound_transfer _).2 fun m' => ?_
  rcases eq_or_ne m' m with rfl | ne
  exacts [fix _ _ (hA _), (greedy_orthogonal_outside m' m _ ne (hA m)).trans bot_le]

theorem sup_is_supported : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' (s.sup A) :=
  e.H_dominates_image.equiv_congruent_finset_sup s fun m _ => atom_is_supported hA m

theorem val_of_sup_is_sum : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => exact valued_complete_lattice.val_bot
  | insert m s hm ih =>
    have h := valued_lattice.val_add_lattice (A m) (s.sup A)
    have and_subspace_intersection_trivial : A m ⊓ s.sup A = ⊥ := by
      have := meet_atom_isolate s hA m
      rw [ite_eq_right hm] at this
      rw [← le_bot_iff, inf_comm, ← this]
      exact inf_le_inf_left _ (hA m)
    rw [and_subspace_intersection_trivial, valued_complete_lattice.val_bot, add_zero] at h
    rw [Finset.sup_insert, Finset.sum_insert hm, h, ih]
end cone_module_product_expansion

theorem atoms_cover_top (e : matrix_step_filtration_foundations.pair_with_step_bound M) : (integer_interval_from_radius e).sup (meet_step_sub e) = ⊤ := by
  simpa using (decompose_supported_element e.H_dominates_image.orthogonal_pair_congruent_at_top).symm

theorem atom_outside_support_is_bot {m : ℤ} (hm : m ∉ integer_interval_from_radius e) : meet_step_sub e m = ⊥ := by
  have := meet_atom_isolate (integer_interval_from_radius e) (fun _ => le_rfl : ∀ m, meet_step_sub e m ≤ meet_step_sub e m) m
  rwa [atoms_cover_top, top_inf_eq, ite_eq_right hm] at this

theorem val_decomposition_probabilistic_independence_bounds (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S) : val S = ∑ m ∈ integer_interval_from_radius e, val (S ⊓ meet_step_sub e m) := by
  rw [← val_of_sup_is_sum _ fun m => inf_le_right, ← decompose_supported_element hS]

theorem supported_element_uniqueness (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S) (hT : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' T)
    (h : ∀ m ∈ integer_interval_from_radius e, S ⊓ meet_step_sub e m = T ⊓ meet_step_sub e m) : S = T := by
  rw [decompose_supported_element hS, decompose_supported_element hT]
  exact Finset.sup_congr rfl h

def lower_step_map (e : matrix_step_filtration_foundations.pair_with_step_bound M) (m : ℤ) : M.Sub Unit := ((integer_interval_from_radius e).erase m).sup (meet_step_sub e)

theorem atom_meet_complement_is_bot (e : matrix_step_filtration_foundations.pair_with_step_bound M) (m : ℤ) : meet_step_sub e m ⊓ lower_step_map e m = ⊥ := by
  rw [inf_comm, lower_step_map, meet_atom_isolate _ (fun _ => le_rfl), ite_eq_right (Finset.notMem_erase m _)]

theorem split_by_atom (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S) (m : ℤ) : S = (S ⊓ meet_step_sub e m) ⊔ (S ⊓ lower_step_map e m) := by
  refine le_antisymm ((decompose_supported_element hS).trans_le (Finset.sup_le fun m' hm' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne m' m with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finset.le_sup (Finset.mem_erase.2 ⟨ne, hm'⟩)))

theorem atom_preserves_relation {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' e.z) (hz' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' e.z') (m : ℤ) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' (meet_step_sub e m) := (h.equiv_congruent_sup_inf (hz _) (hz' _)).2

theorem complement_preserves_relation {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' e.z) (hz' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' e.z') (m : ℤ) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' (lower_step_map e m) := h.equiv_congruent_finset_sup _ fun m' _ => atom_preserves_relation h hz hz' m'

theorem evaluation_decomposition_probabilistic_independence_bounds (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S) {x : M.F} (hx : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels e.z e.z' x) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) x = ∑ m ∈ integer_interval_from_radius e, inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (S ⊓ meet_step_sub e m)) x := by
  simp only [step_function_structure_entropy_decomposition_determinant.meet_val_integral_formula]
  rw [← integral_finsetSum _ fun m _ => step_function_structure_entropy_decomposition_determinant.meet_val_integrable _ x]
  congr 1
  ext a
  rw [val_decomposition_probabilistic_independence_bounds (e.H_dominates_image.equiv_congruent_sup_inf hS (hx a)).2, val_decomposition_probabilistic_independence_bounds hS, Finset.sum_sub_distrib]
  simp only [inf_right_comm S]
  split_ifs <;> simp

theorem evaluation_agrees_on_meets {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) : inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) x = inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) y := by
  simp only [step_function_structure_entropy_decomposition_determinant.meet_val_integral_formula, inf_comm S, h]

end entropy_decomposition_determinant.probabilistic_independence_bounds
