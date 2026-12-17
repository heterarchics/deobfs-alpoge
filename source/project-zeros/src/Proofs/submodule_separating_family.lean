module

public import Proofs.valuation_independence_bounds
public import Proofs.sub_unit_predicate_lattice
public import Proofs.submodule_invariant_endomorphism

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (e : matrix_step_filtration_foundations.pair_with_step_bound M) {S T : M.Sub Unit}

def integer_interval_from_radius (e : matrix_step_filtration_foundations.pair_with_step_bound M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem sup_submodule_bound (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).sub_map_by_endomorphism u ≤ T) : matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism u (s.sup A) ≤ T :=
  (matroid_structure_entropy_decomposition_determinant_4.Sub.gc_map_comap_algEndo u).l_le (Finset.sup_le fun m hm => (matroid_structure_entropy_decomposition_determinant_4.Sub.gc_map_comap_algEndo u).le_u (h m hm))

private theorem span_implies {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hf : f * f = f) {x : Unit → M.W}
    (hx : x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism f (⊤ : M.Sub Unit)).1) : (fun i => f.1 (x i)) = x := by
  obtain ⟨y, -, rfl⟩ := hx
  exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val hf) (y i)

private theorem exists_pi_witness : ∃ π : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra,
    (∀ m (S : M.Sub Unit), S ⊓ rep_level_set e m ≤ S.sub_map_by_endomorphism (π m)) ∧
    (∀ m (S : M.Sub Unit), S.sub_map_by_endomorphism (π m) ≤ rep_level_set e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ rep_level_set e m → S.sub_map_by_endomorphism (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ rep_level_set e m' → S.sub_map_by_endomorphism (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (integer_interval_from_radius e).sup fun m => S.sub_map_by_endomorphism (π m)) ∧
    ∀ S : M.Sub Unit, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S ↔ ∀ m, S.sub_map_by_endomorphism (π m) ≤ S := by
  obtain ⟨π, idem, main_inequality_decay, sum, g_S_bound, -, -, transitive_via⟩ := e.idempotent_step_decomposition
  have mapped_sub : ∀ m, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (π m) ⊤ = rep_level_set e m := g_S_bound
  have mem : ∀ m x, x ∈ (rep_level_set e m).1 → x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (π m) (⊤ : M.Sub Unit)).1 :=
    fun m x hx => by rwa [mapped_sub]
  refine ⟨π, fun m S x hx => ⟨x, hx.1, span_implies (idem m) (mem m x hx.2)⟩,
    fun m S => (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ le_top).trans (mapped_sub m).le, fun m S hS => ?_,
    fun m m' S hmm hS => ?_, fun S => ?_, transitive_via⟩
  · rintro _ ⟨x, hx, rfl⟩
    show (fun i => (π m).1 (x i)) ∈ S.1
    rwa [span_implies (idem m) (mem m x (hS hx))]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, -, rfl⟩ := mem m' x (hS hx)
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.2 (funext fun i => ?_)
    exact LinearMap.congr_fun (congrArg Subtype.val (main_inequality_decay m m' hmm)) (y i)
  · have key (s : Finset ℤ) : S.sub_map_by_endomorphism (∑ m ∈ s, π m) ≤ s.sup fun m => S.sub_map_by_endomorphism (π m) := by
      induction s using Finset.induction_on with
      | empty => simp [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sup_insert]
        exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_add_le _ _ S).trans (sup_le_sup_left ih _)
    simpa only [show ∑ m ∈ integer_interval_from_radius e, π m = 1 from sum, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_one] using key (integer_interval_from_radius e)

variable {e}
theorem characterized_submodule_decomposition (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S) :
    S = (integer_interval_from_radius e).sup fun m => S ⊓ rep_level_set e m := by
  obtain ⟨π, -, g_S_bound, -, -, cover, transitive_via⟩ := exists_pi_witness e
  exact le_antisymm ((cover S).trans (Finset.sup_mono_fun fun m _ => le_inf ((transitive_via S).1 hS m)
    (g_S_bound m S))) (Finset.sup_le fun m _ => inf_le_left)

section cone_module_product_expansion
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ rep_level_set e m)
include hA
theorem sup_infimum_intersection (m : ℤ) : s.sup A ⊓ rep_level_set e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, sub, -, self, main_inequality_decay, -, -⟩ := exists_pi_witness e
  refine le_antisymm ((sub m _).trans (sup_submodule_bound _ s fun k hk => ?_)) ?_
  · by_cases final_assembly_result : k = m
    · subst final_assembly_result; simpa only [hk, ↓reduceIte] using self k _ (hA k)
    · exact (main_inequality_decay m k _ (Ne.symm final_assembly_result) (hA k)).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem each_component_satisfies_characterization (m : ℤ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' (A m) := by
  obtain ⟨π, -, -, self, main_inequality_decay, -, transitive_via⟩ := exists_pi_witness e
  refine (transitive_via _).2 fun k => ?_
  by_cases final_assembly_result : k = m
  · exact final_assembly_result ▸ self k _ (hA k)
  · exact (main_inequality_decay k m _ final_assembly_result (hA m)).trans bot_le

theorem sup_is_supported : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' (s.sup A) :=
  e.top_relation.disjoint_implies_sup_predicate s fun m _ => each_component_satisfies_characterization hA m

theorem sup_val_eq_sum : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => simp [valued_complete_lattice.val_bot]
  | insert a s ha ih =>
    have meet : A a ⊓ s.sup A = ⊥ := le_bot_iff.1 <| (le_inf inf_le_right
      (inf_le_left.trans (hA a))).trans_eq (by simpa [ha] using sup_infimum_intersection s hA a)
    have := valued_lattice.val_add_modular (A a) (s.sup A)
    rw [meet, valued_complete_lattice.val_bot] at this
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih]
    linarith

end cone_module_product_expansion

theorem atoms_cover_top (e : matrix_step_filtration_foundations.pair_with_step_bound M) : (integer_interval_from_radius e).sup (rep_level_set e) = ⊤ := by
  simpa using (characterized_submodule_decomposition e.top_relation.disjoint_implies_top_le).symm

theorem proj_eq_bot_outside_support {m : ℤ} (hm : m ∉ integer_interval_from_radius e) : rep_level_set e m = ⊥ := by
  simpa [atoms_cover_top, hm] using sup_infimum_intersection (integer_interval_from_radius e) (fun k => le_refl (rep_level_set e k)) m

theorem val_eq_sum_proj_meets (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S) :
    val S = ∑ m ∈ integer_interval_from_radius e, val (S ⊓ rep_level_set e m) :=
  (congrArg val (characterized_submodule_decomposition hS)).trans (sup_val_eq_sum _ fun m => inf_le_right)

theorem eq_of_meets_eq_on_support (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S) (hT : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' T)
    (h : ∀ m ∈ integer_interval_from_radius e, S ⊓ rep_level_set e m = T ⊓ rep_level_set e m) : S = T :=
  (characterized_submodule_decomposition hS).trans ((Finset.sup_congr rfl h).trans (characterized_submodule_decomposition hT).symm)

def shift_erase (e : matrix_step_filtration_foundations.pair_with_step_bound M) (m : ℤ) : M.Sub Unit := ((integer_interval_from_radius e).erase m).sup (rep_level_set e)

theorem proj_meet_compl_eq_bot (e : matrix_step_filtration_foundations.pair_with_step_bound M) (m : ℤ) : rep_level_set e m ⊓ shift_erase e m = ⊥ := by
  simpa [shift_erase, inf_comm] using sup_infimum_intersection ((integer_interval_from_radius e).erase m) (fun k => le_refl (rep_level_set e k)) m

theorem eq_join_proj_compl_proj (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S) (m : ℤ) :
    S = (S ⊓ rep_level_set e m) ⊔ (S ⊓ shift_erase e m) := by
  refine le_antisymm ((characterized_submodule_decomposition hS).le.trans (Finset.sup_le fun k hk => ?_))
    (sup_le inf_le_left inf_le_left)
  by_cases final_assembly_result : k = m
  · exact final_assembly_result ▸ le_sup_left
  · exact (inf_le_inf_left S (Finset.le_sup (f := rep_level_set e) (Finset.mem_erase.2 ⟨final_assembly_result, hk⟩))).trans
      le_sup_right

theorem proj_in_interval {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' e.z)
    (hz' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' e.z') (m : ℤ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' (rep_level_set e m) :=
  (h.closed_under_sup_and_inf (hz _) (hz' _)).2

theorem compl_proj_in_interval {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' e.z)
    (hz' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' e.z') (m : ℤ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' (shift_erase e m) :=
  h.disjoint_implies_sup_predicate _ fun k _ => proj_in_interval h hz hz' k

theorem eval_eq_sum_proj_evals (hS : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S) {x : M.F} (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' x) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) x = ∑ m ∈ integer_interval_from_radius e, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (S ⊓ rep_level_set e m)) x := by
  simp only [step_function_structure_entropy_decomposition_determinant.inner_product_step_of_set]
  rw [← integral_finsetSum _ fun m _ => step_function_structure_entropy_decomposition_determinant.lattice_meet_integrable _ _]
  congr 1 with a
  rw [Finset.sum_sub_distrib, val_eq_sum_proj_meets (e.top_relation.closed_under_sup_and_inf hS (hx a)).2]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => by rw [inf_right_comm]
  · split_ifs
    exacts [val_eq_sum_proj_meets hS, Finset.sum_const_zero.symm]

theorem eval_congruence_on_meets {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) x = inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) y := by
  simp only [step_function_structure_entropy_decomposition_determinant.inner_product_step_of_set, inf_comm S, h]

end entropy_decomposition_determinant.probabilistic_independence_bounds
