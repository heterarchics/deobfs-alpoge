module

public import Proofs.basis_transform_filtration
public import Proofs.submodule_invariance
public import Proofs.submodule_lattice_basic

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {I : Type} [Fintype I]

def submodule_of_sub (S : M.Sub Unit) : Submodule K M.W := S.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_constant_submodule_iff {S : M.Sub Unit} {w : M.W} : w ∈ submodule_of_sub S ↔ (fun _ : Unit => w) ∈ S.1 := Iff.rfl
theorem submodule_le_imp_sub_le {S T : M.Sub Unit} (h : ∀ w ∈ submodule_of_sub S, w ∈ submodule_of_sub T) : S ≤ T := fun x hx => h (x ()) hx
theorem sub_unit_le_implies_mem {S T : M.Sub Unit} (h : S ≤ T) {w : M.W} (hw : w ∈ submodule_of_sub S) : w ∈ submodule_of_sub T := h hw
theorem mem_top_iff_x (w : M.W) : w ∈ submodule_of_sub (⊤ : M.Sub Unit) := trivial
theorem mem_bot_sub_unit_to_submodule_iff {w : M.W} : w ∈ submodule_of_sub (⊥ : M.Sub Unit) ↔ w = 0 :=
  ⟨fun h => congrFun (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.1 h) (), fun h => matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.2 (funext fun _ => h)⟩
theorem mem_inf_iff_mem_both {S T : M.Sub Unit} {w : M.W} : w ∈ submodule_of_sub (S ⊓ T) ↔ w ∈ submodule_of_sub S ∧ w ∈ submodule_of_sub T := Iff.rfl
theorem mem_sup_sub_unit_to_submodule_iff {S T : M.Sub Unit} {w : M.W} : w ∈ submodule_of_sub (S ⊔ T) ↔ ∃ u ∈ submodule_of_sub S, ∃ v ∈ submodule_of_sub T, u + v = w := by
  refine ⟨fun h => ?_, fun ⟨u, hu, v, boolean_component_weight, e⟩ => matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_sup_mem_iff.2 ⟨_, hu, _, boolean_component_weight, funext fun _ => e⟩⟩
  obtain ⟨u, hu, v, boolean_component_weight, e⟩ := matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_sup_mem_iff.1 h
  exact ⟨u (), hu, v (), boolean_component_weight, congrFun e ()⟩
theorem finset_sup_sub_unit_to_submodule_le {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, submodule_of_sub (A j) ≤ T) : submodule_of_sub (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S => submodule_of_sub S ≤ T) (fun w hw => ?_) (fun S hS S' hS' w hw => ?_) h
  · rw [mem_bot_sub_unit_to_submodule_iff.1 hw]; exact T.zero_mem
  · obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := mem_sup_sub_unit_to_submodule_iff.1 hw
    exact T.add_mem (hS hu) (hS' boolean_component_weight)
theorem pi_unit_const (S : M.Sub Unit) : singletons_iInf (fun _ : Unit => S) = S :=
  matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => (pi_sub_mem_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem mem_idempotent_sub_unit_iff {u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hu : u * u = u) {w : M.W} :
    w ∈ submodule_of_sub (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo u ⊤) ↔ u.1 w = w := by
  have idem : ∀ w, u.1 (u.1 w) = u.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hu) w
  refine ⟨?_, fun h => ⟨fun _ => w, trivial, funext fun _ => h⟩⟩
  rintro ⟨x, -, e⟩
  rw [← show u.1 (x ()) = w from congrFun e (), idem]

macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
  Set.mem_univ, Pi.neg_apply, true_and] at *; omega))

structure orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition (M : finite_strict_complete_distance.{0} K) (I : Type) [Fintype I] where
  pr : I → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  idem : ∀ k, pr k * pr k = pr k
  greedy_orthogonal_outside : ∀ k l, k ≠ l → pr k * pr l = 0
  sum : ∑ k, pr k = 1

namespace orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
variable (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {A B : Set I} {w : M.W}
open Classical in
def P (A : Set I) : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := ∑ k, if k ∈ A then F.pr k else 0
def p (A : Set I) : M.W →ₗ[K] M.W := (F.P A).1
def E (A : Set I) : M.Sub Unit := matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo (F.P A) ⊤

theorem central_idempotent_mul (A B : Set I) : F.P A * F.P B = F.P (A ∩ B) := by
  classical
  simp only [P, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.greedy_orthogonal_outside k l hl.symm]) (by simp)]
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB, F.idem]
theorem measure_of_universe_is_one_central_idempotent_projection : F.P Set.univ = 1 := by simp [P, F.sum]
theorem measure_of_empty_set_is_zero : F.P ∅ = 0 := by simp [P]
theorem central_idempotent_split (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB]
theorem central_idempotent_finite_partition {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> simp [hA]

theorem central_proj_compose (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.central_idempotent_mul A B)) w
theorem central_proj_univ (w : M.W) : F.p Set.univ w = w := by rw [p, measure_of_universe_is_one_central_idempotent_projection]; rfl
theorem central_proj_empty (w : M.W) : F.p ∅ w = 0 := by rw [p, measure_of_empty_set_is_zero]; rfl
theorem central_proj_split (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.central_idempotent_split A B)) w
theorem central_proj_partition {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have := LinearMap.congr_fun (congrArg Subtype.val (F.central_idempotent_finite_partition h (Finset.univ.image h) A)) w
  simpa [p] using this
theorem mem_submodule_iff_fixed : w ∈ submodule_of_sub (F.E A) ↔ F.p A w = w := mem_idempotent_sub_unit_iff (by rw [central_idempotent_mul, Set.inter_self])
theorem proj_mem_submodule (A : Set I) (w : M.W) : F.p A w ∈ submodule_of_sub (F.E A) := by rw [mem_submodule_iff_fixed, central_proj_compose, Set.inter_self]
variable {F}
theorem proj_agree_on_submodule (hw : w ∈ submodule_of_sub (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') : F.p B w = F.p B' w := by
  rw [← F.mem_submodule_iff_fixed.1 hw, central_proj_compose, central_proj_compose]
  congr 2
  ext k
  exact and_congr_left (h k)
theorem proj_zero_on_disjoint (hw : w ∈ submodule_of_sub (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 :=
  (proj_agree_on_submodule hw fun k hk => iff_of_false (h k hk) (Set.notMem_empty k)).trans (F.central_proj_empty w)
theorem proj_id_on_contained (hw : w ∈ submodule_of_sub (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w :=
  (proj_agree_on_submodule hw fun k hk => iff_of_true (h k hk) hk).trans (F.mem_submodule_iff_fixed.1 hw)
theorem closure_monotone_central_idempotent_projection (h : A ⊆ B) : F.E A ≤ F.E B := submodule_le_imp_sub_le fun _ hw => F.mem_submodule_iff_fixed.2 (proj_id_on_contained hw h)
theorem proj_mem_closure_of_transfer (hw : w ∈ submodule_of_sub (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) : F.p B w ∈ submodule_of_sub (F.E C) := by
  rw [← F.mem_submodule_iff_fixed.1 hw, central_proj_compose]
  exact sub_unit_le_implies_mem (closure_monotone_central_idempotent_projection fun _ hl => h _ hl.2 hl.1) (F.proj_mem_submodule _ w)
theorem proj_zero_implies_mem_closure (hw : w ∈ submodule_of_sub (F.E A)) (h0 : F.p B w = 0) {C : Set I} (h : ∀ k ∈ A, k ∉ B → k ∈ C) :
    w ∈ submodule_of_sub (F.E C) := by
  have e := F.central_proj_split Set.univ B w
  rw [Set.univ_inter, Set.univ_inter, h0, zero_add, central_proj_univ] at e
  exact e ▸ proj_mem_closure_of_transfer hw h
variable (F)
theorem closure_univ_is_top : F.E Set.univ = ⊤ := top_unique (submodule_le_imp_sub_le fun w _ => F.mem_submodule_iff_fixed.2 (F.central_proj_univ w))
theorem closure_empty_is_bot : F.E ∅ = ⊥ := bot_unique (submodule_le_imp_sub_le fun w hw => mem_bot_sub_unit_to_submodule_iff.2 ((F.mem_submodule_iff_fixed.1 hw).symm.trans (F.central_proj_empty w)))
theorem closure_inter_eq_inf (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B :=
  le_antisymm (le_inf (closure_monotone_central_idempotent_projection Set.inter_subset_left) (closure_monotone_central_idempotent_projection Set.inter_subset_right))
    (submodule_le_imp_sub_le fun w hw => by rw [mem_submodule_iff_fixed, ← central_proj_compose, F.mem_submodule_iff_fixed.1 hw.2, F.mem_submodule_iff_fixed.1 hw.1])
theorem closure_union_eq_sup (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (submodule_le_imp_sub_le fun w hw => ?_)
    (sup_le (closure_monotone_central_idempotent_projection Set.subset_union_left) (closure_monotone_central_idempotent_projection Set.subset_union_right))
  refine mem_sup_sub_unit_to_submodule_iff.2 ⟨_, proj_mem_closure_of_transfer hw (B := Set.univ ∩ A) fun k _ h => h.2,
    _, proj_mem_closure_of_transfer hw (B := Set.univ ∩ Aᶜ) fun k hk h => hk.resolve_left h.2, ?_⟩
  rw [central_proj_split, central_proj_univ]
theorem closure_full_set_is_top (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, closure_univ_is_top]
theorem closure_empty_set_is_bot (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, closure_empty_is_bot]
theorem closure_compl_is_complement (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← closure_inter_eq_inf, Set.inter_compl_self, closure_empty_is_bot]),
    codisjoint_iff.2 (by rw [← closure_union_eq_sup, Set.union_compl_self, closure_univ_is_top])⟩
theorem closure_modular_pair (A B : Set I) : bounded_orbit_point (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [bounded_orbit_point, ← closure_inter_eq_inf, ← closure_inter_eq_inf, ← closure_union_eq_sup, Set.inter_union_compl]
theorem val_union_subadditive_central_idempotent_projection_2 (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [closure_union_eq_sup]
  linarith [valued_lattice.val_add_lattice (F.E A) (F.E B), valued_complete_lattice.padic_val_nonneg_from_norm_bound (F.E A ⊓ F.E B)]
theorem val_diff_subtractive (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have := valued_lattice.val_add_lattice (F.E (A ∩ Bᶜ)) (F.E B)
  rw [← closure_union_eq_sup, ← closure_inter_eq_inf, F.closure_empty_set_is_bot (A := _ ∩ B) (fun k hk => hk.1.2 hk.2), valued_complete_lattice.val_bot,
    show A ∩ Bᶜ ∪ B = A by ext k; have := @h k; simp; tauto] at this
  linarith
theorem closure_le_of_singletons {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine submodule_le_imp_sub_le fun w hw => ?_
  rw [← F.mem_submodule_iff_fixed.1 hw, ← F.central_proj_partition id]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k ∈ A
  · exact sub_unit_le_implies_mem ((closure_monotone_central_idempotent_projection fun l hl => hl.2).trans (h k hk)) (F.proj_mem_submodule _ w)
  · rw [Set.eq_empty_of_forall_notMem (s := A ∩ {l | id l = k}) fun l hl => hk ((show l = k from hl.2) ▸ hl.1), central_proj_empty]
    exact Submodule.zero_mem _

def homogeneous_eval_membership_relation (c : matrix_step_filtration_foundations.pair_with_step_bound M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}

theorem read_unit_antitone_structured {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : step_function_props fun a : ℝ => F.E {k | a ≤ f k} := by
  refine step_function_props.bounded_monotone_is_lipschitz (fun a b h => closure_monotone_central_idempotent_projection fun k hk => h.trans hk) (fun a => ?_) ⟨-R, F.closure_full_set_is_top fun k => ?_⟩
    ⟨R + 1, F.closure_empty_set_is_bot fun k hk => ?_⟩
  · refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => congrArg F.E (Set.ext fun k => ?_)⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [Set.mem_ofPred_eq, ← Int.ceil_le, this]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem step_fn_of_upper_set_bounded {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : is_step_function_matrix_step_filtration_foundations (F.read_unit_antitone_structured hf).to_module_map R := by
  refine ⟨fun a => congrArg F.E (Set.ext fun k => ?_), F.closure_full_set_is_top fun k => ?_, F.closure_empty_set_is_bot fun k hk => ?_⟩
  · simp only [Set.mem_ofPred_eq, Int.cast_le, Int.ceil_le]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem Lp_has_measurable_rep {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : ∃ c : matrix_step_filtration_foundations.pair_with_step_bound M, c.R = R ∧ F.homogeneous_eval_membership_relation c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => by simpa using hf k
  refine ⟨⟨_, (F.read_unit_antitone_structured hf').to_module_map, R, ?_, F.step_fn_of_upper_set_bounded hf⟩, rfl, fun a => ⟨rfl, by simp⟩⟩
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [((F.step_fn_of_upper_set_bounded hf).box (F.step_fn_of_upper_set_bounded hf')).1, (F.step_fn_of_upper_set_bounded hf).add_step (F.step_fn_of_upper_set_bounded hf'),
    step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  simp only [step_function_props.smul_step_commutes, ← closure_inter_eq_inf]
  split_ifs with ha
  · refine top_unique (F.closure_univ_is_top ▸ F.closure_le_of_singletons fun k _ => le_iSup_of_le (f k) (closure_monotone_central_idempotent_projection ?_))
    rintro l rfl
    have : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply]
    omega
  · refine bot_unique (iSup_le fun n => (F.closure_empty_set_is_bot fun k hk => ?_).le)
    have : 0 < ⌈a⌉ := Int.ceil_pos.2 (not_le.1 ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply] at hk
    omega
theorem uniform_bound_exists_multivariable_power_series_bounds (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun k => (f k).natAbs).bddAbove
  exact ⟨b, fun k => by rw [← Int.natCast_natAbs]; exact_mod_cast hb ⟨k, rfl⟩⟩
theorem exists_chain_representing_any_f (f : I → ℤ) : ∃ c : matrix_step_filtration_foundations.pair_with_step_bound M, F.homogeneous_eval_membership_relation c f :=
  (uniform_bound_exists_multivariable_power_series_bounds f).elim fun _ h => (F.Lp_has_measurable_rep h).imp fun _ => And.right
end orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
