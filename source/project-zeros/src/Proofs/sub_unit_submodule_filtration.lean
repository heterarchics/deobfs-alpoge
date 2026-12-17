module

public import Proofs.submodule_filtration_basis
public import Proofs.submodule_invariant_endomorphism
public import Proofs.submodule_lattice_operations

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {I : Type} [Fintype I]

def submodule_of_sub (S : M.Sub Unit) : Submodule K M.W := S.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem mem_constant_submodule_iff {S : M.Sub Unit} {w : M.W} : w ∈ submodule_of_sub S ↔ (fun _ : Unit => w) ∈ S.1 := Iff.rfl
theorem injective_order {S T : M.Sub Unit} (h : ∀ w ∈ submodule_of_sub S, w ∈ submodule_of_sub T) : S ≤ T := fun x hx => h (x ()) hx
theorem sub_le_implies_sub_le {S T : M.Sub Unit} (h : S ≤ T) {w : M.W} (hw : w ∈ submodule_of_sub S) : w ∈ submodule_of_sub T := h hw
theorem carrier_top_is_universal (w : M.W) : w ∈ submodule_of_sub (⊤ : M.Sub Unit) := Submodule.mem_top
theorem carrier_bot_iff_eq_zero {w : M.W} : w ∈ submodule_of_sub (⊥ : M.Sub Unit) ↔ w = 0 :=
  (Submodule.mem_bot K).trans ⟨fun h => congrFun h (), fun h => h ▸ rfl⟩
theorem mem_inf_sub_unit_to_submodule_iff {S T : M.Sub Unit} {w : M.W} : w ∈ submodule_of_sub (S ⊓ T) ↔ w ∈ submodule_of_sub S ∧ w ∈ submodule_of_sub T := Iff.rfl
theorem carrier_sup_iff_sum_decomposition {S T : M.Sub Unit} {w : M.W} :
    w ∈ submodule_of_sub (S ⊔ T) ↔ ∃ u ∈ submodule_of_sub S, ∃ v ∈ submodule_of_sub T, u + v = w := by
  refine ⟨fun hw => ?_, fun ⟨u, hu, v, boolean_component_weight, e⟩ => Submodule.mem_sup.2 ⟨_, hu, _, boolean_component_weight, e ▸ rfl⟩⟩
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hw
  exact ⟨y (), hy, z (), hz, congrFun e ()⟩
theorem carrier_finset_sup_le {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, submodule_of_sub (A j) ≤ T) : submodule_of_sub (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => submodule_of_sub S ≤ T) ?_ ?_ h
  · intro w hw; rw [carrier_bot_iff_eq_zero.1 hw]; exact T.zero_mem
  · intro S hS S' hS' w hw
    obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := carrier_sup_iff_sum_decomposition.1 hw; exact T.add_mem (hS hu) (hS' boolean_component_weight)
theorem pi_unit_id (S : M.Sub Unit) : singletons_iInf (fun _ : Unit => S) = S :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => (pi_mem_iff_forall _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem carrier_idempotent_mul_top_iff {u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hu : u * u = u) {w : M.W} :
    w ∈ submodule_of_sub (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism u ⊤) ↔ u.1 w = w := by
  refine ⟨fun ⟨x, _, e⟩ => ?_, fun h => ⟨fun _ => w, Submodule.mem_top, funext fun _ => h⟩⟩
  obtain rfl : u.1 (x ()) = w := congrFun e ()
  exact LinearMap.congr_fun (congrArg Subtype.val hu) _
macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
  Set.mem_compl_iff, Set.mem_univ, Pi.neg_apply, true_and] at *; omega))
structure orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition (M : finite_strict_complete_distance.{0} K) (I : Type) [Fintype I] where
  pr : I → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra
  idem : ∀ k, pr k * pr k = pr k
  main_inequality_decay : ∀ k l, k ≠ l → pr k * pr l = 0
  sum : ∑ k, pr k = 1

namespace orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
variable (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {A B : Set I} {w : M.W}
open Classical in
def P (A : Set I) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra := ∑ k, if k ∈ A then F.pr k else 0
def p (A : Set I) : M.W →ₗ[K] M.W := (F.P A).1
def E (A : Set I) : M.Sub Unit := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (F.P A) ⊤
theorem P_mul_eq_P_inter (A B : Set I) : F.P A * F.P B = F.P (A ∩ B) := by
  classical
  simp only [P, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.main_inequality_decay, hl]) (by simp)]
  split_ifs <;> simp_all [F.idem]
theorem measure_of_universe_is_one_central_idempotent_projection : F.P Set.univ = 1 := by simp [P, F.sum]
theorem measure_of_empty_set_is_zero : F.P ∅ = 0 := by simp [P]
theorem P_split_complement (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  classical
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp_all
theorem P_finite_partition_sum {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ A <;> simp [hk, Finset.sum_ite_eq]
theorem p_composition_eq_inter (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w := by
  rw [p, p, p, ← P_mul_eq_P_inter]; rfl
theorem central_proj_univ (w : M.W) : F.p Set.univ w = w := by rw [p, measure_of_universe_is_one_central_idempotent_projection]; rfl
theorem central_proj_empty (w : M.W) : F.p ∅ w = 0 := by rw [p, measure_of_empty_set_is_zero]; rfl
theorem p_split_complement (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w := by
  rw [p, p, p, ← F.P_split_complement A B]; rfl
theorem p_finite_partition_sum {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have e := F.P_finite_partition_sum h (Finset.univ.image h) A
  rw [show A ∩ {k | h k ∈ Finset.univ.image h} = A by ext; simp] at e
  simp only [p, ← e, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
theorem mem_E_iff_fixed_point : w ∈ submodule_of_sub (F.E A) ↔ F.p A w = w :=
  carrier_idempotent_mul_top_iff (by rw [P_mul_eq_P_inter, Set.inter_self])
theorem p_mem_E (A : Set I) (w : M.W) : F.p A w ∈ submodule_of_sub (F.E A) :=
  F.mem_E_iff_fixed_point.2 (by rw [p_composition_eq_inter, Set.inter_self])
variable {F}
private theorem p_restrict_on_E (hw : w ∈ submodule_of_sub (F.E A)) : F.p B w = F.p (B ∩ A) w := by
  rw [← F.p_composition_eq_inter, F.mem_E_iff_fixed_point.1 hw]
theorem p_agree_on_E_when_agree_on_A (hw : w ∈ submodule_of_sub (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') :
    F.p B w = F.p B' w := by
  rw [p_restrict_on_E hw, p_restrict_on_E (B := B') hw, show B ∩ A = B' ∩ A from Set.ext fun k =>
    ⟨fun ⟨h1, h2⟩ => ⟨(h k h2).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h k h2).2 h1, h2⟩⟩]
theorem projection_zero_on_disjoint (hw : w ∈ submodule_of_sub (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 := by
  rw [p_agree_on_E_when_agree_on_A hw (B' := ∅) fun k hk => iff_false_intro (h k hk), F.central_proj_empty]
theorem projection_identity_on_subset (hw : w ∈ submodule_of_sub (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w := by
  rw [p_agree_on_E_when_agree_on_A hw (B' := Set.univ) fun k hk => iff_true_intro (h k hk), F.central_proj_univ]
theorem E_monotone (h : A ⊆ B) : F.E A ≤ F.E B :=
  injective_order fun _ hw => F.mem_E_iff_fixed_point.2 (projection_identity_on_subset hw fun _ hk => h hk)
theorem projection_range_preservation (hw : w ∈ submodule_of_sub (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) :
    F.p B w ∈ submodule_of_sub (F.E C) := by
  rw [F.mem_E_iff_fixed_point, F.p_composition_eq_inter, p_restrict_on_E hw, p_restrict_on_E (B := B) hw, show C ∩ B ∩ A = B ∩ A from Set.ext fun k =>
    ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h k h2 h1, h1⟩, h2⟩⟩]
theorem projection_zero_membership (hw : w ∈ submodule_of_sub (F.E A)) (h0 : F.p B w = 0) {C : Set I}
    (h : ∀ k ∈ A, k ∉ B → k ∈ C) : w ∈ submodule_of_sub (F.E C) := by
  have e : F.p Bᶜ w = w := by
    have := F.p_split_complement Set.univ B w
    rwa [Set.univ_inter, Set.univ_inter, h0, zero_add, F.central_proj_univ] at this
  rw [F.mem_E_iff_fixed_point, ← e, F.p_composition_eq_inter]
  exact p_agree_on_E_when_agree_on_A hw fun k hk => ⟨fun h' => h'.2, fun h' => ⟨h k hk h', h'⟩⟩
variable (F)
theorem E_univ_eq_top : F.E Set.univ = ⊤ := by rw [E, measure_of_universe_is_one_central_idempotent_projection, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_one]
theorem E_empty_eq_bot : F.E ∅ = ⊥ := by rw [E, measure_of_empty_set_is_zero, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_zero]
theorem E_inter_eq_inf (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B := by
  refine le_antisymm (le_inf (E_monotone Set.inter_subset_left) (E_monotone Set.inter_subset_right)) ?_
  refine injective_order fun w hw => F.mem_E_iff_fixed_point.2 ?_
  rw [← F.p_composition_eq_inter, F.mem_E_iff_fixed_point.1 (mem_inf_sub_unit_to_submodule_iff.1 hw).2, F.mem_E_iff_fixed_point.1 (mem_inf_sub_unit_to_submodule_iff.1 hw).1]
theorem E_union_eq_sup (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (injective_order fun w hw => carrier_sup_iff_sum_decomposition.2 ⟨_, projection_range_preservation hw fun k _ h => h.2, _,
    projection_range_preservation hw fun k hk h => hk.resolve_left h.2, (F.p_split_complement _ A w).trans (F.mem_E_iff_fixed_point.1 hw)⟩)
    (sup_le (E_monotone Set.subset_union_left) (E_monotone Set.subset_union_right))
theorem closure_full_set_is_top (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, E_univ_eq_top]
theorem closure_empty_set_is_bot (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, E_empty_eq_bot]
theorem closure_compl_is_complement (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← E_inter_eq_inf, Set.inter_compl_self, E_empty_eq_bot]),
    codisjoint_iff.2 (by rw [← E_union_eq_sup, Set.union_compl_self, E_univ_eq_top])⟩
theorem closure_modular_pair (A B : Set I) : tensor_rank_existence (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [tensor_rank_existence, ← E_inter_eq_inf, ← E_inter_eq_inf, ← E_union_eq_sup, Set.inter_union_compl]
theorem val_union_subadditive_central_idempotent_projection_3 (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [E_union_eq_sup, ← valued_lattice.val_add_modular]; linarith [valued_complete_lattice.val_nonneg_orthogonal_pair_lattice_steps_3 (F.E A ⊓ F.E B)]
theorem val_complement_subtraction (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have e := valued_lattice.val_add_modular (F.E B) (F.E (A ∩ Bᶜ))
  have u : B ∪ A ∩ Bᶜ = A := Set.union_diff_cancel h
  rw [← E_union_eq_sup, ← E_inter_eq_inf, F.closure_empty_set_is_bot (A := B ∩ (A ∩ Bᶜ)) fun k hk => hk.2.2 hk.1,
    valued_complete_lattice.val_bot, u] at e
  linarith
theorem E_le_of_singletons_le {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine injective_order fun w hw => ?_
  rw [← F.mem_E_iff_fixed_point.1 hw, ← F.p_finite_partition_sum id A w]
  refine Submodule.sum_mem _ fun m _ => sub_le_implies_sub_le ?_ (F.p_mem_E _ w)
  by_cases hm : m ∈ A
  · exact (E_monotone fun k hk => hk.2).trans (h m hm)
  · exact (F.closure_empty_set_is_bot (A := A ∩ {k | id k = m}) fun k ⟨h1, h2⟩ => hm (h2 ▸ h1)).trans_le bot_le
private theorem E_eq_iSup_singletons (A : Set I) : F.E A = ⨆ k ∈ Finset.univ, ⨆ _ : k ∈ A, F.E {k} :=
  le_antisymm (F.E_le_of_singletons_le fun k hk => le_iSup₂_of_le k (Finset.mem_univ k) (le_iSup_of_le hk le_rfl))
    (iSup₂_le fun _ _ => iSup_le fun hk => E_monotone (Set.singleton_subset_iff.2 hk))

def homogeneous_eval_membership_relation (c : matrix_step_filtration_foundations.pair_with_step_bound M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}
theorem read_unit_is_measurable_or_integrable {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    step_function_props fun a : ℝ => F.E {k | a ≤ f k} := by
  rw [show (fun a : ℝ => F.E {k | a ≤ f k}) = _ from funext fun a => F.E_eq_iSup_singletons _]
  exact step_function_structure_entropy_decomposition_determinant.shifted_family_is_valid _ _ _ (by simpa [E_univ_eq_top] using (F.E_eq_iSup_singletons Set.univ).symm)
theorem sublevel_filter_is_step_function_at_bound_R {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    is_step_function_matrix_step_filtration_foundations (F.read_unit_is_measurable_or_integrable hf).to_module_map R := by
  refine ⟨fun a => ?_, F.closure_full_set_is_top fun k => ?_, F.closure_empty_set_is_bot fun k => ?_⟩
  · simp only [step_function_props.step_eval_eq, Int.cast_le, Int.ceil_le]
  · simp only [Set.mem_ofPred_eq]; exact_mod_cast (abs_le.1 (hf k)).1
  · simp only [Set.mem_ofPred_eq, not_le]
    exact_mod_cast Int.lt_add_one_of_le (abs_le.1 (hf k)).2
theorem tov_nonempty {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) :
    ∃ c : matrix_step_filtration_foundations.pair_with_step_bound M, c.R = R ∧ F.homogeneous_eval_membership_relation c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => (abs_neg (f k)).trans_le (hf k)
  refine ⟨⟨(F.read_unit_is_measurable_or_integrable hf).to_module_map, (F.read_unit_is_measurable_or_integrable hf').to_module_map, R, ?_, F.sublevel_filter_is_step_function_at_bound_R hf⟩, rfl,
    fun a => ⟨rfl, by simp⟩⟩
  refine step_function_structure_entropy_decomposition_determinant.neg_relation_dense_criterion ((Set.countable_range (Int.cast : ℤ → ℝ)).dense_compl ℝ) fun a ha => ?_
  have e : {k | -a ≤ ((-f) k : ℝ)} = {k | a ≤ (f k : ℝ)}ᶜ := Set.ext fun k => by
    simp only [Pi.neg_apply, Int.cast_neg, neg_le_neg_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
      not_le]
    exact (le_iff_lt_or_eq).trans (or_iff_left fun e => ha ⟨f k, e⟩)
  show IsCompl (F.E {k | a ≤ (f k : ℝ)}) (F.E {k | -a ≤ ((-f) k : ℝ)})
  rw [e]; exact F.closure_compl_is_complement _
theorem inverse_error_bounded (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  refine ⟨∑ k, (f k).natAbs, fun k => ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.single_le_sum (f := fun k => (f k).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)
theorem integer_seq_has_cover (f : I → ℤ) : ∃ c : matrix_step_filtration_foundations.pair_with_step_bound M, F.homogeneous_eval_membership_relation c f := by
  obtain ⟨R, hR⟩ := inverse_error_bounded f
  exact (F.tov_nonempty hR).imp fun _ h => h.2
end orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
