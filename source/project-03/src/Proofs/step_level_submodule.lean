module

public import Proofs.sub_unit_submodule_filtration
public import Proofs.modular_lattice_step_metric

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {I : Type} [Fintype I]

namespace orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
variable (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) {f g h : I → ℤ} {Y Z : M.Sub Unit} {A B : Set I}
def color_indicator (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) : M.Sub Unit :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
def full_step_window_sub (f : I → ℤ) (Z : M.Sub Unit) : M.Sub Unit := ⨆ n, F.color_indicator f Z n
def common_fixed_set (h : I → ℤ) (Z : M.Sub Unit) : Prop := ∀ m, ∀ w ∈ submodule_of_sub Z, F.p {k | h k = m} w ∈ submodule_of_sub Z

variable {F}
theorem homogeneous_eval_membership_relation.hensel_derivative_val_one_factorization {c : matrix_step_filtration_foundations.pair_with_step_bound M} (hc : F.homogeneous_eval_membership_relation c f) (n : ℤ) : c.z.step n = F.E {k | n ≤ f k} := by
  simp only [(hc n).1, Int.cast_le]
theorem homogeneous_eval_membership_relation.chain_backward_step_eq_level_set {c : matrix_step_filtration_foundations.pair_with_step_bound M} (hc : F.homogeneous_eval_membership_relation c f) (n : ℤ) : c.z'.step (-n) = F.E {k | f k ≤ n} := by
  simp only [(hc (-n)).2, neg_le_neg_iff, Int.cast_le]
theorem homogeneous_eval_membership_relation.pair_filter_map {c : matrix_step_filtration_foundations.pair_with_step_bound M} (hc : F.homogeneous_eval_membership_relation c f) (Z : M.Sub Unit) : c.pair_filter_map Unit Z = F.full_step_window_sub f Z := by
  refine iSup_congr fun n => ?_
  rw [pi_unit_const, pi_unit_const, pi_unit_const, hc.hensel_derivative_val_one_factorization, hc.chain_backward_step_eq_level_set, ← Int.cast_one, ← Int.cast_add, hc.hensel_derivative_val_one_factorization]
  rfl
theorem homogeneous_eval_membership_relation.eq {c c' : matrix_step_filtration_foundations.pair_with_step_bound M} (hc : F.homogeneous_eval_membership_relation c f) (hc' : F.homogeneous_eval_membership_relation c' f) : c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (hc' a).1.trans (hc a).1.symm), step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem sup_step_monotone (f : I → ℤ) : Monotone (F.full_step_window_sub f) := by
  obtain ⟨c, hc⟩ := F.exists_chain_representing_any_f f
  simpa only [← funext hc.pair_filter_map] using c.pair_filter_map_monotone Unit
theorem val_of_sort_preserved (f : I → ℤ) (Z : M.Sub Unit) : val (F.full_step_window_sub f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.exists_chain_representing_any_f f
  exact hc.pair_filter_map Z ▸ c.pair_filter_map_preserves_measure Unit Z
theorem diameter_nonexpansive (f : I → ℤ) (Y Z : M.Sub Unit) : valued_lattice.join_meet_val_diff (F.full_step_window_sub f Y) (F.full_step_window_sub f Z) ≤ valued_lattice.join_meet_val_diff Y Z :=
  valued_lattice.sub_map_distance_le (F.sup_step_monotone f) (F.val_of_sort_preserved f) Y Z

theorem distance_bound_four_B {c c' : matrix_step_filtration_foundations.pair_with_step_bound M} (hc : F.homogeneous_eval_membership_relation c f) (hc' : F.homogeneous_eval_membership_relation c' g) (hB : ∀ k ∉ B, f k = g k) (X : integral_element_structure M)
    {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) : valued_lattice.join_meet_val_diff (X.proj_map_x γ c) (X.proj_map_x γ c') ≤ 4 * val (F.E B) := by
  have sp : ∀ C, bounded_orbit_point (F.E Bᶜ) (F.E B) (F.E C) := fun C => by simpa using F.closure_modular_pair Bᶜ C
  refine integral_element_structure.distance_bound_four_B hγ X c c' (F.closure_compl_is_complement B).symm (fun a => ?_) fun a => ?_
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    exact ⟨sp _, sp _, sp _, sp _⟩
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    simp only [← closure_inter_eq_inf]
    constructor <;> exact congrArg F.E (Set.ext fun k => and_congr_left fun hk => by simp [hB k hk])
theorem sort_difference_bound (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    valued_lattice.join_meet_val_diff (F.full_step_window_sub f Z) (F.full_step_window_sub g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.exists_chain_representing_any_f f
  obtain ⟨c', hc'⟩ := F.exists_chain_representing_any_f g
  have one : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  simpa only [integral_element_structure.const_lattice_transform one, hc.pair_filter_map, hc'.pair_filter_map] using F.distance_bound_four_B hc hc' hB (integral_element_structure.const Z) one

variable {F}
theorem sort_level_set_characterization {n : ℤ} {y : M.W} :
    y ∈ submodule_of_sub (F.color_indicator f Z n) ↔ ∃ z ∈ submodule_of_sub Z, z ∈ submodule_of_sub (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · rintro ⟨hy, hy'⟩
    obtain ⟨z, ⟨hz, hz'⟩, v, boolean_component_weight, e⟩ := mem_sup_sub_unit_to_submodule_iff.1 hy
    refine ⟨z, hz, hz', ?_⟩
    have h₁ : F.p {k | f k ≤ n} y = y := F.mem_submodule_iff_fixed.1 hy'
    rw [← h₁, ← e, map_add, proj_zero_on_disjoint boolean_component_weight (B := {k | f k ≤ n}) (by tiles), add_zero]
    exact proj_agree_on_submodule hz' fun k hk => ⟨le_of_eq, fun h => le_antisymm h hk⟩
  · rintro ⟨z, hz, hz', rfl⟩
    refine ⟨mem_sup_sub_unit_to_submodule_iff.2 ⟨z, ⟨hz, hz'⟩, -F.p (Set.univ ∩ {k | f k = n}ᶜ) z, Submodule.neg_mem _
      (proj_mem_closure_of_transfer hz' fun k hk h => lt_of_le_of_ne hk (Ne.symm h.2)), ?_⟩, proj_mem_closure_of_transfer hz' fun k _ h => le_of_eq h⟩
    have := F.central_proj_split Set.univ {k | f k = n} z
    rw [Set.univ_inter, central_proj_univ] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem projection_in_sort {n : ℤ} {z : M.W} (hz : z ∈ submodule_of_sub Z) (hz' : z ∈ submodule_of_sub (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ submodule_of_sub (F.full_step_window_sub f Z) := sub_unit_le_implies_mem (le_iSup (F.color_indicator f Z) n) (sort_level_set_characterization.2 ⟨z, hz, hz', rfl⟩)
theorem sort_as_sup_of_level_parts {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.full_step_window_sub f Z = s.sup (F.color_indicator f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.color_indicator f Z) n)
  by_cases hn : n ∈ s
  · exact Finset.le_sup hn
  · refine submodule_le_imp_sub_le fun y hy => ?_
    obtain ⟨z, -, hz, rfl⟩ := sort_level_set_characterization.1 hy
    rw [proj_zero_on_disjoint hz (B := {k | f k = n}) fun k _ h => hn ((show f k = n from h) ▸ hs k)]
    exact Submodule.zero_mem _
theorem sort_le_submodule_criterion {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ submodule_of_sub Z, z ∈ submodule_of_sub (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) : submodule_of_sub (F.full_step_window_sub f Z) ≤ T := by
  rw [sort_as_sup_of_level_parts (s := Finset.univ.image f) fun k => Finset.mem_image_of_mem f (Finset.mem_univ k)]
  refine finset_sup_sub_unit_to_submodule_le fun n _ y hy => ?_
  obtain ⟨z, hz, hz', rfl⟩ := sort_level_set_characterization.1 hy
  exact H n z hz hz'
theorem sort_le_subunit_criterion {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ submodule_of_sub Z, z ∈ submodule_of_sub (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ submodule_of_sub T) : F.full_step_window_sub f Z ≤ T :=
  submodule_le_imp_sub_le fun _ hw => sort_le_submodule_criterion H hw
theorem sort_le_by_fibers_criterion {T : M.Sub Unit} (morphism_evaluation_at_points : F.common_fixed_set h Z) (H : ∀ k₀, ∀ z ∈ submodule_of_sub Z,
    z ∈ submodule_of_sub (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ submodule_of_sub T) : F.full_step_window_sub f Z ≤ T := by
  refine sort_le_subunit_criterion fun n z hz hz' => ?_
  rw [← F.central_proj_partition h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases hk : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := hk
    rw [← central_proj_compose]
    exact H k₀ _ (morphism_evaluation_at_points _ z hz) (proj_mem_closure_of_transfer hz' fun k hk hk' => ⟨hk, hk'⟩)
  · rw [proj_zero_on_disjoint hz' (B := {k | f k = n} ∩ {k | h k = m}) fun k _ hk' => hk ⟨k, hk'⟩]
    exact Submodule.zero_mem _

theorem sort_neg_sort_is_compatible (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (f : I → ℤ) (Z : M.Sub Unit) : F.common_fixed_set f (F.full_step_window_sub (-f) Z) := by
  intro m w hw
  refine sort_le_submodule_criterion (T := (submodule_of_sub (F.full_step_window_sub (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => ?_) hw
  rw [Submodule.mem_comap]
  by_cases hn : n = -m
  · rw [proj_id_on_contained (F.proj_mem_submodule _ z) (B := {k | f k = m}) (by tiles)]
    exact projection_in_sort hz hz'
  · rw [proj_zero_on_disjoint (F.proj_mem_submodule _ z) (B := {k | f k = m}) (by tiles)]
    exact Submodule.zero_mem _
theorem sort_of_E_is_E (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (f : I → ℤ) (A : Set I) : F.full_step_window_sub f (F.E A) = F.E A :=
  valued_lattice.val_antisymm (sort_le_subunit_criterion fun _ _ hz _ => proj_mem_closure_of_transfer hz fun _ hk _ => hk) (F.val_of_sort_preserved f _).ge
theorem val_sort_meet_E_preserved (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.full_step_window_sub f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.val_of_sort_preserved f (Z ⊓ _)]
  congr 1
  refine le_antisymm (submodule_le_imp_sub_le fun w hw => ?_)
    (le_inf (F.sup_step_monotone f inf_le_left) ((F.sup_step_monotone f inf_le_right).trans (F.sort_of_E_is_E f _).le))
  rw [← F.mem_submodule_iff_fixed.1 hw.2]
  refine sort_le_submodule_criterion (T := (submodule_of_sub (F.full_step_window_sub f (Z ⊓ _))).comap (F.p {k | n ≤ f k})) (fun l z hz hz' => ?_) hw.1
  rw [Submodule.mem_comap]
  by_cases hl : n ≤ l
  · rw [proj_id_on_contained (F.proj_mem_submodule _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact projection_in_sort ⟨hz, sub_unit_le_implies_mem (closure_monotone_central_idempotent_projection fun k hk => hl.trans hk) hz'⟩ hz'
  · rw [proj_zero_on_disjoint (F.proj_mem_submodule _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact Submodule.zero_mem _

theorem sort_invariant_under_order_preserving_reindex (morphism_evaluation_at_points : F.common_fixed_set h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) : F.full_step_window_sub f Z = F.full_step_window_sub g Z := by
  refine valued_lattice.val_antisymm (sort_le_by_fibers_criterion morphism_evaluation_at_points fun k₀ z hz hz' => ?_) (by rw [val_of_sort_preserved, val_of_sort_preserved])
  rw [proj_agree_on_submodule hz' (B' := {k | g k = g k₀}) fun k hk => by
    simp only [Set.mem_ofPred_eq, le_antisymm_iff, H k k₀ hk.2, H k₀ k hk.2.symm]]
  exact projection_in_sort hz (sub_unit_le_implies_mem (closure_monotone_central_idempotent_projection fun k hk => (H k₀ k hk.2.symm).1 hk.1) hz')
theorem sort_idempotent_composition (hY : F.common_fixed_set h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) : F.full_step_window_sub g (F.full_step_window_sub f Y) = F.full_step_window_sub g Y := by
  refine (valued_lattice.val_antisymm (sort_le_by_fibers_criterion hY fun k₀ z hz hz' => ?_) (by rw [val_of_sort_preserved, val_of_sort_preserved, val_of_sort_preserved])).symm
  have h₁ : F.p {k | f k = f k₀} z ∈ submodule_of_sub (F.full_step_window_sub f Y) :=
    projection_in_sort hz (sub_unit_le_implies_mem (closure_monotone_central_idempotent_projection fun k hk => H k₀ k hk.2.symm hk.1) hz')
  have h₂ := projection_in_sort (f := g) (n := g k₀) h₁ (proj_mem_closure_of_transfer hz' fun k hk _ => hk.1)
  rwa [central_proj_compose, proj_agree_on_submodule hz' (B := _ ∩ {k | f k = f k₀}) (B' := {k | g k = g k₀}) fun k hk =>
    and_iff_left_of_imp fun e => le_antisymm (H k k₀ hk.2 (le_of_eq e)) (H k₀ k hk.2.symm hk.1)] at h₂
theorem sort_composition_distance_bound (hY : F.common_fixed_set h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    valued_lattice.join_meet_val_diff (F.full_step_window_sub g (F.full_step_window_sub f Y)) (F.full_step_window_sub g Y) ≤ 4 * val (F.E B) := by
  classical
  let s : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have ne : ∀ k, (s k).Nonempty := fun k => ⟨k, by simp [s]⟩
  let f' : I → ℤ := fun k => (s k).sup' (ne k) f
  have ref : ∀ k l, h k = h l → g k ≤ g l → f' k ≤ f' l := fun k l e hg =>
    Finset.sup'_mono f (fun i hi => by simp only [s, Finset.mem_filter] at *; exact ⟨hi.1, hi.2.1.trans e,
      hi.2.2.trans hg⟩) (ne k)
  rw [← sort_idempotent_composition hY ref]
  refine (F.diameter_nonexpansive g _ _).trans (F.sort_difference_bound (fun k hk => le_antisymm ?_ ?_) Y)
  · exact Finset.le_sup' f (by simp [s])
  · exact Finset.sup'_le _ _ fun l hl => by simp only [s, Finset.mem_filter] at hl; exact H k hk l hl.2.1 hl.2.2
end orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition

def sum_val_inf (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem sum_val_inf_le_card_mul (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : sum_val_inf x s Z ≤ s.card * M.top_val := by
  rw [sum_val_inf]
  simpa using Finset.sum_le_card_nsmul s _ M.top_val fun n _ => valued_lattice.val_monotone_modular_lattice_metric_2 (le_top (a := Z ⊓ x n))
theorem sum_val_inf_diff_le (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    sum_val_inf x s Y - sum_val_inf x s Z ≤ s.card * valued_lattice.join_meet_val_diff Y Z := by
  rw [sum_val_inf, sum_val_inf, ← Finset.sum_sub_distrib]
  simpa using Finset.sum_le_card_nsmul s _ (valued_lattice.join_meet_val_diff Y Z) fun n _ =>
    ((le_abs_self _).trans (valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_2 _ _)).trans (valued_lattice.dist_inf_le_dist Y Z (x n))

namespace orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
variable (F : orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem lim_inf_le_lim_meet (A : Set I) : F.full_step_window_sub g (Z ⊓ F.E A) ≤ F.full_step_window_sub g Z ⊓ F.E A :=
  le_inf (F.sup_step_monotone g inf_le_left) ((F.sup_step_monotone g inf_le_right).trans (F.sort_of_E_is_E g A).le)
theorem sum_val_inf_monotone_lim (A : ℤ → Set I) : sum_val_inf (fun n => F.E (A n)) s Z ≤ sum_val_inf (fun n => F.E (A n)) s (F.full_step_window_sub g Z) :=
  Finset.sum_le_sum fun n _ => (F.val_of_sort_preserved g _).ge.trans (valued_lattice.val_monotone_modular_lattice_metric_2 (F.lim_inf_le_lim_meet g Z (A n)))
theorem sum_val_inf_lim_eq_at_Z : sum_val_inf (fun n => F.E {k | n ≤ f k}) s (F.full_step_window_sub f Z) = sum_val_inf (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.val_sort_meet_E_preserved f Z n
theorem lim_meet_sup_le (n : ℤ) : (F.full_step_window_sub g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.full_step_window_sub g (F.color_indicator f Z n) := by
  set S := (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k} with hS
  set P := F.E {k | n < f k} with hP
  set Q := F.E {k | f k ≤ n} with hQ
  have hPQ : IsCompl P Q := by simpa only [Set.compl_ofPred, not_lt] using F.closure_compl_is_complement {k | n < f k}
  have hU : F.full_step_window_sub g (S ⊓ Q) ≤ Q := (F.lim_inf_le_lim_meet g S _).trans inf_le_right
  have h_weighted_homog_sum : P ≤ F.full_step_window_sub g S := (F.sort_of_E_is_E g _).ge.trans (F.sup_step_monotone g le_sup_right)
  have val_finset_sup : ∀ U ≤ Q, val (U ⊔ P) = val U + val P := fun U hU => by
    have := valued_lattice.val_add_lattice U P
    rwa [(hPQ.disjoint.mono_right hU).symm.eq_bot, valued_complete_lattice.val_bot, add_zero] at this
  have e : F.full_step_window_sub g (S ⊓ Q) ⊔ P = F.full_step_window_sub g S := by
    refine valued_lattice.val_antisymm (sup_le (F.sup_step_monotone g inf_le_left) h_weighted_homog_sum) (le_of_eq ?_)
    rw [val_finset_sup _ hU, val_of_sort_preserved, val_of_sort_preserved, ← val_finset_sup _ inf_le_right, sup_comm, inf_comm,
      ← sup_inf_assoc_of_le _ (show P ≤ S from le_sup_right), hPQ.sup_eq_top, top_inf_eq]
  calc _ ≤ (F.full_step_window_sub g (S ⊓ Q) ⊔ P) ⊓ Q := inf_le_inf_right _ (e ▸ sup_le (F.sup_step_monotone g le_sup_left) h_weighted_homog_sum)
    _ = F.full_step_window_sub g (S ⊓ Q) := by rw [sup_inf_assoc_of_le _ hU, hPQ.inf_eq_bot, sup_bot_eq]
theorem commutator_bound_central_idempotent_projection (hs : ∀ k, f k ∈ s) : valued_lattice.join_meet_val_diff (F.full_step_window_sub f (F.full_step_window_sub g Z)) (F.full_step_window_sub g (F.full_step_window_sub f Z)) ≤
    2 * (sum_val_inf (fun n => F.E {k | n ≤ f k}) s (F.full_step_window_sub g Z) - sum_val_inf (fun n => F.E {k | n ≤ f k}) s Z) := by
  have boolean_component_weight : val (F.full_step_window_sub f (F.full_step_window_sub g Z)) = val (F.full_step_window_sub g (F.full_step_window_sub f Z)) := by simp only [val_of_sort_preserved]
  have h₁ := valued_lattice.val_diff_eq_rel_diff (F.full_step_window_sub f (F.full_step_window_sub g Z)) (F.full_step_window_sub g (F.full_step_window_sub f Z))
  rw [valued_lattice.symmetric_rel_decomposition, show valued_lattice.rel (F.full_step_window_sub g (F.full_step_window_sub f Z)) _ = valued_lattice.rel _ (F.full_step_window_sub g (F.full_step_window_sub f Z)) by linarith, ← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [sort_as_sup_of_level_parts (f := f) (Z := F.full_step_window_sub g Z) hs, sum_val_inf, sum_val_inf, ← Finset.sum_sub_distrib]
  refine (valued_lattice.rel_sup_le_sum_modular_lattice_metric_2 _ _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (valued_lattice.rel_antimono_right _ ((F.lim_meet_sup_le f g Z n).trans (F.sup_step_monotone g (le_iSup (F.color_indicator f Z) n)))).trans ?_
  refine ((valued_lattice.rel_meet_le _ _ _).trans (valued_lattice.rel_join_le _ _ _)).trans (le_of_eq ?_)
  rw [valued_lattice.rel, inf_eq_right.2 (F.lim_inf_le_lim_meet g Z _), val_of_sort_preserved]
end orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition
end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
