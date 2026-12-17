module

public import Proofs.pi_map_submodule_rank
public import Proofs.submodule_seminorm_lattice
import Proofs.lattice_valuation_summable
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
def proj_first_component (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : M.Sub Unit := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism f ⊤
def Stab (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (S : M.Sub Unit) : Prop := S.sub_map_by_endomorphism f ≤ S
theorem unit_action_preserves_card (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    finite_strict_complete_distance.theta_log_map (M := M) (S.sub_map_by_endomorphism u.1) = finite_strict_complete_distance.theta_log_map S := by
  obtain ⟨φ, hφ, happ⟩ := finite_strict_complete_distance.exists_hom_extending_unit_action u; rw [← happ]; exact hφ ι S
theorem unit_gives_natural_transform (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) : ∃ φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.sub_map_by_endomorphism u.1 := by
  obtain ⟨φ, -, happ⟩ := finite_strict_complete_distance.exists_hom_extending_unit_action u; exact ⟨φ, fun ι _ S => happ ι S⟩
def unit_subobject_hom (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4 := (unit_gives_natural_transform u).choose
theorem unit_app_eval (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (unit_subobject_hom u).app ι S =
    S.sub_map_by_endomorphism u.1 := (unit_gives_natural_transform u).choose_spec ι S
theorem unit_trivial_index_card (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) (S : M.Sub Unit) : finite_strict_complete_distance.theta_log_map (M := M) ((unit_subobject_hom u).app Unit S)
    = finite_strict_complete_distance.theta_log_map S := by
  rw [unit_app_eval]; exact unit_action_preserves_card u S
def unit_action_on_F (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) (x : M.F) : M.F := finite_strict_complete_distance.lift_filter_from_submodule (unit_subobject_hom u) (unit_trivial_index_card u) x
theorem equiv_step_commutes (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) (x : M.F) (a : ℝ) : (unit_action_on_F u x).step a = (x.step a).sub_map_by_endomorphism
    u.1 := unit_app_eval u Unit (x.step a)
theorem equiv_mul_compat (u u' : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) (x : M.F) : unit_action_on_F (u * u') x = unit_action_on_F u (unit_action_on_F u' x) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [equiv_step_commutes, equiv_step_commutes, equiv_step_commutes, Units.val_mul, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul]
theorem equiv_add_compat_probabilistic_independence_bounds (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) (x y : M.F) : unit_action_on_F u (x ⊞₂ y) = unit_action_on_F u x ⊞₂ unit_action_on_F u y :=
  finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation _ _ x y
theorem equiv_smul_compat (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) (c : ℝ≥0) (x : M.F) : unit_action_on_F u (c • x) = c • unit_action_on_F u x :=
  finite_strict_complete_distance.map_preserves_smul _ _ c x
theorem equiv_preserves_metric (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) (x y : M.F) : fin_sum_inclusion (unit_action_on_F u x) (unit_action_on_F u y) = fin_sum_inclusion x y :=
  inner_isometry_preserved (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation _ _) (finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation _ _) x y
theorem stab_implies_fixed_probabilistic_independence_bounds_4 {u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : unit_action_on_F u x = x := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_); rw [equiv_step_commutes]
  exact finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 (h a) (unit_action_preserves_card u _).ge
section Calculus
variable {e f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {S : M.Sub Unit}
theorem support_mul_anti_mul (f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : proj_first_component (f * g) = (proj_first_component g).sub_map_by_endomorphism f := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul f g ⊤
theorem support_mul_le_left (f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : proj_first_component (f * g) ≤ proj_first_component f := matroid_structure_entropy_decomposition_determinant_4.Sub.top_seminorm_mul_le_fst f g
theorem support_add_le_sup (f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : proj_first_component (f + g) ≤ proj_first_component f ⊔ proj_first_component g := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_add_le f g ⊤
theorem support_eq_bot_iff_x : proj_first_component f = ⊥ ↔ f = 0 := matroid_structure_entropy_decomposition_determinant_4.Sub.annihilator_top_eq_bot_iff
theorem support_le_idempotent_iff (he : e * e = e) : proj_first_component f ≤ proj_first_component e ↔ e * f = f := matroid_structure_entropy_decomposition_determinant_4.Sub.top_seminorm_le_iff_mul_eq he
theorem sub_norm_le_global_norm (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (S : M.Sub Unit) : S.sub_map_by_endomorphism f ≤ proj_first_component f :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support f le_top
theorem norm_eval_eq_apply (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : finite_strict_complete_distance.theta_log_map (proj_first_component f) = finite_strict_complete_distance.rank_in_subset f := rfl
theorem Stab.integrable_zero_2 (S : M.Sub Unit) : Stab 0 S := (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_zero S).trans_le bot_le
theorem Stab.one_2 (S : M.Sub Unit) : Stab 1 S := (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_one S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul f g S).trans_le ((matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S :=
  (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_add_le f g S).trans (sup_le hf hg)
theorem Stab.sub_2 (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S :=
  (matroid_structure_entropy_decomposition_determinant_4.Sub.seminorm_sub_le_add f g S).trans (sup_le hf hg)
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_smul_le_submodule_lattice_operations_2 c f S).trans hf
theorem Stab.height_sum_le_bounded_arithmetic_instances_3 {J : Type*} {s : Finset J} {a : J → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := matroid_structure_entropy_decomposition_determinant_4.Sub.seminorm_finset_sum_le h
theorem norm_zero_of_tendsto_zero_bound {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, finite_strict_complete_distance.rank_in_subset f ≤ r n) : f = 0 :=
  finite_strict_complete_distance.seminorm_faithful.1 (le_antisymm (ge_of_tendsto hr h) (finite_strict_complete_distance.step_norm_nonneg f))
end Calculus
structure orthogonal_decomposition_probabilistic_independence_bounds (M : finite_strict_complete_distance.{0} K) where
  π : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra
  idem : ∀ i, π i * π i = π i
  multidim_character_sum : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, proj_first_component (π i) = ⊤
  sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * finite_strict_complete_distance.theta_log_map (proj_first_component (π i))
namespace orthogonal_decomposition_probabilistic_independence_bounds
variable (G : orthogonal_decomposition_probabilistic_independence_bounds M)
def upper_tail_sup (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, proj_first_component (G.π l)
def lower_tail_sup (i : ℤ) : M.Sub Unit := ⨆ l < i, proj_first_component (G.π l)
def specialized_witness_weighted_valuation_3 (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0
theorem pi_mul_orthogonality_filtration_shift_and_stabilization_3 (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  · subst h; exact G.idem i
  · exact G.multidim_character_sum i j h
theorem pi_selects_coefficient (a : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
  · rw [mul_assoc, G.idem]
  · intro j _ hj; rw [mul_assoc, G.multidim_character_sum j i hj, mul_zero]
theorem pi_sum_mul_pi_eq_pi {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.pi_selects_coefficient (fun _ => 1) hi
theorem pi_subset_mul_sum {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s,
    G.π j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => G.pi_sum_mul_pi_eq_pi (h hi)
private theorem trace_sum_decomposition (s : Finset ℤ) :
    finite_strict_complete_distance.rank_in_subset (∑ i ∈ s, G.π i) = ∑ i ∈ s, finite_strict_complete_distance.theta_log_map (proj_first_component (G.π i)) := by
  induction s using Finset.induction_on with
  | empty => simp [finite_strict_complete_distance.seminorm_faithful]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    refine finite_strict_complete_distance.seminorm_orthogonal_idempotent_additivity (G.idem a) (G.pi_subset_mul_sum subset_rfl) ?_ ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => G.multidim_character_sum a j (by rintro rfl; exact ha hj)
    · rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => G.multidim_character_sum j a (by rintro rfl; exact ha hj)
theorem summable_trace_of_generators : Summable fun i : ℤ => finite_strict_complete_distance.theta_log_map (proj_first_component (G.π i)) := by
  refine summable_of_sum_le (c := M.lift_sum_formula) (fun _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) fun s => ?_; rw [← G.trace_sum_decomposition]
  exact finite_strict_complete_distance.rank_monotone_in_naturals le_top
theorem trace_complement_tendsto_zero : Tendsto (fun s : Finset ℤ => finite_strict_complete_distance.rank_in_subset (1 - ∑ i ∈ s, G.π i)) atTop (𝓝
    0) := by
  have htop : M.lift_sum_formula ≤ ∑' i, finite_strict_complete_distance.theta_log_map (proj_first_component (G.π i)) := by
    have := valued_complete_lattice.sup_val_le_sum_val (L := M.Sub Unit) (a := fun i => proj_first_component (G.π i)) G.summable_trace_of_generators
    rwa [G.total] at this
  have hle : ∑' i, finite_strict_complete_distance.theta_log_map (proj_first_component (G.π i)) ≤ M.lift_sum_formula :=
    G.summable_trace_of_generators.tsum_le_of_sum_le fun s => by rw [← G.trace_sum_decomposition]; exact finite_strict_complete_distance.rank_monotone_in_naturals le_top
  have key : ∀ s : Finset ℤ,
      finite_strict_complete_distance.rank_in_subset (1 - ∑ i ∈ s, G.π i) = M.lift_sum_formula - ∑ i ∈ s, finite_strict_complete_distance.theta_log_map (proj_first_component (G.π i)) := fun s => by
    have h := finite_strict_complete_distance.rank_add_rank_eq_total_of_compl
      (matroid_structure_entropy_decomposition_determinant_4.Sub.top_seminorm_is_compl (ι := Unit) (G.pi_subset_mul_sum (subset_refl s)))
    rw [← G.trace_sum_decomposition]; simp only [finite_strict_complete_distance.rank_in_subset]; linarith
  simp_rw [key]
  have := (tendsto_const_nhds (x := M.lift_sum_formula)).sub G.summable_trace_of_generators.hasSum
  rwa [le_antisymm hle htop, sub_self] at this
theorem summable_quadratic_weighted_trace (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * finite_strict_complete_distance.theta_log_map (proj_first_component (G.π i)) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _))
    (fun i => ?_) ((G.sq.mul_left 2).add (G.summable_trace_of_generators.mul_left (2 * t ^ 2)))
  have := finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (proj_first_component (G.π i)); nlinarith [sq_nonneg ((i : ℝ) - t)]
theorem norm_sup_generators (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : proj_first_component f = ⨆ i, proj_first_component (f * G.π i) := by
  refine le_antisymm ?_ (iSup_le fun i => support_mul_le_left f _)
  refine finite_strict_complete_distance.rank_le_of_tendsto_zero (l := atTop)
    (T := fun s : Finset ℤ => proj_first_component (f * (1 - ∑ i ∈ s, G.π i))) ?_ (Eventually.of_forall fun s => ?_)
  · exact squeeze_zero (fun _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) (fun s => (finite_strict_complete_distance.seminorm_submultiplicative _ _).2)
      G.trace_complement_tendsto_zero
  · calc proj_first_component f = proj_first_component (∑ i ∈ s, f * G.π i + f * (1 - ∑ i ∈ s, G.π i)) := by
          rw [← Finset.mul_sum, ← mul_add, add_sub_cancel, mul_one]
      _ ≤ proj_first_component (∑ i ∈ s, f * G.π i) ⊔ proj_first_component (f * (1 - ∑ i ∈ s, G.π i)) := support_add_le_sup _ _
      _ ≤ (⨆ i, proj_first_component (f * G.π i)) ⊔ proj_first_component (f * (1 - ∑ i ∈ s, G.π i)) :=
          sup_le_sup_right (matroid_structure_entropy_decomposition_determinant_4.Sub.seminorm_finset_sum_le fun i _ => le_iSup (fun i => proj_first_component (f * G.π i)) i) _
theorem right_cancellation_generators {f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero]
  refine norm_zero_of_tendsto_zero_bound G.trace_complement_tendsto_zero (Eventually.of_forall fun s => ?_)
  have : f - g = (f - g) * (1 - ∑ i ∈ s, G.π i) := by
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [sub_mul, h, sub_self]
  rw [this]; exact (finite_strict_complete_distance.seminorm_submultiplicative _ _).2
theorem left_cancellation_generators {f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  rw [← sub_eq_zero]
  refine norm_zero_of_tendsto_zero_bound G.trace_complement_tendsto_zero (Eventually.of_forall fun s => ?_)
  have : f - g = (1 - ∑ i ∈ s, G.π i) * (f - g) := by
    rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [mul_sub, h, sub_self]
  rw [this]; exact (finite_strict_complete_distance.seminorm_submultiplicative _ _).1
theorem exists_unit_matching_right_action (a : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : ∃ u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := finite_strict_complete_distance.summable_family_convergence (fun i => a i * G.π i)
    (Summable.of_nonneg_of_le (fun _ => finite_strict_complete_distance.step_norm_nonneg _) (fun i => (finite_strict_complete_distance.seminorm_submultiplicative _ _).2)
        G.summable_trace_of_generators)
  refine ⟨u, fun i => sub_eq_zero.1 (norm_zero_of_tendsto_zero_bound hu ?_)⟩
  filter_upwards [Filter.eventually_ge_atTop {i}] with s hs
  have : u * G.π i - a i * G.π i = -((∑ j ∈ s, a j * G.π j - u) * G.π i) := by
    rw [sub_mul, G.pi_selects_coefficient a (hs (Finset.mem_singleton_self i))]; abel
  rw [this, finite_strict_complete_distance.seminorm_negation_invariance]; exact (finite_strict_complete_distance.seminorm_submultiplicative _ _).1
def of_Over_pair (f : ℤ → K) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra := (G.exists_unit_matching_right_action fun i => f i • 1).choose
theorem right_mul_pi_as_smul (f : ℤ → K) (i : ℤ) : G.of_Over_pair f * G.π i = f i • G.π i := by
  have := (G.exists_unit_matching_right_action fun i => f i • (1 : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra)).choose_spec i
  rw [smul_mul_assoc, one_mul] at this; exact this
theorem left_mul_pi_as_smul (f : ℤ → K) (i : ℤ) : G.π i * G.of_Over_pair f = f i • G.π i := by
  refine G.right_cancellation_generators fun j => ?_
  rw [mul_assoc, G.right_mul_pi_as_smul, mul_smul_comm, smul_mul_assoc, G.pi_mul_orthogonality_filtration_shift_and_stabilization_3]; split_ifs with h
  · rw [h]
  · simp
theorem operator_multiplicative (f g : ℤ → K) : G.of_Over_pair (f * g) = G.of_Over_pair f * G.of_Over_pair g := by
  refine G.right_cancellation_generators fun i => ?_
  rw [G.right_mul_pi_as_smul, mul_assoc, G.right_mul_pi_as_smul, mul_smul_comm, G.right_mul_pi_as_smul, smul_smul, Pi.mul_apply,
      mul_comm]
theorem operator_additive_filtration_shift_and_stabilization (f g : ℤ → K) : G.of_Over_pair (f + g) = G.of_Over_pair f + G.of_Over_pair g := by
  refine G.right_cancellation_generators fun i => ?_
  rw [G.right_mul_pi_as_smul, add_mul, G.right_mul_pi_as_smul, G.right_mul_pi_as_smul, Pi.add_apply, add_smul]
theorem operator_smul_linear (c : K) (f : ℤ → K) : G.of_Over_pair (c • f) = c • G.of_Over_pair f := by
  refine G.right_cancellation_generators fun i => ?_
  rw [G.right_mul_pi_as_smul, smul_mul_assoc, G.right_mul_pi_as_smul, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem operator_preserves_one : G.of_Over_pair 1 = 1 := by
  refine G.right_cancellation_generators fun i => ?_; rw [G.right_mul_pi_as_smul, one_mul, Pi.one_apply, one_smul]
theorem stab_conjugation_implies_stab {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j)
    S) :
    Stab f S := by
  refine finite_strict_complete_distance.rank_le_of_tendsto_zero (l := atTop)
    (T := fun s : Finset ℤ => proj_first_component (f - (∑ i ∈ s, G.π i) * f * ∑ i ∈ s, G.π i)) ?_
    (Eventually.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) (fun s => ?_)
      (by simpa using G.trace_complement_tendsto_zero.const_mul 2)
    set e := ∑ i ∈ s, G.π i; have : f - e * f * e = (1 - e) * f + e * f * (1 - e) := by noncomm_ring
    change finite_strict_complete_distance.rank_in_subset _ ≤ _; rw [this]
    linarith [finite_strict_complete_distance.measure_subadditivity_drop_distance_truncation ((1 - e) * f) (e * f * (1 - e)), (finite_strict_complete_distance.seminorm_submultiplicative (1 - e) f).1,
      (finite_strict_complete_distance.seminorm_submultiplicative (e * f) (1 - e)).2]
  · set e := ∑ i ∈ s, G.π i
    have hS : Stab (e * f * e) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.height_sum_le_bounded_arithmetic_instances_3 fun i _ => Stab.height_sum_le_bounded_arithmetic_instances_3 fun j _ => h _ _
    calc S.sub_map_by_endomorphism f = S.sub_map_by_endomorphism (e * f * e + (f - e * f * e)) := by rw [add_sub_cancel]
      _ ≤ S.sub_map_by_endomorphism (e * f * e) ⊔ S.sub_map_by_endomorphism (f - e * f * e) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_add_le _ _ _
      _ ≤ S ⊔ proj_first_component (f - e * f * e) := sup_le_sup hS (sub_norm_le_global_norm _ _)
theorem stab_conjugation_with_generators_implies_stab {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (h_stab_conj : ∀ i, Stab (G.π i) S) : Stab f S := G.stab_conjugation_implies_stab h
theorem stab_of_distinguished {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.of_Over_pair f) S := by
  refine G.stab_conjugation_implies_stab fun i j => ?_; rw [G.left_mul_pi_as_smul, smul_mul_assoc]
  exact ((hS i).mul (hS j)).smul _
def probability_x (s : Set ℤ) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra := G.of_Over_pair (s.indicator 1)
open Classical in
theorem indicator_pi_mul_pi (s : Set ℤ) (i : ℤ) : G.probability_x s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [probability_x, G.right_mul_pi_as_smul]; by_cases h : i ∈ s <;> simp [h]
theorem applied_to_eigenvector (s t : Set ℤ) : G.probability_x s * G.probability_x t = G.probability_x (s ∩ t) := by
  rw [probability_x, probability_x, probability_x, ← G.operator_multiplicative, Set.inter_indicator_one]
theorem indicator_idempotent_filtration_shift_and_stabilization (s : Set ℤ) : G.probability_x s * G.probability_x s = G.probability_x s := by rw [applied_to_eigenvector, Set.inter_self]
theorem one_minus_indicator_pi (s : Set ℤ) : 1 -                  G.probability_x s = G.probability_x sᶜ := by
  refine G.right_cancellation_generators fun i => ?_; rw [sub_mul, one_mul, G.indicator_pi_mul_pi,             G.indicator_pi_mul_pi]
  by_cases h : i ∈ s <;> simp [h]
theorem singleton_indicator_eq_pi (i : ℤ) : G.probability_x {i} =                G.π i := by
  refine G.right_cancellation_generators fun j => ?_; rw [G.indicator_pi_mul_pi, G.pi_mul_orthogonality_filtration_shift_and_stabilization_3];                   by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]
theorem ici_indicator_difference (i : ℤ) : G.probability_x (Set.Ici i) - G.probability_x (Set.Ici (i + 1)) = G.π i := by
  refine G.right_cancellation_generators fun j => ?_; rw [sub_mul, G.indicator_pi_mul_pi, G.indicator_pi_mul_pi, G.pi_mul_orthogonality_filtration_shift_and_stabilization_3]
  simp only [Set.mem_Ici]; by_cases h1 : i = j
  · subst h1; simp
  · by_cases h2 : i + 1 ≤ j
    · simp [h1, h2, show i ≤ j by omega]
    · simp [h1, h2, show ¬i ≤ j by omega]
theorem indicator_pi_action (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (s : Set ℤ) : (proj_first_component (G.probability_x s)).sub_map_by_endomorphism f = ⨆ l ∈ s, proj_first_component (f *
    G.π l) := by
  rw [← support_mul_anti_mul, G.norm_sup_generators]; refine iSup_congr fun l => ?_; rw [mul_assoc, G.indicator_pi_mul_pi]
  by_cases h : l ∈ s
  · rw [iSup_pos h]; simp only [h, ↓reduceIte]
  · rw [iSup_neg h]; simp only [h, ↓reduceIte, mul_zero]; exact support_eq_bot_iff_x.2 rfl
theorem of_filtration_pair_tov_chain_3 (s : Set ℤ) : proj_first_component (G.probability_x s) = ⨆ l ∈ s, proj_first_component (G.π l) := by
  simpa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_one] using G.indicator_pi_action 1 s
theorem upper_tail_eq_indicator_icci (i : ℤ) : G.upper_tail_sup i = proj_first_component (G.probability_x (Set.Ici i)) := (G.of_filtration_pair_tov_chain_3 _).symm
theorem lower_tail_eq_indicator_icio (i : ℤ) : G.lower_tail_sup i = proj_first_component (G.probability_x (Set.Iio i)) := (G.of_filtration_pair_tov_chain_3 _).symm
theorem antitone_filtration_shift_and_stabilization : Antitone G.upper_tail_sup := fun i j h => iSup₂_mono' fun l hl => ⟨l, h.trans hl, le_rfl⟩
theorem monotone_filtration_shift_and_stabilization : Monotone G.lower_tail_sup :=
  fun i j h => iSup₂_mono' fun l hl => ⟨l, lt_of_lt_of_le hl h, le_rfl⟩
theorem pi_le_upper_tail {i l : ℤ} (h : i ≤ l) : proj_first_component (G.π l) ≤ G.upper_tail_sup i := le_iSup₂_of_le l h le_rfl
theorem pi_le {i l : ℤ} (h : l < i) : proj_first_component (G.π l) ≤ G.lower_tail_sup i := le_iSup₂_of_le l h le_rfl
theorem is_compl (i : ℤ) : IsCompl (G.upper_tail_sup i) (G.lower_tail_sup i) := by
  rw [G.upper_tail_eq_indicator_icci, G.lower_tail_eq_indicator_icio, ← Set.compl_Ici, ← G.one_minus_indicator_pi]; exact matroid_structure_entropy_decomposition_determinant_4.Sub.top_seminorm_is_compl (G.indicator_idempotent_filtration_shift_and_stabilization _)
theorem action_formula_filtration_shift_and_stabilization_2 (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (i : ℤ) : (G.upper_tail_sup i).sub_map_by_endomorphism f = ⨆ l ≥ i, proj_first_component (f * G.π l) := by
  rw [G.upper_tail_eq_indicator_icci]; exact G.indicator_pi_action f _
theorem action_formula_filtration_shift_and_stabilization_3 (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (i : ℤ) : (G.lower_tail_sup i).sub_map_by_endomorphism f = ⨆ l < i, proj_first_component (f * G.π l) := by
  rw [G.lower_tail_eq_indicator_icio]; exact G.indicator_pi_action f _
theorem stab_iff_decompose_compl (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.upper_tail_sup i ⊔ S ⊓ G.lower_tail_sup i
    := by
  have key : ∀ i, Stab (G.probability_x (Set.Ici i)) S ↔ S = S ⊓ G.upper_tail_sup i ⊔ S ⊓ G.lower_tail_sup i := fun i => by
    rw [G.upper_tail_eq_indicator_icci, G.lower_tail_eq_indicator_icio, ← Set.compl_Ici, ← G.one_minus_indicator_pi]; exact matroid_structure_entropy_decomposition_determinant_4.idempotent_decomposition_of_submodule (G.indicator_idempotent_filtration_shift_and_stabilization _) S
  simp only [← key]
  exact ⟨fun h i => G.stab_of_distinguished h _, fun h i => G.ici_indicator_difference i ▸ (h i).sub_2 (h (i + 1))⟩
def reversed_projection : orthogonal_decomposition_probabilistic_independence_bounds M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  multidim_character_sum i j h := G.multidim_character_sum _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.summable_quadratic_weighted_trace 1).comp_injective inj
theorem reversed_projection_value (i : ℤ) : G.reversed_projection.upper_tail_sup i = G.lower_tail_sup (-i) := by
  refine le_antisymm (iSup₂_le fun l hl => G.pi_le (by omega)) (iSup₂_le fun l hl => ?_)
  refine le_iSup₂_of_le (-l - 1) (by omega) ?_
  show proj_first_component (G.π l) ≤ proj_first_component (G.π (-(-l - 1) - 1)); rw [show -(-l - 1) - 1 = l by omega]
theorem norm_bound_by_sum_indicators (s : Set ℤ) : finite_strict_complete_distance.theta_log_map (proj_first_component (G.probability_x s)) ≤ ∑' l, s.indicator (fun l => finite_strict_complete_distance.theta_log_map (proj_first_component
    (G.π l))) l := by
  have ha : ∀ l, finite_strict_complete_distance.theta_log_map (⨆ (_ : l ∈ s), proj_first_component (G.π l)) = s.indicator (fun l => finite_strict_complete_distance.theta_log_map (proj_first_component (G.π l)))
      l := by
    intro l; by_cases h : l ∈ s
    · rw [iSup_pos h, Set.indicator_of_mem h]
    · rw [iSup_neg h, finite_strict_complete_distance.rank_bot_zero]; exact (Set.indicator_apply_eq_zero.2 fun h' => absurd h' h).symm
  have hs : Summable fun l => finite_strict_complete_distance.theta_log_map (⨆ (_ : l ∈ s), proj_first_component (G.π l)) :=
    (G.summable_trace_of_generators.indicator s).congr fun l => (ha l).symm
  rw [G.of_filtration_pair_tov_chain_3, ← tsum_congr ha]
  exact valued_complete_lattice.sup_val_le_sum_val (L := M.Sub Unit) (a := fun l => ⨆ (_ : l ∈ s), proj_first_component (G.π l)) hs
theorem tendsto_n_times_norm_zero : Tendsto (fun n : ℕ => (n : ℝ) * finite_strict_complete_distance.theta_log_map (G.upper_tail_sup n)) atTop (𝓝 0) := by
  set c := fun l : ℤ => (l : ℝ) ^ 2 * finite_strict_complete_distance.theta_log_map (proj_first_component (G.π l))
  have c0 : ∀ l, 0 ≤ c l := fun l => mul_nonneg (sq_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)
  have tail : Tendsto (fun n : ℕ => ∑' l, (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (n : ℕ) l => (Set.Ici (n : ℤ)).indicator c l) (g := fun _ => (0 : ℝ)) (bound := c)
          G.sq
      (fun l => tendsto_const_nhds.congr' ?_) (Eventually.of_forall fun n l => ?_)
    · simpa using this
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      exact (Set.indicator_apply_eq_zero.2 fun h => absurd (Set.mem_Ici.1 h) (by omega)).symm
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun l _ => c0 l) l)]
      exact Set.indicator_le_self' (fun l _ => c0 l) l
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)) (fun n => ?_) tail
  rw [G.upper_tail_eq_indicator_icci]; refine (mul_le_mul_of_nonneg_left (G.norm_bound_by_sum_indicators _) n.cast_nonneg).trans ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun l => ?_) ((G.summable_trace_of_generators.indicator _).mul_left _)
      (G.sq.indicator _)
  by_cases h : l ∈ Set.Ici (n : ℤ)
  · have hn : (n : ℤ) ≤ l ^ 2 := by
      rcases (show l = 0 ∨ 1 ≤ l by have := Set.mem_Ici.1 h; omega) with rfl | hl
      · have := Set.mem_Ici.1 h; simp; omega
      · nlinarith [Set.mem_Ici.1 h]
    simp only [Set.indicator_of_mem h, c]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)
  · simp [h]
theorem sup_projection_is_top : ⨆ i, G.upper_tail_sup i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_le fun i => (G.pi_le_upper_tail le_rfl).trans (le_iSup G.upper_tail_sup i)))
theorem inf_projection_is_bot : ⨅ i, G.upper_tail_sup i = ⊥ := by
  have hl : Tendsto (fun n : ℕ => finite_strict_complete_distance.theta_log_map (G.upper_tail_sup n)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)
      ((eventually_ge_atTop 1).mono fun n hn =>
        le_mul_of_one_le_left (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) (by exact_mod_cast hn)) G.tendsto_n_times_norm_zero
  have h0 : finite_strict_complete_distance.theta_log_map (⨅ i, G.upper_tail_sup i) ≤ 0 :=
    ge_of_tendsto hl (Eventually.of_forall fun n => finite_strict_complete_distance.rank_monotone_in_naturals (iInf_le _ _))
  exact (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 bot_le (h0.trans finite_strict_complete_distance.rank_bot_zero.ge)).symm
private theorem integrable_on_positive_axis : IntegrableOn (fun a : ℝ => a * finite_strict_complete_distance.theta_log_map (G.upper_tail_sup ⌈a - 1 / 2⌉))
    (Set.Ioi 0) := by
  have anti : Antitone fun a : ℝ => finite_strict_complete_distance.theta_log_map (G.upper_tail_sup ⌈a - 1 / 2⌉) := fun a b h =>
    finite_strict_complete_distance.rank_monotone_in_naturals (G.antitone_filtration_shift_and_stabilization (Int.ceil_mono (by linarith)))
  refine integrable_on_x_times_antitone (r := fun l : ℤ => (l : ℝ) + 1 / 2) (fun l => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (proj_first_component
      (G.π l)))
    (G.summable_quadratic_weighted_trace (1 / 2)) anti (fun _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) fun a _ => ?_
  rw [G.upper_tail_eq_indicator_icci]; refine (ENNReal.ofReal_le_ofReal (G.norm_bound_by_sum_indicators _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) _)
    (G.summable_trace_of_generators.indicator _)]
  refine tsum_congr fun l => ?_; by_cases h : a ≤ (l : ℝ) + 1 / 2
  · have hl : l ∈ Set.Ici ⌈a - 1 / 2⌉ := Set.mem_Ici.2 (Int.ceil_le.2 (by linarith))
    rw [Set.indicator_of_mem hl, Set.indicator_of_mem (Set.mem_Iic.2 h)]
  · have hl : l ∉ Set.Ici ⌈a - 1 / 2⌉ := fun hl => h (by linarith [Int.ceil_le.1 (Set.mem_Ici.1
      hl)])
    rw [Set.indicator_apply_eq_zero.2 fun h' => absurd h' hl, ENNReal.ofReal_zero,
      Set.indicator_apply_eq_zero.2 fun h' => absurd (Set.mem_Iic.1 h') h]
theorem measurable_projection_step : step_function_props fun a : ℝ => G.upper_tail_sup ⌈a - 1 / 2⌉ := by
  have anti : Antitone fun a : ℝ => G.upper_tail_sup ⌈a - 1 / 2⌉ := fun a b h =>
    G.antitone_filtration_shift_and_stabilization (Int.ceil_mono (by linarith))
  refine ⟨anti, fun a => ?_, ?_, ?_, G.integrable_on_positive_axis, ?_⟩
  · refine le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have hc : (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a := by linarith [Int.ceil_lt_add_one (a - 1 / 2)]
    obtain ⟨b, hb1, hb2⟩ := exists_between hc
    exact iInf₂_le_of_le b hb2 (G.antitone_filtration_shift_and_stabilization (Int.le_ceil_iff.2 (by linarith)))
  · refine top_le_iff.1 (G.sup_projection_is_top.ge.trans (iSup_le fun i : ℤ => ?_))
    refine le_iSup_of_le ((i : ℝ) + 1 / 2) ?_
    simp only [add_sub_cancel_right, Int.ceil_intCast, le_refl]
  · refine le_bot_iff.1 ((le_iInf fun i : ℤ => ?_).trans G.inf_projection_is_bot.le)
    refine iInf_le_of_le ((i : ℝ) + 1 / 2) ?_
    simp only [add_sub_cancel_right, Int.ceil_intCast, le_refl]
  ·
    have hr : IntegrableOn (fun a : ℝ => -a * finite_strict_complete_distance.theta_log_map (G.reversed_projection.upper_tail_sup ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * finite_strict_complete_distance.theta_log_map (G.reversed_projection.upper_tail_sup ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.reversed_projection.integrable_on_positive_axis)
    have anticomm_relation : Antitone fun a : ℝ => val (G.upper_tail_sup ⌈a - 1 / 2⌉) := fun a b h => finite_strict_complete_distance.rank_monotone_in_naturals (anti h)
    refine hr.mono' (measurable_id.mul (measurable_const.sub anticomm_relation.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    have hc := finite_strict_complete_distance.rank_add_rank_eq_total_of_compl (G.is_compl ⌈a - 1 / 2⌉)
    have hle : finite_strict_complete_distance.theta_log_map (G.lower_tail_sup ⌈a - 1 / 2⌉) ≤ finite_strict_complete_distance.theta_log_map (G.reversed_projection.upper_tail_sup ⌈-a - 1 / 2⌉) := by
      rw [reversed_projection_value]; refine finite_strict_complete_distance.rank_monotone_in_naturals (G.monotone_filtration_shift_and_stabilization ?_); rw [le_neg, Int.ceil_le]; push_cast
      linarith [Int.ceil_lt_add_one (a - 1 / 2)]
    rw [finite_strict_complete_distance.val_eq_M_val, finite_strict_complete_distance.val_unfold, norm_mul, Real.norm_of_nonpos ha.le,
      Real.norm_of_nonneg (sub_nonneg.2 (show finite_strict_complete_distance.theta_log_map _ ≤ M.lift_sum_formula from finite_strict_complete_distance.rank_monotone_in_naturals le_top))]
    exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.2 ha.le)
theorem measurable_dual_projection_step : step_function_props fun a : ℝ => G.lower_tail_sup (-⌈a - 1 / 2⌉) := by
  simpa only [reversed_projection_value] using G.reversed_projection.measurable_projection_step
def p_in_weight_set : M.F := G.measurable_projection_step.to_module_map
def w' : M.F := G.measurable_dual_projection_step.to_module_map
theorem upper_step_eval (a : ℝ) : G.p_in_weight_set.step a = G.upper_tail_sup ⌈a - 1 / 2⌉ := rfl
theorem step_function_identity_filtration_shift_and_stabilization (a : ℝ) : G.w'.step a = G.lower_tail_sup (-⌈a - 1 / 2⌉) := rfl
theorem weight_sum_vanishes : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair G.p_in_weight_set G.w' := by
  have dense : Dense (Set.range fun i : ℤ => (i : ℝ) + 1 / 2)ᶜ := (Set.countable_range
      _).dense_compl ℝ
  refine step_function_structure_entropy_decomposition_determinant.neg_relation_dense_criterion dense fun a ha => ?_
  have kernel_nonzero : ∀ i : ℤ, a ≠ i + 1 / 2 := fun i h => ha ⟨i, h.symm⟩
  have key : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    have h1 := Int.ceil_lt_add_one (a - 1 / 2)
    have h2 : a - 1 / 2 < ⌈a - 1 / 2⌉ :=
      lt_of_le_of_ne (Int.le_ceil _) fun h => kernel_nonzero ⌈a - 1 / 2⌉ (by linarith)
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  rw [upper_step_eval, step_function_identity_filtration_shift_and_stabilization, key, neg_neg]; exact G.is_compl _
theorem equality_characterization (S : M.Sub Unit) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level G.p_in_weight_set G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [stab_iff_decompose_compl]; constructor
  · intro h i; have hs := G.weight_sum_vanishes.step_decomposition_sup_inf_orthogonal_pair_lattice_steps h ((i : ℝ) + 1 / 2)
    rw [upper_step_eval, add_sub_cancel_right, Int.ceil_intCast] at hs
    refine le_antisymm (hs.le.trans (sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => ?_))
        _))
      (sup_le inf_le_left inf_le_left)
    rw [step_function_identity_filtration_shift_and_stabilization]; refine G.monotone_filtration_shift_and_stabilization ?_; rw [neg_le, Int.le_ceil_iff]; push_cast
    linarith [Set.mem_Ioi.1 hb]
  · intro h
    refine (G.weight_sum_vanishes.equality_characterization S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [upper_step_eval, step_function_identity_filtration_shift_and_stabilization]
    refine (h ⌈a - 1 / 2⌉).le.trans (sup_le_sup_left (inf_le_inf_left S (G.monotone_filtration_shift_and_stabilization ?_)) _)
    rw [le_neg, Int.ceil_le]; push_cast; linarith [Int.ceil_lt_add_one (a - 1 / 2)]
theorem specialized_witness_weighted_valuation_3.projection_vanishes_beyond_n {G : orthogonal_decomposition_probabilistic_independence_bounds M} {n : ℕ} (h : G.specialized_witness_weighted_valuation_3 n) {i : ℤ} (hi : n ≤ i) : G.upper_tail_sup i = ⊥ :=
  iSup₂_eq_bot.2 fun l hl => by rw [h l (Or.inr (by omega)), support_eq_bot_iff_x.2 rfl]
theorem specialized_witness_weighted_valuation_3.dual_projection_vanishes_below_neg_n {G : orthogonal_decomposition_probabilistic_independence_bounds M} {n : ℕ} (h : G.specialized_witness_weighted_valuation_3 n) {i : ℤ} (hi : i ≤ -n) : G.lower_tail_sup i = ⊥ :=
  iSup₂_eq_bot.2 fun l hl => by rw [h l (Or.inl (by omega)), support_eq_bot_iff_x.2 rfl]
theorem specialized_witness_weighted_valuation_3.dual_projection_full_below_neg_n {G : orthogonal_decomposition_probabilistic_independence_bounds M} {n : ℕ} (h : G.specialized_witness_weighted_valuation_3 n) {i : ℤ} (hi : i ≤ -n) : G.upper_tail_sup i = ⊤ := by
  simpa [h.dual_projection_vanishes_below_neg_n hi] using (G.is_compl i).sup_eq_top
theorem specialized_witness_weighted_valuation_3.eval_point_bounded_by_kR {G : orthogonal_decomposition_probabilistic_independence_bounds M} {n : ℕ} (h : G.specialized_witness_weighted_valuation_3 n) (m : ℕ) : is_step_function_matrix_step_filtration_foundations (((2 * m : ℕ) : ℝ≥0) • G.p_in_weight_set)
    (2 * m * n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using is_step_function_matrix_step_filtration_foundations.integrable_zero_2
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.p_in_weight_set).step a = G.upper_tail_sup ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (by positivity), upper_step_eval]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k =>
      by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]; push_cast
    constructor <;> intro h <;> linarith
  simp only [is_step_function_matrix_step_filtration_foundations, step]
  refine ⟨fun a => congrArg G.upper_tail_sup (eq_of_forall_ge_iff fun k => ?_), h.dual_projection_full_below_neg_n ?_, h.projection_vanishes_beyond_n ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]; push_cast; linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]; push_cast; linarith
section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem e_mul_diff_orthogonality (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1)
    else 0 := by
  rw [mul_sub, mul, mul]; split_ifs with h
  · rw [max_eq_right h, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
private theorem e_diff_product_orthogonality (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, e_mul_diff_orthogonality mul, e_mul_diff_orthogonality mul]; by_cases h : i = j
  · subst h; simp
  · by_cases h' : i ≤ j
    · simp [h, h', show i + 1 ≤ j by omega]
    · simp [h, h', show ¬i + 1 ≤ j by omega]
private theorem e_diff_mul_succ_zero (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by
  rw [sub_mul, mul, mul, max_eq_right (by omega), max_self, sub_self]
end Chain
private theorem direct_limit_exists {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, proj_first_component (e i) = A i) ∧ ∀ i, proj_first_component (1 - e i) = C i := by
  choose e idem h_compl_submodules imC using fun i => matroid_structure_entropy_decomposition_determinant_4.compl_pair_gives_idempotent (h i)
  refine ⟨e, fun i j => ?_, h_compl_submodules, imC⟩; rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (support_le_idempotent_iff (idem i)).1 ((h_compl_submodules j).trans_le ((hA hij).trans (h_compl_submodules i).ge))
  · rw [max_eq_left hij]
    have h1 := (support_le_idempotent_iff (f := 1 - e j) (IsIdempotentElem.one_sub (idem i))).1
      ((imC j).trans_le ((hC hij).trans (imC i).ge))
    have h2 : (1 - e i) * (1 - e j) = 1 - e j - e i + e i * e j := by noncomm_ring
    rw [h2] at h1
    calc e i * e j = (1 - e j - e i + e i * e j) - (1 - e j) + e i := by abel
      _ = e i := by rw [h1]; abel
private theorem e_i_bounded_by_sup_of_differences {e : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (small : Tendsto (fun k => finite_strict_complete_distance.theta_log_map (proj_first_component (e
    k))) atTop (𝓝 0))
    (i : ℤ) : proj_first_component (e i) ≤ ⨆ l ≥ i, proj_first_component (e l - e (l + 1)) := by
  refine finite_strict_complete_distance.rank_le_of_tendsto_zero small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hik ih =>
    have hk : proj_first_component (e k) ≤ proj_first_component (e k - e (k + 1)) ⊔ proj_first_component (e (k + 1)) := by
      simpa using support_add_le_sup (e k - e (k + 1)) (e (k + 1))
    exact ih.trans (sup_le le_sup_left (hk.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥
        i) => proj_first_component (e l - e (l + 1))) k hik) _)))
theorem exists_g_from_complementary_antitone_chain {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i,
    IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (finite_strict_complete_distance.theta_log_map (A i) - finite_strict_complete_distance.theta_log_map (A (i + 1)))) :
    ∃ G : orthogonal_decomposition_probabilistic_independence_bounds M, (∀ i, G.upper_tail_sup i = A i) ∧ ∀ i, G.lower_tail_sup i = C i := by
  obtain ⟨e, mul, h_compl_submodules, imC⟩ := direct_limit_exists hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have h_idempotent_8 : ∀ i, (e i - e (i + 1)) * (e i - e (i + 1)) = e i - e (i + 1) := fun i =>
    (e_diff_product_orthogonality mul i i).trans (ite_eq_left rfl)
  have h_diff_product_zero : ∀ i j, i ≠ j → (e i - e (i + 1)) * (e j - e (j + 1)) = 0 := fun i j hij =>
    (e_diff_product_orthogonality mul i j).trans (ite_eq_right hij)
  have derivation_of_quotient_power : ∀ i, finite_strict_complete_distance.theta_log_map (proj_first_component (e i - e (i + 1))) = finite_strict_complete_distance.theta_log_map (A i) - finite_strict_complete_distance.theta_log_map (A (i + 1)) := fun i =>
      by
    have := finite_strict_complete_distance.seminorm_orthogonal_idempotent_additivity (h_idempotent_8 i) (idem (i + 1)) (e_diff_mul_succ_zero mul i)
      ((e_mul_diff_orthogonality mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this; rw [← h_compl_submodules i, ← h_compl_submodules (i + 1)]; simp only [finite_strict_complete_distance.rank_in_subset] at this; unfold proj_first_component
    linarith
  have small : Tendsto (fun k => finite_strict_complete_distance.theta_log_map (proj_first_component (e k))) atTop (𝓝 0) := by
    simpa only [bot, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.rank_bot_zero, h_compl_submodules] using valued_complete_lattice.antitone_val_tendsto_iInf hA
  have le : ∀ i, A i ≤ ⨆ l ≥ i, proj_first_component (e l - e (l + 1)) := fun i =>
    (h_compl_submodules i).ge.trans (e_i_bounded_by_sup_of_differences small i)
  let G : orthogonal_decomposition_probabilistic_independence_bounds M := ⟨fun i => e i - e (i + 1), h_idempotent_8, h_diff_product_zero,
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l
        le_rfl))),
    by simpa only [derivation_of_quotient_power] using sq⟩
  have ge : ∀ i, G.upper_tail_sup i = A i := fun i => by
    refine le_antisymm (iSup₂_le fun l hl => ?_) (le i); rw [← h_compl_submodules i]
    exact (support_le_idempotent_iff (idem i)).2 ((e_mul_diff_orthogonality mul i l).trans (ite_eq_left hl))
  refine ⟨G, ge, fun i => finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 (iSup₂_le fun l hl => ?_) ?_⟩
  · rw [← imC i]; refine (support_le_idempotent_iff (IsIdempotentElem.one_sub (idem i))).2 ?_
    rw [sub_mul, one_mul, sub_eq_self]
    exact (e_mul_diff_orthogonality mul i l).trans (ite_eq_right (by omega))
  · have h1 := finite_strict_complete_distance.rank_add_rank_eq_total_of_compl (h i); have h2 := finite_strict_complete_distance.rank_add_rank_eq_total_of_compl (G.is_compl i)
    rw [ge] at h2; linarith
end orthogonal_decomposition_probabilistic_independence_bounds
theorem existence_of_graded_object {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : orthogonal_decomposition_probabilistic_independence_bounds M,
    (∀ i : ℤ, G.upper_tail_sup i = n.step (i * δ)) ∧ (∀ i : ℤ, n.measure_m_equals_opaque_constant {i * δ} = 0 → G.lower_tail_sup i = n'.step (-(i * δ)))
        ∧
      ∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  have top : ⨆ i : ℤ, n.step (i * δ) = ⊤ := by
    refine top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋ (n.anti ?_)))
    exact (le_div_iff₀ hδ).1 (Int.floor_le _)
  have bot : ⨅ i : ℤ, n.step (i * δ) = ⊥ := by
    refine le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉ (n.anti ?_)).trans n.bot.le)
    exact (div_le_iff₀ hδ).1 (Int.le_ceil _)
  obtain ⟨G, ge, lt⟩ := orthogonal_decomposition_probabilistic_independence_bounds.exists_g_from_complementary_antitone_chain (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i =>
        h.neg_relation_step_sup_compl _)
    top bot (n.summable_step_differences_weighted hδ)
  refine ⟨G, ge, fun i hi => finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 ?_ ?_, fun S hS => (G.stab_iff_decompose_compl S).2 fun i
      => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · have h1 := finite_strict_complete_distance.rank_add_rank_eq_total_of_compl (h.is_compl hi)
    have h2 := finite_strict_complete_distance.rank_add_rank_eq_total_of_compl (G.is_compl i); rw [ge] at h2; linarith
  · rw [ge, lt]; exact h.step_decomposition_sup_inf_orthogonal_pair_lattice_steps hS _
end entropy_decomposition_determinant.probabilistic_independence_bounds
