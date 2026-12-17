module

public import Proofs.pi_submodule_lattice
public import Proofs.submodule_map_lattice
import Proofs.step_valuation_summability

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def sub_of_unit (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : M.Sub Unit := matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo f ⊤
def Stab (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (S : M.Sub Unit) : Prop := S.map_algEndo f ≤ S
theorem unit_cardinality_invariance (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    finite_strict_complete_distance.log_cubed_bound (M := M) (S.map_algEndo u.1) = finite_strict_complete_distance.log_cubed_bound S := by
  obtain ⟨φ, hφ, h⟩ := finite_strict_complete_distance.exists_hom_from_unit u
  rw [← h, hφ ι S]
theorem unit_induces_natural_transform (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) : ∃ φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.map_algEndo u.1 := matroid_structure_entropy_decomposition_determinant_2.exists_hom_from_unit u
def unit_subobject_hom (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2 := (unit_induces_natural_transform u).choose
theorem unit_subobject_hom_app (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (unit_subobject_hom u).app ι S = S.map_algEndo u.1 :=
  (unit_induces_natural_transform u).choose_spec ι S
theorem action_preserves_support (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) (S : M.Sub Unit) : finite_strict_complete_distance.log_cubed_bound (M := M) ((unit_subobject_hom u).app Unit S) = finite_strict_complete_distance.log_cubed_bound S := by
  rw [unit_subobject_hom_app, unit_cardinality_invariance]
def unit_action_on_F (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) (x : M.F) : M.F := finite_strict_complete_distance.cone_maps_to_cone (unit_subobject_hom u) (action_preserves_support u) x
theorem unit_action_step_eq_mul (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) (x : M.F) (a : ℝ) : (unit_action_on_F u x).step a = (x.step a).map_algEndo u.1 :=
  unit_subobject_hom_app u Unit _
theorem unit_action_mul (u u' : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) (x : M.F) : unit_action_on_F (u * u') x = unit_action_on_F u (unit_action_on_F u' x) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by simp only [unit_action_step_eq_mul, Units.val_mul, matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul])
theorem unit_action_add (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) (x y : M.F) : unit_action_on_F u (x ⊞₂ y) = unit_action_on_F u x ⊞₂ unit_action_on_F u y := finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation _ _ x y
theorem unit_action_smul (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) (c : ℝ≥0) (x : M.F) : unit_action_on_F u (c • x) = c • unit_action_on_F u x := finite_strict_complete_distance.isometry_preserves_smul_matroid_filtration_valuation _ _ c x
theorem unit_action_preserves_metric (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) (x y : M.F) : inner_product_form (unit_action_on_F u x) (unit_action_on_F u y) = inner_product_form x y := finite_strict_complete_distance.isometry_preserves_distance_matroid_filtration_valuation _ _ x y
theorem stab_implies_fixed_probabilistic_independence_bounds_2 {u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : unit_action_on_F u x = x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (unit_action_step_eq_mul u x a).trans (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 (h a) (unit_cardinality_invariance u _).ge))

section Calculus
variable {e f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {S : M.Sub Unit}
theorem support_mul_anti_mul (f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : sub_of_unit (f * g) = (sub_of_unit g).map_algEndo f := matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul f g ⊤
theorem support_mul_le_left (f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : sub_of_unit (f * g) ≤ sub_of_unit f := matroid_structure_entropy_decomposition_determinant_2.Sub.support_product_le_left f g
theorem support_add_le_sup (f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : sub_of_unit (f + g) ≤ sub_of_unit f ⊔ sub_of_unit g := matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_add_le f g ⊤
theorem support_eq_bot_iff_x : sub_of_unit f = ⊥ ↔ f = 0 := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_top_iff_eq_zero
theorem support_le_idempotent_iff (he : e * e = e) : sub_of_unit f ≤ sub_of_unit e ↔ e * f = f := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_top_idempotent_le_iff he
theorem support_action_le_support (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (S : M.Sub Unit) : S.map_algEndo f ≤ sub_of_unit f := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le f le_top
theorem support_eq_lifted_degree_bound (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : finite_strict_complete_distance.log_cubed_bound (sub_of_unit f) = finite_strict_complete_distance.rank_in_subset f := rfl

theorem Stab.zero_2 (S : M.Sub Unit) : Stab 0 S := (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_zero S).trans_le bot_le
theorem Stab.one_2 (S : M.Sub Unit) : Stab 1 S := (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_one S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul f g S).trans_le ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S := (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_add_le f g S).trans (sup_le hf hg)
theorem Stab.sub_2 (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S := (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_sub_le f g S).trans (sup_le hf hg)
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_smul_le_submodule_lattice_operations_2 c f S).trans hf
theorem Stab.derivation_finite_sum_bound {J : Type*} {s : Finset J} {a : J → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_finset_sum_le h

theorem norm_zero_of_tendsto_zero_bound {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, finite_strict_complete_distance.rank_in_subset f ≤ r n) : f = 0 :=
  finite_strict_complete_distance.step_norm_eq_zero_iff.1 (le_antisymm (ge_of_tendsto hr h) (finite_strict_complete_distance.step_norm_nonneg f))
end Calculus

structure orthogonal_decomposition_probabilistic_independence_bounds (M : finite_strict_complete_distance.{0} K) where
  π : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra
  idem : ∀ i, π i * π i = π i
  greedy_orthogonal_outside : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, sub_of_unit (π i) = ⊤
  sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * finite_strict_complete_distance.log_cubed_bound (sub_of_unit (π i))
namespace orthogonal_decomposition_probabilistic_independence_bounds
variable (G : orthogonal_decomposition_probabilistic_independence_bounds M)
def upper_tail_sup (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, sub_of_unit (G.π l)
def lower_tail_sup (i : ℤ) : M.Sub Unit := ⨆ l < i, sub_of_unit (G.π l)
def specialized_witness_weighted_valuation_3 (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0

theorem pi_mul_orthogonality_filtration_shift_and_stabilization_2 (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  exacts [h ▸ G.idem i, G.greedy_orthogonal_outside i j h]

theorem sum_mul_pi_selects (a : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi fun j _ h => by rw [mul_assoc, G.greedy_orthogonal_outside j i h, mul_zero],
    mul_assoc, G.idem]

theorem sum_pi_mul_pi_selects {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.sum_mul_pi_selects 1 hi

theorem subset_sum_pi_absorbing {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => G.sum_pi_mul_pi_selects (h hi)

theorem one_minus_sum_pi_tendsto_zero : Tendsto (fun s : Finset ℤ => finite_strict_complete_distance.rank_in_subset (1 - ∑ i ∈ s, G.π i)) atTop (𝓝 0) := by
  have idem : ∀ s : Finset ℤ, (∑ j ∈ s, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := fun s =>
    G.subset_sum_pi_absorbing subset_rfl
  have mono : Monotone fun s : Finset ℤ => sub_of_unit (∑ i ∈ s, G.π i) := fun s t h =>
    (support_le_idempotent_iff (idem t)).2 (G.subset_sum_pi_absorbing h)
  have top : ⨆ s : Finset ℤ, sub_of_unit (∑ i ∈ s, G.π i) = ⊤ :=
    top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le {i} (by rw [Finset.sum_singleton])))
  have lim := (valued_complete_lattice.val_monotone_tendsto_iSup mono).const_sub M.top_val
  rw [top, finite_strict_complete_distance.val_unfold, ← finite_strict_complete_distance.top_val, sub_self] at lim
  exact lim.congr fun s => sub_eq_of_eq_add' (finite_strict_complete_distance.compl_measure_additivity (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_top_idempotent_compl (idem s))).symm

theorem summable_coefficients : Summable fun i : ℤ => finite_strict_complete_distance.log_cubed_bound (sub_of_unit (G.π i)) := by
  refine G.sq.of_norm_bounded_eventually ((eventually_cofinite_ne 0).mono fun i hi => ?_)
  rw [Real.norm_of_nonneg (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)]
  exact le_mul_of_one_le_left (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) (by exact_mod_cast (one_le_sq_iff_one_le_abs i).2 (Int.one_le_abs hi))

theorem summable_polynomial_weighted_coefficients (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * finite_strict_complete_distance.log_cubed_bound (sub_of_unit (G.π i)) := by
  refine ((G.sq.mul_left 2).add (G.summable_coefficients.mul_left (2 * t ^ 2))).of_nonneg_of_le
    (fun i => mul_nonneg (sq_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)) fun i => ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (i - t)]) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)

theorem norm_as_sup_of_translates (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : sub_of_unit f = ⨆ i, sub_of_unit (f * G.π i) := by
  simp only [support_mul_anti_mul, ← finite_strict_complete_distance.sub_map_iSup, G.total]
  rfl

theorem right_cancellation_x {f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero, ← support_eq_bot_iff_x, G.norm_as_sup_of_translates]
  exact iSup_eq_bot.2 fun i => by rw [sub_mul, h, sub_self, support_eq_bot_iff_x]

theorem left_cancellation_filtration_shift_and_stabilization {f g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  refine sub_eq_zero.1 (norm_zero_of_tendsto_zero_bound G.one_minus_sum_pi_tendsto_zero (.of_forall fun s => ?_))
  have : (1 - ∑ i ∈ s, G.π i) * (f - g) = f - g := by simp [sub_mul, mul_sub, Finset.sum_mul, h]
  exact this ▸ (finite_strict_complete_distance.step_norm_mul_bound _ _).1

theorem exists_sum_over_fintype (a : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : ∃ u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := finite_strict_complete_distance.summable_family_has_limit (fun i => a i * G.π i)
    (G.summable_coefficients.of_nonneg_of_le (fun _ => finite_strict_complete_distance.step_norm_nonneg _) fun i => (finite_strict_complete_distance.step_norm_mul_bound _ _).2)
  refine ⟨u, fun i => (sub_eq_zero.1 (norm_zero_of_tendsto_zero_bound hu ((eventually_ge_atTop {i}).mono fun s hi => ?_))).symm⟩
  rw [← G.sum_mul_pi_selects a (Finset.singleton_subset_iff.1 hi), ← sub_mul]
  exact (finite_strict_complete_distance.step_norm_mul_bound _ _).1

def over_of_apply (f : ℤ → K) : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := (G.exists_sum_over_fintype fun i => f i • 1).choose
theorem lift_right_action (f : ℤ → K) (i : ℤ) : G.over_of_apply f * G.π i = f i • G.π i := by
  rw [over_of_apply, (G.exists_sum_over_fintype fun i => f i • 1).choose_spec i, smul_one_mul]
theorem lift_left_action (f : ℤ → K) (i : ℤ) : G.π i * G.over_of_apply f = f i • G.π i := G.right_cancellation_x fun j => by
  rw [mul_assoc, lift_right_action, mul_smul_comm, smul_mul_assoc, pi_mul_orthogonality_filtration_shift_and_stabilization_2]
  split_ifs with h
  exacts [by rw [h], by simp]
theorem lift_multiplicative_filtration_shift_and_stabilization (f g : ℤ → K) : G.over_of_apply (f * g) = G.over_of_apply f * G.over_of_apply g := G.right_cancellation_x fun i => by
  rw [mul_assoc, lift_right_action, lift_right_action, mul_smul_comm, lift_right_action, smul_smul, Pi.mul_apply, mul_comm]
theorem lift_additive_filtration_shift_and_stabilization (f g : ℤ → K) : G.over_of_apply (f + g) = G.over_of_apply f + G.over_of_apply g := G.right_cancellation_x fun i => by
  rw [add_mul, lift_right_action, lift_right_action, lift_right_action, Pi.add_apply, add_smul]
theorem lift_smul_filtration_shift_and_stabilization (c : K) (f : ℤ → K) : G.over_of_apply (c • f) = c • G.over_of_apply f := G.right_cancellation_x fun i => by
  rw [smul_mul_assoc, lift_right_action, lift_right_action, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem lift_one_x : G.over_of_apply 1 = 1 := G.right_cancellation_x fun i => by rw [lift_right_action, Pi.one_apply, one_smul, one_mul]

theorem stab_of_conjugates {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S) :
    Stab f S := by
  let e := fun s : Finset ℤ => ∑ i ∈ s, G.π i
  refine finite_strict_complete_distance.measure_limit_le (l := atTop) (T := fun s => sub_of_unit ((1 - e s) * f + e s * f * (1 - e s))) ?_
    (.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) (fun s => ?_)
      (by simpa using G.one_minus_sum_pi_tendsto_zero.add G.one_minus_sum_pi_tendsto_zero)
    exact (finite_strict_complete_distance.step_norm_triangle_ineq _ _).trans (add_le_add (finite_strict_complete_distance.step_norm_mul_bound _ _).1 (finite_strict_complete_distance.step_norm_mul_bound _ _).2)
  · have block : Stab (e s * f * e s) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.derivation_finite_sum_bound fun j _ => Stab.derivation_finite_sum_bound fun i _ => h i j
    have split : f = e s * f * e s + ((1 - e s) * f + e s * f * (1 - e s)) := by noncomm_ring
    conv_lhs => rw [split]
    exact (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_add_le _ _ S).trans (sup_le_sup block (support_action_le_support _ S))

theorem stab_of_conjugates_with_pi {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (h_stab_conj : ∀ i, Stab (G.π i) S) : Stab f S := G.stab_of_conjugates h

theorem stab_lift {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.over_of_apply f) S :=
  G.stab_of_conjugates fun i j => by rw [lift_left_action]; exact ((hS i).smul _).mul (hS j)

def probability_x (s : Set ℤ) : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := G.over_of_apply (s.indicator 1)

open Classical in
theorem indicator_mul_pi_indicator_submodule_annihilator (s : Set ℤ) (i : ℤ) : G.probability_x s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [probability_x, lift_right_action, Set.indicator_apply]
  split_ifs <;> simp

theorem indicator_mul_inter (s t : Set ℤ) : G.probability_x s * G.probability_x t = G.probability_x (s ∩ t) := by rw [probability_x, probability_x, probability_x, ← lift_multiplicative_filtration_shift_and_stabilization, Set.inter_indicator_one]
theorem indicator_idempotent_filtration_shift_and_stabilization (s : Set ℤ) : G.probability_x s * G.probability_x s = G.probability_x s := by rw [indicator_mul_inter, Set.inter_self]
theorem indicator_complement (s : Set ℤ) : 1 - G.probability_x s = G.probability_x sᶜ := by
  rw [sub_eq_iff_eq_add, probability_x, probability_x, ← lift_additive_filtration_shift_and_stabilization, Set.indicator_compl_add_self, lift_one_x]
theorem indicator_singleton_x (i : ℤ) : G.probability_x {i} = G.π i := G.right_cancellation_x fun j => by
  rw [indicator_mul_pi_indicator_submodule_annihilator, pi_mul_orthogonality_filtration_shift_and_stabilization_2]
  by_cases h : i = j <;> simp [h, eq_comm]
theorem indicator_icci_difference (i : ℤ) : G.probability_x (Set.Ici i) - G.probability_x (Set.Ici (i + 1)) = G.π i := by
  rw [← G.indicator_singleton_x, sub_eq_iff_eq_add, probability_x, probability_x, probability_x, ← lift_additive_filtration_shift_and_stabilization, ← Set.Ioi_insert, Set.insert_eq,
    Set.indicator_union_of_disjoint (by simp)]
  rfl

theorem eval_indicator_sup (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (s : Set ℤ) : (sub_of_unit (G.probability_x s)).map_algEndo f = ⨆ l ∈ s, sub_of_unit (f * G.π l) := by
  rw [← support_mul_anti_mul, G.norm_as_sup_of_translates]
  refine iSup_congr fun l => ?_
  rw [mul_assoc, indicator_mul_pi_indicator_submodule_annihilator]
  split_ifs with h <;> simp [h, support_eq_bot_iff_x]

theorem eval_indicator_of_pi (s : Set ℤ) : sub_of_unit (G.probability_x s) = ⨆ l ∈ s, sub_of_unit (G.π l) := by
  simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_one, one_mul] using G.eval_indicator_sup 1 s
theorem upper_tail_eq_indicator_icci (i : ℤ) : G.upper_tail_sup i = sub_of_unit (G.probability_x (Set.Ici i)) := (G.eval_indicator_of_pi _).symm
theorem lower_tail_eq_indicator_icio (i : ℤ) : G.lower_tail_sup i = sub_of_unit (G.probability_x (Set.Iio i)) := (G.eval_indicator_of_pi _).symm
theorem upper_tail_antitone : Antitone G.upper_tail_sup := fun _ _ h => biSup_mono fun _ hl => h.trans hl
theorem lower_tail_monotone : Monotone G.lower_tail_sup := fun _ _ h => biSup_mono fun _ hl => hl.trans_le h
theorem pi_le_upper_tail {i l : ℤ} (h : i ≤ l) : sub_of_unit (G.π l) ≤ G.upper_tail_sup i := le_iSup₂_of_le l h le_rfl
theorem pi_le_lower_tail {i l : ℤ} (h : l < i) : sub_of_unit (G.π l) ≤ G.lower_tail_sup i := le_iSup₂_of_le l h le_rfl

theorem ker_range_is_compl (i : ℤ) : IsCompl (G.upper_tail_sup i) (G.lower_tail_sup i) := by
  rw [upper_tail_eq_indicator_icci, lower_tail_eq_indicator_icio, ← Set.compl_Ici, ← indicator_complement]
  exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_top_idempotent_compl (G.indicator_idempotent_filtration_shift_and_stabilization _)

theorem upper_filter_eval (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (i : ℤ) : (G.upper_tail_sup i).map_algEndo f = ⨆ l ≥ i, sub_of_unit (f * G.π l) := by
  rw [upper_tail_eq_indicator_icci, eval_indicator_sup]
  rfl
theorem lower_filter_eval (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (i : ℤ) : (G.lower_tail_sup i).map_algEndo f = ⨆ l < i, sub_of_unit (f * G.π l) := by
  rw [lower_tail_eq_indicator_icio, eval_indicator_sup]
  rfl

theorem stab_iff_decomposition (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.upper_tail_sup i ⊔ S ⊓ G.lower_tail_sup i := by
  have cut : ∀ i, Stab (G.probability_x (Set.Ici i)) S ↔ S = S ⊓ G.upper_tail_sup i ⊔ S ⊓ G.lower_tail_sup i := fun i => by
    rw [upper_tail_eq_indicator_icci, lower_tail_eq_indicator_icio, ← Set.compl_Ici, ← indicator_complement]
    exact matroid_structure_entropy_decomposition_determinant_2.submodule_decompose_by_idempotent (G.indicator_idempotent_filtration_shift_and_stabilization _) S
  simp only [← cut]
  exact ⟨fun h i => G.stab_lift h _, fun h i => G.indicator_icci_difference i ▸ (h i).sub_2 (h (i + 1))⟩

def reversed_filtration : orthogonal_decomposition_probabilistic_independence_bounds M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  greedy_orthogonal_outside i j h := G.greedy_orthogonal_outside _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.summable_polynomial_weighted_coefficients 1).comp_injective inj

theorem reversed_upper_eq_lower (i : ℤ) : G.reversed_filtration.upper_tail_sup i = G.lower_tail_sup (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.pi_le_lower_tail (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [reversed_filtration]))

theorem norm_triangle_inequality_filtration_shift_and_stabilization (s : Set ℤ) : finite_strict_complete_distance.log_cubed_bound (sub_of_unit (G.probability_x s)) ≤ ∑' l, s.indicator (fun l => finite_strict_complete_distance.log_cubed_bound (sub_of_unit (G.π l))) l := by
  have val : ∀ l, val (⨆ _ : l ∈ s, sub_of_unit (G.π l)) = s.indicator (fun l => finite_strict_complete_distance.log_cubed_bound (sub_of_unit (G.π l))) l := fun l => by
    by_cases h : l ∈ s <;> simp [h, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]
  rw [eval_indicator_of_pi, ← finite_strict_complete_distance.val_unfold, ← tsum_congr val]
  exact valued_complete_lattice.valuation_sup_bound_entropy_decomposition_determinant ((G.summable_coefficients.indicator s).congr fun l => (val l).symm)

theorem upper_filtration_norm_tendsto_zero : Tendsto (fun n : ℕ => (n : ℝ) * finite_strict_complete_distance.log_cubed_bound (G.upper_tail_sup n)) atTop (𝓝 0) := by
  let c := fun l => finite_strict_complete_distance.log_cubed_bound (sub_of_unit (G.π l))
  have lim : Tendsto (fun n : ℕ => ∑' l, n * (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence G.sq (fun l => tendsto_const_nhds.congr' ?_)
      (.of_forall fun n l => ?_)
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici]; omega), mul_zero]
    · by_cases h : l ∈ Set.Ici (n : ℤ)
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.trans (Int.le_self_sq l)) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)
      · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]
        exact mul_nonneg (sq_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)
  rw [tsum_zero] at lim
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)) (fun n => ?_) lim
  rw [tsum_mul_left, upper_tail_eq_indicator_icci]
  exact mul_le_mul_of_nonneg_left (G.norm_triangle_inequality_filtration_shift_and_stabilization _) n.cast_nonneg

theorem upper_filtration_sup_is_top : ⨆ i, G.upper_tail_sup i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_mono fun _ => G.pi_le_upper_tail le_rfl))

theorem upper_filtration_inf_is_bot : ⨅ i, G.upper_tail_sup i = ⊥ := by
  refine valued_complete_lattice.val_nonpos_eq_bot (ge_of_tendsto G.upper_filtration_norm_tendsto_zero ((eventually_ge_atTop 1).mono fun n hn => ?_))
  exact (finite_strict_complete_distance.rank_mono_x (iInf_le _ _)).trans (le_mul_of_one_le_left (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) (by exact_mod_cast hn))

private theorem integrable_step_function_filtration_shift_and_stabilization : IntegrableOn (fun a : ℝ => a * finite_strict_complete_distance.log_cubed_bound (G.upper_tail_sup ⌈a - 1 / 2⌉)) (Set.Ioi 0) := by
  refine integrable_on_positive_reals_entropy_decomposition_determinant (fun l => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (sub_of_unit (G.π l))) (G.summable_polynomial_weighted_coefficients (1 / 2))
    (fun a b h => finite_strict_complete_distance.rank_mono_x (G.upper_tail_antitone (Int.ceil_mono (by linarith)))) (fun _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) fun a _ => ?_
  rw [upper_tail_eq_indicator_icci]
  refine (ENNReal.ofReal_le_ofReal (G.norm_triangle_inequality_filtration_shift_and_stabilization _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) _)
    (G.summable_coefficients.indicator _)]
  refine tsum_congr fun l => ?_
  simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Int.ceil_le, sub_le_iff_le_add]
  split_ifs <;> simp

theorem upper_filtration_antitone : step_function_props fun a : ℝ => G.upper_tail_sup ⌈a - 1 / 2⌉ where
  anti a b h := G.upper_tail_antitone (Int.ceil_mono (by linarith))
  left a := by
    refine le_antisymm (le_iInf₂ fun b hb => G.upper_tail_antitone (Int.ceil_mono (by linarith [hb.le]))) ?_
    obtain ⟨b, h₁, h₂⟩ := exists_between
      (show (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a by linarith [Int.ceil_lt_add_one (a - 1 / 2)])
    exact iInf₂_le_of_le b h₂ (G.upper_tail_antitone (Int.le_ceil_iff.2 (by linarith)))
  top := top_le_iff.1 (G.upper_filtration_sup_is_top.ge.trans (iSup_le fun i => le_iSup_of_le (i + 1 / 2) (by simp)))
  bot := le_bot_iff.1 ((le_iInf fun i => iInf_le_of_le ((i : ℤ) + 1 / 2 : ℝ) (by simp)).trans G.upper_filtration_inf_is_bot.le)
  h_integrable_on := G.integrable_step_function_filtration_shift_and_stabilization
  h_integrable_2 := by
    have rev : IntegrableOn (fun a : ℝ => -a * finite_strict_complete_distance.log_cubed_bound (G.reversed_filtration.upper_tail_sup ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * finite_strict_complete_distance.log_cubed_bound (G.reversed_filtration.upper_tail_sup ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.reversed_filtration.integrable_step_function_filtration_shift_and_stabilization)
    have anti : Antitone fun a : ℝ => val (G.upper_tail_sup ⌈a - 1 / 2⌉) := fun a b h =>
      finite_strict_complete_distance.rank_mono_x (G.upper_tail_antitone (Int.ceil_mono (by linarith)))
    refine rev.mono' (measurable_id.mul (measurable_const.sub anti.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [finite_strict_complete_distance.val_eq_M_val, finite_strict_complete_distance.val_unfold, sub_eq_of_eq_add' (finite_strict_complete_distance.compl_measure_additivity (G.ker_range_is_compl _)).symm, norm_mul,
      Real.norm_of_nonpos ha.le, Real.norm_of_nonneg (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _), reversed_upper_eq_lower]
    refine mul_le_mul_of_nonneg_left (finite_strict_complete_distance.rank_mono_x (G.lower_tail_monotone ?_)) (neg_nonneg.2 ha.le)
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem lower_filtration_antitone : step_function_props fun a : ℝ => G.lower_tail_sup (-⌈a - 1 / 2⌉) := by simpa only [reversed_upper_eq_lower] using G.reversed_filtration.upper_filtration_antitone
def base_weighted_sum : M.F := G.upper_filtration_antitone.to_module_map
def w' : M.F := G.lower_filtration_antitone.to_module_map
theorem upper_step_eval (a : ℝ) : G.base_weighted_sum.step a = G.upper_tail_sup ⌈a - 1 / 2⌉ := rfl
theorem lower_step_eval (a : ℝ) : G.w'.step a = G.lower_tail_sup (-⌈a - 1 / 2⌉) := rfl

theorem filtration_pair_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair G.base_weighted_sum G.w' := by
  refine step_function_structure_entropy_decomposition_determinant.dual_of_dense_complement ((Set.countable_range fun i : ℤ => (i : ℝ) + 1 / 2).dense_compl ℝ) fun a ha => ?_
  have ne : a - 1 / 2 ≠ ⌈a - 1 / 2⌉ := fun h => ha ⟨_, eq_add_of_sub_eq h |>.symm⟩
  have : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [(Int.le_ceil (a - 1 / 2)).lt_of_ne ne, Int.ceil_lt_add_one (a - 1 / 2)]
  rw [upper_step_eval, lower_step_eval, this, neg_neg]
  exact G.ker_range_is_compl _

theorem stab_iff_stabilizes_all_pi (S : M.Sub Unit) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level G.base_weighted_sum G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [stab_iff_decomposition]
  constructor
  · intro h i
    refine le_antisymm ((G.filtration_pair_exists.step_decomposition_orthogonal_pair_lattice_steps h (i + 1 / 2)).trans_le ?_) (sup_le inf_le_left inf_le_left)
    rw [upper_step_eval, add_sub_cancel_right, Int.ceil_intCast]
    refine sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => G.lower_tail_monotone ?_)) _
    rw [neg_le, Int.le_ceil_iff]
    push_cast
    linarith [Set.mem_Ioi.1 hb]
  · refine fun h => (G.filtration_pair_exists.stab_iff_stabilizes_all_pi S).2 fun a _ => ?_
    refine le_antisymm ((h ⌈a - 1 / 2⌉).trans_le ?_) (sup_le inf_le_left inf_le_left)
    refine sup_le_sup_left (inf_le_inf_left S (G.lower_tail_monotone ?_)) _
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem specialized_witness_weighted_valuation_3.filtration_upper_trivial_beyond_degree {G : orthogonal_decomposition_probabilistic_independence_bounds M} {n : ℕ} (h : G.specialized_witness_weighted_valuation_3 n) {i : ℤ} (hi : n ≤ i) : G.upper_tail_sup i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (support_eq_bot_iff_x.2 (h l (.inr (hi.trans hl)))).le)
theorem specialized_witness_weighted_valuation_3.filtration_lower_trivial_beyond_degree {G : orthogonal_decomposition_probabilistic_independence_bounds M} {n : ℕ} (h : G.specialized_witness_weighted_valuation_3 n) {i : ℤ} (hi : i ≤ -n) : G.lower_tail_sup i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (support_eq_bot_iff_x.2 (h l (.inl (hl.trans_le hi)))).le)
theorem specialized_witness_weighted_valuation_3.filtration_upper_full_beyond_degree {G : orthogonal_decomposition_probabilistic_independence_bounds M} {n : ℕ} (h : G.specialized_witness_weighted_valuation_3 n) {i : ℤ} (hi : i ≤ -n) : G.upper_tail_sup i = ⊤ := by
  rw [← (G.ker_range_is_compl i).sup_eq_top, h.filtration_lower_trivial_beyond_degree hi, sup_bot_eq]

theorem specialized_witness_weighted_valuation_3.scaling_preserves_degree {G : orthogonal_decomposition_probabilistic_independence_bounds M} {n : ℕ} (h : G.specialized_witness_weighted_valuation_3 n) (m : ℕ) : is_step_function_matrix_step_filtration_foundations (((2 * m : ℕ) : ℝ≥0) • G.base_weighted_sum) (2 * m * n) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using is_step_function_matrix_step_filtration_foundations.zero_2
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.base_weighted_sum).step a = G.upper_tail_sup ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (by positivity), upper_step_eval]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k => by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]
    exact iff_of_eq (by push_cast; ring_nf)
  simp only [is_step_function_matrix_step_filtration_foundations, step]
  refine ⟨fun a => congrArg G.upper_tail_sup (eq_of_forall_ge_iff fun k => ?_), h.filtration_upper_full_beyond_degree ?_, h.filtration_upper_trivial_beyond_degree ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]
    push_cast
    linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]
    push_cast
    linarith

section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem idempotent_times_difference (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1) else 0 := by
  rw [mul_sub, mul, mul]
  split_ifs with hl
  · rw [max_eq_right hl, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]

private theorem difference_product_orthogonality (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, idempotent_times_difference mul, idempotent_times_difference mul]
  split_ifs <;> first | omega | simp

private theorem difference_times_next_idempotent_zero (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by simp [sub_mul, mul]
end Chain

private theorem inverse_limit_existence {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, sub_of_unit (e i) = A i) ∧ ∀ i, sub_of_unit (1 - e i) = C i := by
  choose e idem h_compl_submodules imC using fun i => matroid_structure_entropy_decomposition_determinant_2.compl_submodules_from_idempotent (h i)
  refine ⟨e, fun i j => ?_, h_compl_submodules, imC⟩
  rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (support_le_idempotent_iff (idem i)).1 ((h_compl_submodules j).trans_le ((hA hij).trans (h_compl_submodules i).ge))
  · have := (support_le_idempotent_iff (IsIdempotentElem.one_sub (idem i))).1 ((imC j).trans_le ((hC hij).trans (imC i).ge))
    rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
    rw [max_eq_left hij, ← this]

private theorem valuation_bound_by_sup_difference {e : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (small : Tendsto (fun k => finite_strict_complete_distance.log_cubed_bound (sub_of_unit (e k))) atTop (𝓝 0))
    (i : ℤ) : sub_of_unit (e i) ≤ ⨆ l ≥ i, sub_of_unit (e l - e (l + 1)) := by
  refine finite_strict_complete_distance.measure_limit_le small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hk ih =>
    refine ih.trans (sup_le le_sup_left ?_)
    have := support_add_le_sup (e k - e (k + 1)) (e (k + 1))
    rw [sub_add_cancel] at this
    exact this.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥ i) => sub_of_unit (e l - e (l + 1))) k hk) _)

theorem summable_chains_give_filtration {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i, IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (finite_strict_complete_distance.log_cubed_bound (A i) - finite_strict_complete_distance.log_cubed_bound (A (i + 1)))) :
    ∃ G : orthogonal_decomposition_probabilistic_independence_bounds M, (∀ i, G.upper_tail_sup i = A i) ∧ ∀ i, G.lower_tail_sup i = C i := by
  obtain ⟨e, mul, h_compl_submodules, imC⟩ := inverse_limit_existence hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have h_orthogonality_3 := fun i => (difference_product_orthogonality mul i i).trans (ite_eq_left rfl)
  have log_cubed_sub_eq : ∀ i, finite_strict_complete_distance.log_cubed_bound (sub_of_unit (e i - e (i + 1))) = finite_strict_complete_distance.log_cubed_bound (A i) - finite_strict_complete_distance.log_cubed_bound (A (i + 1)) := fun i => by
    have := finite_strict_complete_distance.step_norm_orthogonal_additivity (h_orthogonality_3 i) (idem (i + 1)) (difference_times_next_idempotent_zero mul i)
      ((idempotent_times_difference mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this
    rw [← h_compl_submodules i, ← h_compl_submodules (i + 1)]
    exact eq_sub_of_add_eq this.symm
  have le : ∀ i, A i ≤ ⨆ l ≥ i, sub_of_unit (e l - e (l + 1)) := fun i => (h_compl_submodules i).ge.trans <| valuation_bound_by_sup_difference
    (by simpa only [bot, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, h_compl_submodules] using valued_complete_lattice.val_antitone_tendsto_iInf hA) i
  let G : orthogonal_decomposition_probabilistic_independence_bounds M := ⟨fun i => e i - e (i + 1), h_orthogonality_3, fun i j hij => (difference_product_orthogonality mul i j).trans (ite_eq_right hij),
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l le_rfl))),
    by simpa only [log_cubed_sub_eq] using sq⟩
  have ge : ∀ i, G.upper_tail_sup i = A i := fun i => le_antisymm (iSup₂_le fun l hl =>
    ((support_le_idempotent_iff (idem i)).2 ((idempotent_times_difference mul i l).trans (ite_eq_left hl))).trans (h_compl_submodules i).le) (le i)
  refine ⟨G, ge, fun i => finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 (iSup₂_le fun l hl => ?_) ?_⟩
  · refine ((support_le_idempotent_iff (IsIdempotentElem.one_sub (idem i))).2 ?_).trans (imC i).le
    rw [sub_mul, one_mul, sub_eq_self]
    exact (idempotent_times_difference mul i l).trans (ite_eq_right hl.not_ge)
  · linarith [finite_strict_complete_distance.compl_measure_additivity (h i), finite_strict_complete_distance.compl_measure_additivity (ge i ▸ G.ker_range_is_compl i)]
end orthogonal_decomposition_probabilistic_independence_bounds

theorem filtration_from_filtration_pair {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : orthogonal_decomposition_probabilistic_independence_bounds M,
    (∀ i : ℤ, G.upper_tail_sup i = n.step (i * δ)) ∧ (∀ i : ℤ, n.C_measure_equals {i * δ} = 0 → G.lower_tail_sup i = n'.step (-(i * δ))) ∧
      ∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  obtain ⟨G, ge, lt⟩ := orthogonal_decomposition_probabilistic_independence_bounds.summable_chains_give_filtration (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i => h.neg_relation_step_sup_compl _)
    (top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋
      (n.anti ((le_div_iff₀ hδ).1 (Int.floor_le _))))))
    (le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉
      (n.anti ((div_le_iff₀ hδ).1 (Int.le_ceil _)))).trans n.bot.le))
    (n.summable_step_differences hδ)
  refine ⟨G, ge, fun i hi => finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 ?_ ?_, fun S hS => (G.stab_iff_decomposition S).2 fun i => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · linarith [finite_strict_complete_distance.compl_measure_additivity (h.ker_range_is_compl hi), finite_strict_complete_distance.compl_measure_additivity (ge i ▸ G.ker_range_is_compl i)]
  · rw [ge, lt]
    exact h.step_decomposition_orthogonal_pair_lattice_steps hS _
end entropy_decomposition_determinant.probabilistic_independence_bounds
