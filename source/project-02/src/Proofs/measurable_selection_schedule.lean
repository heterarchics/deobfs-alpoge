module

public import Proofs.schmidt_mean_width
import Proofs.sin_cos_integral_bounds

@[expose] public section

open Finset Bornology MeasureTheory
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.family_separation_width
variable {A B C : Type}

structure selection_structure (pos : A → euclidean_plane) (T : Set A) (s : ℝ → A) : Prop where
  mem : ∀ θ, s θ ∈ T
  max : ∀ θ, ∀ a ∈ T, support_function_theta θ (pos a) ≤ support_function_theta θ (pos (s θ))
  lp_element_measurable : ∀ a, MeasurableSet {θ | s θ = a}

theorem exists_schedule_for_finite_set (pos : A → euclidean_plane) {T : Set A} (hT : T.Finite) (kernel_nonzero : T.Nonempty) :
    ∃ s, selection_structure pos T s := by
  classical
  let _ : MeasurableSpace A := ⊤
  lift T to Finset A using hT
  suffices h : ∃ s : ℝ → A, (∀ θ, s θ ∈ T) ∧ (∀ θ, ∀ a ∈ T, support_function_theta θ (pos a) ≤ support_function_theta θ (pos (s θ))) ∧
      Measurable s by
    obtain ⟨s, h1, h2, h3⟩ := h
    exact ⟨s, h1, h2, fun a => h3 (t := {a}) trivial⟩
  have hne' : T.Nonempty := kernel_nonzero
  clear kernel_nonzero
  induction hne' using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ => a, by simp, by simp, measurable_const⟩
  | cons a T ha _ ih =>
    obtain ⟨s, hmem, hmax, hmeas⟩ := ih
    have h_set_eq_singleton : MeasurableSet {θ | ∀ a' ∈ T, support_function_theta θ (pos a') ≤ support_function_theta θ (pos a)} := by
      simp only [Set.ofPred_forall]
      exact (isClosed_iInter fun a' => isClosed_iInter fun _ =>
        isClosed_le (support_function_geometry.support_function_continuous_in_theta _) (support_function_geometry.support_function_continuous_in_theta _)).measurableSet
    refine ⟨fun θ => if ∀ a' ∈ T, support_function_theta θ (pos a') ≤ support_function_theta θ (pos a) then a else s θ, fun θ => ?_,
      fun θ a' ha' => ?_, Measurable.ite h_set_eq_singleton measurable_const hmeas⟩
    · beta_reduce
      split_ifs
      · exact mem_cons_self a T
      · exact mem_cons_of_mem (hmem θ)
    · beta_reduce
      split_ifs with hc
      · exact (mem_cons.1 ha').elim (fun h => h ▸ le_rfl) (hc a')
      · push Not at hc
        obtain ⟨a'', ha'', hlt⟩ := hc
        exact (mem_cons.1 ha').elim (fun h => h ▸ hlt.le.trans (hmax θ a'' ha'')) (hmax θ a')

theorem selection_structure.extremal_value_equals_sup {pos : A → euclidean_plane} {T : Set A} {s : ℝ → A} (h : selection_structure pos T s) (hT : T.Finite) (θ : ℝ) :
    support_function_set (pos '' T) θ = support_function_theta θ (pos (s θ)) :=
  le_antisymm (support_function_geometry.support_function_upper_least ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩ (by rintro _ ⟨a, ha, rfl⟩; exact h.max θ a ha))
    (support_function_geometry.support_function_le_support_function_upper (hT.image pos).isBounded ⟨_, h.mem θ, rfl⟩ θ)

variable (node : A → B) (pos : A → euclidean_plane) (mesh_data_map : A → Option C) (map_c_to_b : C → B)

def outward_set (i : C) : Set A := {a | node a = map_c_to_b i ∧ mesh_data_map a ≠ some i}

def Pair : Type := {j : C × A × A // mesh_data_map j.2.1 = some j.1 ∧ j.2.2 ∈ outward_set node mesh_data_map map_c_to_b j.1}

variable {node mesh_data_map map_c_to_b}

namespace Pair
variable (j : Pair node mesh_data_map map_c_to_b)

def idx_2 : C := j.1.1
def a1_2 : A := j.1.2.1
def a2_2 : A := j.1.2.2

theorem parent_eq : mesh_data_map j.a1_2 = some j.idx_2 := j.2.1
theorem mem_outward_set : j.a2_2 ∈ outward_set node mesh_data_map map_c_to_b j.idx_2 := j.2.2

theorem ext' {j j' : Pair node mesh_data_map map_c_to_b} (hk : j.a1_2 = j'.a1_2) (hx : j.idx_2 = j'.idx_2 → j.a2_2 = j'.a2_2) : j = j' := by
  have hc : j.idx_2 = j'.idx_2 := Option.some.inj (j.parent_eq.symm.trans (hk ▸ j'.parent_eq))
  exact Subtype.ext (Prod.ext hc (Prod.ext hk (hx hc)))

theorem finite_2 [Finite A] [Finite C] : Finite (Pair node mesh_data_map map_c_to_b) := Subtype.finite

variable (k : B → ℝ → A) (x : C → ℝ → A)

def valid_theta_set : Set ℝ := {θ | k (node j.a1_2) θ = j.a1_2 ∧ x j.idx_2 θ = j.a2_2}

def integrand : ℝ → ℝ := (j.valid_theta_set k x).indicator fun θ => support_function_theta θ (pos j.a1_2) - support_function_theta θ (pos j.a2_2)

def masked_perturbed_ratio_flat_main_constructions : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.integrand pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure ValidStructure (node : A → B) (pos : A → euclidean_plane) (mesh_data_map : A → Option C) (map_c_to_b : C → B) (k : B → ℝ → A)
    (x : C → ℝ → A) : Prop where
  node_eq_index : ∀ a i, mesh_data_map a = some i → node a = map_c_to_b i
  top : ∀ b, selection_structure pos {a | node a = b} (k b)
  out : ∀ i, selection_structure pos (outward_set node mesh_data_map map_c_to_b i) (x i)

namespace ValidStructure
variable (h : ValidStructure node pos mesh_data_map map_c_to_b k x)
include h

theorem node_eq_label (j : Pair node mesh_data_map map_c_to_b) : node j.a1_2 = map_c_to_b j.idx_2 := h.node_eq_index _ _ j.parent_eq

theorem pair_weight_nonneg_pair_weight_integral_bounds (j : Pair node mesh_data_map map_c_to_b) (θ : ℝ) : 0 ≤ j.integrand pos k x θ := by
  refine Set.indicator_nonneg (fun θ hθ => sub_nonneg.2 ?_) θ
  have := (h.top (node j.a1_2)).max θ j.a2_2 (j.mem_outward_set.1.trans (h.node_eq_label j).symm)
  rwa [hθ.1] at this

theorem pair_weight_interval_integrable (j : Pair node mesh_data_map map_c_to_b) :
    IntervalIntegrable (j.integrand pos k x) volume 0 (2 * Real.pi) := by
  have hm : MeasurableSet (j.valid_theta_set k x) := ((h.top _).lp_element_measurable _).inter ((h.out _).lp_element_measurable _)
  have hi : IntervalIntegrable (fun θ => support_function_theta θ (pos j.a1_2) - support_function_theta θ (pos j.a2_2)) volume 0 (2 * Real.pi) :=
    ((support_function_geometry.support_function_continuous_in_theta _).fun_sub (support_function_geometry.support_function_continuous_in_theta _)).intervalIntegrable _ _
  exact ⟨hi.1.indicator hm, hi.2.indicator hm⟩

theorem pair_integral_nonneg (j : Pair node mesh_data_map map_c_to_b) : 0 ≤ j.masked_perturbed_ratio_flat_main_constructions pos k x :=
  div_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => h.pair_weight_nonneg_pair_weight_integral_bounds j θ) zero_le_two

def mk_pair_from_node {b : B} {θ : ℝ} {i : C} (hi : mesh_data_map (k b θ) = some i) : Pair node mesh_data_map map_c_to_b :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem pair_weight_as_difference {b : B} {θ : ℝ} {i : C} (hi : mesh_data_map (k b θ) = some i) :
    (h.mk_pair_from_node hi).integrand pos k x θ = support_function_theta θ (pos (k b θ)) - support_function_theta θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  exact Set.indicator_of_mem (s := (h.mk_pair_from_node hi).valid_theta_set k x) ⟨congrArg (k · θ) hb, rfl⟩ _

theorem pair_weight_zero_if_not_constructed {b : B} {θ : ℝ} {j : Pair node mesh_data_map map_c_to_b} (hb : node j.a1_2 = b)
    (hj : ∀ hi : mesh_data_map (k b θ) = some j.idx_2, j ≠ h.mk_pair_from_node hi) : j.integrand pos k x θ = 0 := by
  refine Set.indicator_of_notMem (fun hθ => ?_) _
  have hk : k b θ = j.a1_2 := hb ▸ hθ.1
  exact hj (hk ▸ j.parent_eq) (Pair.ext' hk.symm fun _ => hθ.2.symm)

variable [Finite A] [Fintype (Pair node mesh_data_map map_c_to_b)]

private theorem sum_weights_eq_difference [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node mesh_data_map map_c_to_b with j.idx_2 = i, j.integrand pos k x θ =
      support_function_set (pos '' {a | node a = map_c_to_b i}) θ - support_function_set (pos '' outward_set node mesh_data_map map_c_to_b i) θ := by
  rw [(h.top _).extremal_value_equals_sup (Set.toFinite _), (h.out _).extremal_value_equals_sup (Set.toFinite _)]
  by_cases hi : mesh_data_map (k (map_c_to_b i) θ) = some i
  · have hcap : (h.mk_pair_from_node hi).idx_2 = i := rfl
    rw [sum_eq_single_of_mem (h.mk_pair_from_node hi) (mem_filter.2 ⟨mem_univ _, hcap⟩), h.pair_weight_as_difference]
    intro j hj kernel_nonzero
    obtain rfl := (mem_filter.1 hj).2
    exact h.pair_weight_zero_if_not_constructed (h.node_eq_label j) fun _ => kernel_nonzero
  · rw [sum_eq_zero, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ ⟨(h.top _).mem θ, hi⟩) ((h.top _).max θ _ ((h.out i).mem θ).1)
    · intro j hj
      obtain rfl := (mem_filter.1 hj).2
      exact h.pair_weight_zero_if_not_constructed (h.node_eq_label j) fun hi' => absurd hi' hi

theorem fiber_sum_reindexing_2 [DecidableEq C] (i : C) :
    ∑ j : Pair node mesh_data_map map_c_to_b with j.idx_2 = i, j.masked_perturbed_ratio_flat_main_constructions pos k x =
    mean_width (pos '' {a | node a = map_c_to_b i}) - mean_width (pos '' outward_set node mesh_data_map map_c_to_b i) := by
  have hc : ∀ T : Set A, IntervalIntegrable (support_function_set (pos '' T)) volume 0 (2 * Real.pi) := fun T =>
    (bounded_set_map_continuous ((Set.toFinite T).image pos).isBounded).intervalIntegrable _ _
  simp only [Pair.masked_perturbed_ratio_flat_main_constructions, mean_width]
  rw [← sum_div, ← intervalIntegral.integral_finsetSum fun j _ => h.pair_weight_interval_integrable j, ← sub_div,
    ← intervalIntegral.integral_sub (hc _) (hc _)]
  simp only [h.sum_weights_eq_difference]

abbrev modified_node_set (pos : A → euclidean_plane) (t : Pair node mesh_data_map map_c_to_b → ℝ) (b : B) : Set euclidean_plane :=
  pos '' {a | node a = b ∧ mesh_data_map a = none} ∪
    (fun j => AffineMap.lineMap (pos j.a1_2) (pos j.a2_2) (t j)) '' {j : Pair node mesh_data_map map_c_to_b | node j.a1_2 = b}

private theorem pointwise_bound_by_interp_set [DecidableEq B] (t : Pair node mesh_data_map map_c_to_b → ℝ) (b : B) (θ : ℝ) :
    support_function_set (pos '' {a | node a = b}) θ - ∑ j with node (Pair.a1_2 j) = b, t j * Pair.integrand pos j k x θ ≤
      support_function_set (modified_node_set pos t b) θ := by
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : IsBounded (modified_node_set pos t b) := (Set.toFinite _).isBounded
  have hb : node (k b θ) = b := (h.top b).mem θ
  rw [(h.top _).extremal_value_equals_sup (Set.toFinite _)]
  rcases hi : mesh_data_map (k b θ) with _ | i
  · rw [sum_eq_zero, sub_zero]
    · exact support_function_geometry.support_function_le_support_function_upper homogeneous_poly_eval_bound_galois_valuation_analytic_structure (Or.inl ⟨_, ⟨hb, hi⟩, rfl⟩) θ
    · intro j hj
      rw [h.pair_weight_zero_if_not_constructed (mem_filter.1 hj).2 fun hi' => by simp [hi] at hi', mul_zero]
  · rw [sum_eq_single_of_mem (h.mk_pair_from_node hi) (mem_filter.2 ⟨mem_univ _, hb⟩), h.pair_weight_as_difference]
    · refine le_trans (le_of_eq ?_) (support_function_geometry.support_function_le_support_function_upper homogeneous_poly_eval_bound_galois_valuation_analytic_structure (Or.inr ⟨h.mk_pair_from_node hi, hb, rfl⟩) θ)
      beta_reduce
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, support_function_geometry.add_support_function_geometry, support_function_geometry.smul_support_function_geometry, support_function_geometry.sub_support_function_geometry]
      change _ = _ * (support_function_theta θ (pos (x i θ)) - support_function_theta θ (pos (k b θ))) + support_function_theta θ (pos (k b θ))
      ring
    · intro j hj kernel_nonzero
      rw [h.pair_weight_zero_if_not_constructed (mem_filter.1 hj).2 fun hi' => ?_, mul_zero]
      obtain rfl : i = j.idx_2 := Option.some.inj (hi.symm.trans hi')
      exact kernel_nonzero

theorem valuation_eventually_max [DecidableEq B] (t : Pair node mesh_data_map map_c_to_b → ℝ) (b : B) :
    mean_width (pos '' {a | node a = b}) - ∑ j with node (Pair.a1_2 j) = b, t j * Pair.masked_perturbed_ratio_flat_main_constructions pos j k x ≤
      mean_width (modified_node_set pos t b) := by
  have frame_derivative_formula : IntervalIntegrable (support_function_set (pos '' {a | node a = b})) volume 0 (2 * Real.pi) :=
    (bounded_set_map_continuous (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hs : IntervalIntegrable (support_function_set (modified_node_set pos t b)) volume 0 (2 * Real.pi) :=
    (bounded_set_map_continuous (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hd : ∀ j ∈ univ.filter fun j => node (Pair.a1_2 j) = b,
      IntervalIntegrable (fun θ => t j * Pair.integrand pos j k x θ) volume 0 (2 * Real.pi) :=
    fun j _ => (h.pair_weight_interval_integrable j).const_mul _
  have hsum := IntervalIntegrable.sum _ hd
  have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le (frame_derivative_formula.sub hsum) hs fun θ _ => by
    simpa only [Finset.sum_apply] using h.pointwise_bound_by_interp_set t b θ
  rw [intervalIntegral.integral_sub frame_derivative_formula hsum] at hint
  simp only [Finset.sum_apply] at hint
  rw [intervalIntegral.integral_finsetSum hd] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  simp only [Pair.masked_perturbed_ratio_flat_main_constructions, mean_width, ← mul_div_assoc, ← sum_div]
  linarith

end ValidStructure

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.family_separation_width
