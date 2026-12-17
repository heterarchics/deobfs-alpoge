module

public import Proofs.mean_width_properties
import Proofs.trig_integral_bounds

@[expose] public section

open Finset Bornology MeasureTheory
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.family_separation_width
variable {A B C : Type}

structure selection_structure (pos : A → grid_pair) (T : Set A) (s : ℝ → A) : Prop where
  mem : ∀ θ, s θ ∈ T
  max : ∀ θ, ∀ a ∈ T, support_function_theta θ (pos a) ≤ support_function_theta θ (pos (s θ))
  measurable_coe_x : ∀ a, MeasurableSet {θ | s θ = a}

theorem finite_set_has_element (pos : A → grid_pair) {T : Set A} (hT : T.Finite) (kernel_nonzero : T.Nonempty) :
    ∃ s, selection_structure pos T s := by
  classical
  have key (S : Finset A) (hS : S.Nonempty) : ∃ s, selection_structure pos (S : Set A) s := by
    refine hS.cons_induction
      (fun a => ⟨fun _ => a, fun _ => by simp, by simp, fun _ => .const _⟩) ?_
    rintro a S ha - ⟨s, hs⟩
    set P : Set ℝ := {θ | ∀ b ∈ S, support_function_theta θ (pos b) ≤ support_function_theta θ (pos a)} with h_p_def_2
    have hP : MeasurableSet P := by
      simp only [h_p_def_2, Set.setOf_forall]
      exact S.measurableSet_biInter fun b _ => (isClosed_le (support_function_geometry.support_function_continuous_in_theta _)
        (support_function_geometry.support_function_continuous_in_theta _)).measurableSet
    refine ⟨fun θ => if θ ∈ P then a else s θ, fun θ => ?_, fun θ b hb => ?_, fun c => ?_⟩
    · split_ifs <;> simp [Finset.mem_coe.1 (hs.mem θ)]
    · obtain rfl | hb := Finset.mem_cons.1 hb <;> split_ifs with hθ
      · exact le_rfl
      · simp only [h_p_def_2, Set.mem_ofPred_eq, not_forall, not_le] at hθ
        obtain ⟨c, hc, hlt⟩ := hθ
        exact hlt.le.trans (hs.max θ c hc)
      · exact hθ b hb
      · exact hs.max θ b hb
    · simp only [ite_eq_iff]
      exact (hP.inter (.const _)).union (hP.compl.inter (hs.measurable_coe_x c))
  simpa using key hT.toFinset (by simpa using kernel_nonzero)

theorem selection_structure.pos_image_theta_eq_pos_s_theta {pos : A → grid_pair} {T : Set A} {s : ℝ → A} (h : selection_structure pos T s)
    (hT : T.Finite) (θ : ℝ) :
    support_function_set (pos '' T) θ = support_function_theta θ (pos (s θ)) :=
  le_antisymm (support_function_geometry.support_function_of_set_least_upper_bound ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩
      fun _ ⟨a, ha, e⟩ => e ▸ h.max θ a ha)
    (support_function_geometry.support_function_le_support_function_of_set (hT.image pos).isBounded (Set.mem_image_of_mem pos (h.mem θ)) θ)

variable (node : A → B) (pos : A → grid_pair) (mesh_data_map : A → Option C) (map_c_to_b : C → B)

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

theorem pair_finite_instance [Finite A] [Finite C] : Finite (Pair node mesh_data_map map_c_to_b) := by
  unfold Pair; infer_instance

variable (k : B → ℝ → A) (x : C → ℝ → A)

def valid_theta_set : Set ℝ := {θ | k (node j.a1_2) θ = j.a1_2 ∧ x j.idx_2 θ = j.a2_2}

def integrand : ℝ → ℝ := (j.valid_theta_set k x).indicator fun θ => support_function_theta θ (pos j.a1_2) - support_function_theta θ (pos j.a2_2)

def action_2 : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.integrand pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure pair_structure_family_separation_width (node : A → B) (pos : A → grid_pair) (mesh_data_map : A → Option C) (map_c_to_b : C → B)
    (k : B → ℝ → A) (x : C → ℝ → A) : Prop where
  node_eq_index : ∀ a i, mesh_data_map a = some i → node a = map_c_to_b i
  top : ∀ b, selection_structure pos {a | node a = b} (k b)
  out : ∀ i, selection_structure pos (outward_set node mesh_data_map map_c_to_b i) (x i)

namespace pair_structure_family_separation_width
variable (h : pair_structure_family_separation_width node pos mesh_data_map map_c_to_b k x)
include h

theorem pair_node_eq_child (j : Pair node mesh_data_map map_c_to_b) : node j.a1_2 = map_c_to_b j.idx_2 :=
  h.node_eq_index _ _ j.parent_eq

theorem pair_function_interval_integrable (j : Pair node mesh_data_map map_c_to_b) :
    IntervalIntegrable (j.integrand pos k x) volume 0 (2 * Real.pi) :=
  intervalIntegrable_iff.2 <| (intervalIntegrable_iff.1 <|
    ((support_function_geometry.support_function_continuous_in_theta _).sub (support_function_geometry.support_function_continuous_in_theta _)
      ).intervalIntegrable _ _).indicator (((h.top _).measurable_coe_x _).inter ((h.out _).measurable_coe_x _))

theorem nonneg_t_from_height_bound (j : Pair node mesh_data_map map_c_to_b) : 0 ≤ j.action_2 pos k x := by
  unfold Pair.action_2 Pair.integrand
  refine div_nonneg (intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
    Set.indicator_nonneg (fun θ hθ => ?_) θ) zero_le_two
  obtain ⟨h1, -⟩ := hθ
  have := (h.top _).max θ j.a2_2 (j.mem_outward_set.1.trans (h.pair_node_eq_child j).symm)
  rw [h1] at this
  exact sub_nonneg.2 this

def prime_index_pair {b : B} {θ : ℝ} {i : C} (hi : mesh_data_map (k b θ) = some i) : Pair node mesh_data_map map_c_to_b :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem pair_derivative_decomposition {b : B} {θ : ℝ} {i : C} (hi : mesh_data_map (k b θ) = some i) :
    (h.prime_index_pair hi).integrand pos k x θ = support_function_theta θ (pos (k b θ)) - support_function_theta θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  unfold Pair.integrand
  rw [Set.indicator_of_mem]
  · rfl
  · exact ⟨show k (node (k b θ)) θ = k b θ by rw [hb], rfl⟩

theorem pair_derivative_zero_off_match {b : B} {θ : ℝ} {j : Pair node mesh_data_map map_c_to_b} (hb : node j.a1_2 = b)
    (hj : ∀ hi : mesh_data_map (k b θ) = some j.idx_2, j ≠ h.prime_index_pair hi) : j.integrand pos k x θ = 0 := by
  unfold Pair.integrand
  refine Set.indicator_of_notMem (fun hm => ?_) _
  obtain ⟨h1, h2⟩ := hm
  rw [hb] at h1
  exact hj (by rw [h1]; exact j.parent_eq) (Subtype.ext (Prod.ext rfl (Prod.ext h1.symm h2.symm)))

variable [Finite A] [Fintype (Pair node mesh_data_map map_c_to_b)]

private theorem pair_sum_eq_image_difference [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node mesh_data_map map_c_to_b with j.idx_2 = i, j.integrand pos k x θ =
      support_function_set (pos '' {a | node a = map_c_to_b i}) θ - support_function_set (pos '' outward_set node mesh_data_map map_c_to_b i) θ := by
  rw [(h.top (map_c_to_b i)).pos_image_theta_eq_pos_s_theta (Set.toFinite _), (h.out i).pos_image_theta_eq_pos_s_theta (Set.toFinite _)]
  by_cases hi : mesh_data_map (k (map_c_to_b i) θ) = some i
  · rw [Finset.sum_eq_single_of_mem (s := univ.filter fun j : Pair node mesh_data_map map_c_to_b => j.idx_2 = i)
      (h.prime_index_pair hi) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) fun j hj kernel_nonzero => ?_]
    · exact h.pair_derivative_decomposition hi
    · have hc : j.idx_2 = i := (Finset.mem_filter.1 hj).2
      exact h.pair_derivative_zero_off_match (hc ▸ h.pair_node_eq_child j) fun hi' e =>
        kernel_nonzero (e.trans (Subtype.ext (by simp [prime_index_pair, hc])))
  · rw [Finset.sum_eq_zero fun j hj => ?_, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ (And.intro ((h.top _).mem θ) hi))
        ((h.top _).max θ _ ((h.out i).mem θ).1)
    · have hc : j.idx_2 = i := (Finset.mem_filter.1 hj).2
      exact h.pair_derivative_zero_off_match (hc ▸ h.pair_node_eq_child j) fun hi' => absurd (hc ▸ hi') hi

theorem pair_sum_eq_integral_difference [DecidableEq C] (i : C) :
    ∑ j : Pair node mesh_data_map map_c_to_b with j.idx_2 = i, j.action_2 pos k x =
    mean_width (pos '' {a | node a = map_c_to_b i}) - mean_width (pos '' outward_set node mesh_data_map map_c_to_b i) := by
  have hI : ∀ K : Set grid_pair, IsBounded K → IntervalIntegrable (support_function_set K) volume 0 (2 * Real.pi) :=
    fun K hK => (support_function_of_set_continuous hK).intervalIntegrable _ _
  unfold Pair.action_2 mean_width
  rw [← Finset.sum_div, ← sub_div, ← intervalIntegral.integral_finsetSum
      fun j _ => h.pair_function_interval_integrable j, ← intervalIntegral.integral_sub
      (hI _ ((Set.toFinite _).image _).isBounded) (hI _ ((Set.toFinite _).image _).isBounded)]
  exact congrArg (· / 2) (intervalIntegral.integral_congr fun θ _ => h.pair_sum_eq_image_difference i θ)

abbrev modified_node_set (pos : A → grid_pair) (t : Pair node mesh_data_map map_c_to_b → ℝ) (b : B) : Set grid_pair :=
  pos '' {a | node a = b ∧ mesh_data_map a = none} ∪
    (fun j => AffineMap.lineMap (pos j.a1_2) (pos j.a2_2) (t j)) ''
      {j : Pair node mesh_data_map map_c_to_b | node j.a1_2 = b}

omit h in
private theorem pair_convex_hull_bounded (t : Pair node mesh_data_map map_c_to_b → ℝ) (b : B) :
    IsBounded (modified_node_set pos t b) :=
  (((Set.toFinite _).image _).union ((Set.toFinite _).image _)).isBounded

private theorem pair_pointwise_inequality [DecidableEq B] (t : Pair node mesh_data_map map_c_to_b → ℝ) (b : B) (θ : ℝ) :
    support_function_set (pos '' {a | node a = b}) θ - ∑ j with node (Pair.a1_2 j) = b, t j * Pair.integrand pos j k x θ ≤
      support_function_set (modified_node_set pos t b) θ := by
  rw [(h.top b).pos_image_theta_eq_pos_s_theta (Set.toFinite _)]
  have diophantine_approximation_property_holds_integral_extension_automorphism : node (k b θ) = b := (h.top b).mem θ
  rcases hc : mesh_data_map (k b θ) with _ | i
  · rw [Finset.sum_eq_zero fun j hj => ?_, sub_zero]
    · exact support_function_geometry.support_function_le_support_function_of_set (pair_convex_hull_bounded t b)
        (Set.mem_union_left _ ⟨k b θ, ⟨diophantine_approximation_property_holds_integral_extension_automorphism, hc⟩, rfl⟩) θ
    · rw [h.pair_derivative_zero_off_match (Finset.mem_filter.1 hj).2 fun hi => absurd (hc.symm.trans hi) (by simp),
        mul_zero]
  · rw [Finset.sum_eq_single_of_mem
      (s := univ.filter fun j : Pair node mesh_data_map map_c_to_b => node j.a1_2 = b) (h.prime_index_pair hc)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, diophantine_approximation_property_holds_integral_extension_automorphism⟩) fun j hj kernel_nonzero => ?_]
    · have hy := support_function_geometry.support_function_le_support_function_of_set (pair_convex_hull_bounded (pos := pos) t b)
        (Set.mem_union_right _ ⟨h.prime_index_pair hc, diophantine_approximation_property_holds_integral_extension_automorphism, rfl⟩) θ
      rw [h.pair_derivative_decomposition hc]
      simp only [Pair.a1_2, Pair.a2_2, prime_index_pair, AffineMap.lineMap_apply_module,
        support_function_geometry.add_support_function_geometry, support_function_geometry.smul_support_function_geometry] at hy ⊢
      linarith
    · rw [h.pair_derivative_zero_off_match (Finset.mem_filter.1 hj).2 fun hi' e => kernel_nonzero (e.trans
        (Subtype.ext (by simp [prime_index_pair, Option.some.inj (hi'.symm.trans hc)]))), mul_zero]

theorem linear_combination_of_evaluations [DecidableEq B] (t : Pair node mesh_data_map map_c_to_b → ℝ) (b : B) :
    mean_width (pos '' {a | node a = b}) - ∑ j with node (Pair.a1_2 j) = b, t j * Pair.action_2 pos j k x ≤
      mean_width (modified_node_set pos t b) := by
  set s := univ.filter fun j : Pair node mesh_data_map map_c_to_b => node j.a1_2 = b
  have hI : ∀ j ∈ s, IntervalIntegrable (fun θ => t j * Pair.integrand pos j k x θ) volume 0
      (2 * Real.pi) := fun j _ => (h.pair_function_interval_integrable j).const_mul (t j)
  have hS := IntervalIntegrable.sum s hI
  rw [Finset.sum_fn] at hS
  have hK := (support_function_of_set_continuous ((Set.toFinite {a | node a = b}).image pos).isBounded
    ).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have key := intervalIntegral.integral_mono_on Real.two_pi_pos.le (hK.sub hS)
    ((support_function_of_set_continuous (pair_convex_hull_bounded t b)).intervalIntegrable _ _)
    fun θ _ => h.pair_pointwise_inequality t b θ
  rw [intervalIntegral.integral_sub hK hS, intervalIntegral.integral_finsetSum hI] at key
  simp only [intervalIntegral.integral_const_mul] at key
  unfold mean_width Pair.action_2
  simp only [← mul_div_assoc, ← Finset.sum_div]
  linarith

end pair_structure_family_separation_width

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.family_separation_width
