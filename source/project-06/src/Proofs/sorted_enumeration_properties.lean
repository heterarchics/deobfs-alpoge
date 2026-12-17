module

public import Proofs.entropy_fiber_bound
public import Proofs.schmidt_mean_width

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
open Flat (eval_subst_valuation)
variable {E : Finset ℝ}

structure step_finite_decomposition (E : Finset ℝ) (n : ℕ) (e : Fin (n + 1) → ℝ) : Prop where
  mono : StrictMono e
  zero : e 0 = 0
  image : (univ.image fun α : Fin n => e α.succ) = E

theorem sorted_enumeration_exists (hE : ∀ a ∈ E, 0 < a) : ∃ n e, step_finite_decomposition E n e := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2 ⟨fun _ => hE _ (by simp), ?_⟩, rfl, ?_⟩
  · exact (E.orderEmbOfFin rfl).strictMono
  · simp

namespace step_finite_decomposition
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : step_finite_decomposition E n e)
include h

theorem sorted_enumeration_surjective {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by simpa [← h.image] using ha

theorem nonneg_s (k : Fin (n + 1)) : 0 ≤ e k := h.zero ▸ h.mono.monotone (Fin.zero_le k)

theorem rank_by_counting_less (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.sorted_enumeration_surjective ha
  exact h.zero ▸ h.mono (Fin.succ_pos α)

theorem sorted_enumeration_le_last (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.sorted_enumeration_surjective ha
  exact h.mono.monotone (Fin.le_last _)

theorem sorted_enumeration_zero_or_in_E (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  cases k using Fin.cases with
  | zero => exact .inl h.zero
  | succ α => exact .inr (h.image ▸ mem_image_of_mem _ (mem_univ α))

theorem filtration_step_sum_formulas : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  have h1 := Fin.sum_univ_succ e
  have h2 := Fin.sum_univ_castSucc e
  rw [sum_sub_distrib]
  linarith [h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc fun k => e k * l k.succ, h.zero, Fin.succ_last, hl]
  simp only [zero_mul, mul_zero, zero_add, add_zero, Fin.succ_castSucc]

end step_finite_decomposition

open Classical in
def le_subsingleton (E : Finset ℝ) (y : ℝ) : Finset (bool_or_finset_sum E) := {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem inl_mem_le_subsingleton {y : ℝ} (b : Bool) : .inl b ∈ le_subsingleton E y := by simp [le_subsingleton]

theorem inr_mem_le_subsingleton_iff {y : ℝ} {a : E} : .inr a ∈ le_subsingleton E y ↔ (a : ℝ) ≤ y := by
  simp only [le_subsingleton, mem_filter, mem_univ, true_and, Sum.inr.injEq, forall_eq']

theorem g_empty_eq_L (hE : ∀ a ∈ E, 0 < a) : two_element_finset E = le_subsingleton E 0 := by
  ext (b | a)
  · cases b <;> simp [two_element_finset, inl_mem_le_subsingleton]
  · simp [two_element_finset, inr_mem_le_subsingleton_iff, hE a a.2]

theorem univ_eq_le_subsingleton {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = le_subsingleton E y := by
  ext (b | a)
  · simp [inl_mem_le_subsingleton]
  · simp [inr_mem_le_subsingleton_iff, hy a a.2]

theorem nonneg_on_zero_three (j : ℕ) : 0 ≤ eval_option_pl_u j := Real.sqrt_nonneg _

private theorem pair_in_segment {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : euclidean_plane) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have h0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, sub_nonneg.2 ((div_le_one h0).2 hy), by positivity, by ring, ?_⟩
  ext i
  fin_cases i
  · simp
    field_simp
  · simp

private theorem dist_formula_2d (a b c d : ℝ) : dist (!₂[a, b] : euclidean_plane) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq]

private theorem zero_eq_origin : (0 : euclidean_plane) = !₂[0, 0] := by
  ext i
  fin_cases i <;> rfl

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem sup_value_formula (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    eval_subst_valuation (fun v : le_subsingleton E y => test_vector E j L v) = (L + y * eval_option_pl_u j + √(L ^ 2 + (y * eval_option_pl_u j) ^ 2)) / 2 := by
  have hy0 : 0 ≤ y * eval_option_pl_u j := mul_nonneg (hy.elim ge_of_eq fun h => (hE y h).le) (nonneg_on_zero_three j)
  have h1 : eval_subst_valuation (fun v : le_subsingleton E y => test_vector E j L v) = eval_subst_valuation ![0, !₂[0, L], !₂[y * eval_option_pl_u j, 0]] := by
    refine le_antisymm (convex_hull_monotone_indexed_norm_entropy_fiber_2 _ _ ?_) (convex_hull_monotone_indexed_norm_entropy_fiber_2 _ _ fun v => subset_convexHull _ _ ?_)
    · rintro ⟨(_ | _) | a, boolean_component_weight⟩
      · exact subset_convexHull _ _ ⟨0, rfl⟩
      · exact subset_convexHull _ _ ⟨1, rfl⟩
      · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 2)
          (pair_in_segment (hE a a.2) (inr_mem_le_subsingleton_iff.1 boolean_component_weight) _)
    · fin_cases v
      · exact ⟨⟨_, inl_mem_le_subsingleton false⟩, rfl⟩
      · exact ⟨⟨_, inl_mem_le_subsingleton true⟩, rfl⟩
      · rcases hy with rfl | hy
        · exact ⟨⟨_, inl_mem_le_subsingleton false⟩, by simpa [test_vector] using zero_eq_origin⟩
        · exact ⟨⟨.inr ⟨y, hy⟩, inr_mem_le_subsingleton_iff.2 le_rfl⟩, rfl⟩
  rw [h1, length_three_points, zero_eq_origin, dist_formula_2d, dist_formula_2d, dist_formula_2d]
  simp only [sub_self, zero_sub, sub_zero, even_two, Even.neg_pow, zero_pow two_ne_zero, zero_add, add_zero]
  rw [Real.sqrt_sq hL, Real.sqrt_sq hy0, add_comm (_ ^ 2)]
  ring

theorem sup_upper_bound (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    eval_subst_valuation (fun v : lift_to_extended_index E => test_vector E j L v) ≤ y * eval_option_pl_u j := by
  refine (convex_hull_monotone_indexed_norm_entropy_fiber_2 _ ![0, !₂[y * eval_option_pl_u j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, boolean_component_weight⟩
    · exact subset_convexHull _ _ ⟨0, rfl⟩
    · simp [lift_to_extended_index] at boolean_component_weight
    · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1)
        (pair_in_segment (hE a a.2) (hy a a.2) _)
  · rw [length_two_points, zero_eq_origin, dist_formula_2d]
    simpa using Real.sqrt_sq (mul_nonneg hy0 (nonneg_on_zero_three j))

omit hE

def g_function_property (φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (bool_or_finset_sum E), .inl false ∈ S → φ.g S = eval_subst_valuation fun v : S => test_vector E j L v

namespace g_function_property
variable {j} {φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)} (h : g_function_property φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ} (he : step_finite_decomposition E n e) (hL : 0 < L)
include h he hL

theorem g_singleton_bounds (k : Fin (n + 1)) : L + e k * eval_option_pl_u j / 2 ≤ φ.g (le_subsingleton E (e k)) ∧
    φ.g (le_subsingleton E (e k)) ≤ L + e k * eval_option_pl_u j / 2 + (e (Fin.last n) * eval_option_pl_u j) ^ 2 / (4 * L) := by
  rw [h _ (inl_mem_le_subsingleton _), sup_value_formula he.rank_by_counting_less j hL.le (he.sorted_enumeration_zero_or_in_E k)]
  have h1 : L ≤ √(L ^ 2 + (e k * eval_option_pl_u j) ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (e k * eval_option_pl_u j)])
  have h2 := (sqrt_bound_approximation (x := e k * eval_option_pl_u j) hL).2
  have h3 : (e k * eval_option_pl_u j) ^ 2 / (2 * L) ≤ (e (Fin.last n) * eval_option_pl_u j) ^ 2 / (2 * L) := by
    have := he.nonneg_s k
    have := nonneg_on_zero_three j
    have := he.mono.monotone (Fin.le_last k)
    gcongr
  have h4 : (e (Fin.last n) * eval_option_pl_u j) ^ 2 / (2 * L) = 2 * ((e (Fin.last n) * eval_option_pl_u j) ^ 2 / (4 * L)) := by
    field_simp
    ring
  constructor <;> linarith

theorem g_empty_eq_L : φ.g (two_element_finset E) = L := by
  rw [embedding_scheme_construction.g_empty_eq_L he.rank_by_counting_less, h _ (inl_mem_le_subsingleton _), sup_value_formula he.rank_by_counting_less j hL.le (.inl rfl)]
  simp [Real.sqrt_sq hL.le]

theorem g_univ_upper_bound : φ.g univ ≤ L + e (Fin.last n) * eval_option_pl_u j := by
  rw [univ_eq_le_subsingleton he.sorted_enumeration_le_last, h _ (inl_mem_le_subsingleton _), sup_value_formula he.rank_by_counting_less j hL.le (he.sorted_enumeration_zero_or_in_E _)]
  have h0 := mul_nonneg (he.nonneg_s (Fin.last n)) (nonneg_on_zero_three j)
  have : √(L ^ 2 + (e (Fin.last n) * eval_option_pl_u j) ^ 2) ≤ L + e (Fin.last n) * eval_option_pl_u j :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  linarith

omit hL in
theorem iterate_bound_linear_number_field_approximation_and_witt_vectors : φ.g (lift_to_extended_index E) ≤ e (Fin.last n) * eval_option_pl_u j :=
  (h _ false_in_complement_finset).trans_le (sup_upper_bound he.rank_by_counting_less j (he.nonneg_s _) he.sorted_enumeration_le_last)

end g_function_property
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
