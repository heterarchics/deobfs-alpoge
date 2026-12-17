module

public import Proofs.entropy_fiber_bounds
public import Proofs.mean_width_properties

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

theorem isometric_Lp_embedding (hE : ∀ a ∈ E, 0 < a) : ∃ n e, step_finite_decomposition E n e :=
  ⟨E.card, Fin.cons 0 (E.orderEmbOfFin rfl),
    Fin.strictMono_cons.2
      ⟨fun j => hE _ (E.orderEmbOfFin_mem rfl j), (E.orderEmbOfFin rfl).strictMono⟩,
    Fin.cons_zero _ _, by simpa using E.image_orderEmbOfFin_univ rfl⟩

namespace step_finite_decomposition
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : step_finite_decomposition E n e)
include h

theorem enumeration_covers_set {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by
  rw [← h.image] at ha
  simpa using ha

theorem s_nonneg (k : Fin (n + 1)) : 0 ≤ e k :=
  h.zero.symm.trans_le (h.mono.monotone (Fin.zero_le _))

theorem u0_lower_bound (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.enumeration_covers_set ha
  exact h.zero.symm.trans_lt (h.mono (Fin.succ_pos α))

theorem sorted_enumeration_le_last (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.enumeration_covers_set ha
  exact h.mono.monotone (Fin.le_last _)

theorem enumeration_values_zero_or_in_set (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  refine Fin.cases (.inl h.zero) (fun α => .inr ?_) k
  exact h.image ▸ mem_image_of_mem _ (mem_univ α)

theorem step_rank_sum_pair_formula : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_succ e, Fin.sum_univ_castSucc e, h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [h.zero, zero_mul, zero_add, Fin.succ_last, hl, mul_zero, add_zero, Fin.succ_castSucc]

end step_finite_decomposition

open Classical in
def leq_subset_of_sum_type (E : Finset ℝ) (y : ℝ) : Finset (bool_or_finset_sum E) :=
  {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem inl_mem_leq_subset {y : ℝ} (b : Bool) : .inl b ∈ leq_subset_of_sum_type E y := by
  simp [leq_subset_of_sum_type]

theorem inr_mem_leq_subset_iff {y : ℝ} {a : E} : .inr a ∈ leq_subset_of_sum_type E y ↔ (a : ℝ) ≤ y := by
  simp only [leq_subset_of_sum_type, mem_filter, mem_univ, true_and, Sum.inr.injEq]
  exact ⟨fun h => h a rfl, fun h b hb => hb ▸ h⟩

theorem g_on_positive_set_eq_L (hE : ∀ a ∈ E, 0 < a) : two_element_finset E = leq_subset_of_sum_type E 0 := by
  ext ((_ | _) | a) <;> simp [two_element_finset, inl_mem_leq_subset, inr_mem_leq_subset_iff, hE]

theorem univ_eq_leq_subset_when_all_bounded {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = leq_subset_of_sum_type E y := by
  ext ((_ | _) | a) <;> simp [inl_mem_leq_subset, inr_mem_leq_subset_iff, hy]

theorem sequence_nonnegativity (j : ℕ) : 0 ≤ log_ratio_expr j := Real.sqrt_nonneg _

private theorem point_in_segment_convex_combination {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : euclidean_plane) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have hy0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, by rwa [sub_nonneg, div_le_one hy0], (div_pos ha hy0).le,
    by ring, ?_⟩
  ext i
  fin_cases i <;> simp
  field_simp

private theorem dist_2d_points (a b c d : ℝ) :
    dist (!₂[a, b] : euclidean_plane) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem zero_eq_pair_zero : (0 : euclidean_plane) = !₂[0, 0] := by
  ext i
  fin_cases i <;> simp

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem sup_of_bounded_subset_formula (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    eval_subst_valuation (fun v : leq_subset_of_sum_type E y => test_vector E j L v) =
      (L + y * log_ratio_expr j + √(L ^ 2 + (y * log_ratio_expr j) ^ 2)) / 2 := by
  have hw : 0 ≤ y * log_ratio_expr j := mul_nonneg (hy.elim (·.ge) fun h => (hE y h).le) (sequence_nonnegativity j)
  trans eval_subst_valuation ![(0 : euclidean_plane), !₂[0, L], !₂[y * log_ratio_expr j, 0]]
  · apply le_antisymm <;> apply convex_hull_monotone_indexed_norm_entropy_fiber_3
    · rintro ⟨(_ | _) | a, boolean_component_weight⟩
      · exact subset_convexHull ℝ _ ⟨0, rfl⟩
      · exact subset_convexHull ℝ _ ⟨1, rfl⟩
      · refine segment_subset_convexHull ?_ ?_ (point_in_segment_convex_combination (hE _ a.2) (inr_mem_leq_subset_iff.1 boolean_component_weight) _)
        exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
    · intro v
      fin_cases v
      · exact subset_convexHull ℝ _ ⟨⟨.inl false, inl_mem_leq_subset _⟩, rfl⟩
      · exact subset_convexHull ℝ _ ⟨⟨.inl true, inl_mem_leq_subset _⟩, rfl⟩
      · rcases hy with rfl | hy
        · refine subset_convexHull ℝ _ ⟨⟨.inl false, inl_mem_leq_subset _⟩, ?_⟩
          simp [test_vector, zero_eq_pair_zero]
        · exact subset_convexHull ℝ _ ⟨⟨.inr ⟨y, hy⟩, inr_mem_leq_subset_iff.2 le_rfl⟩, rfl⟩
  rw [triangle_x, zero_eq_pair_zero]
  simp [dist_2d_points, Real.sqrt_sq hL, Real.sqrt_sq hw, abs_of_nonneg hL, abs_of_nonneg hw, add_comm,
    add_left_comm, add_assoc]

theorem sup_of_full_set_bound (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    eval_subst_valuation (fun v : pred_B E => test_vector E j L v) ≤ y * log_ratio_expr j := by
  refine (convex_hull_monotone_indexed_norm_entropy_fiber_3 _ ![(0 : euclidean_plane), !₂[y * log_ratio_expr j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, boolean_component_weight⟩
    · exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · simp [pred_B] at boolean_component_weight
    · refine segment_subset_convexHull ?_ ?_ (point_in_segment_convex_combination (hE _ a.2) (hy _ a.2) _)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  rw [length_two_points, zero_eq_pair_zero]
  simp [dist_2d_points, Real.sqrt_sq (mul_nonneg hy0 (sequence_nonnegativity j))]

omit hE

def g_function_property (φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (bool_or_finset_sum E), .inl false ∈ S → φ.g S = eval_subst_valuation fun v : S => test_vector E j L v

namespace g_function_property
variable {j} {φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)} (h : g_function_property φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ}
  (he : step_finite_decomposition E n e) (hL : 0 < L)
include h he hL

theorem g_bounded_subset_two_sided_bound (k : Fin (n + 1)) : L + e k * log_ratio_expr j / 2 ≤ φ.g (leq_subset_of_sum_type E (e k)) ∧
    φ.g (leq_subset_of_sum_type E (e k)) ≤ L + e k * log_ratio_expr j / 2 + (e (Fin.last n) * log_ratio_expr j) ^ 2 / (4 * L) := by
  rw [h _ (inl_mem_leq_subset _), sup_of_bounded_subset_formula he.u0_lower_bound j hL.le (he.enumeration_values_zero_or_in_set k)]
  have h1 : L ≤ √(L ^ 2 + (e k * log_ratio_expr j) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 := (sqrt_upper_lower_bounds (x := e k * log_ratio_expr j) hL).2
  have h3 : (e k * log_ratio_expr j) ^ 2 / (2 * L) / 2 ≤ (e (Fin.last n) * log_ratio_expr j) ^ 2 / (4 * L) := by
    rw [div_div, show 2 * L * 2 = 4 * L by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (he.s_nonneg k) (sequence_nonnegativity j))
      (mul_le_mul_of_nonneg_right (he.mono.monotone (Fin.le_last k)) (sequence_nonnegativity j)) 2) (by linarith)
  constructor <;> linarith

theorem g_on_positive_set_eq_L : φ.g (two_element_finset E) = L := by
  rw [embedding_scheme_construction.g_on_positive_set_eq_L he.u0_lower_bound, h _ (inl_mem_leq_subset _), sup_of_bounded_subset_formula he.u0_lower_bound j hL.le (.inl rfl),
    zero_mul, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL.le]
  ring

theorem g_on_univ_upper_bound : φ.g univ ≤ L + e (Fin.last n) * log_ratio_expr j := by
  have hX := mul_nonneg (he.s_nonneg (Fin.last n)) (sequence_nonnegativity j)
  rw [embedding_scheme_construction.univ_eq_leq_subset_when_all_bounded he.sorted_enumeration_le_last, h _ (inl_mem_leq_subset _),
    sup_of_bounded_subset_formula he.u0_lower_bound j hL.le (he.enumeration_values_zero_or_in_set _)]
  have : √(L ^ 2 + (e (Fin.last n) * log_ratio_expr j) ^ 2) ≤ L + e (Fin.last n) * log_ratio_expr j :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

omit hL in
theorem g_on_full_set_upper_bound : φ.g (pred_B E) ≤ e (Fin.last n) * log_ratio_expr j := by
  rw [h _ false_in_complement_finset]
  exact sup_of_full_set_bound he.u0_lower_bound j (he.s_nonneg _) he.sorted_enumeration_le_last

end g_function_property
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
