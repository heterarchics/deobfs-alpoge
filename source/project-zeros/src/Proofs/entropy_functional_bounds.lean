module

public import Proofs.consistent_labeling_weight
import Proofs.tensor_entropy_inequality
import Proofs.slice_fiber_entropy_bound
import Proofs.slice_fiber_entropy_decomposition

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open slice_fiber_entropy_decomposition
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section section_start_13
variable (F : valuation_class_entropy_decomposition_determinant_3 P)

theorem entropy_additivity_indexed_norm_entropy_fiber {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (entropy_structure_instance F y).sup_valuation_ratio (of_product S T) (fun v a => ws v a.1 + wt v a.2) =
      (entropy_structure_instance F y).sup_valuation_ratio S ws + (entropy_structure_instance F y).sup_valuation_ratio T wt :=
  le_antisymm ((entropy_structure_instance F y).entropy_subadditivity_product hS hT ws wt) (tensor_subadditivity F y hS hT ws wt)

theorem entropy_comparison_via_polynomial {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : polynomial_interpolation_condition_entropy_decomposition_determinant_3 A e S T)
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (entropy_structure_instance F y).sup_valuation_ratio S ws ≤ (entropy_structure_instance F y).sup_valuation_ratio T wt := slice_fiber_entropy_decomposition.entropy_comparison_via_polynomial F y A e h h0 hw

theorem entropy_log_sum_inequality {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v) (m₀ : M) (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((entropy_structure_instance F y).sup_valuation_ratio (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) / F.g fun v : S => y v)) ≤
      (entropy_structure_instance F y).sup_valuation_ratio (sum_over_consistent_labelings S m₀ T) wt := slice_fiber_entropy_decomposition.entropy_log_sum_inequality F y hT hg wt

theorem entropy_pushforward {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (entropy_structure_instance F y).sup_valuation_ratio (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) = (entropy_structure_instance F (y ∘ h)).sup_valuation_ratio T wt :=
  le_antisymm (entropy_bound_under_push_other_way F h h0 y wt) (entropy_bound_under_push_one_way F h h0 y wt)

theorem entropy_update_bound_indexed_norm_entropy_fiber {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (v : V) (q : P) (A : Finset (X v))
    (hA : ∀ x, T x ≠ 0 → x v ∈ A) : (entropy_structure_instance F (Function.update y v q)).sup_valuation_ratio T wt ≤
      (entropy_structure_instance F y).sup_valuation_ratio T wt + Real.log A.card * F.d (y v) q := by
  refine height_function_structure_indexed_norm_entropy_fiber.phi_upper_bound_from_pointwise _ h0 wt fun n τ hτ => ?_
  have h1 := (entropy_structure_instance F y).height_bound_via_weighted_sum (fun _ a => a) wt T n τ hτ
  have h2 := F.move (color_indicator (fun _ a => a) T n τ) y v q (Fintype.piFinset fun _ => A)
    fun x hx => Fintype.mem_piFinset.2 fun i => hA _ ((nonzero_count_implies_fibers_and_nonzero_terms hx).2 i)
  rw [Fintype.card_piFinset_const, Nat.cast_pow, Real.log_pow] at h2
  simp only [entropy_val_simp] at h1 ⊢
  linarith

theorem bound_with_log_card {M : Type} [Fintype M] [DecidableEq M] {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (entropy_structure_instance F y).sup_valuation_ratio (conditional_labeling_weight S q c T) (fun v a => wt v a.1) ≤ (entropy_structure_instance F y).sup_valuation_ratio T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) :=
  slice_fiber_entropy_decomposition.bound_with_log_card F h0 y wt hS hc q

end section_start_13

section flat
variable (F : Flat)

theorem entropy_convex_on_univ {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) :
    ConvexOn ℝ Set.univ fun p : (V → euclidean_plane) × (∀ v, X v → ℝ) => (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 p.1).sup_valuation_ratio T p.2 := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => height_function_structure_indexed_norm_entropy_fiber.phi_upper_bound_from_pointwise _ h0 _ fun n τ hτ => ?_⟩
  have hp := mul_le_mul_of_nonneg_left ((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 p.1).height_bound_via_weighted_sum (fun _ a => a) p.2 T n τ hτ) ha
  have hq := mul_le_mul_of_nonneg_left ((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 q.1).height_bound_via_weighted_sum (fun _ a => a) q.2 T n τ hτ) hb
  have h1 := (F.flat_convex_on_val (color_indicator (fun _ a => a) T n τ)).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  have h2 : weighted_sum_indexed_norm_entropy_fiber (a • p + b • q).2 τ = a * weighted_sum_indexed_norm_entropy_fiber p.2 τ + b * weighted_sum_indexed_norm_entropy_fiber q.2 τ := by
    simp [weighted_sum_indexed_norm_entropy_fiber, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  simp only [entropy_val_simp, smul_eq_mul, Prod.fst_add, Prod.smul_fst] at hp hq h1 ⊢
  linarith

theorem entropy_shift_invariance {T : (∀ v, X v) → ℚ} (y : V → euclidean_plane) (wt : ∀ v, X v → ℝ) (c : euclidean_plane) :
    (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 fun v => y v + c).sup_valuation_ratio T wt = (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 y).sup_valuation_ratio T wt := by
  have h (n : ℕ) (R : (∀ v, Fin n → X v) → ℚ) : F.val (mk_problem_instance R fun v => y v + c) = F.val (mk_problem_instance R y) :=
    F.flat_val_translation_invariant (mk_problem_instance R y) c
  simp only [height_function_structure_indexed_norm_entropy_fiber.sup_valuation_ratio, entropy_val_simp, h]

theorem entropy_scaling (hF : F.diophantine_approximation_main_4) {T : (∀ v, X v) → ℚ} (y : V → euclidean_plane) (wt : ∀ v, X v → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 fun v => t • y v).sup_valuation_ratio T (fun v a => t * wt v a) = t * (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 y).sup_valuation_ratio T wt := by
  have h (n : ℕ) (τ : ∀ v, X v → ℕ) (R : (∀ v, Fin n → X v) → ℚ) :
      (F.val (mk_problem_instance R fun v => t • y v) + weighted_sum_indexed_norm_entropy_fiber (fun v a => t * wt v a) τ) / n =
        t * ((F.val (mk_problem_instance R y) + weighted_sum_indexed_norm_entropy_fiber wt τ) / n) := by
    have h1 : F.val (mk_problem_instance R fun v => t • y v) = t * F.val (mk_problem_instance R y) := hF (mk_problem_instance R y) t ht
    have h2 : weighted_sum_indexed_norm_entropy_fiber (fun v a => t * wt v a) τ = t * weighted_sum_indexed_norm_entropy_fiber wt τ := by simp only [weighted_sum_indexed_norm_entropy_fiber, mul_sum, mul_assoc]
    rw [h1, h2, ← mul_add, mul_div_assoc]
  simp only [height_function_structure_indexed_norm_entropy_fiber.sup_valuation_ratio, entropy_val_simp, h]
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg ht]
  congr 1
  ext r
  constructor
  · rintro ⟨n, τ, hn, hτ, rfl⟩
    exact ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, τ, hn, hτ, rfl⟩, rfl⟩
    exact ⟨n, τ, hn, hτ, rfl⟩
end flat

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
