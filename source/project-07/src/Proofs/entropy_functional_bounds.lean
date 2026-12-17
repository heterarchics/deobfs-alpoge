module

public import Proofs.norm_entropy_fiber_2
import Proofs.entropy_height_bounds
import Proofs.entropy_coefficient_consistency
import Proofs.slice_fiber_entropy_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open slice_fiber_entropy_decomposition
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section section_start_12
variable (F : valuation_class_entropy_decomposition_determinant_2 P)

theorem entropy_additivity_indexed_norm_entropy_fiber {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (entropy_structure_instance F y).sup_valuation_ratio (add_params S T) (fun v a => ws v a.1 + wt v a.2) =
      (entropy_structure_instance F y).sup_valuation_ratio S ws + (entropy_structure_instance F y).sup_valuation_ratio T wt :=
  le_antisymm ((entropy_structure_instance F y).entropy_subadditivity_height_entropy_bounds hS hT ws wt) (subadditivity_of_entropy_functional F y hS hT ws wt)

theorem entropy_comparison_via_polynomial {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : polynomial_interpolation_condition_entropy_decomposition_determinant_2 A e S T)
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (entropy_structure_instance F y).sup_valuation_ratio S ws ≤ (entropy_structure_instance F y).sup_valuation_ratio T wt := slice_fiber_entropy_decomposition.entropy_comparison_via_polynomial F y A e h h0 hw

theorem log_sum_exp_bound {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P) (S : Finset V)
    (hT : ∀ m, T m ≠ 0) (hg : 0 < F.g fun v : S => y v) (m₀ : M) (wt : ∀ v, X v × M → ℝ) :
    (F.g fun v : S => y v) * Real.log (∑ m, Real.exp
      ((entropy_structure_instance F y).sup_valuation_ratio (T m) (fun v a => wt v (a, if v ∈ S then m else m₀)) / F.g fun v : S => y v)) ≤
      (entropy_structure_instance F y).sup_valuation_ratio (def_indexed_norm_entropy_fiber_2 S m₀ T) wt := slice_fiber_entropy_decomposition.log_sum_exp_bound F y hT hg wt

theorem entropy_pushforward {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (entropy_structure_instance F y).sup_valuation_ratio (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) = (entropy_structure_instance F (y ∘ h)).sup_valuation_ratio T wt :=
  le_antisymm (height_pushforward_lower_bound F h h0 y wt) (height_pushforward_upper_bound F h h0 y wt)

theorem entropy_update_bound_indexed_norm_entropy_fiber {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (v : V) (q : P) (A : Finset (X v))
    (hA : ∀ x, T x ≠ 0 → x v ∈ A) : (entropy_structure_instance F (Function.update y v q)).sup_valuation_ratio T wt ≤
      (entropy_structure_instance F y).sup_valuation_ratio T wt + Real.log A.card * F.d (y v) q := by
  refine valuation_structure_indexed_norm_entropy_fiber.entropy_bound_from_multiset_sup _ h0 wt fun n τ hτ => ?_
  have h1 := (entropy_structure_instance F y).entropy_bound_with_coefficients (fun _ a => a) wt T n τ hτ
  have h2 := F.move (color_indicator (fun _ a => a) T n τ) y v q (Fintype.piFinset fun _ => A)
    fun x hx => Fintype.mem_piFinset.2 fun i => hA _ ((nonzero_implies_fiber_and_nonzero hx).2 i)
  rw [Fintype.card_piFinset_const, Nat.cast_pow, Real.log_pow] at h2
  simp only [entropy_val_simp] at h1 ⊢
  linarith

theorem entropy_coloring_bound {M : Type} [Fintype M] [DecidableEq M] {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (entropy_structure_instance F y).sup_valuation_ratio (conditional_rational_weight_indexed_norm_entropy_fiber S q c T) (fun v a => wt v a.1) ≤ (entropy_structure_instance F y).sup_valuation_ratio T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) :=
  slice_fiber_entropy_decomposition.entropy_coloring_bound F h0 y wt hS hc q

end section_start_12

section flat
variable (F : Flat)

theorem entropy_convex_on_univ {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) :
    ConvexOn ℝ Set.univ fun p : (V → euclidean_plane) × (∀ v, X v → ℝ) => (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 p.1).sup_valuation_ratio T p.2 := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab => valuation_structure_indexed_norm_entropy_fiber.entropy_bound_from_multiset_sup _ h0 _ fun n τ hτ => ?_⟩
  have hp := mul_le_mul_of_nonneg_left ((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 p.1).entropy_bound_with_coefficients (fun _ a => a) p.2 T n τ hτ) ha
  have hq := mul_le_mul_of_nonneg_left ((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 q.1).entropy_bound_with_coefficients (fun _ a => a) q.2 T n τ hτ) hb
  have h1 := (F.flat_convex_on_from_linear_map (color_indicator (fun _ a => a) T n τ)).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  have h2 : weighted_type_sum (a • p + b • q).2 τ = a * weighted_type_sum p.2 τ + b * weighted_type_sum q.2 τ := by
    simp [weighted_type_sum, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  simp only [entropy_val_simp, smul_eq_mul, Prod.fst_add, Prod.smul_fst] at hp hq h1 ⊢
  linarith

theorem entropy_shift_invariance {T : (∀ v, X v) → ℚ} (y : V → euclidean_plane) (wt : ∀ v, X v → ℝ) (c : euclidean_plane) :
    (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 fun v => y v + c).sup_valuation_ratio T wt = (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).sup_valuation_ratio T wt := by
  have h (n : ℕ) (R : (∀ v, Fin n → X v) → ℚ) : F.val (mk_valuation_data_entropy_decomposition_determinant R fun v => y v + c) = F.val (mk_valuation_data_entropy_decomposition_determinant R y) :=
    F.flat_val_invariant_under_constant_shift (mk_valuation_data_entropy_decomposition_determinant R y) c
  simp only [valuation_structure_indexed_norm_entropy_fiber.sup_valuation_ratio, entropy_val_simp, h]

theorem entropy_scaling (hF : F.diophantine_approximation_main_5) {T : (∀ v, X v) → ℚ} (y : V → euclidean_plane) (wt : ∀ v, X v → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 fun v => t • y v).sup_valuation_ratio T (fun v a => t * wt v a) = t * (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).sup_valuation_ratio T wt := by
  have h (n : ℕ) (τ : ∀ v, X v → ℕ) (R : (∀ v, Fin n → X v) → ℚ) :
      (F.val (mk_valuation_data_entropy_decomposition_determinant R fun v => t • y v) + weighted_type_sum (fun v a => t * wt v a) τ) / n =
        t * ((F.val (mk_valuation_data_entropy_decomposition_determinant R y) + weighted_type_sum wt τ) / n) := by
    have h1 : F.val (mk_valuation_data_entropy_decomposition_determinant R fun v => t • y v) = t * F.val (mk_valuation_data_entropy_decomposition_determinant R y) := hF (mk_valuation_data_entropy_decomposition_determinant R y) t ht
    have h2 : weighted_type_sum (fun v a => t * wt v a) τ = t * weighted_type_sum wt τ := by simp only [weighted_type_sum, mul_sum, mul_assoc]
    rw [h1, h2, ← mul_add, mul_div_assoc]
  simp only [valuation_structure_indexed_norm_entropy_fiber.sup_valuation_ratio, entropy_val_simp, h]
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
