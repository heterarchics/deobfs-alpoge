module

public import Proofs.valuation_fiber_entropy

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {X Y Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {n : ℕ}

set_option linter.unusedSectionVars false

section count
variable {A L : Type} [Fintype A]

open Classical in
def homogeneous_independent_count_bound (c : A → L) (a : Fin n → A) (l : L) : ℕ := #{i | c (a i) = l}

open Classical in
theorem fiber_count_lt_succ_indexed_norm_entropy_fiber_2 (c : A → L) (a : Fin n → A) (l : L) : homogeneous_independent_count_bound c a l < n + 1 :=
  Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))

theorem fiber_count_sum_decomposition [Fintype L] (c : A → L) (a : Fin n → A) (f : L → ℝ) :
    ∑ i, f (c (a i)) = ∑ l, f l * homogeneous_independent_count_bound c a l := by
  classical
  rw [← sum_fiberwise univ fun i => c (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, sum_const, nsmul_eq_mul, mul_comm, homogeneous_independent_count_bound]

theorem fiber_count_congr_of_index_fibers (c : A → L) {a b : Fin n → A} (h : homogeneous_independent_count_bound (fun x => x) a = homogeneous_independent_count_bound (fun x => x) b) :
    homogeneous_independent_count_bound c a = homogeneous_independent_count_bound c b := by
  classical
  have key : ∀ (a : Fin n → A) l, (homogeneous_independent_count_bound c a l : ℝ) = ∑ x, (if c x = l then 1 else 0 : ℝ) * homogeneous_independent_count_bound (fun x => x) a x :=
    fun a l => by rw [← fiber_count_sum_decomposition (fun x => x) a fun x => if c x = l then 1 else 0]; simp [homogeneous_independent_count_bound]
  funext l
  exact Nat.cast_injective (R := ℝ) (by rw [key, key, h])

end count

theorem multiset_integral_agrees_on_support {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v => f v (x v)) (r_nonneg : ∀ x, ¬(∀ v, p v (x v)) → R x = 0) :
    integer_representable R T := by
  classical
  refine integer_representable.sub_2 (fun v a => if p v a then 1 else 0) f fun x => ?_
  by_cases hp : ∀ v, p v (x v)
  · simp [hp, hR x hp]
  · obtain ⟨v, ratio_le_sum_cross⟩ := not_forall.1 hp
    rw [r_nonneg x hp, prod_eq_zero (mem_univ v) (by simp [ratio_le_sum_cross]), zero_mul]

variable (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ)

theorem weighted_count_matches_when_type_matches {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ∀ v, homogeneous_independent_count_bound (c v) (z v) = τ v) :
    index_var c T n τ z = power_sum_product_bound n T z := ite_eq_left fun v l => congrFun (h v) l

theorem weighted_count_zero_when_type_mismatch {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : ¬∀ v, homogeneous_independent_count_bound (c v) (z v) = τ v) :
    index_var c T n τ z = 0 := ite_eq_right fun h' => h fun v => funext (h' v)

variable {c T}

theorem weighted_count_nonzero_implies_type_match {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : index_var c T n τ z ≠ 0) :
    ∀ v, homogeneous_independent_count_bound (c v) (z v) = τ v := by_contra fun h' => h (weighted_count_zero_when_type_mismatch c T h')

theorem weighted_count_nonzero_implies_standard_nonzero {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v} (h : index_var c T n τ z ≠ 0) : power_sum_product_bound n T z ≠ 0 :=
  weighted_count_matches_when_type_matches c T (weighted_count_nonzero_implies_type_match h) ▸ h

theorem weighted_sum_decomposition_indexed_norm_entropy_fiber [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ∀ v, homogeneous_independent_count_bound (c v) (z v) = τ v) : weighted_type_sum β τ = ∑ v, ∑ i, β v (c v (z v i)) :=
  sum_congr rfl fun v _ => by rw [fiber_count_sum_decomposition, h]

theorem weighted_count_multiset_integral_equivalence (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ) : integer_representable (index_var c T n τ) (power_sum_product_bound n T) :=
  multiset_integral_agrees_on_support (fun _ a => a) (fun v a => homogeneous_independent_count_bound (c v) a = τ v) (fun _ => weighted_count_matches_when_type_matches c T)
    fun _ => weighted_count_zero_when_type_mismatch c T

def count_to_fin_succ (c : ∀ v, X v → Λ v) (z : ∀ v, Fin n → X v) (v : V) (l : Λ v) : Fin (n + 1) := ⟨homogeneous_independent_count_bound (c v) (z v) l, fiber_count_lt_succ_indexed_norm_entropy_fiber_2 ..⟩

theorem count_to_fin_succ_eq_iff {z : ∀ v, Fin n → X v} {τ : ∀ v, Λ v → Fin (n + 1)} :
    count_to_fin_succ c z = τ ↔ ∀ v, homogeneous_independent_count_bound (c v) (z v) = fun l => (τ v l : ℕ) := by
  simp only [funext_iff, Fin.ext_iff, count_to_fin_succ]

theorem sum_over_types_reduces_to_single_term [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (U : (∀ v, Λ v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ)
    (hU : ∀ τ z, ¬(∀ v, homogeneous_independent_count_bound (c v) (z v) = fun l => (τ v l : ℕ)) → U τ z = 0) (z : ∀ v, Fin n → X v) :
    (∑ τ, U τ) z = U (count_to_fin_succ c z) z := by
  rw [Finset.sum_apply]
  exact sum_eq_single _ (fun τ _ hτ => hU τ z fun h => hτ (count_to_fin_succ_eq_iff.2 h).symm) (by simp)

theorem sum_weighted_counts_equals_standard_count [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∑ τ : ∀ v, Λ v → Fin (n + 1), index_var c T n (fun v l => τ v l) = power_sum_product_bound n T := by
  funext z
  rw [sum_over_types_reduces_to_single_term (c := c) _ fun _ _ => weighted_count_zero_when_type_mismatch c T]
  exact weighted_count_matches_when_type_matches c T fun _ => rfl

theorem log_card_pi_fin_succ_indexed_norm_entropy_fiber_2 [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (n : ℕ) :
    Real.log (Fintype.card (∀ v, Λ v → Fin (n + 1))) = (∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1) := by
  simp [prod_pow_eq_pow_sum]

def curry_pair_fn (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin (m * n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

theorem prod_over_flattened_index {M : Type} [CommMonoid M] {m : ℕ} (f : (∀ v, X v) → M) (z : ∀ v, Fin m → Fin n → X v) :
    (∏ k, f fun v => curry_pair_fn (X v) m n (z v) k) = ∏ j, ∏ i, f fun v => z v j i := by
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]
  simp [curry_pair_fn, Function.uncurry]

theorem standard_count_multiplicative {m : ℕ} (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → Fin n → X v) :
    (power_sum_product_bound (m * n) T fun v => curry_pair_fn (X v) m n (z v)) = power_sum_product_bound m (power_sum_product_bound n T) z := prod_over_flattened_index T z

theorem sum_over_flattened_index {A : Type} {m : ℕ} (f : A → ℝ) (a : Fin m → Fin n → A) :
    ∑ k, f (curry_pair_fn A m n a k) = ∑ j, ∑ i, f (a j i) := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  simp [curry_pair_fn, Function.uncurry]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
