module

public import Proofs.fiber_count_height

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {X Y Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {n : ℕ}

set_option linter.unusedSectionVars false

section count
variable {A L : Type} [Fintype A]

open Classical in
def finsupp_of_tuple (c : A → L) (a : Fin n → A) (l : L) : ℕ := #{i | c (a i) = l}

open Classical in
theorem fiber_count_lt_succ_indexed_norm_entropy_fiber_3 (c : A → L) (a : Fin n → A) (l : L) : finsupp_of_tuple c a l < n + 1 :=
  Nat.lt_succ_of_le <| (card_filter_le _ _).trans (card_univ.trans (Fintype.card_fin n)).le

theorem fiber_count_sum_reindexing [Fintype L] (c : A → L) (a : Fin n → A) (f : L → ℝ) :
    ∑ i, f (c (a i)) = ∑ l, f l * finsupp_of_tuple c a l := by
  classical
  rw [← sum_fiberwise univ (fun i => c (a i))]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, mul_comm, finsupp_of_tuple]

theorem fiber_count_congruence (c : A → L) {a b : Fin n → A}
    (h : finsupp_of_tuple (fun x => x) a = finsupp_of_tuple (fun x => x) b) : finsupp_of_tuple c a = finsupp_of_tuple c b := by
  classical
  funext l
  have key : ∀ a : Fin n → A,
      (finsupp_of_tuple c a l : ℝ) = ∑ x, (if c x = l then (1 : ℝ) else 0) * finsupp_of_tuple (fun x => x) a x := fun a => by
    rw [← fiber_count_sum_reindexing (fun x => x) a fun x => if c x = l then (1 : ℝ) else 0]; simp [finsupp_of_tuple]
  exact_mod_cast (key a).trans (by rw [h, ← key b] : _ = (finsupp_of_tuple c b l : ℝ))

end count

theorem multilinear_function_agreement {R : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v)
    (p : ∀ v, X v → Prop) (hR : ∀ x, (∀ v, p v (x v)) → R x = T fun v => f v (x v))
    (r_nonneg : ∀ x, ¬(∀ v, p v (x v)) → R x = 0) : integer_factorizable R T := by
  classical
  refine integer_factorizable.sub_2 (fun v a => if p v a then 1 else 0) f fun x => ?_
  by_cases hx : ∀ v, p v (x v)
  · simp [hR x hx, hx]
  · obtain ⟨v, boolean_component_weight⟩ := not_forall.1 hx
    rw [r_nonneg x hx, prod_eq_zero (mem_univ v) (by simp [boolean_component_weight]), zero_mul]

variable (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ)

theorem weighted_count_matches_when_fiber_equals_type {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ∀ v, finsupp_of_tuple (c v) (z v) = τ v) : index_var c T n τ z = nat_poly_bound_growth_bound_predicates n T z :=
  ite_eq_left fun v l => congrFun (h v) l

theorem weighted_count_vanishes_on_fiber_mismatch {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : ¬∀ v, finsupp_of_tuple (c v) (z v) = τ v) : index_var c T n τ z = 0 :=
  ite_eq_right fun h' => h fun v => funext (h' v)

variable {c T}

theorem nonzero_weighted_count_implies_fiber_match {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : index_var c T n τ z ≠ 0) : ∀ v, finsupp_of_tuple (c v) (z v) = τ v :=
  not_not.1 fun hn => h (weighted_count_vanishes_on_fiber_mismatch c T hn)

theorem nonzero_weighted_count_implies_nonzero_base {τ : ∀ v, Λ v → ℕ} {z : ∀ v, Fin n → X v}
    (h : index_var c T n τ z ≠ 0) : nat_poly_bound_growth_bound_predicates n T z ≠ 0 := by
  rwa [weighted_count_matches_when_fiber_equals_type c T (nonzero_weighted_count_implies_fiber_match h)] at h

theorem weighted_sum_expansion_indexed_norm_entropy_fiber [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ}
    {z : ∀ v, Fin n → X v} (h : ∀ v, finsupp_of_tuple (c v) (z v) = τ v) :
    weighted_sum_indexed_norm_entropy_fiber β τ = ∑ v, ∑ i, β v (c v (z v i)) :=
  sum_congr rfl fun v _ => by rw [fiber_count_sum_reindexing (c v) (z v) (β v), h v]

theorem weighted_count_relation_to_base (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ) :
    integer_factorizable (index_var c T n τ) (nat_poly_bound_growth_bound_predicates n T) :=
  multilinear_function_agreement (fun _ w => w) (fun v w => finsupp_of_tuple (c v) w = τ v) (fun _ => weighted_count_matches_when_fiber_equals_type c T)
    fun _ => weighted_count_vanishes_on_fiber_mismatch c T

def finsupp_count_of_finset (c : ∀ v, X v → Λ v) (z : ∀ v, Fin n → X v) (v : V) (l : Λ v) : Fin (n + 1) :=
  ⟨finsupp_of_tuple (c v) (z v) l, fiber_count_lt_succ_indexed_norm_entropy_fiber_3 ..⟩

theorem sum_collapses_to_canonical_index [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)]
    (U : (∀ v, Λ v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ)
    (hU : ∀ τ z, ¬(∀ v, finsupp_of_tuple (c v) (z v) = fun l => (τ v l : ℕ)) → U τ z = 0)
    (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = U (finsupp_count_of_finset c z) z := by
  rw [Finset.sum_apply, sum_eq_single (finsupp_count_of_finset c z) _ (by simp)]
  intro τ _ hτ
  refine hU τ z fun h => hτ ?_
  funext v l
  exact Fin.ext (congrFun (h v) l).symm

theorem sum_weighted_count_equals_base [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (c : ∀ v, X v → Λ v)
    (T : (∀ v, X v) → ℚ) (n : ℕ) :
    ∑ τ : ∀ v, Λ v → Fin (n + 1), index_var c T n (fun v l => τ v l) = nat_poly_bound_growth_bound_predicates n T := by
  funext z
  exact (sum_collapses_to_canonical_index _ (fun τ _ h => weighted_count_vanishes_on_fiber_mismatch c T h) z).trans
    (weighted_count_matches_when_fiber_equals_type c T fun _ => rfl)

theorem log_card_pi_fin_succ_indexed_norm_entropy_fiber_3 [∀ v, Fintype (Λ v)] [∀ v, DecidableEq (Λ v)] (n : ℕ) :
    Real.log (Fintype.card (∀ v, Λ v → Fin (n + 1))) =
      (∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1) := by
  simp [Fintype.card_pi, prod_pow_eq_pow_sum, Real.log_pow]

def curry_pair_fn (X : Type) (m n : ℕ) : (Fin m → Fin n → X) ≃ (Fin (m * n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))

theorem flatten_index_reassoc {m : ℕ} (T : (∀ v, X v) → ℚ) (z : ∀ v, Fin m → Fin n → X v) :
    (nat_poly_bound_growth_bound_predicates (m * n) T fun v => curry_pair_fn (X v) m n (z v)) = nat_poly_bound_growth_bound_predicates m (nat_poly_bound_growth_bound_predicates n T) z := by
  rw [nat_poly_bound_growth_bound_predicates, ← finProdFinEquiv.prod_comp]
  simp [curry_pair_fn, nat_poly_bound_growth_bound_predicates, Fintype.prod_prod_type]

theorem sum_over_flattened_grid {A : Type} {m : ℕ} (f : A → ℝ) (a : Fin m → Fin n → A) :
    ∑ k, f (curry_pair_fn A m n a k) = ∑ j, ∑ i, f (a j i) := by
  rw [← finProdFinEquiv.sum_comp]
  simp [curry_pair_fn, Fintype.sum_prod_type]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
