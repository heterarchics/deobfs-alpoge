module

public import Proofs.integer_representable_equivalence

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def bounded_approximation_entropy_decomposition_determinant (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ integer_representable ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem integer_representable.approximation_smul_invariant_entropy_decomposition_determinant (h : integer_representable S T) (c : ℚ) : integer_representable (c • S) (c • T) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun x => by rw [contraction_smul_linear, Pi.smul_apply, Pi.smul_apply, hA]⟩

theorem integer_representable.integer_smul_approximation [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : integer_representable ((c : ℚ) • S) S := by
  obtain ⟨u⟩ := ‹Nonempty V›
  refine integer_representable.sub_2 (fun v _ => if v = u then c else 1) (fun _ x => x) fun x => ?_
  simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem bounded_approximation_entropy_decomposition_determinant.lam_ge_1 (h : bounded_approximation_entropy_decomposition_determinant H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact (Nat.one_le_cast.2 hq).trans hH

theorem integer_representable.approx_implies_bounded_approx (h : integer_representable S T) (hH : 1 ≤ H) : bounded_approximation_entropy_decomposition_determinant H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem approximation_data_structure_inner_product_convergence.approx_has_bounded_height [Nonempty V] (h : approximation_data_structure_inner_product_convergence S T) : ∃ H, bounded_approximation_entropy_decomposition_determinant H S T := by
  obtain ⟨q, hq, h⟩ := h.exists_rational_scaling
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by simpa using h⟩

theorem bounded_approximation_entropy_decomposition_determinant.mono (h : bounded_approximation_entropy_decomposition_determinant H S T) (hH : H ≤ H') : bounded_approximation_entropy_decomposition_determinant H' S T :=
  let ⟨q, hq, h_remainder_bound, h⟩ := h
  ⟨q, hq, h_remainder_bound.trans hH, h⟩

protected theorem bounded_approximation_entropy_decomposition_determinant.trans (h : bounded_approximation_entropy_decomposition_determinant H S T) (h' : bounded_approximation_entropy_decomposition_determinant H' T U) : bounded_approximation_entropy_decomposition_determinant (H * H') S U := by
  obtain ⟨q, hq, h_remainder_bound, h⟩ := h
  obtain ⟨q', hq', hq_exists_2, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul h_remainder_bound hq_exists_2 (by positivity) ((Nat.cast_nonneg q).trans h_remainder_bound)
  · have := (h.approximation_smul_invariant_entropy_decomposition_determinant q').trans h'
    rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this

theorem bounded_approximation_entropy_decomposition_determinant.bounded_approx_right_compose (h : bounded_approximation_entropy_decomposition_determinant H S T) (h' : integer_representable T U) : bounded_approximation_entropy_decomposition_determinant H S U := by
  simpa using h.trans (h'.approx_implies_bounded_approx le_rfl)

theorem integer_representable.bounded_approx_left_compose (h : integer_representable S T) (h' : bounded_approximation_entropy_decomposition_determinant H T U) : bounded_approximation_entropy_decomposition_determinant H S U := by
  simpa using (h.approx_implies_bounded_approx le_rfl).trans h'

protected theorem bounded_approximation_entropy_decomposition_determinant.kronecker_2 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : bounded_approximation_entropy_decomposition_determinant H S T) (h' : bounded_approximation_entropy_decomposition_determinant H' S' T') : bounded_approximation_entropy_decomposition_determinant (H * H') (kronecker_2 S S') (kronecker_2 T T') := by
  obtain ⟨q, hq, h_remainder_bound, h⟩ := h
  obtain ⟨q', hq', hq_exists_2, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul h_remainder_bound hq_exists_2 (by positivity) ((Nat.cast_nonneg q).trans h_remainder_bound)
  · convert h.kronecker_2 h' using 1
    funext z
    simp only [kronecker_2, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    ring

protected theorem bounded_approximation_entropy_decomposition_determinant.indexed_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {H : ι → ℝ} (h : ∀ i, bounded_approximation_entropy_decomposition_determinant (H i) (S i) (T i)) :
    bounded_approximation_entropy_decomposition_determinant (∏ i, H i) (indexed_mul S) (indexed_mul T) := by
  choose q hq h_remainder_bound h using h
  refine ⟨∏ i, q i, prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => h_remainder_bound i
  · convert integer_representable.indexed_mul h using 1
    funext z
    simp [indexed_mul, prod_mul_distrib]

protected theorem bounded_approximation_entropy_decomposition_determinant.power_sum_product_bound (h : bounded_approximation_entropy_decomposition_determinant H S T) (n : ℕ) : bounded_approximation_entropy_decomposition_determinant (H ^ n) (power_sum_product_bound n S) (power_sum_product_bound n T) := by
  simpa [eq_fin] using bounded_approximation_entropy_decomposition_determinant.indexed_mul (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (H := fun _ => H) fun _ => h

theorem bounded_approximation_entropy_decomposition_determinant.relation_pow_monotone [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H) {m n : ℕ}
    (h : m ≤ n) : bounded_approximation_entropy_decomposition_determinant (H ^ (n - m)) (power_sum_product_bound m T) (power_sum_product_bound n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  obtain ⟨t, ht⟩ := hT y
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl
    exact hy (by simpa using ht)
  have w_height_bound : (t.natAbs : ℝ) ≤ H := by simpa [ht] using hH y
  rw [Nat.add_sub_cancel_left]
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.2 height_of_finite_family_nonneg) k, ?_, ?_⟩
  · push_cast
    exact pow_le_pow_left₀ (by positivity) w_height_bound k
  · have h1 : integer_representable ((t : ℚ) ^ k • power_sum_product_bound m T) (kronecker_2 (power_sum_product_bound m T) (power_sum_product_bound k T)) :=
      integer_representable.sub' (fun v x => (x, fun _ => y v)) fun x => by simp [kronecker_2, power_sum_product_bound, ht, mul_comm]
    have h2 := ((integer_representable.integer_smul_approximation (t.sign ^ k) _).trans h1).trans (sum_le_exp_ge_two T m k).2
    have h3 : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
      rw [Int.cast_pow, ← mul_pow, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast, Nat.cast_pow]
    rwa [smul_smul, h3] at h2

theorem pair_decomposition_sum [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (B : ∀ v, X v → A × Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    tensor_contraction B (kronecker_2 (constant_on_finset_indicator (A := A) univ) T) x = ∑ a, tensor_contraction (fun v x y => B v x (a, y)) T x := by
  obtain ⟨u⟩ := ‹Nonempty V›
  simp only [tensor_contraction]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p : A × ∀ v, Y v => fun v => (p.1, p.2 v)) ?_ _ _ ?_ ?_
  · rintro ⟨a, y⟩ ⟨a', y'⟩ h
    have h' : ∀ v, a = a' ∧ y v = y' v := fun v => Prod.ext_iff.1 (congrFun h v)
    exact Prod.ext (h' u).1 (funext fun v => (h' v).2)
  · intro z hz
    have : ¬∀ v w, (z v).1 = (z w).1 := fun h =>
      hz ⟨((z u).1, fun v => (z v).2), funext fun v => Prod.ext (h u v) rfl⟩
    simp [kronecker_2, constant_on_finset_indicator, this]
  · intro p
    simp [kronecker_2, constant_on_finset_indicator]

theorem integer_representable.exists_sum_over_fintype [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : integer_representable S (kronecker_2 (constant_on_finset_indicator (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, integer_representable (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => tensor_contraction (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB, pair_decomposition_sum, Finset.sum_apply]

end entropy_decomposition_determinant
