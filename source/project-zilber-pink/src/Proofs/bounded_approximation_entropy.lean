module

public import Proofs.integer_representable_equivalence

@[expose] public section


open Finset Filter Topology

namespace entropy_decomposition_determinant

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def bounded_approximation_entropy_decomposition_determinant (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ integer_factorizable ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem integer_factorizable.scalar_mul_relation [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : integer_factorizable ((c : ℚ) • S) S := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact integer_factorizable.sub_2 (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by
    simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem bounded_approximation_entropy_decomposition_determinant.lam_ge_1 (h : bounded_approximation_entropy_decomposition_determinant H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact le_trans (by exact_mod_cast hq) hH

theorem integer_factorizable.approx_implies_bounded_approx (h : integer_factorizable S T) (hH : 1 ≤ H) : bounded_approximation_entropy_decomposition_determinant H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem approximation_data_structure_inner_product_convergence.relation_existence_entropy_decomposition_determinant [Nonempty V] (h : approximation_data_structure_inner_product_convergence S T) : ∃ H, bounded_approximation_entropy_decomposition_determinant H S T := by
  obtain ⟨q, hq, h⟩ := h.exists_rational_scaling
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by rwa [Nat.cast_pow]⟩

theorem bounded_approximation_entropy_decomposition_determinant.mono (h : bounded_approximation_entropy_decomposition_determinant H S T) (hH : H ≤ H') : bounded_approximation_entropy_decomposition_determinant H' S T := by
  obtain ⟨q, hq, h_apply_11, h⟩ := h
  exact ⟨q, hq, h_apply_11.trans hH, h⟩

protected theorem bounded_approximation_entropy_decomposition_determinant.trans (h : bounded_approximation_entropy_decomposition_determinant H S T) (h' : bounded_approximation_entropy_decomposition_determinant H' T U) : bounded_approximation_entropy_decomposition_determinant (H * H') S U := by
  obtain ⟨q, hq, hH, A, hA⟩ := h
  obtain ⟨q', hq', h_apply_11, h'⟩ := h'
  have h1 : integer_factorizable ((q' : ℚ) • (q : ℚ) • S) ((q' : ℚ) • T) :=
    ⟨A, fun x => by rw [Pi.smul_apply, hA x, smul_right_entropy_decomposition_determinant, Pi.smul_apply]⟩
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hH h_apply_11 (by positivity) ((Nat.cast_nonneg _).trans hH)
  · simpa [smul_smul, mul_comm] using h1.trans h'

theorem bounded_approximation_entropy_decomposition_determinant.target_weakening (h : bounded_approximation_entropy_decomposition_determinant H S T) (h' : integer_factorizable T U) : bounded_approximation_entropy_decomposition_determinant H S U := by
  simpa using h.trans (h'.approx_implies_bounded_approx le_rfl)

theorem integer_factorizable.compose_second_bound (h : integer_factorizable S T) (h' : bounded_approximation_entropy_decomposition_determinant H T U) : bounded_approximation_entropy_decomposition_determinant H S U := by
  simpa using (h.approx_implies_bounded_approx le_rfl).trans h'

protected theorem bounded_approximation_entropy_decomposition_determinant.proj_second_component {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : bounded_approximation_entropy_decomposition_determinant H S T) (h' : bounded_approximation_entropy_decomposition_determinant H' S' T') :
    bounded_approximation_entropy_decomposition_determinant (H * H') (proj_second_component S S') (proj_second_component T T') := by
  obtain ⟨q, hq, hH, h⟩ := h
  obtain ⟨q', hq', h_apply_11, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hH h_apply_11 (by positivity) ((Nat.cast_nonneg _).trans hH)
  · convert integer_factorizable.proj_second_component h h' using 1
    funext z
    simp [proj_second_component]
    ring

protected theorem bounded_approximation_entropy_decomposition_determinant.indexed_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ}
    {H : ι → ℝ} (h : ∀ i, bounded_approximation_entropy_decomposition_determinant (H i) (S i) (T i)) :
    bounded_approximation_entropy_decomposition_determinant (∏ i, H i) (indexed_mul S) (indexed_mul T) := by
  choose q hq hH h using h
  refine ⟨∏ i, q i, Finset.prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hH i
  · convert integer_factorizable.indexed_mul h using 1
    funext z
    simp [indexed_mul, Finset.prod_mul_distrib]

protected theorem bounded_approximation_entropy_decomposition_determinant.nat_poly_bound_growth_bound_predicates (h : bounded_approximation_entropy_decomposition_determinant H S T) (n : ℕ) : bounded_approximation_entropy_decomposition_determinant (H ^ n) (nat_poly_bound_growth_bound_predicates n S) (nat_poly_bound_growth_bound_predicates n T) := by
  have := bounded_approximation_entropy_decomposition_determinant.indexed_mul (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this

theorem bounded_approximation_entropy_decomposition_determinant.relation_between_shifted_sequences [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H)
    {m n : ℕ} (h : m ≤ n) : bounded_approximation_entropy_decomposition_determinant (H ^ (n - m)) (nat_poly_bound_growth_bound_predicates m T) (nat_poly_bound_growth_bound_predicates n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.mp h0
  obtain ⟨t, ht⟩ := hT y
  have height_of_finite_family_nonneg : t ≠ 0 := by rintro rfl; simp [ht] at hy
  have h_int_repr : integer_factorizable ((t : ℚ) ^ k • nat_poly_bound_growth_bound_predicates m T) (proj_second_component (nat_poly_bound_growth_bound_predicates m T) (nat_poly_bound_growth_bound_predicates k T)) :=
    integer_factorizable.sub' (fun v z => (z, fun _ => y v)) fun x => by simp [proj_second_component, nat_poly_bound_growth_bound_predicates, ht, mul_comm]
  have e : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
    rw [← Int.cast_pow, ← Int.cast_mul, ← mul_pow, Int.sign_mul_self_eq_natAbs]
    norm_cast
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.mpr height_of_finite_family_nonneg) k, ?_, ?_⟩
  · rw [Nat.add_sub_cancel_left]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by simpa [ht] using hH y) k
  · rw [← e, ← smul_smul]
    exact (integer_factorizable.scalar_mul_relation _ _).trans (h_int_repr.trans (add_apply_2 T m k).2)

theorem partition_sum_decomposition_entropy_decomposition_determinant [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (B : ∀ v, X v → A × Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    factor_sum_product B (proj_second_component (of_finset_x (A := A) univ) T) x = ∑ a, factor_sum_product (fun v x y => B v x (a, y)) T x := by
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [factor_sum_product, proj_second_component]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p v => (p.1, p.2 v)) ?_ _ _ ?_ fun p => ?_
  · intro p p' hp
    exact Prod.ext (congrArg Prod.fst (congrFun hp o) :)
      (funext fun v => (congrArg Prod.snd (congrFun hp v) :))
  · intro z hz
    have hc : ¬∀ u ∈ univ, ∀ v ∈ univ, (z u).1 = (z v).1 := fun cubic_diophantine_bound_for_helper_fn => hz ⟨((z o).1,
      fun v => (z v).2), funext fun v => Prod.ext (cubic_diophantine_bound_for_helper_fn o (mem_univ _) v (mem_univ _)) rfl⟩
    simp only [of_finset_x, hc, ite_false, zero_mul, mul_zero]
  · simp [of_finset_x]

theorem integer_factorizable.exists_unit_matching_right_action [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : integer_factorizable S (proj_second_component (of_finset_x (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, integer_factorizable (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => factor_sum_product (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB x, partition_sum_decomposition_entropy_decomposition_determinant, Finset.sum_apply]

end entropy_decomposition_determinant
