import Proofs.seminorm_closure_implications
import Proofs.ex_iterate_growth_bounds

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.bounded_coefficient_sum
open coefficient_bundle
open HahnSeries (single)

variable {g : ℕ}

section Bounded

variable {σ τ : Type}

private theorem sum_natAbs_over_support_subset {P : MvPolynomial σ ℤ} {T : Finset (σ →₀ ℕ)} (hT : P.support ⊆ T) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ T, (P.coeff a).natAbs :=
  Finset.sum_subset hT fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem coeff_natAbs_sum_sub_le_add (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [sum_natAbs_over_support_subset (T := P.support ∪ Q.support) (support_sub σ P Q),
    sum_natAbs_over_support_subset (T := P.support ∪ Q.support) Finset.subset_union_left,
    sum_natAbs_over_support_subset (T := P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [coeff_sub]; exact Int.natAbs_sub_le _ _

private theorem coeff_natAbs_sum_monomial_le (d : σ →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial d c).support, ((monomial d c).coeff a).natAbs ≤ c.natAbs := by
  classical
  rw [sum_natAbs_over_support_subset (support_monomial_subset), Finset.sum_singleton]
  simp

private theorem coeff_natAbs_sum_mul_X_eq (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_mul_X, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => by simp only [addRightEmbedding_apply, coeff_mul_X]

theorem poly_degree_monotone_algebraic_independence_bounding {s s' : ℕ} (h : s ≤ s') {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure s P) : bounded_height_number_field_structure s' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem zero_polynomial_satisfies_property (s : ℕ) : bounded_height_number_field_structure s (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

theorem degree_of_variable {s : ℕ} (hs : 1 ≤ s) (i : σ) : bounded_height_number_field_structure s (X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hs, ?_⟩
  refine (coeff_natAbs_sum_monomial_le (Finsupp.single i 1) 1).trans ?_
  simpa using Nat.one_le_two_pow

theorem height_rename_injective_number_field_approximation_and_witt_vectors {f : σ → τ} (hf : Function.Injective f) {s : ℕ} {P : MvPolynomial σ ℤ}
    (hP : bounded_height_number_field_structure s P) : bounded_height_number_field_structure s (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_) hP.2
  rw [coeff_rename_mapDomain f hf]

private theorem bounded_degree_subtraction {s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure s P) (hQ : bounded_height_number_field_structure s Q) :
    bounded_height_number_field_structure (s + 1) (P - Q) := by
  refine ⟨(totalDegree_sub P Q).trans (max_le (hP.1.trans (Nat.le_succ s)) (hQ.1.trans (Nat.le_succ s))), ?_⟩
  refine (coeff_natAbs_sum_sub_le_add P Q).trans ?_
  have := hP.2
  have := hQ.2
  rw [pow_succ]
  omega

private theorem constant_one_genericity (s : ℕ) : bounded_height_number_field_structure s (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply]
  refine (coeff_natAbs_sum_monomial_le 0 1).trans ?_
  simpa using Nat.one_le_two_pow

theorem coeff_natabs_bound_mul_X_sub_one {s : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure s P) (i : σ) :
    bounded_height_number_field_structure (s + 2) (P * X i - 1) := by
  have h : bounded_height_number_field_structure (s + 1) (P * X i) := by
    refine ⟨(totalDegree_mul P (X i)).trans ?_, ?_⟩
    · have := hP.1
      rw [totalDegree_X]; omega
    · rw [coeff_natAbs_sum_mul_X_eq]; exact hP.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))
  exact bounded_degree_subtraction h (constant_one_genericity _)

theorem bounded_coefficient_sum_X_sub {s : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure s P) (i : σ) :
    bounded_height_number_field_structure (s + 2) (X i - P) :=
  bounded_degree_subtraction (degree_of_variable (s := s + 1) (by omega) i) (poly_degree_monotone_algebraic_independence_bounding (Nat.le_succ s) hP)

theorem bounded_coefficient_sum_nat_mul_X_sub_one {s n : ℕ} (hn : n ≤ 2 ^ s) (i : σ) :
    bounded_height_number_field_structure (s + 2) ((n : MvPolynomial σ ℤ) * X i - 1) := by
  have hC : bounded_height_number_field_structure s (C (n : ℤ) : MvPolynomial σ ℤ) := by
    refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
    rw [C_apply]
    exact (coeff_natAbs_sum_monomial_le 0 (n : ℤ)).trans (by simpa using hn)
  have e : (n : MvPolynomial σ ℤ) = C (n : ℤ) := (map_natCast C n).symm
  rw [e]
  exact coeff_natabs_bound_mul_X_sub_one hC i

theorem small_height_reindex {T V : Type} [Fintype T] {n s : ℕ} (hT : Fintype.card T ≤ n)
    (E : T → MvPolynomial V ℤ) (hE : ∀ j, bounded_height_number_field_structure s (E j)) : ∃ P : Fin n → MvPolynomial V ℤ,
      (∀ i, bounded_height_number_field_structure s (P i)) ∧ ∀ (R : Type) [CommRing R] (v : V → R),
        (∀ i, aeval v (P i) = 0) ↔ ∀ j, aeval v (E j) = 0 := by
  classical
  let e := Fintype.equivFin T
  refine ⟨fun i => if h : (i : ℕ) < Fintype.card T then E (e.symm ⟨i, h⟩) else 0, fun i => ?_,
    fun R _ v => ⟨fun h j => ?_, fun h i => ?_⟩⟩
  · dsimp only
    split_ifs
    · exact hE _
    · exact zero_polynomial_satisfies_property s
  · have := h ⟨e j, (e j).2.trans_le hT⟩
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
    exact this
  · dsimp only
    split_ifs
    · exact h _
    · simp

theorem cardinality_bound_via_injective_coding {N : ℕ} (co : Fin N → ℕ × ℤ) (co_intertwining : Function.Injective co)
    (hrange : Set.range co = full_index_range g) :
    Fintype.card (Fin 3 ⊕ Fin (2 * g) ⊕ Fin (2 * g) ⊕ Fin N) ≤ tower_exponential_bound_integral_covering_and_lifting g := by
  classical
  have hN : N = (full_index_range g).card := by
    have h_zero_locus_prop : Finset.univ.image co = full_index_range g := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hrange]
    rw [← h_zero_locus_prop, Finset.card_image_of_injective _ co_intertwining, Finset.card_univ, Fintype.card_fin]
  have height_product_bound_height_invariance_and_dependence : (full_index_range g).card = (4 * g + 2) * ((4 * g + 2) ^ 2 + 1 + 2 * g) := by
    rw [full_index_range, Finset.card_product, Finset.card_range, Int.card_Icc]
    rw [show ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))) = (((4 * g + 2) ^ 2 + 1 + 2 * g : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  simp only [Fintype.card_sum, Fintype.card_fin]
  rw [hN, height_product_bound_height_invariance_and_dependence]
  set x := 4 * g + 2 with hx
  have hx2 : 2 ≤ x := by omega
  have hg : 2 * g ≤ x := by omega
  have h1 : x ^ 2 + 1 + 2 * g ≤ x ^ 2 + x := by omega
  have h3 : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h4 : x ≤ x ^ 3 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h5 : x ^ 2 ≤ x ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have reduction_coordinate_height_dichotomy : 4 ≤ x ^ 2 := by nlinarith
  have h7 : 4 * x ^ 3 ≤ x ^ 8 := by
    calc 4 * x ^ 3 ≤ x ^ 2 * x ^ 3 := Nat.mul_le_mul_right _ reduction_coordinate_height_dichotomy
      _ = x ^ 5 := by ring
      _ ≤ x ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hmul : x * (x ^ 2 + 1 + 2 * g) ≤ x ^ 3 + x ^ 2 := by
    calc x * (x ^ 2 + 1 + 2 * g) ≤ x * (x ^ 2 + x) := Nat.mul_le_mul_left _ h1
      _ = x ^ 3 + x ^ 2 := by ring
  have z_sub_x_ne_zero := ex_iterate_growth_bounds.iterate_ex_growth_bound g (k := 2) le_rfl
  have h_sub_ne_zero := ex_iterate_growth_bounds.iterate_ex_bounded_by_target_ex_iterate_growth_bounds (g := g) (k := 2) (by omega)
  rw [← hx] at z_sub_x_ne_zero
  omega

end Bounded

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.bounded_coefficient_sum
