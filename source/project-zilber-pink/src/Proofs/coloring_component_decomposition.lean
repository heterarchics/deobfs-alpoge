module

public import Proofs.fiber_integral_bounds

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

set_option linter.unusedSectionVars false

variable {Q : Type} [Fintype Q] [DecidableEq Q] {J k : ℕ} (L : Fin 3 → (augmented_label → Q) → ℚ)
  (R : Fin J → (augmented_label → Q) → ℚ)

def index_var (c : Fin 3) (o : Option (Fin J)) : (augmented_label → Q) → ℚ :=
  if c = 0 then o.elim 0 R else o.elim (L c) 0

def multilinear_component_sum (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : augmented_label → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, index_var L R (ω i) (ν i) fun l => z l i
    else 0

def restricted_color_sum (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : augmented_label → {i // ν i = none} → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ ∀ i, ω i = 0 ↔ ν i ≠ none then
    ∏ i : {i // ν i = none}, L (ω i) fun l => z l i else 0

variable {L R}

theorem component_sum_decomposition_weierstrass_curve_lattice_embedding (h : L 0 = ∑ j, R j) (τ : Fin 3 → ℕ) :
    tensor_product_bound_product L k τ = ∑ ν, multilinear_component_sum L R τ ν := by
  funext z
  have hp (c w) : ∑ o, index_var L R c o w = L c w := by
    fin_cases c <;> simp [index_var, Fintype.sum_option, h]
  simp only [tensor_product_bound_product, multilinear_component_sum, Finset.sum_apply, ← hp, Fintype.prod_sum]
  rw [sum_comm]
  simp only [sum_ite_irrel, sum_const_zero]

theorem component_scaling (q : ℚ) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    multilinear_component_sum (q • L) (q • R) τ ν = q ^ k • multilinear_component_sum L R τ ν := by
  funext z
  simp only [multilinear_component_sum, Pi.smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero, ← Fin.prod_const,
    ← prod_mul_distrib]
  congr! with ω _ _ i
  cases ν i <;> by_cases hc : ω i = 0 <;> simp [index_var, hc]

theorem component_norm_bound (τ : Fin 3 → ℕ) :
    ∑ ν : Fin k → Option (Fin J), ∑ z, |(multilinear_component_sum L R τ ν z : ℝ)| ≤
    (∑ o, ∑ c, ∑ z, |(index_var L R c o z : ℝ)|) ^ k := by
  calc _ ≤ ∑ ν : Fin k → Option (Fin J), ∑ z : augmented_label → Fin k → Q, ∑ ω : Fin k → Fin 3,
        ∏ i, |(index_var L R (ω i) (ν i) (fun l => z l i) : ℝ)| := by
        gcongr with ν _ z _
        rw [multilinear_component_sum, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
        split_ifs
        · rw [Rat.cast_prod, Finset.abs_prod]
        · simpa using prod_nonneg fun i _ => abs_nonneg _
    _ = _ := by
        rw [← Fin.prod_const]
        simp only [Fintype.prod_sum]
        refine sum_congr rfl fun ν _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun ω _ => Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

theorem component_factorization (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : augmented_label → Fin k → Q) :
    multilinear_component_sum L R τ ν z = (∏ i, (ν i).elim 1 R fun l => z l i) * restricted_color_sum L τ ν fun l i => z l i := by
  simp only [multilinear_component_sum, restricted_color_sum, mul_sum, mul_ite, mul_zero]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hC : ∀ c, #{i | ω i = c} = τ c
  · by_cases hD : ∀ i, ω i = 0 ↔ ν i ≠ none
    · rw [if_pos hC, if_pos ⟨hC, hD⟩, ← prod_subtype {i | ν i = none} (by simp)
        fun i => L (ω i) fun l => z l i, prod_filter, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have := hD i
      cases h : ν i <;> simp_all [index_var]
    · obtain ⟨i, hi⟩ := not_forall.1 hD
      rw [if_pos hC, if_neg fun h => hi (h.2 i)]
      refine prod_eq_zero (mem_univ i) ?_
      cases h : ν i <;> by_cases h0 : ω i = 0 <;> simp_all [index_var]
  · simp [hC]

theorem component_integrality (h : ∀ c, Integral (L c)) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    Integral (restricted_color_sum L τ ν) := by
  choose f hf using h
  exact fun z => ⟨_, by simp only [restricted_color_sum, hf]; norm_cast⟩

theorem component_vanishing {τ : Fin 3 → ℕ} {ν : Fin k → Option (Fin J)} (h : #{i | ν i ≠ none} ≠ τ 0) :
    multilinear_component_sum L R τ ν = 0 := by
  funext z
  rw [component_factorization, Pi.zero_apply, restricted_color_sum]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun ω _ => if_neg ?_)
  rintro ⟨hC, hD⟩
  exact h (by rw [← hC 0]; congr 1; ext i; simp [hD i])

variable {u : ℕ} {p : Fin J → ℕ}

theorem component_height_bound (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c))
    (hR : ∀ j, factorizable_with_finite_types four_element_lookup (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ)
    (ν : Fin k → Option (Fin J)) {a b n : ℕ} (ha : ∑ i, (ν i).elim 0 p = a)
    (hb : ∑ i, (ν i).elim 0 (fun j => u - p j) = b) (hn : #{i | ν i = none} = n) :
    factorizable_with_finite_types four_element_lookup (multilinear_component_sum L R τ ν) fun e => 2 ^ (![a, a, b, b] e + u * n * ![1, 1, 2, 0] e) := by
  haveI : Nonempty Q := Fintype.card_pos_iff.1 (by rw [hQ]; positivity)
  have h1 : factorizable_with_finite_types four_element_lookup (indexed_mul fun i : Fin k => (ν i).elim 1 R) fun e =>
      ∏ i, 2 ^ ![(ν i).elim 0 p, (ν i).elim 0 p, (ν i).elim 0 (u - p ·),
        (ν i).elim 0 (u - p ·)] e := by
    refine factorizable_with_finite_types.indexed_mul fun i => ?_
    cases ν i
    exacts [factorizable_with_finite_types.one_2.mono fun _ => Nat.one_le_two_pow, hR _]
  have h3 : integer_factorizable (multilinear_component_sum L R τ ν) (proj_second_component (indexed_mul fun i : Fin k => (ν i).elim 1 R) (restricted_color_sum L τ ν)) :=
    integer_factorizable.sub' (fun _ x => (x, fun i => x i)) (component_factorization τ ν)
  refine factorizable_with_finite_types.mono (h3.trans (h1.proj_second_component (integral_bound_vector_1120 (component_integrality hL τ ν)))) fun e => le_of_eq ?_
  rw [prod_pow_eq_pow_sum, Fintype.card_fun, Fintype.card_subtype, hn, hQ, ← pow_mul, ← pow_mul,
    ← pow_add]
  fin_cases e <;> simp [ha, hb, mul_assoc]

theorem weighted_sum_bound_with_exponential_factors (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c)) (hp : ∀ j, p j ≤ u)
    (hR : ∀ j, factorizable_with_finite_types four_element_lookup (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ)
    (P : ℕ) :
    factorizable_with_finite_types four_element_lookup (∑ ν : Fin k → Option (Fin J),
      if ∑ i, (ν i).elim 0 p = P then multilinear_component_sum L R τ ν else 0) fun e =>
      ((J + 1) ^ k) ^ ![1, 1, 1, 0] e *
        2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
        u * (k - τ 0) * ![1, 1, 2, 0] e) := by
  refine factorizable_with_finite_types.mono ((integer_factorizable.height_sum_le_bounded_arithmetic_instances_3 fun ν => ?_).trans (factorizable_with_finite_types.proj_second_component integral_bound_vector_1110 (integer_factorizable.identity_2 (edge_indicator four_element_lookup
    fun e => Fin (2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
      u * (k - τ 0) * ![1, 1, 2, 0] e)))))) fun e => le_of_eq ?_
  · split_ifs with hP
    · by_cases hτ : #{i | ν i ≠ none} = τ 0
      · have hk : P + ∑ i, (ν i).elim 0 (u - p ·) = u * τ 0 := by
          rw [← hP, ← hτ, ← sum_add_distrib, card_filter, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          cases ν i with
          | none => simp
          | some j => simpa using Nat.add_sub_of_le (hp j)
        have := card_filter_add_card_filter_not (s := univ) (ν · = none)
        have h2 : #{i | ¬ν i = none} = τ 0 := hτ
        simp only [card_univ, Fintype.card_fin] at this
        exact factorizable_with_finite_types.mono (component_height_bound (b := u * τ 0 - P) (n := k - τ 0) hQ hL hR τ ν hP (by omega)
          (by omega)) fun e => le_of_eq (by rw [min_eq_left (by omega)])
      · rw [component_vanishing hτ]; exact factorizable_with_finite_types.integrable_zero_2
    · exact factorizable_with_finite_types.integrable_zero_2
  · simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

theorem sum_log_weighted_monotone {m : ℕ} (left_kernel_of_one_minus_eps : 0 < J) (hm : m ≤ k) (P : ℕ) :
    ∑ e : Fin 4, Real.log (((J + 1) ^ k) ^ ![1, 1, 1, 0] e *
      2 ^ (![min P (u * m), min P (u * m), u * m - P,
      u * m - P] e + u * (k - m) * ![1, 1, 2, 0] e) : ℕ) ≤
      (2 * u * k + 2 * u * (k - m) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  have hJ1 : Real.log (J + 1) ≤ Real.log 2 + Real.log J := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by positivity) (by norm_cast; omega)
  have hab : (min P (u * m) : ℝ) + ((u * m - P : ℕ) : ℝ) = u * m := by
    exact_mod_cast (by omega : min P (u * m) + (u * m - P) = u * m)
  simp only [Fin.sum_univ_four]
  norm_num [Real.log_mul, Real.log_pow, Nat.cast_sub hm, (by positivity : ((J : ℝ) + 1) ^ k ≠ 0)]
  nlinarith [mul_le_mul_of_nonneg_left hJ1 (by positivity : (0 : ℝ) ≤ 3 * k), hab,
    Real.log_nonneg one_le_two]

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
