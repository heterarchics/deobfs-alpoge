import Mathlib
import Proofs.smooth_homogeneous_poly
import Proofs.adjoin_root_matrix_norm

noncomputable section
namespace bounded_height_framework.D
open Polynomial

section Weight
variable {K : Type} [Field K]

theorem weighted_homogeneous_iff_homogeneous_unit_weights {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n : ℤ) ↔ p.IsHomogeneous n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

def valuation_division (a : ℕ) (n : ℤ) (u : (analytic_growth_bounds K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace valuation_division
variable {a : ℕ}

private theorem subtype_mem_iff_exists_witness (m : ℤ) (p : analytic_growth_bounds K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem zero_2 (n : ℤ) : valuation_division a n (0 : (analytic_growth_bounds K)[X]) := by
  intro i d hd
  simp at hd

theorem mul {n m : ℤ} {u v : (analytic_growth_bounds K)[X]} (hu : valuation_division a n u) (boolean_component_weight : valuation_division a m v) :
    valuation_division a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← subtype_mem_iff_exists_witness]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [subtype_mem_iff_exists_witness, he]
  exact (hu x.1).mul (boolean_component_weight x.2)

theorem sub_2 {n : ℤ} {u v : (analytic_growth_bounds K)[X]} (hu : valuation_division a n u) (boolean_component_weight : valuation_division a n v) :
    valuation_division a n (u - v) := by
  intro i
  rw [coeff_sub, ← subtype_mem_iff_exists_witness]
  exact Submodule.sub_mem _ ((subtype_mem_iff_exists_witness _ _).2 (hu i)) ((subtype_mem_iff_exists_witness _ _).2 (boolean_component_weight i))

theorem add {n : ℤ} {u v : (analytic_growth_bounds K)[X]} (hu : valuation_division a n u) (boolean_component_weight : valuation_division a n v) :
    valuation_division a n (u + v) := by
  intro i
  rw [coeff_add, ← subtype_mem_iff_exists_witness]
  exact Submodule.add_mem _ ((subtype_mem_iff_exists_witness _ _).2 (hu i)) ((subtype_mem_iff_exists_witness _ _).2 (boolean_component_weight i))

theorem predicate_contains_x_pow (j : ℕ) : valuation_division a (a * (j : ℤ)) (X ^ j : (analytic_growth_bounds K)[X]) := by
  intro i
  rw [coeff_X_pow]
  split_ifs with h
  · subst h
    rw [sub_self]
    simpa using MvPolynomial.isWeightedHomogeneous_C (fun _ : Fin 2 => (1 : ℤ)) (1 : K)
  · intro d hd
    simp at hd

theorem graded_poly_division {N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : valuation_division a (a * (N : ℤ)) G) :
    ∀ (k : ℕ) (n : ℤ) (u : (analytic_growth_bounds K)[X]), u.natDegree = k → valuation_division a n u →
      ∃ f r : (analytic_growth_bounds K)[X], valuation_division a (n - a * (N : ℤ)) f ∧ valuation_division a n r ∧ r.degree < G.degree ∧
        r + G * f = u := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, zero_2 _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have h_cast_left : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have h_min_spec : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact h_min_spec hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]; exact leadingCoeff_ne_zero.mpr hu0
  set c : (analytic_growth_bounds K)[X] := C (u.coeff k) * X ^ (k - N) with h_c_def_3
  have s_comp_c_eq : valuation_division a (n - a * (N : ℤ)) c := by
    intro i
    rw [h_c_def_3, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      have he : n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * (k : ℤ) := by
        rw [Nat.cast_sub h_cast_left]; ring
      rw [he]
      exact hu k
    · intro d hd
      simp at hd
  have power_series_homogenized_eval : valuation_division a n (c * G) := by
    have := mul s_comp_c_eq hw
    rwa [sub_add_cancel] at this
  have h_weight_sub : valuation_division a n (u - c * G) := sub_2 hu power_series_homogenized_eval
  by_cases hu' : u - c * G = 0
  · refine ⟨c, 0, s_comp_c_eq, zero_2 _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact h_min_spec
    · linear_combination (-1 : (analytic_growth_bounds K)[X]) * hu'
  have total_coeff_degree : (c * G).degree = u.degree := by
    rw [hG.degree_mul, h_c_def_3, degree_C_mul_X_pow _ hlc, degree_eq_natDegree h_min_spec,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_cast_left]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, h_c_def_3, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).degree < u.degree := degree_sub_lt_left total_coeff_degree.symm hu0 hlead
  have logHeight_nat_bound : (u - c * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ logHeight_nat_bound n (u - c * G) rfl h_weight_sub
  refine ⟨f + c, r, add hf s_comp_c_eq, hr, hrd, ?_⟩
  linear_combination he

theorem mod_remainder {N : ℕ} {n : ℤ} {G u : (analytic_growth_bounds K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : valuation_division a (a * (N : ℤ)) G) (hu : valuation_division a n u) : valuation_division a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := graded_poly_division hG hN hw _ n u rfl hu
  rw [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]
  exact hr

end valuation_division

theorem monic_homogeneous_degree_condition.implies_graded_condition {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) : valuation_division a (a * (N : ℤ)) G := by
  intro i
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hi]; ring
    rw [he, weighted_homogeneous_iff_homogeneous_unit_weights]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    intro d hd
    simp at hd

theorem resultant_is_homogeneous_root_height_bounds_3 {K : Type} [Field K] {a N w : ℕ} {G H : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (h_apply_4 : ∀ i, w < a * i → H.coeff i = 0) :
    (project_x G H).IsHomogeneous (N * w) := by
  have split_factor : valuation_division a (w : ℤ) H := by
    intro i
    by_cases hi : a * i ≤ w
    · have he : (w : ℤ) - a * (i : ℤ) = ((w - a * i : ℕ) : ℤ) := by
        rw [Nat.cast_sub hi, Nat.cast_mul]
      rw [he, weighted_homogeneous_iff_homogeneous_unit_weights]
      exact hH i
    · rw [h_apply_4 i (by omega)]
      intro d hd
      simp at hd
  have h_poly_weight_bounded := hG.implies_graded_condition
  set b := (AdjoinRoot.powerBasis' hG.monic).basis with hb
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  have hentry : ∀ i j : Fin (AdjoinRoot.powerBasis' hG.monic).dim,
      (Algebra.leftMulMatrix b (AdjoinRoot.mk G H) i j).IsWeightedHomogeneous (fun _ => (1 : ℤ))
        ((w : ℤ) + a * (j : ℕ) - a * (i : ℕ)) := by
    intro i j
    rw [hb, left_mul_matrix_entry_coeff]
    exact (valuation_division.mod_remainder hG.monic hG.deg h_poly_weight_bounded (split_factor.mul (valuation_division.predicate_contains_x_pow (j : ℕ)))) i
  rw [← weighted_homogeneous_iff_homogeneous_unit_weights, project_x, Algebra.norm_eq_matrix_det b, Matrix.det_apply',
    ← valuation_division.subtype_mem_iff_exists_witness]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [valuation_division.subtype_mem_iff_exists_witness, ← zero_add ((N * w : ℕ) : ℤ)]
  refine MvPolynomial.IsWeightedHomogeneous.mul ?_ ?_
  · rw [← map_intCast (MvPolynomial.C : K →+* analytic_growth_bounds K)]
    exact MvPolynomial.isWeightedHomogeneous_C _ _
  · have hsum : ∑ i, ((w : ℤ) + a * ((i : Fin (AdjoinRoot.powerBasis' hG.monic).dim) : ℕ) - a * ((σ i : Fin _) : ℕ))
        = ((N * w : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Equiv.sum_comp σ (fun i : Fin (AdjoinRoot.powerBasis' hG.monic).dim => (a : ℤ) * ((i : ℕ) : ℤ)),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
      push_cast; ring
    rw [← hsum]
    exact MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => hentry (σ i) i

end Weight

end bounded_height_framework.D
