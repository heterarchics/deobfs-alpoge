import Proofs.adjoin_root_norm_hom
import Proofs.smooth_homogeneous_poly

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial bounded_height_framework.D

section Weight
variable {K : Type} [Field K]

private theorem weighted_homogeneous_iff_homogeneous_root_height_bound_homogenization {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) n ↔ p.IsHomogeneous n := by
  have hw (d : σ →₀ ℕ) :
      Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · exact_mod_cast (hw d).symm.trans (h hd)
  · rw [hw, h hd]

def valuation_division (a : ℕ) (n : ℤ) (u : (analytic_growth_bounds K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace valuation_division
variable {a : ℕ}

theorem zero_2 (n : ℤ) : valuation_division a n (0 : (analytic_growth_bounds K)[X]) := fun i => by
  rw [coeff_zero]
  exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem mul {n m : ℤ} {u v : (analytic_growth_bounds K)[X]} (hu : valuation_division a n u) (boolean_component_weight : valuation_division a m v) :
    valuation_division a (n + m) (u * v) := fun k => by
  rw [coeff_mul]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  convert (hu x.1).mul (boolean_component_weight x.2) using 1
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  push_cast
  ring

theorem sub_2 {n : ℤ} {u v : (analytic_growth_bounds K)[X]} (hu : valuation_division a n u) (boolean_component_weight : valuation_division a n v) :
    valuation_division a n (u - v) := fun i => by
  rw [coeff_sub]
  exact (hu i).sub (boolean_component_weight i)

theorem add {n : ℤ} {u v : (analytic_growth_bounds K)[X]} (hu : valuation_division a n u) (boolean_component_weight : valuation_division a n v) :
    valuation_division a n (u + v) := fun i => by
  rw [coeff_add]
  exact (hu i).add (boolean_component_weight i)

theorem val_pow_X (j : ℕ) : valuation_division a (a * (j : ℤ)) (X ^ j : (analytic_growth_bounds K)[X]) := fun i => by
  rw [coeff_X_pow]
  split_ifs with h
  · rw [h, sub_self]
    exact MvPolynomial.isWeightedHomogeneous_one K _
  · exact MvPolynomial.isWeightedHomogeneous_zero K _ _

private theorem val_div_mod_exists {N : ℕ} {n : ℤ} {G u : (analytic_growth_bounds K)[X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : valuation_division a (a * (N : ℤ)) G) (hu : valuation_division a n u) :
    ∃ f r : (analytic_growth_bounds K)[X], valuation_division a (n - a * (N : ℤ)) f ∧ valuation_division a n r ∧
      r.degree < G.degree ∧ r + G * f = u := by
  obtain ⟨k, hk⟩ : ∃ k, u.natDegree = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, zero_2 _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have h_cast_left : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have h_min_spec : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact h_min_spec hb
  have hlc : u.coeff k ≠ 0 := hk ▸ leadingCoeff_ne_zero.mpr hu0
  set c : (analytic_growth_bounds K)[X] := C (u.coeff k) * X ^ (k - N) with hc
  have s_comp_c_eq : valuation_division a (n - a * (N : ℤ)) c := fun i => by
    rw [hc, coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h, show n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * k by
        rw [Nat.cast_sub h_cast_left]; ring]
      exact hu k
    · exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have h_prod_bound_2 : valuation_division a n (u - c * G) := hu.sub_2 (by simpa using s_comp_c_eq.mul hw)
  by_cases hu' : u - c * G = 0
  · exact ⟨c, 0, s_comp_c_eq, zero_2 _, by simpa [bot_lt_iff_ne_bot] using h_min_spec,
      by linear_combination -hu'⟩
  have total_coeff_degree : (c * G).degree = u.degree := by
    rw [hG.degree_mul, hc, degree_C_mul_X_pow _ hlc, degree_eq_natDegree h_min_spec,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_cast_left]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, hc, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).natDegree < k :=
    hk ▸ natDegree_lt_natDegree hu' (degree_sub_lt_left total_coeff_degree.symm hu0 hlead)
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ hlt h_prod_bound_2 rfl
  exact ⟨f + c, r, hf.add s_comp_c_eq, hr, hrd, by linear_combination he⟩

theorem val_mod_x {N : ℕ} {n : ℤ} {G u : (analytic_growth_bounds K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : valuation_division a (a * (N : ℤ)) G) (hu : valuation_division a n u) : valuation_division a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := val_div_mod_exists hG hN hw hu
  rwa [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]

end valuation_division

theorem h_graded_condition.homogeneous_implies_val {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) :
    valuation_division a (a * (N : ℤ)) G := fun i => by
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi]
      ring
    rw [he, weighted_homogeneous_iff_homogeneous_root_height_bound_homogenization]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem resultant_homogeneous {a N w : ℕ} {G H : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (h_apply_2 : ∀ i, w < a * i → H.coeff i = 0) :
    (project_x G H).IsHomogeneous (N * w) := by
  have split_factor : valuation_division a (w : ℤ) H := fun i => by
    by_cases hi : a * i ≤ w
    · rw [← Nat.cast_mul, ← Nat.cast_sub hi, weighted_homogeneous_iff_homogeneous_root_height_bound_homogenization]
      exact hH i
    · rw [h_apply_2 i (by omega)]
      exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  rw [← weighted_homogeneous_iff_homogeneous_root_height_bound_homogenization, project_x,
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG.monic).basis, Matrix.det_apply']
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← map_intCast (MvPolynomial.C : K →+* analytic_growth_bounds K)]
  refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
  have hsum : ∑ i, ((w : ℤ) + a * ((i : Fin (AdjoinRoot.powerBasis' hG.monic).dim) : ℕ) -
      a * ((σ i : Fin _) : ℕ)) = ((N * w : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin (AdjoinRoot.powerBasis' hG.monic).dim => (a : ℤ) * (i : ℕ)),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
    push_cast
    ring
  rw [← hsum]
  refine MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => ?_
  rw [left_mul_matrix_entry_coeff]
  exact valuation_division.val_mod_x hG.monic hG.deg (h_graded_condition.homogeneous_implies_val hG)
    (split_factor.mul (valuation_division.val_pow_X i)) (σ i)

end Weight

end multivariate_polynomial_homogeneous.heights_valuations_kahler
