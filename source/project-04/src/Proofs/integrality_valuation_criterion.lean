import Proofs.valuation_ring_conjectures
import Proofs.valuation_ring_lifting

noncomputable section

namespace bounded_height_framework.transcendence_height_bounds

open MvPolynomial Module height_bound_conjectures_2 height_bound_conjectures_2.Cone valuation_ring_intermediate_field

theorem homogeneous_aeval_div_by_power {K σ : Type} [Field K] {P : MvPolynomial σ ℤ} {e : ℕ} (h : P.IsHomogeneous e) (x : σ → K) (c : K) :
    aeval (fun i => x i / c) P = aeval x P / c ^ e := by
  rw [P.as_sum, map_sum, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v fatou_component => ?_
  have deg : ∑ i ∈ v.support, v i = e := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 fatou_component)
  simp only [aeval_monomial, Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, deg,
    mul_div_assoc]

theorem valuation_subring_division_criterion_transcendence_height_bounds_2 {K : Type} [Field K] (O : ValuationSubring K) {a b : K} (hb : b ≠ 0) :
    a / b ∈ O ↔ O.valuation a ≤ O.valuation b := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb))]

theorem jacobian_determinant_identity_transcendence_height_bounds_2 {K : Type} [Field K] [CharZero K] {n : ℕ} (D : Fin n → Derivation ℚ K K) {z : Fin n → K}
    (hz : ∀ i, z i ≠ 0) : (∏ i, z i) * multiplicity_limsup D z = (Matrix.of fun i j => D j (z i)).det := by
  rw [multiplicity_limsup, ← Matrix.det_mul_row, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [mul_div_cancel₀, hz]

variable {M r : ℕ} (X : transcendence_data_transcendence_height_bounds_2 M) {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}

def transcendence_data_transcendence_height_bounds_2.weighted_monomial_element (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (j : Fin r) (b : Fin (M + 1)) : X.K :=
  aeval X.x (B j) * X.x b ^ (∑ l, e l - e j)

theorem transcendence_data_transcendence_height_bounds_2.valuation_of_weighted_monomial (hB : ∀ j, (B j).IsHomogeneous (e j)) (O : ValuationSubring X.K) {b : Fin (M + 1)}
    (hb : X.x b ≠ 0) (j : Fin r) (c : Fin (M + 1)) : O.valuation (X.weighted_monomial_element B e j c) =
      O.valuation (aeval (fun i => X.x i / X.x b) (B j)) * O.valuation (X.x c / X.x b) ^ (∑ l, e l - e j) *
        O.valuation (X.x b ^ ∑ l, e l) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (fun l _ => Nat.zero_le (e l)) (Finset.mem_univ j))
  rw [← map_pow, ← map_mul, ← map_mul, homogeneous_aeval_div_by_power (hB j), transcendence_data_transcendence_height_bounds_2.weighted_monomial_element, hd, Nat.add_sub_cancel_left, pow_add, div_pow]
  congr 1
  field_simp

theorem transcendence_data_transcendence_height_bounds_2.valuation_upper_bound_monomial (hB : ∀ j, (B j).IsHomogeneous (e j)) (O : ValuationSubring X.K) {b : Fin (M + 1)}
    (hb : X.x b ≠ 0) (hx : ∀ i, X.x i / X.x b ∈ O) (j : Fin r) (c : Fin (M + 1)) : O.valuation (X.weighted_monomial_element B e j c) ≤
      O.valuation (aeval (fun i => X.x i / X.x b) (B j)) * O.valuation (X.x b ^ ∑ l, e l) := by
  rw [X.valuation_of_weighted_monomial hB O hb]
  exact mul_le_mul' (mul_le_of_le_one_right' (pow_le_one' ((O.valuation_le_one_iff _).2 (hx c)) _)) le_rfl

theorem transcendence_data_transcendence_height_bounds_2.elim_2 (O : ValuationSubring X.K) : ∃ b, X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O := by
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (X.x b)
  have ne : X.x b ≠ 0 := fun h => by simpa [h, X.one] using hb 0
  exact ⟨b, ne, fun i => (valuation_subring_division_criterion_transcendence_height_bounds_2 O ne).2 (hb i)⟩

theorem transcendence_data_transcendence_height_bounds_2.bounded_degree_polynomial_family.mem_2 {X : transcendence_data_transcendence_height_bounds_2 M} (dvr_characterization_of_range : valuation_subring_avoidance_conjecture) (hB : ∀ j, (B j).IsHomogeneous (e j)) {m k : ℕ} {f : X.K}
    (h : X.bounded_degree_polynomial_family B m k f) (A : Subalgebra ℚ X.K) (fg : A.FG) (smooth : Algebra.FormallySmooth ℚ A)
    (fraction_ring_exists : IsFractionRing A X.K) {z : Fin X.n → X.K} (basis : IsTranscendenceBasis ℚ z) (hz : ∀ i, z i ∈ A)
    (span : ∀ w ∈ A, ∃ c : Fin X.n → X.K, (∀ i, c i ∈ A) ∧
      KaehlerDifferential.D ℚ X.K w = ∑ i, c i • KaehlerDifferential.D ℚ X.K (z i))
    (D : Basis (Fin X.n) X.K (Derivation ℚ X.K X.K)) (dual : ∀ i j, D j (z i) = if i = j then 1 else 0) {γ : X.K}
    (hγ : ∀ u, X.max_det_abs u = γ * multiplicity_limsup D u) (a : Fin X.n → ℕ) {b c : Fin (M + 1)} {j : Fin r} (hb : X.x b ≠ 0)
    (hx : ∀ i, X.x i / X.x b ∈ A) (ne : X.weighted_monomial_element B e j c ≠ 0)
    (monomial : (∏ i, z i ^ a i) * X.x b ^ (∑ l, e l) / X.weighted_monomial_element B e j c ∈ A) :
    f / (X.x b ^ k * (γ / ∏ i with 0 < a i, z i) ^ m) ∈ A := by
  by_contra no
  obtain ⟨O, div, le, out, norm_bound_term⟩ := dvr_characterization_of_range X.n ⟨X.K, z, D, basis, fun i j => by rw [dual, if_congr eq_comm rfl rfl],
    (over_of_apply X).fg⟩ A fg smooth fraction_ring_exists hz (fun i w hw => by
      obtain ⟨c, hc, e⟩ := span w hw
      have := congrArg (D i).liftKaehlerDifferential e
      simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, dual, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      exact this ▸ hc i) _ no
  have ratio_field_of_valuation_conditions := fun i => le _ (hx i)
  obtain ⟨u, u₀, mem, units⟩ := h O b div hb ratio_field_of_valuation_conditions
  have entry_in_O := fun i => (O.valuation_le_one_iff _).2 (le _ (hz i))
  have wall : (∏ i with 0 < a i, z i) * multiplicity_limsup D u ∈ O := by
    have h_world : ∏ i with 0 < a i, z i ∈ O := prod_mem fun i _ => le _ (hz i)
    refine ((O.valuation_le_one_iff _).2 h_world).eq_or_lt.elim (fun one => mul_mem h_world ((norm_bound_term u).1 (units ⟨j, ?_⟩)))
      ((norm_bound_term u).2 _)
    rw [map_prod, Finset.prod_eq_one_iff_of_le_one fun i _ => entry_in_O i] at one
    have unit : O.valuation (∏ i, z i ^ a i) = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      rcases (a i).eq_zero_or_pos with h | h
      · rw [h, pow_zero, map_one]
      · rw [map_pow, one i (by simpa using h), one_pow]
    have := ((valuation_subring_division_criterion_transcendence_height_bounds_2 O ne).1 (le _ monomial)).trans (X.valuation_upper_bound_monomial hB O hb ratio_field_of_valuation_conditions j c)
    rw [map_mul, unit] at this
    exact le_antisymm ((O.valuation_le_one_iff _).2 (aeval_t_in_adjoin_t O ratio_field_of_valuation_conditions _))
      (le_of_mul_le_mul_right this (zero_lt_iff.2 ((map_ne_zero _).2 (pow_ne_zero _ hb))))
  rw [hγ] at u₀ mem
  have l₀ := right_ne_zero_of_mul u₀
  refine out ?_
  convert mul_mem mem (pow_mem wall m) using 1
  simp only [mul_pow, div_pow]
  field_simp

end bounded_height_framework.transcendence_height_bounds
