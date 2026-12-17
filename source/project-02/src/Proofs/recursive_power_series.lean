import Proofs.seminorm_closure_implications

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.recursive_power_series_witnesses
open HahnSeries (single)

variable {R : Type} [CommRing R]

def formal_series_partial_sum (b M : ℕ) (c : ℕ → R) : R⸨X⸩ :=
  ∑ w ∈ Finset.range (M + 1), single ((w : ℤ) - b) (if w = 0 then 1 else c w)

open Classical in
def choose_b_zout_coefficient (hF : coprime_interpolation_property) (a b : ℕ) (y u : R⸨X⸩) : MvPolynomial (Fin 2) R :=
  if h : 0 < a ∧ 0 < b ∧ a.Coprime b ∧ leading_term_at_k a y ∧ leading_term_at_k b u then
    (hF R a b y u h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose else 0

open Classical in
def choose_power_series_witness (hF : coprime_interpolation_property) (hP : inverse_element_property_integral_covering_and_lifting) (a b : ℕ) (ta : R) (y u : R⸨X⸩) : R⸨X⸩ :=
  if h : 0 < a ∧ 0 < b ∧ (a : R) * ta = 1 ∧ leading_term_at_k a y ∧ support_degree_constraint_integral_covering_and_lifting a b (choose_b_zout_coefficient hF a b y u) then
    (hP R a b ta y (choose_b_zout_coefficient hF a b y u) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.exists.choose else 0

def scaled_inverse_coefficient (g : ℕ) (t : R) (a : ℕ) : R := ((small g / a : ℕ) : R) * t

section Construction
variable (hF : coprime_interpolation_property) (hP : inverse_element_property_integral_covering_and_lifting) (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R)

def chain_property : ℕ → R⸨X⸩
  | 0 => single (-(2 * g : ℕ) : ℤ) 1
  | k + 1 => choose_power_series_witness hF hP (2 * g + k) (2 * g + k + 1) (scaled_inverse_coefficient g t (2 * g + k)) (chain_property k)
      (formal_series_partial_sum (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))

def shifted_witness_power_series (h : ℕ) : R⸨X⸩ :=
  choose_power_series_witness hF hP (2 * g) (2 * g + 1) (scaled_inverse_coefficient g t (2 * g)) (chain_property hF hP g t x 0)
    (formal_series_partial_sum (2 * g + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + 1, w) + x (h, (w : ℤ) + h - (2 * g + 1)))

def lift_to_extended_index (j : ℕ) : R⸨X⸩ :=
  if j = 0 then 1 else if j ∈ S then 0 else if j < 2 * g then shifted_witness_power_series hF hP g t x j - chain_property hF hP g t x 1
    else chain_property hF hP g t x (j - 2 * g)

end Construction

def linear_recurrence_power_series (g : ℕ) (b : ℕ → R⸨X⸩) (j : ℕ) : R⸨X⸩ :=
  if g = 0 ∨ j ≤ 4 * g + 1 then b j else
    b (2 * g) * linear_recurrence_power_series g b (j - 2 * g) -
      ∑ l : Fin j, (b (2 * g) * linear_recurrence_power_series g b (j - 2 * g)).coeff (-(l : ℤ)) • linear_recurrence_power_series g b l
termination_by j
decreasing_by all_goals omega

section Basic

theorem polynomial_has_leading_order (b M : ℕ) (c : ℕ → R) : leading_term_at_k b (formal_series_partial_sum b M c) := by
  have key : ∀ n : ℤ, (formal_series_partial_sum b M c).coeff n = ∑ w ∈ Finset.range (M + 1),
      if n = (w : ℤ) - b then (if w = 0 then 1 else c w) else 0 := fun n => by
    unfold formal_series_partial_sum
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : n = (w : ℤ) - b
    · subst h
      simp
    · simp only [h, ↓reduceIte]
      exact HahnSeries.coeff_single_of_ne h
  refine ⟨?_, fun n hn => ?_⟩
  · rw [key, Finset.sum_eq_single 0]
    · simp
    · intro w _ hw
      simp only [show ¬(-(b : ℤ) = (w : ℤ) - b) by omega, ↓reduceIte]
    · simp
  · rw [key]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [show ¬(n = (w : ℤ) - b) by omega, ↓reduceIte]

theorem polynomial_coefficient_extraction (b M : ℕ) (c : ℕ → R) {w : ℕ} (hw : 1 ≤ w) (h_bound_result_3 : w ≤ M) :
    (formal_series_partial_sum b M c).coeff ((w : ℤ) - b) = c w := by
  unfold formal_series_partial_sum
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single w]
  · rw [HahnSeries.coeff_single_same]
    simp only [show w ≠ 0 by omega, ↓reduceIte]
  · intro w' _ hw'
    exact HahnSeries.coeff_single_of_ne (by omega)
  · intro hw'
    exact absurd (Finset.mem_range.2 (by omega)) hw'

theorem bezout_witness_satisfies_property (hF : coprime_interpolation_property) {a b : ℕ} {y u : R⸨X⸩} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hy : leading_term_at_k a y) (hu : leading_term_at_k b u) : polynomial_coefficient_vanishing_integral_covering_and_lifting a b y u (choose_b_zout_coefficient hF a b y u) := by
  unfold choose_b_zout_coefficient
  split
  · exact (hF R a b y u ha hb hab hy hu).1.exists.choose_spec
  · rename_i hn
    exact absurd ⟨ha, hb, hab, hy, hu⟩ hn

theorem power_series_witness_properties (hF : coprime_interpolation_property) (hP : inverse_element_property_integral_covering_and_lifting) {a b : ℕ} {ta : R} {y u : R⸨X⸩} (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) (ht : (a : R) * ta = 1) (hy : leading_term_at_k a y) (hu : leading_term_at_k b u) :
    leading_term_at_k b (choose_power_series_witness hF hP a b ta y u) ∧ bivariate_vanishing_with_weighted_degree_bound a b y (choose_power_series_witness hF hP a b ta y u) (choose_b_zout_coefficient hF a b y u) := by
  have hs := (bezout_witness_satisfies_property hF ha hb hab hy hu).1
  unfold choose_power_series_witness
  split
  · exact (hP R a b ta y (choose_b_zout_coefficient hF a b y u) ha hb ht hy hs).1.exists.choose_spec
  · rename_i hn
    exact absurd ⟨ha, hb, ht, hy, hs⟩ hn

theorem scaled_inverse_is_unit {g a : ℕ} {t : R} (ht : small g * t = 1) (ha : 0 < a) (ha' : a ≤ 4 * g + 2) :
    (a : R) * scaled_inverse_coefficient g t a = 1 := by
  have hdvd : a ∣ small g := Nat.dvd_factorial ha
    (ha'.trans (Nat.le_self_pow (by norm_num) _))
  unfold scaled_inverse_coefficient
  rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  exact ht

theorem recursive_sequence_has_leading_order (hF : coprime_interpolation_property) (hP : inverse_element_property_integral_covering_and_lifting) {g : ℕ} {t : R} (x : ℕ × ℤ → R) (hg : 0 < g)
    (ht : small g * t = 1) {k : ℕ} (hk : k ≤ 2 * g + 1) : leading_term_at_k (2 * g + k) (chain_property hF hP g t x k) := by
  induction k with
  | zero =>
    refine ⟨?_, fun n hn => ?_⟩
    · simp [chain_property, HahnSeries.coeff_single_same]
    · exact HahnSeries.coeff_single_of_ne (by push_cast at hn ⊢; omega)
  | succ k ih =>
    exact (power_series_witness_properties hF hP (by omega) (by omega) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
      (scaled_inverse_is_unit ht (by omega) (by omega)) (ih (by omega)) (polynomial_has_leading_order _ _ _)).1

theorem consecutive_terms_satisfy_relation (hF : coprime_interpolation_property) (hP : inverse_element_property_integral_covering_and_lifting) {g : ℕ} {t : R} (x : ℕ × ℤ → R) (hg : 0 < g)
    (ht : small g * t = 1) {k : ℕ} (hk : k ≤ 2 * g) :
    bivariate_vanishing_with_weighted_degree_bound (2 * g + k) (2 * g + k + 1) (chain_property hF hP g t x k) (chain_property hF hP g t x (k + 1))
      (choose_b_zout_coefficient hF (2 * g + k) (2 * g + k + 1) (chain_property hF hP g t x k)
        (formal_series_partial_sum (2 * g + k + 1) ((4 * g + 2) ^ 2) fun w => x (2 * g + k + 1, w))) := by
  exact (power_series_witness_properties hF hP (by omega) (by omega) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
    (scaled_inverse_is_unit ht (by omega) (by omega)) (recursive_sequence_has_leading_order hF hP x hg ht (by omega))
    (polynomial_has_leading_order _ _ _)).2

theorem recurrence_base_case_recursive_power_series_witnesses {g j : ℕ} (b : ℕ → R⸨X⸩) (hj : j ≤ 4 * g + 1) : linear_recurrence_power_series g b j = b j := by
  rw [linear_recurrence_power_series]
  simp only [show g = 0 ∨ j ≤ 4 * g + 1 from Or.inr hj, ↓reduceIte]

theorem recurrence_step_expansion {g j : ℕ} (b : ℕ → R⸨X⸩) (hg : 0 < g) (hj : 4 * g + 1 < j) :
    linear_recurrence_power_series g b j = b (2 * g) * linear_recurrence_power_series g b (j - 2 * g) - ∑ l ∈ Finset.range j,
      (b (2 * g) * linear_recurrence_power_series g b (j - 2 * g)).coeff (-(l : ℤ)) • linear_recurrence_power_series g b l := by
  rw [linear_recurrence_power_series]
  simp only [show ¬(g = 0 ∨ j ≤ 4 * g + 1) by omega, ↓reduceIte]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun l => (b (2 * g) * linear_recurrence_power_series g b (j - 2 * g)).coeff (-(l : ℤ)) •
    linear_recurrence_power_series g b l) j

end Basic

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.recursive_power_series_witnesses
