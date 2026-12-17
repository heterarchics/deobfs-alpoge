module
public import Proofs.bounded_kernel_lift_degree

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation
open MvPolynomial

variable {k : Type} [Field k] {n : ℕ}

theorem support_degree_le_total_degree_bounded_integral_presentation {p : MvPolynomial (Fin (n + 1)) k} {s : Fin (n + 1) →₀ ℕ} (h : s ∈ p.support) :
    s.degree ≤ p.totalDegree :=
  le_totalDegree h

theorem monomial_total_degree_le_degree (s : Fin (n + 1) →₀ ℕ) (a : k) :
    (monomial s a).totalDegree ≤ s.degree :=
  totalDegree_monomial_le s a

theorem degree_bound_forces_single_support {e : Fin (n + 1) →₀ ℕ} {d : ℕ} (h₁ : e.degree ≤ d) (h₂ : d ≤ e 0) :
    e = Finsupp.single 0 d := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ] at h₁
  have hs : ∑ i : Fin n, e i.succ = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at hs
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Finsupp.single_eq_same]
    omega
  · rw [hs j (Finset.mem_univ _), Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)]

def pseudo_division_remainder (P : MvPolynomial (Fin (n + 1)) k) (D : ℕ) (Q : MvPolynomial (Fin (n + 1)) k) : Prop :=
  ∃ q r, Q = P * q + r ∧ q.totalDegree ≤ D ∧ r.totalDegree ≤ D ∧ ∀ m ∈ r.support, m 0 < P.totalDegree

namespace pseudo_division_remainder

variable {P : MvPolynomial (Fin (n + 1)) k} {D : ℕ}

theorem zero_2 : pseudo_division_remainder P D 0 :=
  ⟨0, 0, by simp, by simp, by simp, by simp⟩

theorem add {Q₁ Q₂ : MvPolynomial (Fin (n + 1)) k} (h₁ : pseudo_division_remainder P D Q₁)
    (h₂ : pseudo_division_remainder P D Q₂) : pseudo_division_remainder P D (Q₁ + Q₂) := by
  classical
  obtain ⟨q₁, r₁, e₁, hq₁, hr₁, hs₁⟩ := h₁
  obtain ⟨q₂, r₂, e₂, hq₂, hr₂, hs₂⟩ := h₂
  refine ⟨q₁ + q₂, r₁ + r₂, by rw [e₁, e₂]; ring, (totalDegree_add _ _).trans (max_le hq₁ hq₂),
    (totalDegree_add _ _).trans (max_le hr₁ hr₂), fun m hm => ?_⟩
  rcases Finset.mem_union.1 (support_add hm) with hm | hm
  exacts [hs₁ m hm, hs₂ m hm]

theorem pseudo_division_monomial_sum {Q : MvPolynomial (Fin (n + 1)) k}
    (h : ∀ m ∈ Q.support, pseudo_division_remainder P D (monomial m (Q.coeff m))) : pseudo_division_remainder P D Q := by
  rw [as_sum Q]
  exact Finset.sum_induction _ (pseudo_division_remainder P D) (fun _ _ => add) zero_2 h

end pseudo_division_remainder

variable {P : MvPolynomial (Fin (n + 1)) k}

theorem remainder_monomial_index_zero_bound {e : Fin (n + 1) →₀ ℕ}
    (he : e ∈ (P - monomial (Finsupp.single 0 P.totalDegree) (P.coeff (Finsupp.single 0 P.totalDegree))).support) :
    e 0 < P.totalDegree := by
  classical
  rw [mem_support_iff, coeff_sub, coeff_monomial] at he
  by_cases h : Finsupp.single 0 P.totalDegree = e
  · subst h
    simp at he
  simp only [h, ↓reduceIte, sub_zero] at he
  by_contra hlt
  exact h (degree_bound_forces_single_support (support_degree_le_total_degree_bounded_integral_presentation (mem_support_iff.2 he)) (not_lt.1 hlt)).symm

theorem low_index_monomial_satisfies_pseudo_division (hP : P.coeff (Finsupp.single 0 P.totalDegree) ≠ 0) (D : ℕ) :
    ∀ j (m : Fin (n + 1) →₀ ℕ) (a : k), m 0 < j → m.degree ≤ D → pseudo_division_remainder P D (monomial m a) := by
  classical
  intro j
  induction j with
  | zero => intro m a h; exact absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro m a hm hD
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | hm
    · exact ih m a hm hD
    by_cases h_j_def : j < P.totalDegree
    · refine ⟨0, monomial m a, by simp, by simp, (monomial_total_degree_le_degree m a).trans hD, fun e he => ?_⟩
      rw [Finset.mem_singleton.1 (support_monomial_subset he), hm]
      exact h_j_def
    rw [not_lt] at h_j_def
    set d := P.totalDegree with hd
    set c := P.coeff (Finsupp.single 0 d) with hc
    set m' := m - Finsupp.single 0 d with hm'
    have hle : Finsupp.single 0 d ≤ m := by
      rw [Finsupp.single_le_iff]
      omega
    have hmm : m' + Finsupp.single 0 d = m := tsub_add_cancel_of_le hle
    have total_coeff_degree : m'.degree + d = m.degree := by rw [← hmm, map_add, Finsupp.degree_single]
    have h_m_ne_zero : m' 0 = m 0 - d := by simp [hm']
    set P' := P - monomial (Finsupp.single 0 d) c with hP'
    have h_n_exists : P'.totalDegree ≤ d :=
      (totalDegree_sub _ _).trans (max_le le_rfl ((monomial_total_degree_le_degree _ _).trans (by simp)))
    have hT : monomial m a - P * monomial m' (c⁻¹ * a) = -(P' * monomial m' (c⁻¹ * a)) := by
      have hsplit : P = P' + monomial (Finsupp.single 0 d) c := by rw [hP']; ring
      conv_lhs => rw [hsplit]
      rw [add_mul, monomial_mul_monomial, add_comm (Finsupp.single 0 d) m', hmm, mul_inv_cancel_left₀ hP]
      ring
    have h_pseudo_div : pseudo_division_remainder P D (monomial m a - P * monomial m' (c⁻¹ * a)) := by
      rw [hT]
      refine pseudo_division_remainder.pseudo_division_monomial_sum fun e he => ?_
      have coroot_commutes_with_other_e : e ∈ (P' * monomial m' (c⁻¹ * a)).support := by simpa using he
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul _ _ coroot_commutes_with_other_e)
      rw [Finset.mem_singleton.1 (support_monomial_subset hy)]
      have hx0 : x 0 < d := remainder_monomial_index_zero_bound hx
      have hxd : x.degree ≤ d := (support_degree_le_total_degree_bounded_integral_presentation hx).trans h_n_exists
      refine ih _ _ ?_ ?_
      · rw [Finsupp.add_apply, h_m_ne_zero]
        omega
      · rw [map_add]
        omega
    obtain ⟨q, r, hQ, hq, hr, hs⟩ := h_pseudo_div
    refine ⟨monomial m' (c⁻¹ * a) + q, r, by linear_combination hQ, ?_, hr, hs⟩
    exact (totalDegree_add _ _).trans (max_le ((monomial_total_degree_le_degree _ _).trans (by omega)) hq)

theorem polynomial_division_by_leading_coefficient : mv_poly_division_remainder := by
  intro k _ n P Q hP
  classical
  obtain ⟨q, r, hQ, hq, hr, hs⟩ : pseudo_division_remainder P Q.totalDegree Q :=
    pseudo_division_remainder.pseudo_division_monomial_sum fun m hm =>
      low_index_monomial_satisfies_pseudo_division hP _ (m 0 + 1) m _ (Nat.lt_succ_self _) (support_degree_le_total_degree_bounded_integral_presentation hm)
  refine ⟨q, r, hQ, hq, hr, ?_⟩
  by_cases hr0 : r = 0
  · exact Or.inl hr0
  right
  obtain ⟨m, hm⟩ : r.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, support_eq_empty]
  exact (degreeOf_lt_iff (Nat.zero_lt_of_lt (hs m hm))).2 hs

end bounded_height_framework_2.bounded_integral_presentation
