import Proofs.taylor_bound_condition
import Auxiliary.witt_teichmuller_twist

noncomputable section

namespace multivariate_polynomial_homogeneous

open MvPolynomial valuation_weight_filtration WittVector

section vanishing

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem ker_truncate_monotone {m n : ℕ} (hmn : m ≤ n) {x : WittVector p S}
    (hx : x ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    x ∈ RingHom.ker (truncate (p := p) (R := S) m) := by
  rw [mem_ker_truncate] at hx ⊢
  exact fun i hi => hx i (hi.trans_le hmn)

private theorem coeff_add_mod_ker_truncate {n : ℕ} (x : WittVector p S) {y : WittVector p S}
    (hy : y ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  classical
  rw [mem_ker_truncate] at hy
  have coeff_select (P : ℕ → Prop) [DecidablePred P] (v : WittVector p S) (l : ℕ) :
      (select P v).coeff l = if P l then v.coeff l else 0 := by
    simp [select]
  have ideal_restriction_norm_bound : ∀ l < n, (select (fun l => ¬l < n) x).coeff l = 0 := fun l hl => by
    simp [coeff_select, hl]
  have h_pow_bound_6 := matroid_isomorphism.witt_vector_add_coeff_below ideal_restriction_norm_bound hy
  have hdisj (l : ℕ) : (select (· < n) x).coeff l = 0 ∨
      (select (fun l => ¬l < n) x + y).coeff l = 0 := by
    by_cases hl : l < n
    · exact Or.inr (h_pow_bound_6.1 l hl)
    · exact Or.inl (by simp [coeff_select, hl])
  have hsplit : x + y = select (· < n) x + (select (fun l => ¬l < n) x + y) := by
    rw [← add_assoc, select_add_select_not]
  rw [hsplit, coeff_add_of_disjoint n _ _ hdisj, h_pow_bound_6.2]
  simp [coeff_select]

private theorem coeff_sum_mod_ker_truncate {ι : Type} (s : Finset ι) {n : ℕ}
    (f : ι → WittVector p S) (hf : ∀ i ∈ s, f i ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      coeff_add_mod_ker_truncate _ (Ideal.sum_mem _ fun k hk => hf k (by simp [hk])),
      ih fun k hk => hf k (by simp [hk])]

variable [CharP S p]

private theorem coeff_mul_mod_ker_truncate {n : ℕ} (z : WittVector p S) {w : WittVector p S}
    (hw : w ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  rw [mem_ker_truncate] at hw
  have hmul := iterate_verschiebung_mul_coeff z (w.shift n) 0 n
  rw [Function.iterate_zero, id, pow_zero, pow_one, zero_add, ← eq_iterate_verschiebung hw,
    shift_coeff, add_zero] at hmul
  exact hmul

private theorem mul_mem_ker_truncate_add {m n : ℕ} {x y : WittVector p S}
    (hx : x ∈ RingHom.ker (truncate (p := p) (R := S) m))
    (hy : y ∈ RingHom.ker (truncate (p := p) (R := S) n)) :
    x * y ∈ RingHom.ker (truncate (p := p) (R := S) (m + n)) := by
  rw [mem_ker_truncate] at hx hy ⊢
  rw [eq_iterate_verschiebung hx, eq_iterate_verschiebung hy, iterate_verschiebung_mul]
  exact fun i hi => iterate_verschiebung_coeff_eq_zero _ hi

variable (p S) in
private def witt_vector_truncation_filter : step_function_structure_entropy_decomposition_determinant (WittVector p S) where
  F x := (RingHom.ker (truncate (p := p) (R := S) (-x).toNat)).toAddSubgroup
  one := (mem_ker_truncate _ _).2 fun _ hi => by simp at hi
  mul {x y _ _} ha hb := ker_truncate_monotone (by omega) (mul_mem_ker_truncate_add ha hb)

private theorem zero_mem_truncation_filter (x : WittVector p S) :
    x ∈ (witt_vector_truncation_filter p S).F 0 :=
  (mem_ker_truncate _ _).2 fun _ hi => by simp at hi

private theorem truncation_filter_monotone : Monotone (witt_vector_truncation_filter p S).F :=
  fun _ _ hxy _ hw => ker_truncate_monotone (p := p) (by omega) hw

end vanishing

theorem eval2_coeff_decomposition_witt (p : ℕ) [Fact p.Prime] {Λ S σ : Type} [CommRing Λ] [CommRing S]
    [CharP S p] [Fintype σ] (c : Λ →+* WittVector p S) (a : σ → WittVector p S)
    (P : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c a P).coeff (j + 1) =
      ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff (j + 1) +
        (eval₂ c (fun i => matroid_isomorphism.alg_ev_map j (a i)) P).coeff (j + 1) := by
  set I := fun n => RingHom.ker (truncate (p := p) (R := S) n)
  set t : σ → WittVector p S := fun i => matroid_isomorphism.alg_ev_map j (a i)
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have pred_trace (i : σ) : a i = t i + h i := (add_sub_cancel _ _).symm
  have hI (i : σ) : h i ∈ I (j + 1) := by
    simp only [I, hh, t, mem_ker_truncate, ← le_coeff_eq_iff_le_sub_coeff_eq_zero]
    intro l hl
    simp [matroid_isomorphism.alg_ev_map, Nat.lt_succ_iff.1 hl]
  have hcoeff (i : σ) : (h i).coeff (j + 1) = (a i).coeff (j + 1) := by
    conv_rhs => rw [pred_trace i, coeff_add_mod_ker_truncate _ (hI i)]
    simp [t, matroid_isomorphism.alg_ev_map]
  have house_zero_eq_zero_house_function_and_theta_polynomials (Q : MvPolynomial σ Λ) : (eval₂ c t Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
    refine witt_truncate_eq_iff.1 ?_ 0 j.zero_le
    rw [hom_eval₂, hom_eval₂]
    congr 1
    funext i
    exact matroid_isomorphism.truncate_above_truncate_id j (a i)
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have hRI : R ∈ I (j + 2) := by
    have hT := (taylor_remainder_filtration_bound c (witt_vector_truncation_filter p S) 0 (j + 1)
      P.totalDegree t h P truncation_filter_monotone (fun _ => zero_mem_truncation_filter _)
      (fun i => ⟨zero_mem_truncation_filter _, hI i⟩) le_rfl).2
    rw [show t + h = a from funext fun i => (pred_trace i).symm] at hT
    exact ker_truncate_monotone (by omega) hT
  have hsum : ∀ i ∈ Finset.univ, eval₂ c t (pderiv i P) * h i ∈ I (j + 1) :=
    fun i _ => Ideal.mul_mem_left _ _ (hI i)
  rw [show eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) by rw [hR]; ring,
    coeff_add_mod_ker_truncate _ (Ideal.add_mem _ (Ideal.sum_mem _ hsum)
      (ker_truncate_monotone (by omega) hRI)),
    coeff_add_mod_ker_truncate _ (ker_truncate_monotone (by omega) hRI),
    (mem_ker_truncate _ _).1 hRI (j + 1) (by omega), add_zero, add_comm,
    coeff_sum_mod_ker_truncate _ _ hsum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul_mod_ker_truncate _ (hI i), house_zero_eq_zero_house_function_and_theta_polynomials, hcoeff]

end multivariate_polynomial_homogeneous
