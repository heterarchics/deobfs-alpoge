import Proofs.hermite_normal_form_bounds
import Proofs.skew_hermitian_diophantine

namespace bounded_star_subalgebra

open Matrix Module

variable {R : Type} [Ring R] [StarRing R] {τ : R →+ ℤ} {N : ℕ}

def bounded_star_submodule (τ : R →+ ℤ) (s : ℕ) : Submodule ℤ R := Submodule.span ℤ {y | τ (star y * y) ≤ s}

theorem bounded_star_submodule_monotone : Monotone (bounded_star_submodule τ) :=
  fun _ _ h => Submodule.span_mono fun _ hy => le_trans (α := ℤ) hy (Nat.cast_le.2 h)

theorem trace_positive_definite_bounded_star_subalgebra.mul_mem_weierstrass_pow (hτ : trace_positive_definite_bounded_star_subalgebra τ) {s : ℕ} {x y : R} (hx : x ∈ bounded_star_submodule τ s) (hy : y ∈ bounded_star_submodule τ s) :
    x * y ∈ bounded_star_submodule τ (s ^ 2) := by
  have := Submodule.mul_mem_mul hx hy
  rw [bounded_star_submodule, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have h0 : 0 ≤ τ (star b * b) := by
    rcases eq_or_ne b 0 with rfl | h0
    · simp
    · exact (hτ.pos b h0).le
  exact (hτ.mul_le a b).trans ((mul_le_mul ha hb h0 (Nat.cast_nonneg s)).trans_eq (by push_cast; ring))

theorem trace_positive_definite_bounded_star_subalgebra.bounded_star_submodule_star_closed (hτ : trace_positive_definite_bounded_star_subalgebra τ) {s : ℕ} {x : R} (hx : x ∈ bounded_star_submodule τ s) :
    star x ∈ bounded_star_submodule τ s := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (by rwa [Set.mem_ofPred_eq, star_star, hτ.comm])
  | zero => simp
  | add y z _ _ hy hz => simpa using add_mem hy hz
  | smul a y _ hy => simpa only [star_zsmul] using Submodule.smul_mem _ a hy

def trace_positive_definite_bounded_star_subalgebra.difference_ideal_sheaf (hτ : trace_positive_definite_bounded_star_subalgebra τ) {s n : ℕ} (h1 : τ 1 ≤ s) (hn : n ≠ 0)
    (h : ∀ x ∈ bounded_star_submodule τ (s ^ 2), n • x ∈ bounded_star_submodule τ s) : StarSubalgebra ℤ R where
  carrier := {x | ∃ m : ℕ, m ≠ 0 ∧ m • x ∈ bounded_star_submodule τ s}
  mul_mem' := fun ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ => ⟨n * (a * b), by positivity, by
    simpa only [smul_mul_smul_comm, smul_smul] using h _ (hτ.mul_mem_weierstrass_pow hx hy)⟩
  add_mem' := fun ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ => ⟨a * b, by positivity, by
    simpa only [smul_add, smul_smul, mul_comm b] using add_mem (nsmul_mem hx b) (nsmul_mem hy a)⟩
  algebraMap_mem' r := ⟨1, one_ne_zero, by
    rw [one_smul, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span (by simpa using h1))⟩
  star_mem' := fun ⟨a, ha, hx⟩ => ⟨a, ha, by simpa only [star_nsmul] using hτ.bounded_star_submodule_star_closed hx⟩

section
variable {M : Type} [AddCommGroup M] [Module.Finite ℤ M]

theorem monotone_submodule_stabilization [Module.Free ℤ M] {A : ℕ → Submodule ℤ M} (hA : Monotone A) :
    ∃ k ≤ finrank ℤ M, ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ A (k + 1), n • x ∈ A k := by
  obtain ⟨k, hk, hr⟩ : ∃ k ≤ finrank ℤ M, finrank ℤ (A k) = finrank ℤ (A (k + 1)) := by
    by_contra! hc
    have : ∀ k ≤ finrank ℤ M + 1, k ≤ finrank ℤ (A k) := fun k hk => by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        exact (ih (by omega)).trans_lt ((Submodule.finrank_mono (hA k.le_succ)).lt_of_ne (hc k (by omega)))
    exact absurd ((this _ le_rfl).trans (Submodule.finrank_le _)) (Nat.not_succ_le_self _)
  have : Finite (A (k + 1) ⧸ (A k).comap (A (k + 1)).subtype) := Submodule.finiteQuotientOfFreeOfRankEq _
    ((Submodule.comapSubtypeEquivOfLe (hA k.le_succ)).finrank_eq.trans hr)
  exact ⟨k, hk, Nat.card (A (k + 1) ⧸ (A k).comap (A (k + 1)).subtype), Nat.card_pos.ne', fun x hx =>
    AddSubgroup.nsmul_index_mem ((A k).comap (A (k + 1)).subtype).toAddSubgroup ⟨x, hx⟩⟩

theorem divisibility_implies_membership_bounded_star_subalgebra {S : Submodule ℤ M} (hS : ∀ n : ℕ, n ≠ 0 → ∀ x, n • x ∈ S → x ∈ S)
    (h : ∀ x, ∃ d : ℕ, 1 < d ∧ ∃ y, x - d • y ∈ S) (x : M) : x ∈ S := by
  by_contra hx
  obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian ℤ M)
    ((fun a => S ⊔ ℤ ∙ a) '' {a | a ∉ S}) ⟨_, x, hx, rfl⟩
  obtain ⟨d, hd, y, hy⟩ := h a
  have h1 : S ⊔ ℤ ∙ a ≤ S ⊔ ℤ ∙ y := sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 (by
    rw [← sub_add_cancel a (d • y)]
    exact Submodule.add_mem_sup hy (nsmul_mem (Submodule.mem_span_singleton_self y) d)))
  have h2 : y ∈ S ⊔ ℤ ∙ a := by
    rw [h1.eq_of_not_lt (hm _ ⟨y, fun h0 => ha (by simpa using add_mem hy (nsmul_mem h0 d)), rfl⟩)]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  obtain ⟨z, hz, _, ⟨k, rfl⟩, rfl⟩ : ∃ z ∈ S, ∃ w, (∃ k : ℤ, k • a = w) ∧ z + w = y := by
    simpa only [Submodule.mem_span_singleton] using Submodule.mem_sup.1 h2
  have h3 : (1 - d * k) • a ∈ S := by
    convert add_mem hy (nsmul_mem hz d) using 1
    module
  refine ha (hS (1 - d * k).natAbs (fun h0 => ?_) a ?_)
  · have := Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg d) (sub_eq_zero.1 (Int.natAbs_eq_zero.1 h0)).symm
    omega
  · rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul]
    exact Submodule.smul_mem _ _ h3

end

theorem exists_conjugate_pair.bounded_element_in_closure [Module.Free ℤ R] [Module.Finite ℤ R] (hτ : trace_positive_definite_bounded_star_subalgebra τ) (h1 : τ 1 ≤ N)
    (hr : finrank ℤ R ≤ N ^ 2) (h : exists_conjugate_pair R (Fin 4) N) (x : R) :
    ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ AddSubgroup.closure {y | τ (star y * y) ≤ dimension_bound_formula_bounded_star_subalgebra N} := by
  have : IsAddTorsionFree R := .of_isTorsionFree ℤ R
  set t := Nat.fermatNumber (N + 1) ^ 2 * (N + 1) with ht
  have hF : ∀ k, 1 < Nat.fermatNumber k := fun k => one_lt_two.trans (Nat.two_lt_fermatNumber k)
  have h0 : N + 1 ≤ t := Nat.le_mul_of_pos_left _ (pow_pos (zero_lt_one.trans (hF _)) 2)
  have mono : Monotone fun k => t ^ 2 ^ k := fun _ _ hk =>
    Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right two_pos hk)
  obtain ⟨k, hk, n, hn, hs⟩ := monotone_submodule_stabilization ((bounded_star_submodule_monotone (τ := τ)).comp mono)
  have main_approximation_existence_e7_padic_matrix_and_dense_action : t ≤ t ^ 2 ^ k := Nat.le_self_pow (by positivity) t
  let S := hτ.difference_ideal_sheaf (s := t ^ 2 ^ k) (h1.trans (Nat.cast_le.2 (by omega))) hn (by
    rw [← pow_mul, ← pow_succ]
    exact hs)
  have sat : ∀ d : ℕ, d ≠ 0 → ∀ x, d • x ∈ S → x ∈ S := fun d hd x ⟨m, hm, hx⟩ =>
    ⟨m * d, mul_ne_zero hm hd, by rwa [mul_smul]⟩
  obtain ⟨m, hm, hx⟩ : x ∈ S := divisibility_implies_membership_bounded_star_subalgebra (S := Subalgebra.toSubmodule S.toSubalgebra) sat
    (fun α => by
      obtain ⟨a, a', ha, u, hu⟩ := (h.lift_equiv_unique (finSumFinEquiv (m := 2) (n := 2))).exists_diophantine_pair_from_skew_hermitian
        (d := fun k => Nat.fermatNumber (k + 1)) (b := fun k => 2 ^ (2 ^ (k : ℕ) - 1)) (fun k => by
          have := Nat.two_pow_pos k
          rw [Nat.fermatNumber, ← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_add]
          congr 2
          omega) (σ := !![0, α; -star α, 0]) (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      refine ⟨_, hF (a + 1), hu.ideal_proportionality_lift hτ S (sat _ (ne_zero_of_lt (hF _))) (ne_zero_of_lt (hF _))
        (ne_zero_of_lt (hF _)) (Nat.coprime_fermatNumber_fermatNumber fun h => ha (Fin.ext (by omega)))
        (fun i k => ⟨1, one_ne_zero, ?_⟩) 0 1⟩
      rw [one_smul]
      refine Submodule.subset_span ((hu.trace_bound_matrix_entries hτ i k).trans
        ((mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans ?_))
      rw [← Nat.cast_mul, Nat.cast_le]
      refine le_trans ?_ main_approximation_existence_e7_padic_matrix_and_dense_action
      rw [ht, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.fermatNumber_mono a.2) (Nat.fermatNumber_mono a'.2)) N.le_succ) x
  refine ⟨m, hm, ?_⟩
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact bounded_star_submodule_monotone (mono (hk.trans hr)) hx

end bounded_star_subalgebra
