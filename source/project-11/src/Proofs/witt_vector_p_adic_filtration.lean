import Proofs.witt_vector_factorization_2

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
namespace witt_vector_p_adic
open Polynomial

variable (p : ℕ) [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]

theorem witt_vector_p_power_coeff (y : WittVector p k) : ∀ n : ℕ,
    (∀ i < n, (y * (p : WittVector p k) ^ n).coeff i = 0) ∧
      ∀ i, (y * (p : WittVector p k) ^ n).coeff (i + n) = y.coeff i ^ p ^ n := by
  intro n
  induction n with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i => by simp⟩
  | succ n ih =>
    have e : y * (p : WittVector p k) ^ (n + 1) =
        WittVector.verschiebung (WittVector.frobenius (y * (p : WittVector p k) ^ n)) := by
      rw [WittVector.verschiebung_frobenius, pow_succ, mul_assoc]
    rw [e]
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · cases i with
      | zero => exact WittVector.verschiebung_coeff_zero _
      | succ j =>
        rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP, ih.1 j (by omega),
          zero_pow hp.out.ne_zero]
    · rw [show i + (n + 1) = (i + n) + 1 by omega, WittVector.verschiebung_coeff_succ,
        WittVector.coeff_frobenius_charP, ih.2 i, ← pow_mul, ← pow_succ]

variable [PerfectRing k p]

theorem witt_vector_p_power_divisibility (n : ℕ) (x : WittVector p k) :
    (p : WittVector p k) ^ n ∣ x ↔ ∀ i < n, x.coeff i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [mul_comm]
    exact (witt_vector_p_power_coeff p y n).1 i hi
  · intro h
    by_cases hx : x = 0
    · rw [hx]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
    by_cases hmn : n ≤ m
    · exact (pow_dvd_pow _ hmn).mul_right _
    · exfalso
      have h1 := h m (by omega)
      have h2 := (witt_vector_p_power_coeff p b m).2 0
      rw [zero_add, mul_comm] at h2
      rw [h2] at h1
      exact hb (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp h1)

theorem witt_vector_power_membership_char (n : ℕ) (x : WittVector p k) :
    x ∈ ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k)
        (WittVector p k)) ↔
      ∀ i < n, x.coeff i = 0 := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact witt_vector_p_power_divisibility p n x

omit [CharP k p] [PerfectRing k p] in
theorem witt_truncate_eq_iff (n : ℕ) (x y : WittVector p k) :
    WittVector.truncate n x = WittVector.truncate n y ↔ ∀ i < n, x.coeff i = y.coeff i := by
  constructor
  · intro h i hi
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨i, hi⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]

omit [CharP k p] [PerfectRing k p] in
theorem witt_vector_diff_coeff_zero_iff_coeff_eq (n : ℕ) (x y : WittVector p k) :
    (∀ i < n, (x - y).coeff i = 0) ↔ ∀ i < n, x.coeff i = y.coeff i := by
  rw [← witt_truncate_eq_iff p n x y, ← sub_eq_zero, ← map_sub, ← (WittVector.truncate n).map_zero,
    witt_truncate_eq_iff p n (x - y) 0]
  simp

theorem witt_vector_congruence_mod_p_power_witt_vector_p_adic (n : ℕ) (x y : WittVector p k) :
    x ≡ y [SMOD
        ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k)
        (WittVector p k))] ↔
      ∀ i < n, x.coeff i = y.coeff i := by
  rw [SModEq.sub_mem, witt_vector_power_membership_char, witt_vector_diff_coeff_zero_iff_coeff_eq]

theorem witt_vector_is_adic_complete_witt_vector_p_adic : IsAdicComplete (Ideal.span {(p : WittVector p k)}) (WittVector p k) where
  haus' x hx := by
    ext i
    have := (witt_vector_congruence_mod_p_power_witt_vector_p_adic p (i + 1) x 0).1 (hx (i + 1)) i (Nat.lt_succ_self i)
    simpa using this
  prec' f hf := by
    refine ⟨WittVector.mk p (fun i => (f (i + 1)).coeff i), fun n => ?_⟩
    rw [witt_vector_congruence_mod_p_power_witt_vector_p_adic]
    intro i hi
    exact ((witt_vector_congruence_mod_p_power_witt_vector_p_adic p (i + 1) _ _).1 (hf (Nat.succ_le_of_lt hi)) i
        (Nat.lt_succ_self i)).symm

theorem hensel_lift_root_witt_vector (f : Polynomial (WittVector p k))
    (hf : IsUnit f.leadingCoeff)
    (a : k) (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := witt_vector_is_adic_complete_witt_vector_p_adic p (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : Polynomial (WittVector p k)) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, Polynomial.eval_map, Polynomial.eval₂_hom]
  have h1 : ∀ z : WittVector p k, z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p k), witt_vector_p_power_divisibility]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨u, hu⟩ := hf
  have h_nat_degree_bound : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k))
          * f.map WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, h_tsupport_subset⟩ := HenselianRing.is_henselian _ h_nat_degree_bound (WittVector.teichmuller p a) (by
      rw [h1, c0, WittVector.teichmuller_coeff_zero, hgm, Polynomial.eval_mul,
          Polynomial.eval_C, ha,
        mul_zero]) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map, hgm,
        Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [Polynomial.eval_mul, Polynomial.eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (h1 _).1 h_tsupport_subset
    rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero, sub_eq_zero] at e
    exact e

end witt_vector_p_adic
end multivariate_polynomial_homogeneous.liouville_witt_cardinality
