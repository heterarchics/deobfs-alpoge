module
public import Proofs.rational_point_specialization

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation.prime_ideal_localization
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped Nat

theorem factorial_nonzero_in_char {k : Type} [Field k] {a b : ℕ} (hab : a ≤ b) (h : (b ! : k) ≠ 0) :
    (a ! : k) ≠ 0 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hab
  intro ha
  apply h
  rw [hm, Nat.cast_mul, ha, zero_mul]

theorem nat_cast_nonzero_in_char {k : Type} [Field k] {n b : ℕ} (hn : 0 < n) (hnb : n ≤ b) (h : (b ! : k) ≠ 0) :
    (n : k) ≠ 0 := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hn hnb
  intro ha
  apply h
  rw [hm, Nat.cast_mul, ha, zero_mul]

theorem int_cast_nonzero_in_char {k : Type} [Field k] {z : ℤ} {b : ℕ} (hz : z ≠ 0) (hzb : z.natAbs ≤ b)
    (h : (b ! : k) ≠ 0) : (z : k) ≠ 0 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · have hn : 0 < n := by omega
    have := nat_cast_nonzero_in_char        hn (by simpa using hzb) h
    exact_mod_cast this
  · have hn : 0 < n := by omega
    have := nat_cast_nonzero_in_char        hn (by simpa using hzb) h
    rw [Int.cast_neg, neg_ne_zero]
    exact_mod_cast this

theorem reduce_mod_p_commutes_aeval {σ ι : Type} (k : Type) [CommRing k] (p : MvPolynomial σ ℤ) (b : σ → MvPolynomial ι ℤ) :
    int_to_ring_map k (aeval b p) = aeval (fun j => int_to_ring_map k (b j)) (int_to_ring_map k p) := by
  have h : (int_to_ring_map k).comp (aeval b).toRingHom =
      (aeval fun j => int_to_ring_map k (b j)).toRingHom.comp (int_to_ring_map k) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
  exact congrArg (fun f => f p) h

theorem reduce_mod_p_map_specialize {σ : Type} (k : Type) [CommRing k] (ω : k) (p : Polynomial (MvPolynomial σ ℤ)) :
    (p.map (rename some).toRingHom).map (spec k ω) = p.map (int_to_ring_map k) := by
  rw [Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp

section
variable {K ι : Type} [Field K]

theorem reduce_mod_p_remainder_in_ideal {d : ℕ} (w : ι → K) (u : MvPolynomial ι ℤ) (base : Fin d → MvPolynomial ι ℤ)
    (P : MvPolynomial ι ℤ) (k : Type) [Field k] (ω : k) (F : MvPolynomial ι ℤ)
    (Q : Polynomial (MvPolynomial (Option (Fin d)) ℤ))
    (affine_theta_formula : aeval w F = eval_at_derivation (aeval w u) (fun j => aeval w (base j)) (aeval w P) Q) :
    int_to_ring_map k F - (Q.map (spec k ω)).eval₂ (aeval fun j => int_to_ring_map k (base j)).toRingHom (int_to_ring_map k P) ∈
      lead_from_matrix w u ω := by
  set J := lead_from_matrix w u ω
  set F' : MvPolynomial ι ℤ := Q.eval₂ (aeval (R := ℤ) fun o : Option (Fin d) => o.elim u base).toRingHom P
  have hcomp : ((aeval w).toRingHom.comp (aeval (R := ℤ) fun o : Option (Fin d) => o.elim u base).toRingHom) =
      (aeval fun o : Option (Fin d) => o.elim (aeval w u) fun j => aeval w (base j)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun o => ?_)
    · simp
    · cases o <;> simp
  have hF' : aeval w F' = eval_at_derivation (aeval w u) (fun j => aeval w (base j)) (aeval w P) Q := by
    change (aeval w).toRingHom F' = _
    rw [Polynomial.hom_eval₂, hcomp]
    rfl
  have h1 : int_to_ring_map k F - int_to_ring_map k F' ∈ J := by
    rw [← map_sub]
    refine le_sup_left (a := (kernel_eval_hom w).map (int_to_ring_map k)) (Ideal.mem_map_of_mem _ ?_)
    rw [RingHom.mem_ker, map_sub, affine_theta_formula, hF', sub_self]
  have hu : Ideal.Quotient.mk J (int_to_ring_map k u) = Ideal.Quotient.mk J (C ω) := by
    rw [Ideal.Quotient.eq]
    exact le_sup_right (a := (kernel_eval_hom w).map (int_to_ring_map k)) (Ideal.subset_span rfl)
  have hφ : (Ideal.Quotient.mk J).comp ((int_to_ring_map k).comp (aeval (R := ℤ) fun o : Option (Fin d) => o.elim u base).toRingHom) =
      (Ideal.Quotient.mk J).comp ((aeval fun j => int_to_ring_map k (base j)).toRingHom.comp (spec k ω)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun o => ?_)
    · simp
    · cases o with
      | none => simpa using hu
      | some j => simp
  have h2 : int_to_ring_map k F' - (Q.map (spec k ω)).eval₂ (aeval fun j => int_to_ring_map k (base j)).toRingHom (int_to_ring_map k P) ∈ J := by
    rw [← Ideal.Quotient.eq]
    have e1 := Polynomial.hom_eval₂ Q (aeval (R := ℤ) fun o : Option (Fin d) => o.elim u base).toRingHom
      ((Ideal.Quotient.mk J).comp (int_to_ring_map k)) P
    have e2 := Polynomial.hom_eval₂ Q ((aeval fun j => int_to_ring_map k (base j)).toRingHom.comp (spec k ω))
      (Ideal.Quotient.mk J) (int_to_ring_map k P)
    rw [Polynomial.eval₂_map]
    simp only [RingHom.comp_apply] at e1 e2
    rw [e1, e2]
    congr 1
  simpa using J.add_mem h1 h2
end

end bounded_height_framework.bounded_integral_presentation.prime_ideal_localization
