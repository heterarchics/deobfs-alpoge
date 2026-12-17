module
public import Proofs.idempotent_projective_module

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open NumberField

theorem different_ideal_nondivisibility {F : Type*} [Field F] [NumberField F] {l : ℕ}
    (hl : l.Prime) {P Q : Ideal (𝓞 F)} [P.IsPrime] {e f n : ℕ}
    (hPQ : P ^ e * Q = Ideal.span {(l : 𝓞 F)}) (hQ : ¬ Q ≤ P) (hf : Ideal.absNorm P = l ^ f)
    (hn : ¬ l ^ n ∣ e * f) : ¬ P ^ (e * n) ∣ differentIdeal ℤ (𝓞 F) := by
  classical
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at hf
    exact pow_ne_zero f hl.ne_zero hf.symm
  have p_eq_maximal_ideal : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP0
  have hsup : P ⊔ Q = ⊤ := by
    by_contra h
    exact hQ ((p_eq_maximal_ideal.eq_of_le h le_sup_left).symm ▸ le_sup_right)
  have hcop : IsCoprime (P ^ (e * n)) (Q ^ n) :=
    (Ideal.isCoprime_iff_sup_eq.mpr hsup).pow
  obtain ⟨a, ha, x, hx, hax⟩ :=
    Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp (Ideal.isCoprime_iff_sup_eq.mp hcop))
  have hx1 : x - 1 ∈ P ^ (e * n) := by
    have : x - 1 = -a := by rw [← hax]; ring
    rw [this]
    exact neg_mem ha
  have hIJ : P ^ (e * n) * Q ^ n = Ideal.span {((l ^ n : ℕ) : 𝓞 F)} := by
    rw [pow_mul, ← mul_pow, hPQ, Ideal.span_singleton_pow, Nat.cast_pow]
  have hnorm : Ideal.absNorm (P ^ (e * n)) = (l ^ n) ^ (e * f) := by
    rw [map_pow, hf, ← pow_mul, ← pow_mul]
    ring_nf
  have pred_trace := trace_congruence_mod_prime_power_j_invariant_torsion hl hIJ hx hx1 hnorm
  have height_invariance_under_field_embedding : P ^ (e * n) * Q ^ n =
      Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {((l ^ n : ℕ) : ℤ)}) := by
    rw [hIJ, Ideal.map_span, Set.image_singleton, map_natCast]
  refine not_dvd_differentIdeal_of_intTrace_not_mem (A := ℤ) (B := 𝓞 F) (P ^ (e * n)) (Q ^ n) height_invariance_under_field_embedding x hx ?_
  rw [Algebra.intTrace_eq_trace, Ideal.mem_span_singleton]
  intro hdvd
  apply hn
  have h2 : ((l ^ n : ℕ) : ℤ) ∣ ((e * f : ℕ) : ℤ) := by
    have := (Int.ModEq.dvd pred_trace.symm)
    have h3 := dvd_sub hdvd this
    simpa using h3
  exact Int.natCast_dvd_natCast.mp h2

end valuation_height_bounds_4.entropy_structure
