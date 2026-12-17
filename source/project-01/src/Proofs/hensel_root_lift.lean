import Proofs.scalar_extension_lattices

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

theorem hensel_lift_simple_root (P : Nat.Primes) (f : ℤ[X]) (hf : f.Monic) (y : algebraic_closure_zmod P)
    (hy : (f.map (Int.castRingHom (algebraic_closure_zmod P))).IsRoot y)
    (hy' : (f.map (Int.castRingHom (algebraic_closure_zmod P))).derivative.eval y ≠ 0) :
    ∃ b : witt_vector_over_Zp P, aeval b f = 0 ∧ b.coeff 0 = y := by
  have hcc : ∀ (h : ℤ[X]) (b : witt_vector_over_Zp P), ((h.map (Int.castRingHom (witt_vector_over_Zp P))).eval b).coeff 0 =
      (h.map (Int.castRingHom (algebraic_closure_zmod P))).eval (b.coeff 0) := by
    intro h b
    have key := Polynomial.hom_eval₂ h (Int.castRingHom (witt_vector_over_Zp P)) (WittVector.constantCoeff) b
    rw [RingHom.ext_int (WittVector.constantCoeff.comp (Int.castRingHom (witt_vector_over_Zp P)))
      (Int.castRingHom (algebraic_closure_zmod P))] at key
    rw [eval_map, eval_map]
    exact key
  set g : (witt_vector_over_Zp P)[X] := f.map (Int.castRingHom (witt_vector_over_Zp P)) with hg
  obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective (p := (P : ℕ)) (R := algebraic_closure_zmod P) y
  have ha₀' : a₀.coeff 0 = y := ha₀
  have h₁ : g.eval a₀ ∈ Ideal.span {((P : ℕ) : witt_vector_over_Zp P)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, hg, hcc, ha₀']
    exact hy
  have h₂ : IsUnit (Ideal.Quotient.mk (Ideal.span {((P : ℕ) : witt_vector_over_Zp P)}) (g.derivative.eval a₀)) := by
    refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
    rw [hg, derivative_map, hcc, ha₀', ← derivative_map]
    exact hy'
  obtain ⟨a, ha, haI⟩ := HenselianRing.is_henselian g (hf.map _) a₀ h₁ h₂
  refine ⟨a, ?_, ?_⟩
  · rw [aeval_def, ← eval_map]
    exact ha
  · rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero] at haI
    have hsub : WittVector.constantCoeff (a - a₀) = 0 := haI
    rw [map_sub, sub_eq_zero] at hsub
    rw [← ha₀']
    exact hsub

end bounded_height_framework_2.algebraic_number_theory_minkowski
