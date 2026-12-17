module
public import Proofs.prime_ideal_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.pair_with_step_bound
open MvPolynomial

namespace aeval_variable_extension

variable {m k : ℕ}

def aeval_append_vars (P : Fin k → MvPolynomial (Fin m) ℚ) :
    MvPolynomial (Fin (m + k)) ℚ →ₐ[ℚ] MvPolynomial (Fin m) ℚ :=
  aeval (Fin.append X P)

theorem aeval_append_vars_rename_id (P : Fin k → MvPolynomial (Fin m) ℚ) (f : MvPolynomial (Fin m) ℚ) :
    aeval_append_vars P (rename (Fin.castAdd k) f) = f := by
  simp [aeval_append_vars, aeval_rename, Function.comp_def, Fin.append_left, aeval_X_left_apply]

theorem aeval_append_vars_surjective (P : Fin k → MvPolynomial (Fin m) ℚ) :
    Function.Surjective (aeval_append_vars P) :=
  fun f => ⟨rename (Fin.castAdd k) f, aeval_append_vars_rename_id P f⟩

theorem aeval_append_vars_kernel_membership (P : Fin k → MvPolynomial (Fin m) ℚ) (f : MvPolynomial (Fin (m + k)) ℚ) :
    f - rename (Fin.castAdd k) (aeval_append_vars P f) ∈
      Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i)) := by
  set J := Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i))
  have h : (Ideal.Quotient.mkₐ ℚ J).comp ((rename (Fin.castAdd k)).comp (aeval_append_vars P)) =
      Ideal.Quotient.mkₐ ℚ J := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simp [aeval_append_vars, Fin.append_left]
    · simp only [AlgHom.comp_apply, aeval_append_vars, aeval_X, Fin.append_right, Ideal.Quotient.mkₐ_eq_mk]
      symm
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨i, rfl⟩
  have := congrArg (fun φ => φ f) h
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  have := Ideal.Quotient.eq.mp this.symm
  exact this

theorem extend_ideal_by_substitutions_equals_comap_of_aeval (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    extend_ideal_by_substitutions I P = I.comap (aeval_append_vars P) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      simpa [Ideal.mem_comap, aeval_append_vars_rename_id] using hf
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp [aeval_append_vars, aeval_rename, Function.comp_def, Fin.append_left, Fin.append_right, aeval_X_left_apply]
  · intro f hf
    have hsplit : f = (f - rename (Fin.castAdd k) (aeval_append_vars P f)) + rename (Fin.castAdd k) (aeval_append_vars P f) := by
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mem_sup_right (aeval_append_vars_kernel_membership P f))
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))

def quotient_equiv_of_ideal_comap (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    (MvPolynomial (Fin (m + k)) ℚ ⧸ extend_ideal_by_substitutions I P) ≃+* (MvPolynomial (Fin m) ℚ ⧸ I) :=
  (Ideal.quotEquivOfEq (by
    rw [← RingHom.comap_ker, Ideal.mk_ker, extend_ideal_by_substitutions_equals_comap_of_aeval]; rfl :
      extend_ideal_by_substitutions I P = RingHom.ker ((Ideal.Quotient.mk I).comp
        (aeval_append_vars P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ)))).trans
    (RingHom.quotientKerEquivOfSurjective
      (Ideal.Quotient.mk_surjective.comp (aeval_append_vars_surjective P)))

end aeval_variable_extension

open aeval_variable_extension in
theorem extend_ideal_preserves_prime_and_krull_dimension : aeval_variable_extension := by
  intro m k I P
  refine ⟨?_, ringKrullDim_eq_of_ringEquiv (quotient_equiv_of_ideal_comap I P)⟩
  rw [extend_ideal_by_substitutions_equals_comap_of_aeval]
  constructor
  · intro h
    have hs : Function.Surjective
        (aeval_append_vars P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ) := aeval_append_vars_surjective P
    have hk : RingHom.ker (aeval_append_vars P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ) ≤
        I.comap (aeval_append_vars P) := fun x hx => by
      have hx' : aeval_append_vars P x = 0 := hx
      simp [Ideal.mem_comap, hx']
    have := Ideal.map_isPrime_of_surjective hs hk
    have e : Ideal.map (aeval_append_vars P : MvPolynomial (Fin (m + k)) ℚ →+* MvPolynomial (Fin m) ℚ)
        (I.comap (aeval_append_vars P)) = I := Ideal.map_comap_of_surjective _ hs I
    rwa [e] at this
  · intro h
    exact Ideal.comap_isPrime (aeval_append_vars P) I

end bounded_height_framework.divisor_bound_lattice_geometry.pair_with_step_bound
