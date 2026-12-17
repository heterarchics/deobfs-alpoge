module

public import Proofs.modular_polynomial_invariance
public import Proofs.q_series_integer_identity
public import Proofs.modular_form_approximation
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace modular_forms_q_expansion

private def q_polynomial_range : Subalgebra ℚ (ℍ → ℂ) :=
  (Polynomial.aeval (R := ℚ) (e4_cubed_over_discriminant : ℍ → ℂ)).range

private theorem mem_q_polynomial_range_iff {f : ℍ → ℂ} :
    f ∈ q_polynomial_range ↔ ∃ P : ℚ[X], ∀ τ, f τ = (P.map (algebraMap ℚ ℂ)).eval (e4_cubed_over_discriminant τ) := by
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨P, fun τ ↦ ?_⟩, fun ⟨P, hP⟩ ↦ ⟨P, funext fun τ ↦ ?_⟩⟩
  · rw [← hP, eval_map_algebraMap]
    exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) e4_cubed_over_discriminant P).symm
  · rw [hP, eval_map_algebraMap]
    exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) e4_cubed_over_discriminant P).symm

private def shift_down (m : ℕ) (x : divisors_antidiagonal_triple_set m) : ℍ → ℂ := fun τ ↦ e4_cubed_over_discriminant (triple_to_upper_half_plane x τ)

private theorem aeval_eta_expansion (m : ℕ) (p : MvPolynomial (divisors_antidiagonal_triple_set m) ℚ) (τ : ℍ) :
    MvPolynomial.aeval (shift_down m) p τ = MvPolynomial.aeval (fun x ↦ shift_down m x τ) p :=
  MvPolynomial.comp_aeval_apply (f := shift_down m) (Pi.evalAlgHom ℚ (fun _ : ℍ ↦ ℂ) τ) p

private theorem psum_in_q_polynomial_range (m r : ℕ) :
    MvPolynomial.aeval (shift_down m) (MvPolynomial.psum (divisors_antidiagonal_triple_set m) ℚ r) ∈ q_polynomial_range := by
  have h_sum_elim_eq : MvPolynomial.aeval (shift_down m) (MvPolynomial.psum (divisors_antidiagonal_triple_set m) ℚ r) =
      fun τ ↦ ∑ x ∈ divisors_antidiagonal_triple_set m, e4_cubed_over_discriminant (triple_to_upper_half_plane x τ) ^ r := by
    funext τ
    rw [aeval_eta_expansion, ← Finset.sum_coe_sort (divisors_antidiagonal_triple_set m)]
    simp [MvPolynomial.psum, shift_down]
  rw [h_sum_elim_eq]
  obtain ⟨c, hc⟩ := exists_integer_coefficients_for_sum_of_powers m r
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      ∑ x ∈ divisors_antidiagonal_triple_set m, e4_cubed_over_discriminant (triple_to_upper_half_plane x (γ • τ)) ^ r =
        ∑ x ∈ divisors_antidiagonal_triple_set m, e4_cubed_over_discriminant (triple_to_upper_half_plane x τ) ^ r := by
    intro γ τ
    obtain ⟨e, he⟩ := sl2_action_permutation_on_triples m γ
    rw [← Finset.sum_coe_sort (divisors_antidiagonal_triple_set m), ← Finset.sum_coe_sort (divisors_antidiagonal_triple_set m)]
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    obtain ⟨δ, hδ⟩ := he x
    rw [hδ, modular_form_sl2_invariance]
  obtain ⟨P, -, -, hP⟩ :=
    qexp_modular_form_polynomial_approximation (⊤ : Ideal ℤ) one_pos hinv (fun _ ↦ Submodule.mem_top) hc
  refine mem_q_polynomial_range_iff.mpr ⟨P.map (algebraMap ℤ ℚ), fun τ ↦ (hP τ).trans ?_⟩
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap]

private theorem esymm_in_q_polynomial_range (m k : ℕ) :
    MvPolynomial.aeval (shift_down m) (MvPolynomial.esymm (divisors_antidiagonal_triple_set m) ℚ k) ∈ q_polynomial_range := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [q_polynomial_range.one_mem]
  have h := congrArg (MvPolynomial.aeval (shift_down m))
    (MvPolynomial.mul_esymm_eq_sum (divisors_antidiagonal_triple_set m) ℚ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at h
  have hmem : (k : ℍ → ℂ) *
      MvPolynomial.aeval (shift_down m) (MvPolynomial.esymm (divisors_antidiagonal_triple_set m) ℚ k) ∈ q_polynomial_range := by
    rw [h]
    refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun a ha ↦ ?_)
    exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih _ (Finset.mem_filter.mp ha).2))
      (psum_in_q_polynomial_range m a.2)
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ] at hmem
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  simpa [smul_smul, inv_mul_cancel₀ hk'] using q_polynomial_range.smul_mem hmem (k : ℚ)⁻¹

theorem coeff_is_polynomial_in_j (m k : ℕ) :
    ∃ P : ℚ[X], ∀ τ,
      (class_polynomial m τ).coeff k = (P.map (algebraMap ℚ ℂ)).eval (e4_cubed_over_discriminant τ) := by
  refine mem_q_polynomial_range_iff (f := fun τ ↦ (class_polynomial m τ).coeff k) |>.mp ?_
  rcases le_or_gt k (divisors_antidiagonal_triple_set m).card with hk | hk
  · have h : (fun τ ↦ (class_polynomial m τ).coeff k) = (-1) ^ ((divisors_antidiagonal_triple_set m).card - k) *
        MvPolynomial.aeval (shift_down m)
          (MvPolynomial.esymm (divisors_antidiagonal_triple_set m) ℚ ((divisors_antidiagonal_triple_set m).card - k)) := by
      funext τ
      have H_product_rule : class_polynomial m τ = ((Finset.univ.val.map fun x : divisors_antidiagonal_triple_set m ↦
          e4_cubed_over_discriminant (triple_to_upper_half_plane x τ)).map fun t ↦ X - C t).prod := by
        rw [class_polynomial, ← Finset.prod_coe_sort, Finset.prod_eq_multiset_prod, Multiset.map_map]
        rfl
      have hcard : Multiset.card (Finset.univ.val.map fun x : divisors_antidiagonal_triple_set m ↦
          e4_cubed_over_discriminant (triple_to_upper_half_plane x τ)) = (divisors_antidiagonal_triple_set m).card := by
        rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
      rw [H_product_rule, Multiset.prod_X_sub_C_coeff _ (hcard ▸ hk), hcard]
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
      rw [aeval_eta_expansion, MvPolynomial.aeval_esymm_eq_multiset_esymm]
      rfl
    rw [h]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (esymm_in_q_polynomial_range m _)
  · have h : (fun τ ↦ (class_polynomial m τ).coeff k) = 0 := funext fun τ ↦
      coeff_eq_zero_of_natDegree_lt (by rw [modular_polynomial_degree]; exact hk)
    rw [h]
    exact zero_mem _

end modular_forms_q_expansion
