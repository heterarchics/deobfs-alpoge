import Mathlib
import Proofs.normalized_log_height

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation

open UpperHalfPlane ModularForm

noncomputable section

abbrev algebraic_closure_Q_in_C : Type := algebraicClosure ℚ ℂ

def j_invariant_abc_analytic_foundation (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

def j_related_by_hecke (N : ℕ) (x y : ℂ) : Prop :=
  ∃ τ τ' : ℍ, (τ' : ℂ) = (N : ℂ) * (τ : ℂ) ∧ x = j_invariant_abc_analytic_foundation τ ∧ y = j_invariant_abc_analytic_foundation τ'

def j_invariant_of_algebraic_tau (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧ x = j_invariant_abc_analytic_foundation τ

def weight_partition {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then j_invariant_of_algebraic_tau (x i) else ∃ N : ℕ, j_related_by_hecke N (x i) (x k)

def affine_variety {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n → K) :=
  {x | ∀ F ∈ p, MvPolynomial.eval x F = 0}

def complex_affine_variety {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Set (Fin n → ℂ) :=
  {x | ∀ F ∈ p, MvPolynomial.aeval x F = 0}

def generic_j_and_hecke_condition {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Prop :=
  (∀ (i : Fin n) (c : ℂ), j_invariant_of_algebraic_tau c → ∃ x ∈ affine_variety p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ (i k : Fin n) (N : ℕ), i ≠ k →
      ∃ x ∈ affine_variety p, ¬ j_related_by_hecke N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def small_leading_coefficient : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 → generic_j_and_hecke_condition p →
        {x | x ∈ complex_affine_variety p ∧ ∃ i k i' k' : Fin n,
          s(i, k) ≠ s(i', k') ∧ weight_partition x i k ∧ weight_partition x i' k'}.Finite

def uniform_hecke_bound_on_curve : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 →
        {x | x ∈ complex_affine_variety p ∧ ∀ i : Fin n, j_invariant_of_algebraic_tau (x i)}.Infinite →
          ∀ i k : Fin n, (∃ x ∈ complex_affine_variety p, ∃ y ∈ complex_affine_variety p, x i ≠ y i) → (∃ x ∈ complex_affine_variety p, ∃ y ∈ complex_affine_variety p, x k ≠ y k) →
            ∃ N : ℕ, ∀ x ∈ complex_affine_variety p, j_related_by_hecke N (x i) (x k)

theorem j_times_discriminant_equals_e4_cubed_abc_analytic_foundation (τ : ℍ) : j_invariant_abc_analytic_foundation τ * discriminant τ = E₄ τ ^ 3 := by
  unfold j_invariant_abc_analytic_foundation
  exact div_mul_cancel₀ _ (discriminant_ne_zero τ)

theorem j_of_i_is_algebraic : j_invariant_of_algebraic_tau (j_invariant_abc_analytic_foundation UpperHalfPlane.I) :=
  ⟨UpperHalfPlane.I, 1, 0, 1, one_ne_zero, by simp, rfl⟩

theorem hecke_one_reflexive_j (τ : ℍ) : j_related_by_hecke 1 (j_invariant_abc_analytic_foundation τ) (j_invariant_abc_analytic_foundation τ) :=
  ⟨τ, τ, by simp, rfl, rfl⟩

theorem no_hecke_zero (x y : ℂ) : ¬ j_related_by_hecke 0 x y := by
  rintro ⟨τ, τ', h, -, -⟩
  have := τ'.im_pos
  have h2 : (τ' : ℂ).im = 0 := by rw [h]; simp
  rw [UpperHalfPlane.coe_im] at h2
  linarith

theorem zero_ideal_one_variable_satisfies_conditions (K : Type) [Field K] [Algebra K ℂ] :
    (⊥ : Ideal (MvPolynomial (Fin 1) K)).IsPrime ∧
      ringKrullDim (MvPolynomial (Fin 1) K ⧸ (⊥ : Ideal (MvPolynomial (Fin 1) K))) = 1 ∧
        generic_j_and_hecke_condition (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
  refine ⟨Ideal.isPrime_bot, ?_, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      ringKrullDim_eq_of_ringEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv]
    exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField K)
  · intro i c _
    have hV : ∀ x : Fin 1 → K, x ∈ affine_variety (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
      intro x F hF
      rw [Ideal.mem_bot] at hF
      simp [hF]
    by_cases hc : c = 0
    · exact ⟨fun _ => 1, hV _, by simp [hc]⟩
    · exact ⟨fun _ => 0, hV _, by intro h; apply hc; rw [← h]; simp⟩
  · intro i k _ h
    exact absurd (Subsingleton.elim i k) h

end

end abc_analytic_foundation
