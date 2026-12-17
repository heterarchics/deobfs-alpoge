module
public import Proofs.discriminant_linear_polynomial
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.Henselian
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Polynomial

private theorem vandermonde_mul_companion_eq_diag_mul_vandermonde {R : Type*} [CommRing R] [Nontrivial R]
    {c : R[X]} {d : ℕ} (hc : c.Monic) (hd : c.natDegree = d) (moller_character_formula : d ≠ 0) {ρ : Fin d → R}
    (bounded_integral_power_and_root : ∀ σ, c.eval (ρ σ) = 0) (h : R[X]) :
    Matrix.vandermonde ρ * multiplication_matrix c d h =
      Matrix.diagonal (fun σ => h.eval (ρ σ)) * Matrix.vandermonde ρ := by
  ext σ j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact moller_character_formula (by simpa using hd.symm)
  have hlt : (X ^ (j : ℕ) * h %ₘ c).natDegree < d :=
    (natDegree_modByMonic_lt _ hc hc1).trans_eq hd
  have heval : (X ^ (j : ℕ) * h %ₘ c).eval (ρ σ) = ρ σ ^ (j : ℕ) * h.eval (ρ σ) := by
    have := aeval_modByMonic_eq_self_of_root (p := X ^ (j : ℕ) * h) (x := ρ σ)
      (by rw [coe_aeval_eq_eval]; exact bounded_integral_power_and_root σ)
    simpa [coe_aeval_eq_eval] using this
  rw [eval_eq_sum_range' hlt, Finset.sum_range] at heval
  simp only [Matrix.vandermonde_apply, multiplication_matrix, remainder_coeff_vector, Matrix.of_apply]
  rw [mul_comm (h.eval _), ← heval]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem vandermonde_determinant_product_roots {R : Type*} [CommRing R] [IsDomain R] {c : R[X]} {d : ℕ}
    (hc : c.Monic) (hd : c.natDegree = d) {ρ : Fin d → R} (bounded_integral_power_and_root : ∀ σ, c.eval (ρ σ) = 0)
    (hinj : Function.Injective ρ) (h : R[X]) : discriminant_of_polynomial c d h = ∏ σ, h.eval (ρ σ) := by
  unfold discriminant_of_polynomial
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · simp
  have key := congrArg Matrix.det (vandermonde_mul_companion_eq_diag_mul_vandermonde hc hd hpos.ne' bounded_integral_power_and_root h)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    mul_comm _ (Matrix.vandermonde ρ).det] at key
  exact mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hinj) key

private theorem witt_vector_separable_root_existence (p : ℕ) [Fact p.Prime] (S : Type) [Field S]
    [CharP S p] [IsAlgClosed S] (d : ℕ) (c : (WittVector p S)[X]) (hc : c.Monic)
    (hd : c.natDegree = d)
    (hsep : (c.map (WittVector.constantCoeff (p := p) (R := S))).Separable) :
    ∃ ρ : Fin d → WittVector p S, (∀ σ, c.eval (ρ σ) = 0) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) := by
  classical
  set φ : WittVector p S →+* S := WittVector.constantCoeff
  set tuple_x := c.map φ with hcb
  have h_nat_degree_3 : tuple_x.natDegree = d := by rw [hcb, hc.natDegree_map, hd]
  have hcard : tuple_x.roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      h_nat_degree_3]
  let e := tuple_x.roots.toFinset.equivFinOfCardEq hcard
  let r : Fin d → S := fun σ => (e.symm σ : S)
  have hr : ∀ σ, tuple_x.eval (r σ) = 0 := fun σ => by
    have hmem := (e.symm σ).2
    rw [Multiset.mem_toFinset, mem_roots (hc.map φ).ne_zero] at hmem
    exact hmem
  have h_rank_2 : Function.Injective r := fun a b hab => e.symm.injective (Subtype.ext hab)
  have hlift : ∀ σ, ∃ a : WittVector p S, c.eval a = 0 ∧ φ a = r σ := by
    intro σ
    obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective p (r σ)
    have aeval_homogeneous_scaling_independence_valuation : φ (c.eval a₀) = tuple_x.eval (r σ) := by
      rw [hcb, eval_map, ← ha₀, eval₂_at_apply]
    have fderiv_of_smooth_map_differentiable : φ ((derivative c).eval a₀) = (derivative tuple_x).eval (r σ) := by
      rw [hcb, derivative_map, eval_map, ← ha₀, eval₂_at_apply]
    have hI : c.eval a₀ ∈ Ideal.span {(p : WittVector p S)} := by
      rw [← WittVector.ker_constantCoeff, RingHom.mem_ker]
      exact aeval_homogeneous_scaling_independence_valuation.trans (hr σ)
    have hunit : IsUnit ((derivative c).eval a₀) := by
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      change φ _ ≠ 0
      rw [fderiv_of_smooth_map_differentiable]
      have := hsep.aeval_derivative_ne_zero (x := r σ) (by rw [coe_aeval_eq_eval]; exact hr σ)
      rwa [coe_aeval_eq_eval] at this
    obtain ⟨a, ha, hsub⟩ := HenselianRing.is_henselian (I := Ideal.span {(p : WittVector p S)})
      c hc a₀ hI (hunit.map _)
    refine ⟨a, ha, ?_⟩
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero] at hsub
    exact hsub.trans ha₀
  choose ρ hρ h_rho_prop using hlift
  refine ⟨ρ, hρ, fun a b hab => h_rank_2 ?_⟩
  have : φ (ρ a) = φ (ρ b) := hab
  rwa [h_rho_prop, h_rho_prop] at this

theorem witt_vector_root_factorization_result : witt_vector_root_factorization := by
  intro p _ S _ _ _ d c hc hd hsep
  obtain ⟨ρ, bounded_integral_power_and_root, hinj⟩ := witt_vector_separable_root_existence p S d c hc hd hsep
  exact ⟨ρ, bounded_integral_power_and_root, hinj, vandermonde_determinant_product_roots hc hd bounded_integral_power_and_root
    (fun a b hab => hinj (congrArg (fun x => x.coeff 0) hab))⟩

end bounded_height_framework_2.gaussian_theta_transformations
