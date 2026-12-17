module
public import Proofs.witt_filtration_axioms
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.abelian_data.symmetric_polynomial_identity
open Polynomial

theorem ring_hom_commutes_with_ring_hom_coefficient_identities {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {N : ℕ} (ε : Fin N → A) (i : Fin N) :
    f (masked_perturbed_ratio_flat_main_constructions ε i) = masked_perturbed_ratio_flat_main_constructions (fun j => f (ε j)) i := by
  have hg : (∏ j, (X - C (ε j))).map f = ∏ j, (X - C (f (ε j))) := by
    simp [Polynomial.map_prod]
  simp only [masked_perturbed_ratio_flat_main_constructions, map_mul, ← hg, derivative_map, eval_map, eval₂_hom]

theorem ring_hom_coeff_product_X_minus_C {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {N : ℕ} (ε : Fin N → A)
    (j : ℕ) : f ((∏ i, (X - C (ε i))).coeff j) = (∏ i, (X - C (f (ε i)))).coeff j := by
  rw [← coeff_map]
  simp [Polynomial.map_prod]

theorem perm_index_shift {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    masked_perturbed_ratio_flat_main_constructions (fun j => ε (σ j)) i = masked_perturbed_ratio_flat_main_constructions ε (σ i) := by
  have h : ∏ j, (X - C (ε (σ j))) = ∏ j, (X - C (ε j)) := Equiv.prod_comp σ fun j => X - C (ε j)
  simp only [masked_perturbed_ratio_flat_main_constructions, h]

theorem coeff_product_X_minus_vars {N : ℕ} (j : ℕ) (hj : j ≤ N) :
    (∏ i : Fin N, (X - C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j =
      (-1) ^ (N - j) * MvPolynomial.esymm (Fin N) ℤ (N - j) := by
  have h := Multiset.prod_X_sub_C_coeff
    (Finset.univ.val.map (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ)) (k := j) (by simpa using hj)
  simp only [Multiset.map_map, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h
  rw [MvPolynomial.esymm_eq_multiset_esymm, ← h]
  rfl

end bounded_height_framework.V.abelian_data.symmetric_polynomial_identity

namespace bounded_height_framework.V.abelian_data
open Polynomial symmetric_polynomial_identity

theorem symmetric_polynomial_identity_exists : symmetric_polynomial_identity := by
  intro N E
  let P : MvPolynomial (Fin N) ℤ := ∑ i, masked_perturbed_ratio_flat_main_constructions MvPolynomial.X i ^ E
  have hsymm : P ∈ MvPolynomial.symmetricSubalgebra (Fin N) ℤ := by
    rw [MvPolynomial.mem_symmetricSubalgebra]
    intro σ
    have hw : ∀ i, MvPolynomial.rename ⇑σ (masked_perturbed_ratio_flat_main_constructions (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ) i) =
        masked_perturbed_ratio_flat_main_constructions MvPolynomial.X (σ i) := by
      intro i
      have h := ring_hom_commutes_with_ring_hom_coefficient_identities (MvPolynomial.rename ⇑σ : MvPolynomial (Fin N) ℤ →ₐ[ℤ] MvPolynomial (Fin N) ℤ).toRingHom
        MvPolynomial.X i
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X] at h
      rw [h]
      exact perm_index_shift MvPolynomial.X σ i
    simp only [P, map_sum, map_pow, hw]
    exact Equiv.sum_comp σ fun i => masked_perturbed_ratio_flat_main_constructions MvPolynomial.X i ^ E
  obtain ⟨ρ, hρ⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin N) (R := ℤ) (n := N) (by simp) ⟨P, hsymm⟩
  have complex_sign_to_zmod2 : (MvPolynomial.symmetricSubalgebra (Fin N) ℤ).val.comp (MvPolynomial.esymmAlgHom (Fin N) ℤ N) =
      MvPolynomial.aeval fun i : Fin N => MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1) := by
    ext i
    simp [MvPolynomial.esymmAlgHom]
  have h_one_le_rho : MvPolynomial.aeval (fun i : Fin N => MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1)) ρ = P := by
    rw [← complex_sign_to_zmod2, AlgHom.comp_apply, hρ]
    rfl
  let c : Fin N → MvPolynomial (Fin N) ℤ := fun j =>
    (∏ i, (X - C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j
  have hc : ∀ i : Fin N, (-1) ^ ((i : ℕ) + 1) * c (Fin.rev i) = MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1) := by
    intro i
    have h1 : N - (Fin.rev i : ℕ) = (i : ℕ) + 1 := by
      rw [Fin.val_rev]
      omega
    simp only [c, coeff_product_X_minus_vars _ (Fin.rev i).isLt.le, h1, ← mul_assoc, ← mul_pow]
    simp
  let τ : MvPolynomial (Fin N) ℤ :=
    MvPolynomial.aeval (fun i : Fin N => (-1) ^ ((i : ℕ) + 1) * MvPolynomial.X (Fin.rev i)) ρ
  have hτ : MvPolynomial.aeval c τ = P := by
    rw [← h_one_le_rho, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X, hc]
  refine ⟨τ, fun S _ ε => ?_⟩
  have h_coeff_eq_11 : (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) = fun j => MvPolynomial.aeval ε (c j) := by
    funext j
    have h := ring_hom_coeff_product_X_minus_C (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
      MvPolynomial.X j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.symm
  rw [h_coeff_eq_11, ← MvPolynomial.comp_aeval, AlgHom.comp_apply, hτ]
  simp only [P, map_sum, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := ring_hom_commutes_with_ring_hom_coefficient_identities (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom MvPolynomial.X i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
  rw [h]

end bounded_height_framework.V.abelian_data
