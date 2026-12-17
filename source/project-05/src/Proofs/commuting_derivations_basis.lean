module
public import Proofs.dual_basis_derivations_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open Module MvPolynomial

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {w_type : Type}
  {ρ : w_type → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data ρ} {Z : number_field_data_structure_derivations_and_power_series_independence k r}

namespace number_field_data_structure_derivations_and_power_series_independence

private theorem derivation_expansion_dual_basis {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.submodule_x ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K)
    (y : Z.K) : X y = ∑ p, Z.submodule_x ω (I₀ p) X * δ p y := by
  simpa using congrArg (fun D : Derivation ℚ Z.K Z.K => D y) (derivation_basis_expansion_derivation_basis_and_jacobian δ hδ X)

private theorem coordinate_expand_via_basis {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.submodule_x ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (X : Derivation ℚ Z.K Z.K) :
    Z.submodule_x ω a X = ∑ p, Z.submodule_x ω (I₀ p) X * Z.submodule_x ω a (δ p) := by
  have h := congrArg (Z.derivation_from_index ω a) (derivation_basis_expansion_derivation_basis_and_jacobian δ hδ X)
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, derivation_from_index_eq] using h

theorem commuting_derivations_existence {deg : w_type → ℕ} (h_main_hyp : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.ring_like_structure_on_relation) (rho_negative : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.submodule_x ω (I₀ i) (δ p) = if i = p then 1 else 0) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (h_deformation : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.submodule_x ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s)
    (h_forall_b_y : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.submodule_x ω a (δ q)) = 0) →
      ∀ s p, ∑ l, u l * δ l (e s p) = 0)
    (P : Fin m → Fin ω.g) (V : Fin m → Derivation ℚ Z.K Z.K)
    (hV : ∀ j a q, V j (Z.submodule_x ω a (δ q)) = 0)
    (prime_lift : ∀ i j, Z.submodule_x ω (P i) (V j) = if i = j then 1 else 0) :
    (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.submodule_x ω a (V j)) = 0 := by
  have hu : ∀ j a q, ∑ p, Z.submodule_x ω (I₀ p) (V j) * δ p (Z.submodule_x ω a (δ q)) = 0 := fun j a q => by
    rw [← derivation_expansion_dual_basis δ hδ, hV]
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin m) (Fin m) Z.K, ∀ s j, γ s j = Z.submodule_x ω (I₀ (σ s)) (V j) :=
    ⟨Matrix.of fun s j => Z.submodule_x ω (I₀ (σ s)) (V j), fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ :
      ∃ H : Matrix (Fin m) (Fin m) Z.K, ∀ i s, H i s = ∑ p, e s p * Z.submodule_x ω (P i) (δ p) :=
    ⟨Matrix.of fun i s => ∑ p, e s p * Z.submodule_x ω (P i) (δ p), fun _ _ => rfl⟩
  have h_continuous_within : ∀ j p, Z.submodule_x ω (I₀ p) (V j) = ∑ s, γ s j * e s p := fun j p => by
    have h := congrFun (h_deformation _ (hu j)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [hγ] using h
  have coeff_equality : H * γ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← prime_lift i j, coordinate_expand_via_basis δ hδ (P i) (V j)]
    simp only [hH, h_continuous_within, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_diff_on_entries : ∀ c s p, V c (e s p) = 0 := fun c s p => by
    rw [derivation_expansion_dual_basis δ hδ]
    exact h_forall_b_y _ (hu c) s p
  have h_v_le_sub : ∀ c i s, V c (H i s) = 0 := fun c i s => by
    simp [hH, Derivation.leibniz, h_diff_on_entries, hV]
  have v_gamma_zero : ∀ c s j, V c (γ s j) = 0 :=
    fun c s j => derivation_vanishes_on_inverse_matrix (V c) (mul_eq_one_comm.mp coeff_equality) (h_v_le_sub c) s j
  have h_sup_property : ∀ i j a, V i (Z.submodule_x ω a (V j)) = 0 := fun i j a => by
    rw [coordinate_expand_via_basis δ hδ a (V j)]
    simp [h_continuous_within, Finset.sum_mul, Derivation.leibniz, v_gamma_zero, h_diff_on_entries, hV]
  refine ⟨fun i j => ?_, h_sup_property⟩
  rw [derivation_basis_expansion_derivation_basis_and_jacobian δ hδ ⁅V i, V j⁆]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← (jacobian_nondegeneracy_property_holds k r w_type ρ deg h_main_hyp ω Z rho_negative).2.2 hω (I₀ p) (V i) (V j), h_sup_property, h_sup_property,
    sub_zero, zero_smul]

end number_field_data_structure_derivations_and_power_series_independence

end valuation_height_bounds_4.derivations_and_power_series_independence
