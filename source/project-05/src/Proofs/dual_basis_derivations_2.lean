module
public import Proofs.jacobian_derivation_vanishing
public import Proofs.jacobian_determinant_ratio
public import Proofs.derivation_kernel_annihilator

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open Module MvPolynomial

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {w_type : Type}
  {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ) (Z : number_field_data_structure_derivations_and_power_series_independence k r)

namespace number_field_data_structure_derivations_and_power_series_independence

def derivation_from_index (a : Fin ω.g) : Derivation ℚ Z.K Z.K →ₗ[Z.K] Z.K where
  toFun := Z.submodule_x ω a
  map_add' δ δ' := by
    simp only [submodule_x, Derivation.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c δ := by
    simp only [submodule_x, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

@[simp]
theorem derivation_from_index_eq (a : Fin ω.g) (δ : Derivation ℚ Z.K Z.K) :
    Z.derivation_from_index ω a δ = Z.submodule_x ω a δ := rfl

variable {ω Z}

theorem derivation_basis_expansion_derivation_basis_and_jacobian {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.submodule_x ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K) :
    X = ∑ p, Z.submodule_x ω (I₀ p) X • δ p := by
  have h_divisibility_3 : ∀ p, Z.submodule_x ω (I₀ p) X = δ.repr X p := by
    intro p
    conv_lhs => rw [← δ.sum_repr X]
    rw [← derivation_from_index_eq, map_sum]
    simp only [map_smul, derivation_from_index_eq, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [h_divisibility_3]
  exact (δ.sum_repr X).symm

theorem lie_bracket_of_dual_basis_derivations_vanishes {deg : w_type → ℕ} (h_main_hyp : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.ring_like_structure_on_relation) (rho_negative : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.submodule_x ω (I₀ i) (δ p) = if i = p then 1 else 0) (p q : Fin Z.n) :
    ⁅δ p, δ q⁆ = 0 := by
  have hsymm := (jacobian_nondegeneracy_property_holds k r w_type ρ deg h_main_hyp ω Z rho_negative).2.2 hω
  rw [derivation_basis_expansion_derivation_basis_and_jacobian δ hδ ⁅δ p, δ q⁆]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← hsymm]
  simp only [hδ]
  split_ifs <;> simp

theorem deriv_dual_basis_symmetry {deg : w_type → ℕ} (h_main_hyp : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.ring_like_structure_on_relation) (rho_negative : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.submodule_x ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (p q : Fin Z.n) : δ p (Z.submodule_x ω a (δ q)) = δ q (Z.submodule_x ω a (δ p)) := by
  have h := (jacobian_nondegeneracy_property_holds k r w_type ρ deg h_main_hyp ω Z rho_negative).2.2 hω a (δ p) (δ q)
  have h0 : Z.submodule_x ω a 0 = 0 := by simp [submodule_x]
  rw [lie_bracket_of_dual_basis_derivations_vanishes h_main_hyp hω rho_negative δ hδ p q, h0] at h
  exact sub_eq_zero.mp h

theorem deriv_annihilator_equiv {I₀ : Fin Z.n → Fin ω.g} (δ : Fin Z.n → Derivation ℚ Z.K Z.K)
    (log_height_rational_bound : ∀ I, Z.ratio_def ω I₀ I = (Matrix.of fun i p => Z.submodule_x ω (I i) (δ p)).det)
    (complex_sign_to_zmod2 : ∀ a p, Z.submodule_x ω a (δ p) = Z.ratio_def ω I₀ (Function.update I₀ p a))
    (X : Derivation ℚ Z.K Z.K) :
    (∀ I, X (Z.ratio_def ω I₀ I) = 0) ↔ ∀ a p, X (Z.submodule_x ω a (δ p)) = 0 := by
  constructor
  · intro h a p
    rw [complex_sign_to_zmod2]
    exact h _
  · intro h I
    rw [log_height_rational_bound]
    exact derivation_vanishes_on_matrix_det X _ fun i j => by simpa using h (I i) j

theorem deriv_adjoin_iff_generators (I₀ : Fin Z.n → Fin ω.g) (X : Derivation ℚ Z.K Z.K) :
    (∀ y ∈ IntermediateField.adjoin ℚ (Set.range (Z.ratio_def ω I₀)), X y = 0) ↔
      ∀ I, X (Z.ratio_def ω I₀ I) = 0 := by
  constructor
  · intro h I
    exact h _ (IntermediateField.subset_adjoin _ _ ⟨I, rfl⟩)
  · intro h y hy
    exact derivation_vanishes_on_adjoin_derivation_vanishing_height_bounds X (by rintro _ ⟨I, rfl⟩; exact h I) hy

end number_field_data_structure_derivations_and_power_series_independence

end valuation_height_bounds_4.derivations_and_power_series_independence
