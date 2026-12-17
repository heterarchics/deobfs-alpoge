module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem modular_fundamental_domain_existence {M : ℕ} {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair} {k : ℕ} {w : ℂ}
    (hP : period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) a c L) (hw : distinct_orbit_condition M a c L k w) :
    ∃ (q : Fin k → SL(2, ℤ) ⧸ Gamma0 M) (ρ : Fin k → ℍ), (∀ i, ρ i ∈ ModularGroup.fd) ∧
      (∀ i, c * period_function a ((q i).out⁻¹ • ρ i) - w ∈ L.lattice) ∧
      ∀ i j, ∀ γ ∈ Gamma0 M, γ • ((q i).out⁻¹ • ρ i) = (q j).out⁻¹ • ρ j → i = j := by
  obtain ⟨τ, term_zkeugi, h_coset_root⟩ := hw
  choose g hg using fun i => ModularGroup.exists_smul_mem_fd (τ i)
  set q : Fin k → SL(2, ℤ) ⧸ Gamma0 M := fun i => (g i : SL(2, ℤ) ⧸ Gamma0 M)
  have hmem : ∀ i, (q i).out⁻¹ * g i ∈ Gamma0 M := fun i =>
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (q i))
  have existence_special_eigenvector : ∀ i, (q i).out⁻¹ • (g i • τ i) = ((q i).out⁻¹ * g i) • τ i := fun i =>
    (mul_smul _ _ _).symm
  refine ⟨q, fun i => g i • τ i, hg, fun i => ?_, fun i j γ hγ hij => ?_⟩
  · rw [existence_special_eigenvector i]
    have h1 := hP _ (hmem i) (τ i)
    have h2 := term_zkeugi i
    have : (c : ℂ) * period_function a (((q i).out⁻¹ * g i) • τ i) - w =
        c * (period_function a (((q i).out⁻¹ * g i) • τ i) - period_function a (τ i)) + (c * period_function a (τ i) - w) := by
      ring
    rw [this]
    exact Submodule.add_mem _ h1 h2
  · simp only [existence_special_eigenvector] at hij
    rw [← mul_smul] at hij
    apply h_coset_root i j (((q j).out⁻¹ * g j)⁻¹ * (γ * ((q i).out⁻¹ * g i)))
    · exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hmem j)) (Subgroup.mul_mem _ hγ (hmem i))
    · rw [mul_smul, hij, ← mul_smul, inv_mul_cancel, one_smul]

end valuation_height_bounds_4
