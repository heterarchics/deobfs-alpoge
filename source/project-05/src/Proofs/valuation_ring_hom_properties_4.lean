module
public import Proofs.subspace_theorem_height
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.lift_preserves_property_5
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

variable {τ K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F)

private theorem val_eq_phi_on_domain_valuation_approximation_height_bounds {c : K} (h : c ∈ z.A) : z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem val_one_eq_one_valuation_approximation_height_bounds : z.val 1 = 1 := by rw [val_eq_phi_on_domain_valuation_approximation_height_bounds z (one_mem _)]; exact map_one z.φ

private theorem val_zero_valuation_approximation_bounds_3 : z.val 0 = 0 := by rw [val_eq_phi_on_domain_valuation_approximation_height_bounds z (zero_mem _)]; exact map_zero z.φ

theorem valuation_domain_membership {e g : ℕ} {y : τ → K} (hz : exponent_bound_membership e y z) (hg : g ≤ e) {c : K} (hc : bounded_dependence_with_constant g y c) :
    c ∈ z.A := by
  obtain ⟨H, hH, ⟨hd, hs⟩, boolean_component_weight⟩ := hc
  exact hz c ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, boolean_component_weight⟩

theorem val_additive_on_A_height_and_valuation_bounds {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [val_eq_phi_on_domain_valuation_approximation_height_bounds z ha, val_eq_phi_on_domain_valuation_approximation_height_bounds z hc, val_eq_phi_on_domain_valuation_approximation_height_bounds z (add_mem ha hc), ← map_add]; rfl

theorem valuation_preserves_multiplication_algebraic_independence_derivations_2 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [val_eq_phi_on_domain_valuation_approximation_height_bounds z ha, val_eq_phi_on_domain_valuation_approximation_height_bounds z hc, val_eq_phi_on_domain_valuation_approximation_height_bounds z (mul_mem ha hc), ← map_mul]; rfl

theorem valuation_preserves_power {a : K} (ha : a ∈ z.A) (m : ℕ) : z.val (a ^ m) = z.val a ^ m := by
  rw [val_eq_phi_on_domain_valuation_approximation_height_bounds z ha, val_eq_phi_on_domain_valuation_approximation_height_bounds z (pow_mem ha m), ← map_pow]; rfl

theorem val_inverse_on_A {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← valuation_preserves_multiplication_algebraic_independence_derivations_2 z ha ha', mul_inv_cancel₀ h0, val_one_eq_one_valuation_approximation_height_bounds]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 {σ : Type} {ξ : σ → K} (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (z.val ∘ ξ) p := by
  let xi_in_closure : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval xi_in_closure p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval xi_in_closure p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval xi_in_closure p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ xi_in_closure) = z.val ∘ ξ := funext fun i => (val_eq_phi_on_domain_valuation_approximation_height_bounds z (hξ i)).symm
  rw [val_eq_phi_on_domain_valuation_approximation_height_bounds z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

theorem holds_for_integral_elements {σ : Type} {ξ : σ → K} (hξ : ∀ i, ξ i ∈ z.A) : structure_equivalence_under_substitution ξ (z.val ∘ ξ) := by
  intro f hf
  rw [← valuation_commutes_with_aeval_algebraic_independence_derivations_2 z hξ f, hf, val_zero_valuation_approximation_bounds_3]

end bounded_height_framework.distance_completeness.lift_preserves_property_5
