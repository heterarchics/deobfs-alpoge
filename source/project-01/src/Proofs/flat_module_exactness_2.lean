module
public import Proofs.graded_flatness_complex
public import Mathlib.RingTheory.Flat.Equalizer

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

universe u

open LinearMap

private theorem kernel_of_surjective_flat_is_flat {B M N : Type u} [CommRing B] [AddCommGroup M]
    [Module B M] [AddCommGroup N] [Module B N] [Module.Flat B M] [Module.Flat B N]
    (g : M →ₗ[B] N) (hg : Function.Surjective g) : Module.Flat B (ker g) := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  have h := (Module.Flat.rTensor_preserves_injective_linearMap (M := M) I.subtype
    I.injective_subtype).comp (g.lTensor_injective_of_exact_of_flat hg _
      (ker g).injective_subtype g.exact_subtype_ker_map I)
  rw [← coe_comp, rTensor_comp_lTensor, ← lTensor_comp_rTensor, coe_comp] at h
  exact h.of_comp

private theorem flat_kernel_exact_sequence {B : Type u} [CommRing B] {X : ℕ → Type u}
    [∀ p, AddCommGroup (X p)] [∀ p, Module B (X p)] (f : ∀ p, X p →ₗ[B] X (p + 1)) (r : ℕ)
    (hex : ∀ p, range (f p) = ker (f (p + 1))) (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ p, r < p → Subsingleton (X p))
    (homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ p, 1 ≤ p → Module.Flat B (X p)) :
    ∀ k p, r < p + k → 1 ≤ p → Module.Flat B (ker (f p)) := by
  intro k
  induction k with
  | zero =>
    intro p hp _
    have := house_zero_eq_zero_house_function_and_theta_polynomials p hp
    infer_instance
  | succ k ih =>
    intro p hp h1
    have := ih (p + 1) (by omega) (by omega)
    have := homogeneous_lift_valuation_coefficient_matrix_encoding p h1
    let g := (f p).codRestrict (ker (f (p + 1))) fun x => hex p ▸ mem_range_self (f p) x
    have hg : Function.Surjective g := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := (hex p ▸ hy : y ∈ range (f p))
      exact ⟨x, rfl⟩
    rw [← ker_codRestrict (ker (f (p + 1))) (f p) fun x => hex p ▸ mem_range_self (f p) x]
    exact kernel_of_surjective_flat_is_flat g hg

theorem flat_exact_sequence_universe_polymorphic : flat_exact_sequence_prop.{u} := by
  intro B _ X _ _ f r h0 hex house_zero_eq_zero_house_function_and_theta_polynomials homogeneous_lift_valuation_coefficient_matrix_encoding
  have := flat_kernel_exact_sequence f r hex house_zero_eq_zero_house_function_and_theta_polynomials homogeneous_lift_valuation_coefficient_matrix_encoding r 1 (by omega) le_rfl
  exact Module.Flat.of_linearEquiv
    ((LinearEquiv.ofInjective (f 0) h0).trans (LinearEquiv.ofEq _ _ (hex 0)))

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
