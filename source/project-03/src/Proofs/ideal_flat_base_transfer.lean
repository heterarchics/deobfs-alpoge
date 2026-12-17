module
public import Proofs.ratio_subalgebra_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

def ideal_map_coefficient_transfer_valuation_ring_division_transfer_3 : Prop :=
  ∀ (B T ι : Type) [CommRing B] [CommRing T] [Algebra B T] [LinearOrder ι]
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ),
    hahn_series_homogeneous.nakayama_inductive_step (hahn_series_homogeneous.mult_by_variable_endomorphism 𝔞 (Unit →₀ T)) (hahn_series_homogeneous.homogeneous_component_submodule_tensor 𝔞 (Unit →₀ T)) q m →
      quotient_degree_condition (𝔞.map (MvPolynomial.map (algebraMap B T))) q m

def flat_base_change_preserves_property : Prop :=
  ∀ (B K ι T L : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing L] [Algebra B L] (y : ι → K) (j : T →ₐ[B] L), Function.Injective j →
    (∀ c, Module.Flat B (adjoin_subalgebra B y c)) → nonzero_divisor_tensor_condition B L y → nonzero_divisor_tensor_condition B T y

def nonvanishing_implies_property_valuation_ring_division_transfer : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K),
    (∀ a, y a ≠ 0) → nonzero_divisor_tensor_condition B T y → tensor_map_injective_valuation_ring_division_transfer B T y

def ring_hom_extension_property : Prop :=
  ∀ (B K ι T A : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing A] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι) (x : T →+* A) (e : adjoin_subalgebra B y o →+* A),
    tensor_map_injective_valuation_ring_division_transfer B T y → (∀ b, e (algebraMap B _ b) = x (algebraMap B T b)) →
      ∃ e' : ratio_subalgebra_descent_data_frobenius_lifting T (tensor_right_unit B T hy o) o →+* A, ∀ w, e' (algebraMap T _ w) = x w

def kernel_of_evaluation_characterization : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (c : ι), (∀ a, y a ≠ 0) → algebraically_independent_graded_localization_algebra B y →
    RingHom.ker (aeval (R := T) fun a =>
      (1 : T) ⊗ₜ[B] (⟨_, ratio_in_valuation_ring_graded_localization_algebra y a c⟩ : adjoin_subalgebra B y c)) =
        mapped_ideal_mv_poly B T y ⊔ Ideal.span {X c - 1}

def system_height_transfer : Prop :=
  ∀ (T ι : Type) [CommRing T] (𝔟 : Ideal (MvPolynomial ι T)) (c : ι) (d : ℕ)
    (G : MvPolynomial ι T), (∀ H ∈ 𝔟, ∀ m, homogeneousComponent m H ∈ 𝔟) → G.IsHomogeneous d →
    G ∈ 𝔟 ⊔ Ideal.span {X c - 1} → ∃ N : ℕ, X c ^ N * G ∈ 𝔟

def homogeneous_ideal_preserved_under_map : Prop :=
  ∀ (B T ι : Type) [CommRing B] [CommRing T] (φ : B →+* T) (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ H ∈ 𝔞, ∀ m, homogeneousComponent m H ∈ 𝔞) →
      ∀ H ∈ 𝔞.map (MvPolynomial.map φ), ∀ m, homogeneousComponent m H ∈ 𝔞.map (MvPolynomial.map φ)

def ideal_containment_property_valuation_ring_division_transfer : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι), algebraically_independent_graded_localization_algebra B y → tensor_map_injective_valuation_ring_division_transfer B T y →
      ideal_vanishing_condition (mapped_ideal_mv_poly B T y) (tensor_right_unit B T hy o)

def implication_chain_to_containment : Prop :=
  kernel_of_evaluation_characterization → system_height_transfer → homogeneous_ideal_preserved_under_map → ideal_containment_property_valuation_ring_division_transfer

def injectivity_of_base_change_map : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ), algebraically_independent_graded_localization_algebra B y →
    (∀ G : MvPolynomial ι T, G.IsHomogeneous m →
      aeval (fun a => (tensor_right_unit B T hy o a : T ⊗[B] normalized_weyl_element B y)) G = 0 →
        G ∈ mapped_ideal_mv_poly B T y) →
      Function.Injective ((graded_component_map_valuation_ring_division_transfer B y o m).baseChange T)

def range_characterization_and_unit_scaling : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ) (z : T ⊗[B] normalized_weyl_element B y),
    (z ∈ LinearMap.range ((graded_component_map_valuation_ring_division_transfer B y o m).baseChange T) ↔ ∃ G : MvPolynomial ι T,
      G.IsHomogeneous m ∧ aeval (fun a => (tensor_right_unit B T hy o a : T ⊗[B] normalized_weyl_element B y)) G = z) ∧
    (z ∈ LinearMap.range ((graded_component_map_valuation_ring_division_transfer B y o m).baseChange T) → ∀ c,
      (((tensor_right_unit B T hy o c)⁻¹ : (T ⊗[B] normalized_weyl_element B y)ˣ) : T ⊗[B] normalized_weyl_element B y) ^ m * z ∈
        ratio_subalgebra_descent_data_frobenius_lifting T (tensor_right_unit B T hy o) c)

def main_convergence_or_approximation_property : Prop :=
  ∀ (B K ι T L : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing L] [Algebra B L] [Fintype ι] [LinearOrder ι] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι)
    (n : ℕ) (j : T →ₐ[B] L) (e : adjoin_subalgebra B y o →+* L), Function.Injective j →
    (∀ b, e (algebraMap B _ b) = algebraMap B L b) → algebraically_independent_graded_localization_algebra B y →
    (∀ c, Module.Flat B (adjoin_subalgebra B y c)) → nonzero_divisor_tensor_condition B L y →
    (∀ q m, n ≤ m → quotient_degree_condition (mapped_ideal_mv_poly B T y) q m) → degree_preservation_with_transcendental B T hy o n

theorem main_theorem_derivation (h₁ : flat_base_change_preserves_property) (h₂ : nonvanishing_implies_property_valuation_ring_division_transfer) (h₃ : ring_hom_extension_property)
    (h₄ : ideal_containment_property_valuation_ring_division_transfer) (h₅ : injectivity_of_base_change_map) (h₆ : range_characterization_and_unit_scaling) (h₇ : homogeneous_preimage_property_descent_data_frobenius_lifting_3)
    (h₈ : ideal_membership_from_vanishing_descent_data_frobenius_lifting) : main_convergence_or_approximation_property := by
  intro B K ι T L _ _ _ _ _ _ _ _ _ y hy o n j e hj he hg hf hr boolean_component_weight
  have : Nonempty ι := ⟨o⟩
  have hc := h₂ B K ι T y hy (h₁ B K ι T L y j hj hf hr)
  have hx := h₄ B K ι T y hy o hg hc
  refine ⟨fun a b hab => ?_, hc, hx, boolean_component_weight, fun m hm =>
    ⟨h₅ B K ι T y hy o m hg (h₈ _ _ _ _ _ m hx (boolean_component_weight 0 m hm)), fun z =>
      ⟨fun hz => (h₆ B K ι T y hy o m z).1.2 (h₇ _ _ _ _ _ m hx (boolean_component_weight 1 m hm) z hz),
        (h₆ B K ι T y hy o m z).2⟩⟩⟩
  obtain ⟨e', coroot_commutes_with_other_e⟩ := h₃ B K ι T L y hy o j e hc fun b => by simp [he]
  refine hj ((coroot_commutes_with_other_e a).symm.trans (Eq.trans ?_ (coroot_commutes_with_other_e b)))
  exact congrArg e' (Subtype.ext hab)

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
