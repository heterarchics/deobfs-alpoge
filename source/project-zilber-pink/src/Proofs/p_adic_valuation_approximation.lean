import Proofs.uniform_diophantine_adjoint
import Proofs.graded_algebra_submonoids

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.diophantine_valuation_approximation
open Matrix Complex data_bundle_almost_complex_lattice_automorphic NumberField
open frobenius_lift_framework (rule_entry commutant_of_lie_element dvd_map graded_structure)
open uniform_diophantine_structural_data (good_function_structure_probabilistic_independence_bounds germ_data_structure theta_function_properties_trace_identities_and_valuation_bounds structure_morphism)

def has_relatively_compact_range {p : ℕ} (v : rule_entry p) : Prop := ∃ (_ : Fact p.Prime) (j : ℂ ≃+* ℂ_[p]), ∀ a, v.ν a = ‖j a‖
def arith_frob_at_existence : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (τ : L →+* ℂ) (σ : L ≃ₐ[K] L) (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime → ¬ (p : ℤ) ∣ discr L → Q.IsMaximal →
  Ideal.absNorm (Q.under (𝓞 K)) = p → IsArithFrobAt (𝓞 K) σ Q → ∃ v : rule_entry p, has_relatively_compact_range v ∧ (∀ a, v.σ (τ a) = τ (σ a)) ∧
    (∀ a : 𝓞 L, v.ν (τ a) < 1 ↔ a ∈ Q) ∧ ∀ (a : K) (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (τ (algebraMap K L a) - q) < ε
def existence_with_prime_r0 (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c c' : ℕ) (ζ : ℂ), 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : rule_entry p) y γ, has_relatively_compact_range v → theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → congruent_mod_n r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → good_function_structure_probabilistic_independence_bounds (S.C D) v y →
    (S.C D).is_Galois_equivariant_pair v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, germ_data_structure (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ dvd_map c p ∧ commutant_of_lie_element p (p ^ c') γ w δ
def existence_with_lie_condition (S : zeta_measure_structure) : Prop := dedekind_zeta_nonvanishing → ∀ D, Top.is_zero_or_monomial D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : vec_2 D.n ℤ) (B : ℕ), theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → D.good_sequence_properties U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B →
  (∀ i, |t i| ≤ B) → cast_vec_int_to_rat t ∈ U → (∀ a ∈ U, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ a = 0) →
  (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ k₁ ≤ c' * Module.finrank ℚ k ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : rule_entry p) γ, has_relatively_compact_range v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).is_Galois_equivariant_pair v.σ y y γ → congruent_mod_n r₀ (γ r₀) 1 → structure_morphism r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, germ_data_structure (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ dvd_map c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        frobenius_lift_framework.Sub p E U t y x γ w 𝔱
theorem main_claim_from_hypothesis {S : zeta_measure_structure} (h : uniform_diophantine_structural_data.existence_with_prime_r0 S) : existence_with_prime_r0 S := fun D s r₀ _ hr =>
  let ⟨c, c', ζ, a, b, f⟩ := h D s r₀ hr
  ⟨c, c', ζ, a, b, fun p v y γ _ => f p v y γ⟩

variable {n l : ℕ} (H : graded_structure n l) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure l) {R : Type} [CommRing R] (A : Subring R) (ϖ : Rˣ)
def parameter_conditions (μ : Fin l → ℤ) (b : sq_matrix n R) : Prop := ∃ k ∈ algebraic_group_decomposition.G H Λ A, ∃ k' ∈ algebraic_group_decomposition.G H Λ A, b = k * H.nat_poly_bound_growth_bound_predicates μ ϖ * k'
def def_null_condition (ν : Fin l → ℤ) (k : sq_matrix n R) : Prop := k ∈ algebraic_group_decomposition.G H Λ A ∧ H.nat_poly_bound_growth_bound_predicates (-ν) ϖ * k * H.nat_poly_bound_growth_bound_predicates ν ϖ ∈ algebraic_group_decomposition.G H Λ A
def factorization_via_weight_shift : Prop := algebraic_group_decomposition.holds_free_lattice_evaluation fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, algebraic_group_decomposition.discrete_valuation_ring_with_uniformizer O ϖ → algebraic_group_decomposition.base_change_data c O.toSubring →
  ∀ μ ν b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → parameter_conditions H Λ O.toSubring ϖ μ b →
    parameter_conditions H Λ O.toSubring ϖ μ (H.nat_poly_bound_growth_bound_predicates (-ν) ϖ * b * H.nat_poly_bound_growth_bound_predicates ν ϖ) → ∃ μ' k₀ k k',
      (∃ w ∈ algebraic_group_decomposition.G H Λ O.toSubring, ∀ u, w * H.nat_poly_bound_growth_bound_predicates μ u = H.nat_poly_bound_growth_bound_predicates μ' u * w) ∧ def_null_condition H Λ O.toSubring ϖ ν k₀ ∧
      def_null_condition H Λ O.toSubring ϖ (ν + μ') k ∧ def_null_condition H Λ O.toSubring ϖ ν k' ∧ b = k₀ * k * H.nat_poly_bound_growth_bound_predicates μ' ϖ * k'
def local_matrix_polynomial_property : Prop := algebraic_group_decomposition.holds_free_lattice_evaluation fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O →
  algebraic_group_decomposition.base_change_data c O.toSubring → ∀ ν k, def_null_condition H Λ O.toSubring ϖ ν k → ∃ B : sq_matrix _ (Polynomial F),
    (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ B.map (Polynomial.eval 1) ∈ algebraic_group_decomposition.T H O.toSubring ∧
    def_null_condition H Λ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) ν B

end almost_complex_lattice_automorphic.diophantine_valuation_approximation
