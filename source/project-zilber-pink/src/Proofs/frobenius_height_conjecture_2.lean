import Proofs.uniform_diophantine_adjoint
import Proofs.integral_patching_fixed_points
import Proofs.graded_algebra_submonoids
import Proofs.frobenius_height_conjectures

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E
open Matrix Complex NumberField Filter Topology
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling Eqv OpSubgroupStructure)
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero exists_good_decomposition_basis_existence_decomposition bounded_element_approximation definable_by_bounded_degree_polynomials refined_local_solution_data paired_relation_structure bounded_integral_element_conjecture_hypothesis_coercions)
abbrev vector_field_and_frame_conditions := IntermediateField ℚ ℂ

variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility)
def rep_pair_admissibility (k : vector_field_and_frame_conditions) (y : vec_2 D.n ℝ) (u : ℕ → sq_matrix D.n ℤ) : Prop := ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) ∧ C.is_Galois_equivariant_pair σ y y u
def is_constructible_curve (D : data_bundle_almost_complex_lattice_automorphic) : Prop := ∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe a = 0) → a = 0
def boolean_formula (D : data_bundle_almost_complex_lattice_automorphic) : Prop := irreducibility_and_nonzero D ∧ exists_good_decomposition_basis_existence_decomposition D ∧ bounded_element_approximation D
variable (S : zeta_measure_structure)

def existence_of_c_n : Prop := ∀ D, Top.is_zero_or_monomial D → ∃ c : ℕ, ∀ y k η, (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin D.n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).is_Galois_equivariant_pair σ y y u → congruent_mod_n N (u N) 1
def reduction_existence : Prop := ∀ D₁ : data_bundle_almost_complex_lattice_automorphic, irreducibility_and_nonzero D₁ → (¬ ∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure D₁.L D₁.y₀ g m)) →
  ∃ (D : data_bundle_almost_complex_lattice_automorphic) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ) (X : ℕ), Top.good_subspace_with_prime_rank D (LinearMap.range ι.mulVecLin) ∧ boolean_formula D ∧ theta_functoriality D₁ D ι 1 X
def homomorphism_degree_bound : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) α, D.Hom D' α → ∃ c : ℕ, ∀ y k η, (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (S.C D').monotone_predicate_le k' (integrality_conditions_main α y) ∧
    (S.C D').bounded_growth_embeddings k' (integrality_conditions_main α y) ((Module.finrank ℚ k + η + 2) ^ c)
def minimal_subspace_transfer : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y, Minimal (fun V => D.stewart_theorem_identity V y ∧ V ≠ ⊥) U → ∃ (D₁ : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin D₁.n) ℤ),
  irreducibility_and_nonzero D₁ ∧ Lie.embedding_data_automorphic_transfer_framework D.L D₁.L φ ∧ (∀ x, cast_vec_int_to_rat x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) ∧ ad D.L ℝ (y - Lie.delta_to_real_matrix φ *ᵥ D₁.y₀) * Lie.delta_to_real_matrix φ = 0 ∧
    ∀ k, (S.C D).monotone_predicate_le k y → ∃ k', k ≤ k' ∧ (S.C D₁).monotone_predicate_le k' D₁.y₀ ∧ ∀ σ u u₁, (∀ a ∈ k', σ a = a) → (S.C D).is_Galois_equivariant_pair σ y y u →
      (S.C D₁).is_Galois_equivariant_pair σ D₁.y₀ D₁.y₀ u₁ → ∀ N, 0 < N → congruent_mod_n N (u N * φ) (φ * u₁ N)
def domain_transfer_to : Prop := ∀ D₀ : data_bundle_almost_complex_lattice_automorphic, irreducibility_and_nonzero D₀ → ∀ f, ∃ c : ℕ, ∀ (F : vector_field_and_frame_conditions) [NumberField F] [IsTotallyReal F] (j : sq_matrix D₀.n ℚ → F),
  Module.finrank ℚ F ≤ f → j 1 = 1 → (∀ a ∈ W.commutant_of_lie_element D₀, ∀ b ∈ W.commutant_of_lie_element D₀, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) →
  ∃ (D : data_bundle_almost_complex_lattice_automorphic) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (ω : F →+* sq_matrix D.n ℚ), irreducibility_and_nonzero D ∧ D.n ≤ c ∧ theta_functoriality D₀ D ι 1 X ∧
    X ≤ ((discr F).natAbs + 2) ^ c ∧ Set.range ω = W.commutant_of_lie_element D ∧ (∀ a ∈ W.commutant_of_lie_element D₀, ι * a = ω (j a) * ι) ∧
    Set.range cast_vec_int_to_rat = (Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : vec_2 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ cast_vec_int_to_rat x} : Set (vec_2 D.n ℚ))
def good_element_structure_valuation_integral_closure_convergence (D : data_bundle_almost_complex_lattice_automorphic) (M w : ℕ) {r : ℕ} (z : vec_2 D.n ℝ → Fin r → ℂ) (Δ : ℕ) : Prop :=
  (∀ y ∈ D.X, ∀ y' ∈ D.X, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (z y) (z y') → ∃ γ ∈ D.tag_of M, y' = multiplicative_action_instance γ y) ∧
  (∀ M' k f, 0 < M' → D.symplectic_change_of_basis M' (w * k) f → ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) ∧ ∀ y ∈ D.X, P.eval₂ (MvPolynomial.eval (z y)) (f y) = 0) ∧
  ∀ k m (f : Fin m → vec_2 D.n ℝ → ℂ), (∀ i, D.symplectic_change_of_basis M k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
    m ≤ Δ * (k + 1) ^ good_dim D.L D.y₀
def construction_condition : Prop := ∀ D₀, boolean_formula D₀ → ∀ n, ∃ (c : ℕ) (r : data_bundle_almost_complex_lattice_automorphic → ℕ → ℕ)
  (z : ∀ D M, vec_2 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, w + r D M ≤ (X + 2) ^ c ∧ good_element_structure_valuation_integral_closure_convergence D M w (z D M) ((X + 2) ^ c) ∧ definable_by_bounded_degree_polynomials D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, refined_local_solution_data D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', irreducibility_and_nonzero D' → theta_functoriality D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((X + Real.log N + 2) ^ c) d ∧ ∀ α, theta_functoriality D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.smooth_decay_condition j ∧ paired_relation_structure D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (integrality_conditions_main α y)) (z D' M')

def congruence_subgroup_bound : Prop := ∀ (n l : ℕ) [Fact l.Prime], ∃ c : ℕ, ∀ (G : Type) [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l])
  (ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l]) (G₂ : Subgroup G) (s : G), G₂.Normal → (∃ g ∈ G₂, ξ (ϱ (s * g)) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
    (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧ ∀ g ∈ N, ξ (ϱ (s * g₁ * g)) ≠ 0

section
variable {𝔤 𝔰 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔰] [LieAlgebra ℂ 𝔰] (f : 𝔰 →ₗ⁅ℂ⁆ 𝔤)
def commute_int_cast_ad : Submodule ℂ 𝔤 := ⨅ y : 𝔰, LinearMap.ker (LieAlgebra.ad ℂ 𝔤 (f y))
def fiber_image_set_finite_branch_covering {r : ℕ} (e : Fin r → 𝔤) (𝓜 : Set 𝔤) : Set (Fin r → ℤ) := {μ | ∃ x ∈ 𝓜, ∀ i, ⁅x, e i⁆ = μ i • e i}
end
def main_lie_classification_prop : Prop := Lie.universal_frame_implication fun {𝔤 _ _ H _} b => Lie.universal_frame_implication fun {𝔰 _ _ H' _} b' => ∀ (f : 𝔰 →ₗ⁅ℂ⁆ 𝔤) (𝓜 : Set 𝔤), f ≠ 0 →
  H'.map f ≤ H → (∀ x ∈ 𝓜, x ∈ H ∧ LieAlgebra.ad ℂ 𝔤 x ^ 3 = LieAlgebra.ad ℂ 𝔤 x ∧ x ∈ f.range.normalizer) →
  (∃ x ∈ 𝓜, x ∉ commute_int_cast_ad f) → ¬ Lie.Ab b'.A (fiber_image_set_finite_branch_covering (fun i => f (b'.e i)) 𝓜) →
  b.A.IsSymm ∧ 4 ≤ Module.finrank ℂ H' ∧ H ≤ f.range.normalizer ∧
    (∀ y, (∀ x ∈ H', ⁅f x, y⁆ = 0) → y ∈ f.range.toSubmodule ⊔ commute_int_cast_ad f) ∧ ∃ μ ∈ 𝓜, ∃ ν ∈ H, Lie.span_implies ν = ⊤ ∧
      Module.finrank ℂ ↥(commute_int_cast_ad f ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 μ) 1) <
        Module.finrank ℂ ↥(f.range.toSubmodule ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 μ) 1) ∧
      ((μ ∈ f.range ∧ Lie.span_implies ((2 : ℂ)⁻¹ • ν) = f.range.toSubmodule ⊔ commute_int_cast_ad f) ∨
        (LinearMap.ker (LieAlgebra.ad ℂ 𝔤 ν) = f.range.toSubmodule ⊔ H.toSubmodule ∧ Module.finrank ℂ H ≤ 7))

section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def approx_pair_polynomial_approximation_bounds_2 (ε : ℝ) (A B : sq_matrix n ℚ_[l]) : Prop := ∀ i j, ‖(A - B) i j‖ < ε
def theta_linear_map (α : sq_matrix n ℚ) : sq_matrix n ℚ_[l] := α.map Rat.cast
end
def submodule_extension_structure (D : data_bundle_almost_complex_lattice_automorphic) (l M : ℕ) : Set (sq_matrix D.n ℚ) := {α | D.Hom D α ∧ (∃ j, is_clearable_by_scaling (l ^ j) α) ∧ Eqv l M α 1}
def p_adic_approximation_property_frobenius_height_conjectures_2 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime], ∀ Γ ≤ D.tag_of 3,
  (∀ x, ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = map_int_to_rat γ.1 - 1}) → ∃ ε > 0, ∀ g : sq_matrix D.n ℚ_[l], Lie.is_good_transform D.L g →
    approx_pair_polynomial_approximation_bounds_2 ε g 1 → ∀ ε' > 0, ∃ γ ∈ Γ, approx_pair_polynomial_approximation_bounds_2 ε' (theta_linear_map (map_int_to_rat γ.1)) g
def separable_minpoly_factorization : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime] (M : ℕ) (s : sq_matrix D.n ℚ_[l]) (a : vec_2 D.n ℚ_[l]), 0 < M → M.Coprime l →
  Lie.is_good_transform D.L s → (minpoly ℚ_[l] (ad D.L ℚ_[l] a)).Separable → (∀ b, ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧
    ∀ b', ad D.L ℚ_[l] a *ᵥ b' = 0 → ad D.L ℚ_[l] b *ᵥ b' = 0) → ∀ ε > 0, ∃ τ ∈ submodule_extension_structure D l M, ∃ (j : ℕ) (v v' : sq_matrix D.n ℚ_[l]),
      0 < j ∧ (∃ x ∈ D.X, integrality_conditions_main τ x = x) ∧ Lie.is_good_transform D.L v ∧ Lie.is_good_transform D.L v' ∧ approx_pair_polynomial_approximation_bounds_2 ε v 1 ∧ approx_pair_polynomial_approximation_bounds_2 ε v' 1 ∧ theta_linear_map τ * v = v * s ^ j * v' ∧
        s * v' = v' * s
def nilpotent_exp_approximation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime] (M : ℕ) (Z : vec_2 D.n ℚ_[l]), is_constructible_curve D → 0 < M → M.Coprime l →
  IsNilpotent (ad D.L ℚ_[l] Z) → ∀ ε > 0, ∃ α ∈ submodule_extension_structure D l M, approx_pair_polynomial_approximation_bounds_2 ε (theta_linear_map α) (IsNilpotent.exp (ad D.L ℚ_[l] Z))

def bounded_conjugation_property : Prop := algebraic_group_decomposition.holds_free_lattice_evaluation fun {n _} H _ _ => ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) ϖ, algebraic_group_decomposition.discrete_valuation_ring_with_uniformizer O ϖ →
  ∃ c : ℕ, ∀ Δ ≤ algebraic_group_decomposition.G H ⊤ (⊤ : Subring K), (∀ g ∈ Δ, g⁻¹ ∈ Δ) → (∃ j : ℕ, ∀ g ∈ Δ, ∀ a b, ϖ.1 ^ j * g a b ∈ O) →
    ∃ h ∈ algebraic_group_decomposition.U H (⊤ : Subring K) Set.univ, ∀ g ∈ Δ, ∀ a b, ϖ.1 ^ c * (h⁻¹ * g * h : sq_matrix n K) a b ∈ O

def discriminant_log_bound_frobenius_height_conjectures : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y k η, (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → ∃ (k₀ : vector_field_and_frame_conditions) (_ : NumberField k₀),
  k₀ ≤ k ∧ (S.C D).monotone_predicate_le k₀ y ∧ (S.C D).bounded_growth_embeddings k₀ y (Module.finrank ℚ k * η) ∧
    Real.log |(discr k₀ : ℝ)| ≤ (Module.finrank ℚ k + η + 2) ^ c
def commutant_of_lie_element (D : data_bundle_almost_complex_lattice_automorphic) (U : nat_le_mul_class D.n) (z : sq_matrix D.n ℤ) : Prop := ∀ a, cast_vec_int_to_rat a ∈ U → cast_vec_int_to_rat (z *ᵥ a) ∈ U ∧
  ∀ b, cast_vec_int_to_rat b ∈ U → z *ᵥ ad D.L ℤ a *ᵥ b = ad D.L ℤ a *ᵥ z *ᵥ b
def base_data_existence_prop : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y k η, (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ p (v : rule_entry p), ¬ p ∣ r → (∀ a ∈ k, v.σ a = a) → uniform_diophantine_structural_data.good_function_structure_probabilistic_independence_bounds (S.C D) v y
def def_conjecture_hypothesis_coercions_4 : Prop := ∀ D, boolean_formula D → ∃ c : ℕ, ∀ x δ N, D.Hom D δ → is_clearable_by_scaling N δ → x ∈ D.X → (∀ y ∈ D.X, integrality_conditions_main δ y = y ↔ y = x) →
  ∃ k, (S.C D).monotone_predicate_le k x ∧ Module.finrank ℚ k ≤ (N + 2) ^ c ∧ (S.C D).bounded_growth_embeddings k x ((N + 2) ^ c)
def transfer_relation_at_N (D : data_bundle_almost_complex_lattice_automorphic) (U : nat_le_mul_class D.n) : Prop := ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U ⊔ D.exists_commute U
def root_data_structure (D : data_bundle_almost_complex_lattice_automorphic) (V : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (x : vec_2 D.n ℝ) : Prop :=
  cast_vec_int_to_rat t ∈ V ∧ ∀ a ∈ V, ad D.L ℚ a *ᵥ cast_vec_int_to_rat t = 0 → ad D.L ℝ x *ᵥ int_to_rat_coe a = 0
def real_field_extension_bound : Prop := ∀ D, boolean_formula D → ∃ c : ℕ, ∀ y k η U t x (B : ℕ), (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → D.stewart_theorem_identity U y →
  D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → transfer_relation_at_N D U → x ∈ D.shifted_set (D.exists_commute U) y → root_data_structure D (D.exists_commute U) t x → |t ⬝ᵥ transpose_relation D.L ℤ *ᵥ t| ≤ B →
  let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ k', k ≤ k' ∧ (Module.finrank ℚ k' : ℝ) ≤ X ∧ (S.C D).monotone_predicate_le k' x ∧ (S.C D).bounded_growth_embeddings k' x X ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) →
    (S.C D).is_Galois_equivariant_pair σ y y u → (S.C D).is_Galois_equivariant_pair σ x x u' → ∀ N : ℕ, 0 < N → ∀ a, cast_vec_int_to_rat a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i

def bounded_norm_at_origin_property : Prop := ∀ D, Top.is_zero_or_monomial D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧
  ∀ p (v : rule_entry p) y γ, uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → congruent_mod_n r₀ (γ r₀) 1 → c < p → v.σ ζ = ζ →
  uniform_diophantine_structural_data.good_function_structure_probabilistic_independence_bounds (S.C D) v y → (S.C D).is_Galois_equivariant_pair v.σ y y γ → ∀ l : ℕ, l.Prime → ∃ (e q : ℕ) (w : ℕ → gl_int D.n) (δ η : sq_matrix D.n ℚ),
    0 < e ∧ q ≤ p ^ c ∧ (l ∣ q → l = p) ∧
    D.Hom D η ∧ (∃ x ∈ D.X, integrality_conditions_main η x = x) ∧ (∃ j, is_clearable_by_scaling (q * p ^ j) η) ∧ IsIntegral ℤ ((q : ℚ) • η) ∧ δ ∈ Algebra.adjoin ℚ {η} ∧ (minpoly ℚ η).Separable ∧
    (∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℚ, (∀ i : ℕ, MvPolynomial.eval (fun a => (δ ^ i) a.1 a.2) Q = 0) →
      MvPolynomial.eval (fun a => η a.1 a.2) Q = 0) ∧
    ∀ M, OpSubgroupStructure p M → w M ∈ D.tag_of 3 ∧ (∀ M', OpSubgroupStructure p M' → M ∣ M' → congruent_mod_n M (w M).1 (w M').1) ∧
      Eqv p M (map_int_to_rat (w M).1 * δ) (map_int_to_rat (γ M ^ e * (w M).1))
def valuation_det_bounds (D : data_bundle_almost_complex_lattice_automorphic) (U : nat_le_mul_class D.n) (y : vec_2 D.n ℝ) : Prop := D.stewart_theorem_identity U y ∧ U ≤ D.minimal_sub_object y ∧
  ∀ U' ≤ U, U' ≠ ⊥ → ∀ (g : ℕ) (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.matrix_over g ℚ) τ, ¬ Real D U' ρ y τ
def vanishing_limit_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y k U, (S.C D).monotone_predicate_le k y → valuation_det_bounds D U y → ∀ l (v : rule_entry l) (e : sq_matrix D.n ℂ) (Z : vec_2 D.n ℂ),
  e * e = e → (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) → (∀ z, commutant_of_lie_element D ⊤ z → ∃ t : ℂ, e * z.map (Int.cast : ℤ → ℂ) = t • e) →
  Z ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie U : Set (vec_2 D.n ℝ))) → (e * ad D.L ℂ Z) ^ 3 = 0 →
  ∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℂ, (∀ u, rep_pair_admissibility (S.C D) k y u → Tendsto (fun j => v.ν (MvPolynomial.eval
    (fun i => (e * (u (l ^ j)).map (Int.cast : ℤ → ℂ)) i.1 i.2) Q)) atTop (𝓝 0)) →
    MvPolynomial.eval (fun i => (e * D.e2 Z) i.1 i.2) Q = 0
def congruence_sequence_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y k U, (S.C D).monotone_predicate_le k y → valuation_det_bounds D U y → ∀ l : ℕ, l.Prime → ∀ e : ℕ → sq_matrix D.n ℤ,
  (∀ j, commutant_of_lie_element D U (e j) ∧ congruent_mod_n (l ^ j) (e (j + 1)) (e j) ∧ ∀ z, commutant_of_lie_element D U z → ∃ t : ℤ, ∀ a, cast_vec_int_to_rat a ∈ U →
    ∀ i, (l : ℤ) ^ j ∣ (e j *ᵥ (z *ᵥ a - t • a)) i) →
  ∃ m : ℕ, ∀ j ≥ m, ∀ a, cast_vec_int_to_rat a ∈ U → ∃ u, rep_pair_admissibility (S.C D) k y u ∧ ∀ b, cast_vec_int_to_rat b ∈ U →
    ∀ i, (l : ℤ) ^ (2 * j - m) ∣ (e (2 * j) *ᵥ (u (l ^ (2 * j)) - 1 - (l : ℤ) ^ j • ad D.L ℤ a) *ᵥ b) i
def definition_coefficient_bounds_4 : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y k η U, (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → valuation_det_bounds D U y →
  ∃ N, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
structure Ext : Prop where
  fr : self_referential_property ∧ def_integral_approximation_bound ∧ master_axioms ∧ approximate_eigenvector_condition ∧ bounded_lattice_approximation ∧ lie_lattice_transfer_property_matrix_quadratic_form_bounds ∧ homomorphism_compatibility ∧ ring_homomorphism_properties
  lie : Lie.main_structural_properties ∧ Lie.coefficient_integral_formula ∧ Lie.m_def_14 ∧ Lie.auxiliary_system_transfer ∧ Lie.coefficient_valuation_transfer ∧ Lie.function_growth_property ∧ Lie.m_property ∧ Lie.main_inductive_step_property ∧ Lie.prop_canonical_bound ∧ main_lie_classification_prop ∧ domain_transfer_to
  ite_choice : reduction_existence ∧ homomorphism_degree_bound S ∧ minimal_subspace_transfer S ∧ Top.step_5_property
  span_of_algebra_map_image : uniform_diophantine_structural_data.prime_existence_in_cover ∧ uniform_diophantine_structural_data.existence_with_prime_r0 S ∧ uniform_diophantine_structural_data.existence_with_lie_condition S ∧ uniform_diophantine_structural_data.unipotent_approximation_property S ∧ uniform_diophantine_structural_data.valuation_subring_condition_uniform_diophantine_structural_data S ∧ existence_of_c_n S
  w : construction_condition S ∧ W.derivation_galois_valuation_integrality
def ext_implies_property_a : Prop := dedekind_zeta_nonvanishing → uniform_diophantine_structural_data.existence_with_prime_r0 S → bounded_norm_at_origin_property S
def main_implication_2_frobenius_height_conjectures : Prop := Ext S → arc_relation_property → quotient_ker_one_minus_sigma_mod_range → determinant_action_invariance → p_adic_approximation_property_frobenius_height_conjectures_2 → separable_minpoly_factorization → nilpotent_exp_approximation → bounded_conjugation_property → discriminant_log_bound_frobenius_height_conjectures S → base_data_existence_prop S → def_conjecture_hypothesis_coercions_4 S → vanishing_limit_property S
def predicate_a_implies_predicate_b : Prop := Ext S → quotient_ker_one_minus_sigma_mod_range → real_field_extension_bound S
def main_implication_4_frobenius_height_conjectures : Prop := Ext S → vanishing_limit_property S → congruence_sequence_property S
def main_implication_5_frobenius_height_conjectures : Prop := Ext S → dedekind_zeta_nonvanishing → arc_relation_property → frobenius_twist_conjugation → quotient_ker_one_minus_sigma_mod_range → determinant_action_invariance → congruence_subgroup_bound → hypotheses_implies_contradiction → nilpotent_exp_approximation → discriminant_log_bound_frobenius_height_conjectures S → base_data_existence_prop S → def_conjecture_hypothesis_coercions_4 S → real_field_extension_bound S →
  bounded_norm_at_origin_property S → vanishing_limit_property S → congruence_sequence_property S → definition_coefficient_bounds_4 S
end almost_complex_lattice_automorphic.E
