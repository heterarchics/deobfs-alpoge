module
public import Proofs.diophantine_approximation_witt

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.integral_over_ideal
open MvPolynomial
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)

def bounded_coeff_set {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def combine_evaluation_data {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) : (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def separable_polynomial_condition {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → poly_eval_via_split_hom c x ϑ a = 0 → ∀ k, ring_hom_from_pq c x (a.coeff k) = 0

def valuation_extension_condition_polynomial_eliminability {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (e : Φ) (c : γ → S) (T : Fin s → S) (Θ : S)
    (v : Φ → S) : Prop :=
  v e * poly_eval_via_split_hom c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.lattice_elem_from_scalars 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, ring_hom_from_pq c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * ring_hom_from_pq c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * ring_hom_from_pq c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.lattice_elem_from_scalars β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.lattice_elem_from_scalars (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def finite_dim_adjoin_property : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) →
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))) X.K

def existence_separable_polynomial_polynomial_eliminability : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ ι : Type) (c : γ → K) (x : ι → K),
  FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) K →
    ∃ (ϑ : K) (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic ∧ poly_eval_via_split_hom c x ϑ W = 0 ∧
      poly_eval_via_split_hom c x ϑ (Polynomial.derivative W) ≠ 0 ∧ separable_polynomial_condition c x ϑ W ∧
      ∀ y : K, ∃ q a, ring_hom_from_pq c x q ≠ 0 ∧ ring_hom_from_pq c x q * y = poly_eval_via_split_hom c x ϑ a

def ideal_preservation_property : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x → ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (bounded_coeff_set c) c' → ∀ f, ring_hom_from_pq c x f = 0 → ring_hom_from_pq c' x' f = 0

def valuation_transfer_property_polynomial_eliminability : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → separable_polynomial_condition c x ϑ W →
  poly_eval_via_split_hom c x ϑ W = 0 → (∀ f, ring_hom_from_pq c x dl * v f = poly_eval_via_split_hom c x ϑ (el f)) →
  (∀ f, ring_hom_from_pq c x f = 0 → ring_hom_from_pq c' x' f = 0) → IsUnit (ring_hom_from_pq c' x' dl) → poly_eval_via_split_hom c' x' Θ W = 0 →
  (∀ f, ring_hom_from_pq c' x' dl * v' f = poly_eval_via_split_hom c' x' Θ (el f)) →
    ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (bounded_coeff_set (combine_evaluation_data c x ϑ v)) (combine_evaluation_data c' x' Θ v')

def valuation_structure_transfer_polynomial_eliminability_3 : Prop := ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (e : Φ)
  (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S) (v' : Φ → S),
  ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (bounded_coeff_set (combine_evaluation_data c T ϑ v)) (combine_evaluation_data c' T' Θ v') → valuation_extension_condition_polynomial_eliminability 𝓜 e c T ϑ v →
    valuation_extension_condition_polynomial_eliminability 𝓜 e c' T' Θ v'

def non_independent_has_nonvanishing_derivative_polynomial_eliminability_3 : Prop := ∀ (κ K τ : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (x : τ → K),
  ¬ AlgebraicIndependent κ x → ∃ P : MvPolynomial τ κ, aeval x P = 0 ∧ ∃ i, aeval x (pderiv i P) ≠ 0

def denominator_clearing_property_polynomial_eliminability_3 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ τ : Type) (c : γ → K)
  (P : MvPolynomial τ (IntermediateField.adjoin ℚ (Set.range c))), ∃ (q : K) (P' : MvPolynomial (γ ⊕ τ) ℤ), q ≠ 0 ∧
    ∀ x : τ → K, ring_hom_from_pq c x P' = q * aeval x P ∧ ∀ i, ring_hom_from_pq c x (pderiv (.inr i) P') = q * aeval x (pderiv i P)

def implicit_function_height_bound : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    wronskian_determinant_diophantine_approximation_framework_2_2 X.D η ≠ 0 → wronskian_determinant_diophantine_approximation_framework_2_2 X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ,
      ring_hom_from_pq c (fun o => o.elim (η' i₀) η) P = 0 ∧
      ring_hom_from_pq c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      ring_hom_from_pq c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      wronskian_determinant_diophantine_approximation_framework_2_2 X.D η' * η' i₀ * ring_hom_from_pq c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(wronskian_determinant_diophantine_approximation_framework_2_2 X.D η * η i₀ * ring_hom_from_pq c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def matrix_permutation_nonsingular_polynomial_eliminability_3 : Prop := ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
  ∃ π : Equiv.Perm (Fin s), ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

def tree_existence_property : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), η root = X.T ∧ wronskian_determinant_diophantine_approximation_framework_2_2 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def model_existence_property : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2), 0 < X.s → ∀ (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ≠ 0) → ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ X.s Φ B') (ϑ : X.K)
      (v : Φ → X.K), implicit_function_property 𝓜 (bounded_coeff_set c) ∧ nondegeneracy_property 𝓜 (bounded_coeff_set c) ∧
        ring_hom_from_pq c X.T 𝓜.dl ≠ 0 ∧ poly_eval_via_split_hom c X.T ϑ 𝓜.W = 0 ∧
        (∀ f, ring_hom_from_pq c X.T 𝓜.dl * v f = poly_eval_via_split_hom c X.T ϑ (𝓜.el f)) ∧
        (∀ β', v (𝓜.lattice_elem_from_scalars β') * wronskian_determinant_diophantine_approximation_framework_2_2 X.D (v ∘ 𝓜.fr β') = 1) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def congruence_condition_b : Prop := non_independent_has_nonvanishing_derivative_polynomial_eliminability_3 → denominator_clearing_property_polynomial_eliminability_3 → implicit_function_height_bound

def implies_tree : Prop := matrix_permutation_nonsingular_polynomial_eliminability_3 → tree_existence_property

def transcendental_ratio_existence : Prop := finite_dim_adjoin_property → existence_separable_polynomial_polynomial_eliminability → ideal_preservation_property → valuation_transfer_property_polynomial_eliminability →
  valuation_structure_transfer_polynomial_eliminability_3 → implicit_function_height_bound → tree_existence_property → model_existence_property

def model_implies_conclusion : Prop := model_existence_property → diophantine_to_covering_implication

theorem main_theorem_polynomial_eliminability (finite : finite_dim_adjoin_property) (generator : existence_separable_polynomial_polynomial_eliminability) (free : ideal_preservation_property)
    (cover : valuation_transfer_property_polynomial_eliminability) (identities : valuation_structure_transfer_polynomial_eliminability_3) (separable : non_independent_has_nonvanishing_derivative_polynomial_eliminability_3)
    (integral : denominator_clearing_property_polynomial_eliminability_3) (std_index_map : matrix_permutation_nonsingular_polynomial_eliminability_3) (exchange : congruence_condition_b) (tree : implies_tree)
    (model : transcendental_ratio_existence) (gate : model_implies_conclusion) : diophantine_to_covering_implication :=
  gate (model finite generator free cover identities (exchange separable integral) (tree std_index_map))

end bounded_height_framework.V.integral_over_ideal
