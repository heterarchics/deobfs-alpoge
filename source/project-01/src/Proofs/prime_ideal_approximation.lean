import Proofs.algebraic_dependence_transfer_4
import Proofs.bertini_kolmogorov_ideals

noncomputable section

open MvPolynomial IsLocalRing derivation_frame_existence IntermediateField ideal_saturation_main_theorems.B ideal_saturation_main_theorems.good_ideal_structure_2

namespace ideal_saturation_main_theorems.D

def witt_vector_algebra_map {N : ℕ} {A : Type} [CommRing A] [IsLocalRing A] (J : Ideal (exponential_map_posdef N A)) : Ideal (exponential_map_posdef N A) :=
  (saturation_2 (J.map (map (residue A)))).comap (map (residue A))

def inductive_hypothesis_scheme_main_implication_chain_4 (Q : ∀ (N _n _d _a _b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (exponential_map_posdef N K))
    (_ : Ideal (exponential_map_posdef N O)), Prop) : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K)
  (I : Ideal (exponential_map_posdef N K)), entropy_axioms_full n d a b I → good_ideal_structure n (I.comap (map O.subtype)) → Q N n d a b K O I (I.comap (map O.subtype))

def homogeneous_span_and_approximation : Prop := ∀ (N m : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (I : Ideal (exponential_map_posdef N K)),
  (∃ G : Fin (bounded_multi_indices N m).card → exponential_map_posdef N O, ∀ f, f ∈ Submodule.span O (Set.range G) ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous m) ∧
    ∀ f : exponential_map_posdef N K, f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : exponential_map_posdef N O), f₀.IsHomogeneous m ∧ f - C c * map O.subtype f₀ ∈ I ∧
      ∀ g : exponential_map_posdef N O, map O.subtype g ∈ I → g.IsHomogeneous m → map (residue O) g ≠ map (residue O) f₀

def prime_ideal_approximation_property_main_implication_chain_4 : Prop := inductive_hypothesis_scheme_main_implication_chain_4 fun N _ _ _ _ K _ O I J => I.IsPrime ∧ (witt_vector_algebra_map J).IsPrime ∧ (∀ l, X l ∉ witt_vector_algebra_map J) ∧ ∃ e,
  ∀ (f : exponential_map_posdef N K) (m : ℕ), e ≤ m → f.IsHomogeneous m → f ∉ I → ∃ (c : K) (f₀ : exponential_map_posdef N O), f₀.IsHomogeneous m ∧
    f₀ ∉ witt_vector_algebra_map J ∧ f - C c * map O.subtype f₀ ∈ I

def system_compactness_condition : Prop := ∀ (N : ℕ) (A k : Type) [CommRing A] [IsLocalRing A] [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 →
  ∃ (k' : Type) (_ : Field k') (φ' : ResidueField A →+* k') (x' : Fin N → k'), x' ≠ 0 ∧ ∀ (f : exponential_map_posdef N A) (m : ℕ),
    f.IsHomogeneous m → eval₂ φ x f = 0 → eval₂ (φ'.comp (residue A)) x' f = 0

def span_implies_generating_set_property : Prop := W.degree_transfer_property_ideal_theory_main fun D N n _ _ O J => ∀ (q : ℕ) (G : Fin q → exponential_map_posdef N O),
  (∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D) → frobenius_energy_measure (N - (n + 1)) G ∧
    ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) x, is_pull_family (gen G) (φ.comp (residue O)) x → is_pull_family J (φ.comp (residue O)) x

def ideal_generation_from_finite_set_main_implication_chain_4_2 : Prop := ∀ (N n : ℕ) (k J : Type) [Field k] [Fintype J] (I : Ideal (exponential_map_posdef N k)) (G : J → exponential_map_posdef N k), good_ideal_structure n I →
  (∀ j, G j ∈ I) → frobenius_energy_measure (N - (n + 1)) G → (∀ (k' : Type) [Field k'] (φ : k →+* k') x, is_pull_family (gen G) φ x → is_pull_family I φ x) →
    strong_effective_nullstellensatz_c (N - (n + 1)) G ∧ saturation_2 (gen G) = saturation_2 I

def radical_ideal_recovery : Prop := inductive_hypothesis_scheme_main_implication_chain_4 fun N _ _ _ _ _ _ O _ J => ∀ (q D : ℕ) (G : Fin q → exponential_map_posdef N O),
  (∀ j, G j ∈ J ∧ (G j).IsHomogeneous D) → saturation_2 (gen (span_2 (residue O) G)) = saturation_2 (J.map (map (residue O))) → saturation_2 (gen G) = J

def existence_of_bezout_certificate : Prop := inductive_hypothesis_scheme_main_implication_chain_4 fun N n d a b _ _ O _ J => ∀ (q : ℕ) (G : Fin q → exponential_map_posdef N O),
  (∀ j, (G j).IsHomogeneous d) → frobenius_energy_measure (N - (n + 1)) G → saturation_2 (gen G) = J → ∃ e γ, exists_good_kahler_form n a b e J γ

def uniform_degree_bound_existence : Prop := ∀ N d : ℕ, ∃ D, ∀ (n a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (exponential_map_posdef N K)),
  entropy_axioms_full n d a b I → entropy_axioms_full n D a b I ∧ ∀ O : ValuationSubring K, good_ideal_up_to_gal n O I → well_behaved_after_move n D a b O I

def rational_parametrization_with_matrix_identity : Prop := ∀ s N c d : ℕ, ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (column_degree_d_exponent_finset s N d) ℚ)
  (a : column_degree_d_exponent_finset s N d → MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ column_degree_d_exponent_finset s N d) ℚ), good_dense_structure a ψ (pair_of_dyadic_invertible_matrices N 1) ∧
    ∀ (K : Type) [Field K] [CharZero K] (y : column_degree_d_exponent_finset s N d → K), (∀ O, good_basis_data ψ O y ↔ ramification_condition_ramification_uniformization c d O (reconstruct_from_coefficients_ideal_saturation_main_theorems y)) ∧ ∀ γ,
      reconstruct_from_coefficients_ideal_saturation_main_theorems (eval_sum_elim_poly a γ y) = C (γ (.inr (0, 0))) * matrix_substitution_polynomial (Matrix.of fun i j => γ (.inl (i, j))) (reconstruct_from_coefficients_ideal_saturation_main_theorems y)

def bounded_gl_orbit_property : Prop := ∀ (s N d p : ℕ) (E : Type) [Field E] [CharZero E] (x : column_degree_d_exponent_finset s N d → E) (τ : Fin p → E)
  (g : GL (Fin N) (AlgebraicClosure E)) (u₀ : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ) (w : Fin p → MvPolynomial (column_degree_d_exponent_finset s N d) ℚ),
  adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, main_arithmetic_geometry_results (algebraMap E (AlgebraicClosure E) ∘ τ) ((matrix_substitution_polynomial g.val (map (algebraMap E _) (reconstruct_from_coefficients_ideal_saturation_main_theorems x))).coeff α)) →
    ∃ u : MvPolynomial (column_degree_d_exponent_finset s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : Fin p → Ω),
      ∃ c : Finset (approximate_eigen_valuation s N Ω), ∀ y, weight_data_structure_analytic_structural_axioms x y → aeval y (u * u₀) ≠ 0 → (∀ a, v a = aeval y (w a) / aeval y u₀) →
        ∃ h : GL (Fin N) Ω, matrix_substitution_polynomial h.val (reconstruct_from_coefficients_ideal_saturation_main_theorems y) ∈ c

def vanishing_to_gl_transform (a b : ℕ) : Prop := ∀ (s N n d t : ℕ) (E : Type) [Field E] [CharZero E] (x : column_degree_d_exponent_finset s N d → E)
  (ψ : Fin t → MvPolynomial (column_degree_d_exponent_finset s N d) ℚ), adjoin ℚ (Set.range x) = ⊤ → good_polynomial_structure_ideal_saturation_main_theorems n d a b (reconstruct_from_coefficients_ideal_saturation_main_theorems x) →
  (∀ O, good_basis_data ψ O x → ramification_condition_ramification_uniformization (N - (n + 1)) d O (reconstruct_from_coefficients_ideal_saturation_main_theorems x)) → ∃ (p : ℕ) (τ : Fin p → E) (g : GL (Fin N) (AlgebraicClosure E)),
    height_bound_condition_main_implication_chain_4 x ψ τ ∧
      ∀ α, main_arithmetic_geometry_results (algebraMap E (AlgebraicClosure E) ∘ τ) ((matrix_substitution_polynomial g.val (map (algebraMap E _) (reconstruct_from_coefficients_ideal_saturation_main_theorems x))).coeff α)

def valuation_scaled_gl_equivalence {s N : ℕ} {K : Type} [Field K] (n d a b : ℕ) (T : Finset K) (F : approximate_eigen_valuation s N K) : Prop := good_polynomial_structure_ideal_saturation_main_theorems n d a b F ∧
  ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ (u : Kˣ) (g : GL (Fin N) K), normalized_and_determined n d a b O (C (u : K) * matrix_substitution_polynomial g.val F)

def finite_orbit_finiteness_condition : Prop := ∀ a b, 0 < a → vanishing_to_gl_transform a b → ∀ (s N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K),
  (⊤ : IntermediateField ℚ K).FG → ∃ c : Finset (approximate_eigen_valuation s N (AlgebraicClosure K)), ∀ F : approximate_eigen_valuation s N K, valuation_scaled_gl_equivalence n d a b T F →
    ∃ h : GL (Fin N) (AlgebraicClosure K), matrix_substitution_polynomial h.val (map (algebraMap K _) F) ∈ c

def stabilizer_finiteness_condition : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (F : approximate_eigen_valuation s N L), good_polynomial_structure_ideal_saturation_main_theorems n d a b F →
  {g : GL (Fin N) L | matrix_substitution_polynomial g.val F = F}.Finite

def valuation_matrix_scalar_condition : Prop := ∀ (N e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (A : Matrix (Fin N) (Fin N) L) (c : L),
  O.valuation (e : L) = 1 → O.valuation c = 1 → A ^ e = c • (1 : Matrix _ _ L) →
  (∀ i j, O.valuation ((A - 1) i j) < 1) → ∃ ζ : L, A = ζ • (1 : Matrix _ _ L)

def valuation_galois_twist_scalar_condition : Prop := ∀ (s N n d a b : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Finset K) (F F' : approximate_eigen_valuation s N K) (g : GL (Fin N) Ω) (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (e : ℕ), 0 < a →
  valuation_scaled_gl_equivalence n d a b T F → valuation_scaled_gl_equivalence n d a b T F' → map (algebraMap K Ω) F' = matrix_substitution_polynomial g.val (map (algebraMap K Ω) F) →
  (∀ t ∈ T, algebraMap K Ω t ∈ O) → galois_ramification_condition O σ → O.valuation (e : Ω) = 1 → (g.val.map σ * (g⁻¹).val) ^ e = 1 →
    ∃ ζ : Ω, g.val.map σ = ζ • g.val

def finite_classification_over_K_condition : Prop := ∀ (s N n d a b : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (T : Finset K) (F₀ : approximate_eigen_valuation s N K), 0 < a → existence_of_contracting_extension K → valuation_scaled_gl_equivalence n d a b T F₀ → ∃ c : Finset (approximate_eigen_valuation s N K), ∀ F,
    valuation_scaled_gl_equivalence n d a b T F → (∃ g : GL (Fin N) Ω, map (algebraMap K Ω) F = matrix_substitution_polynomial g.val (map (algebraMap K Ω) F₀)) →
      ∃ (u : Kˣ) (γ : GL (Fin N) K), C (u : K) * matrix_substitution_polynomial γ.val F ∈ c

def coordinate_variable_embedding (N d q : ℕ) (j : Fin q) : exponential_map_posdef N (MvPolynomial (Fin q × bounded_multi_indices N d) ℚ) := degree_bounded_polynomial fun α => X (j, α)

def universal_polynomial_system_condition : Prop := ∀ N c d q : ℕ, ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (Fin q × bounded_multi_indices N d) ℚ)
  (a : Fin q × bounded_multi_indices N d → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × bounded_multi_indices N d) ℚ),
  good_dense_structure a ψ (pair_of_dyadic_invertible_matrices N q) ∧ (∀ j, (coordinate_variable_embedding N d q j).IsHomogeneous d) ∧ ∀ (K : Type) [Field K] [CharZero K],
    (∀ G : Fin q → exponential_map_posdef N K, (∀ j, (G j).IsHomogeneous d) → ∃ y, ef (coordinate_variable_embedding N d q) y = G) ∧ ∀ y : _ → K,
      (∀ O, good_basis_data ψ O y ↔ exists_lift_with_bounded_coeff c O (ef (coordinate_variable_embedding N d q) y)) ∧ ∀ γ j, ef (coordinate_variable_embedding N d q) (eval_sum_elim_poly a γ y) j =
        ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (ef (coordinate_variable_embedding N d q) y j')

def span_equals_homogeneous_ideal_element {N : ℕ} {K J : Type} [Field K] (D : ℕ) (I : Ideal (exponential_map_posdef N K)) (G : J → exponential_map_posdef N K) : Prop :=
  ∀ f, f ∈ Submodule.span K (Set.range G) ↔ f ∈ I ∧ f.IsHomogeneous D

def ideal_decomposition_and_valuation_condition : Prop := ∀ N n d : ℕ, ∃ D q : ℕ, ∀ (K : Type) [Field K] [CharZero K] (T : Finset K) (I : Ideal (exponential_map_posdef N K)),
  finite_bertini_kolmogorov_classification_2.bounded_degree_ideal n d T I → (∀ (g : GL (Fin N) K) (G : Fin q → exponential_map_posdef N K), span_equals_homogeneous_ideal_element D (move g I) G →
    saturation_2 (gen G) = move g I ∧ existence_good_point_of_degree_n n D G) ∧ ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) →
      ∃ (g : GL (Fin N) K) (G : Fin q → exponential_map_posdef N K), span_equals_homogeneous_ideal_element D (move g I) G ∧ exists_lift_with_bounded_coeff (N - (n + 1)) O G

def nonzero_chi_with_trdeg_witness {N n : ℕ} {K : Type} [Field K] (I : Ideal (exponential_map_posdef N K)) (χ : exponential_map_posdef (n + 1) K) : Prop := χ ≠ 0 ∧ ∃ (R : Type)
  (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
    bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ Algebra.trdeg (AlgebraicClosure K) R = n ∧
      adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧ aeval t (map (algebraMap K (AlgebraicClosure K)) χ) = 0

def specialization_nonvanishing_condition : Prop := quantifier_wrapper fun N n d E _ ι _ _ y G => ∀ (p : ℕ) (τ : Fin p → E) (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (R' : Type) [Field R'] [Algebra (AlgebraicClosure E) R'] (x : Fin N → R'),
  (∀ a, aeval y (w a) = aeval y u₀ * τ a) → specializes_from_closed_point (span_2 (algebraMap E (AlgebraicClosure E)) (ef G y)) x →
  Algebra.trdeg (AlgebraicClosure E) R' = n → generates_over_adjoin_tower n R' (algebraMap E (AlgebraicClosure E) ∘ τ) →
  ∃ (u : MvPolynomial ι ℚ) (χ : exponential_map_posdef (n + 1) (MvPolynomial (Fin p) ℚ)), aeval y u ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K]
    (y' : ι → K), weight_data_structure_analytic_structural_axioms y y' → aeval y' (u * u₀) ≠ 0 → existence_good_point_of_degree_n n d (ef G y') → nonzero_chi_with_trdeg_witness (saturation_2 (gen (ef G y')))
      (map (aeval fun a => aeval y' (w a) / aeval y' u₀ : _ →ₐ[ℚ] K).toRingHom χ)

def finite_witness_set_for_chi_condition : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ c : Finset (exponential_map_posdef (n + 1) K), ∀ I : Ideal (exponential_map_posdef N K), finite_bertini_kolmogorov_classification_2.bounded_degree_ideal n d T I → ∃ χ ∈ c, nonzero_chi_with_trdeg_witness I χ

def minimal_prime_specialization : Prop := ∀ (N n : ℕ) (K : Type) [Field K] (χ : exponential_map_posdef (n + 1) K) (𝓘 : Set (Ideal (exponential_map_posdef N K))),
  (∀ I ∈ 𝓘, nonzero_chi_with_trdeg_witness I χ) → ∃ s : Finset (Ideal (exponential_map_posdef N K)), ∀ I ∈ 𝓘, ∃ J ∈ s, J ∈ 𝓘 ∧ bounded_degree_ideal_equigenericity.equigeneric_ideals (AlgebraicClosure K) I J

def valuation_subring_compatibility_condition {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (J : Ideal (exponential_map_posdef N O))
    (x : Fin N → R) (V : ValuationSubring R) : Prop := V.comap (algebraMap K R) = O ∧
  (∀ (f : exponential_map_posdef N O) (m : ℕ) l, f.IsHomogeneous m → aeval x (map O.subtype f) / x l ^ m ∈ V ∧
    (V.valuation (aeval x (map O.subtype f) / x l ^ m) < 1 ↔ f ∈ witt_vector_algebra_map J)) ∧
  ∀ w : R, ∃ (c : K) (f g : exponential_map_posdef N O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ f ∉ witt_vector_algebra_map J ∧ g ∉ witt_vector_algebra_map J ∧
    w = algebraMap K R c * (aeval x (map O.subtype f) / aeval x (map O.subtype g))

def valuation_extension_existence_condition : Prop := inductive_hypothesis_scheme_main_implication_chain_4 fun N _ _ _ _ K _ O I J => ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R),
  bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity I x → ∃ V, valuation_subring_compatibility_condition J x V

def derivation_valuation_bound_condition_main_implication_chain_4 : Prop := inductive_hypothesis_scheme_main_implication_chain_4 fun N n _ _ _ K _ O I J => ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R) V
  (y : Fin n → R) (D : Fin n → Derivation K R R), bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity I x → valuation_subring_compatibility_condition J x V → derivation_approximation_framework.tangent_space_structure y D → derivation_bound_condition O V D

def valuation_subring_uniqueness_under_derivations : Prop := ∀ (n : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (O : ValuationSubring K)
  (V : Bool → ValuationSubring R) (y : Fin n → R) (D : Fin n → Derivation K R R), derivation_approximation_framework.tangent_space_structure y D → GT.transcendence_basis_derivation_property K R →
  (∀ i, (V i).comap (algebraMap K R) = O ∧ derivation_bound_condition O (V i) D ∧
    ∀ w, ∃ c, (V i).valuation w = (V i).valuation (algebraMap K R c)) → V true = V false

def galois_aut_of_finite_order_trivial : Prop := ∀ (K R : Type) [Field K] [Field R] [Algebra K R] (V : ValuationSubring R) (γ : R ≃ₐ[K] R) (e : ℕ),
  (∀ w, ∃ c, V.valuation w = V.valuation (algebraMap K R c)) → galois_ramification_condition V γ → γ ^ e = 1 → V.valuation (e : R) = 1 → γ = 1

def ring_automorphism_equality_from_ratios : Prop := ∀ (N n d : ℕ) (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra Ω R] [Finite (R ≃ₐ[Ω] R)] (T : Finset K) (I I' : Ideal (exponential_map_posdef N K)) (x x' : Fin N → R)
  (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), finite_bertini_kolmogorov_classification_2.bounded_degree_ideal n d T I → finite_bertini_kolmogorov_classification_2.bounded_degree_ideal n d T I' →
  bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K Ω))) x → bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity (I'.map (map (algebraMap K Ω))) x' →
  (∀ t ∈ T, algebraMap K Ω t ∈ O) → O.valuation (Nat.card (R ≃ₐ[Ω] R) : Ω) = 1 → galois_ramification_condition O σ →
  (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
  (∀ i j, α (x i / x j) = x i / x j ∧ β (x' i / x' j) = x' i / x' j) → α = β

end ideal_saturation_main_theorems.D
