import Proofs.adic_valuation_splitting
import Proofs.graded_algebra_submonoids

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_degree_bounded
open Matrix MvPolynomial

variable {p : ℕ} (v : transcendental_witness p) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility)
def valuation_uniqueness_implies_alpha_existence (r m M : ℕ) (c : vec_2 D.n ℝ) (U : nat_le_mul_class D.n) : Prop := ∀ i f f', shift_le_out v C M i f → shift_le_out v C M i f' → (U = ⊤ → f' = f) →
  (∃ y ∈ D.shifted_set U c, matrix_inverse_data v C i y ∧ v.V.valuation (f y) = 1) → (∃ y ∈ D.shifted_set U c, matrix_inverse_data v C i y ∧ v.V.valuation (f' y) = 1) →
  ∃ j α, multiplier_structure D D (r ^ j) α ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧ (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧
    matrix_inverse_data v C i (transpose_2 α c) ∧ v.V.valuation (f (transpose_2 α c) * f' (transpose_2 α c)) = 1
structure span_condition_with_coprimality_and_red (r m : ℕ) (c : vec_2 D.n ℝ) (𝔱 : nat_le_mul_class D.n) (δ : sq_matrix D.n ℚ) : Prop extends matrix_split_data v C r m c 𝔱 δ where
  tag_of : ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ good_submodule_condition c 𝔱 U → valuation_uniqueness_implies_alpha_existence v C r m (3 * M) c U
  red : ∀ y y', multiplicative_submultiplicative v C 3 0 y y' ↔ ∃ i, matrix_inverse_data v C i y ∧ matrix_inverse_data v C i y' ∧
    ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1
def height_or_linear_form_lower_bound : Prop := ∃ (l : Matrix (Fin (good_dim D.L D.y₀ - 2)) (Fin (C.r 3)) ℂ) (ε : ℝ), 0 < ε ∧
  ∀ y ∈ D.X, ε ≤ H.product_norm_ratio_sum D (C.θ 3) (C.𝒯 3) y ∨ ε * ‖C.θ 3 y‖ ≤ ‖l *ᵥ C.θ 3 y‖
def eigenvalue_closure_decomposition_implies_matrix_bound (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → height_or_linear_form_lower_bound (S.C D)
def Stab (j : ℕ) (𝓗 : Set (sq_matrix D.n ℚ)) : Prop := ∀ β ∈ 𝓗, multiplier_structure D D (p ^ j) β ∧ Eqv p 3 β 1 ∧ ∀ (σ : ℂ ≃+* ℂ) β' y y' y'' u u'',
  (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → C.is_Galois_equivariant_pair σ y y' u → C.is_Galois_equivariant_pair σ (transpose_2 β y) y'' u'' → canonical_submodule_pair u u'' β β' → β' ∈ 𝓗
variable [Fact p.Prime] (s : CoefficientData) {l : ℕ} (H : frobenius_lift_framework.graded_structure s.N l)
structure big_structure_with_etale_algebras_and_frobenius_conditions (δ : sq_matrix D.n ℚ) (𝒜 : ∀ M, Set (refined_local_solution_data v C s M))
    (Φ : ∀ {M} (a : refined_local_solution_data v C s M), (a.R →+* a.R) → sq_matrix s.N a.R) : Prop extends big_structure v C s δ 𝒜 Φ where
  matrix_block_embedding : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, total_variable_type a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B)
    (is_pull_family : (B →+* v.V) → vec_2 D.n ℝ → sq_matrix D.n ℚ → Prop) (e : ℕ) (g : Fin (C.r 3) → B),
      ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧ IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧
      (∀ x y E, a.is_pull_family x y E → ∀ β ∈ 𝓗, ∃! x', RingHom.comp x' ι = x ∧ is_pull_family x' y β) ∧
      (∀ x' y E, a.is_pull_family (RingHom.comp x' ι) y E → ∃ β ∈ 𝓗, ∀ β', is_pull_family x' y β' ↔ ∃ γ ∈ D.tag_of 3, β' = map_int_to_rat γ.1 * β) ∧
      (∀ x' y β, is_pull_family x' y β → ∀ l, (x' (g l) : ℂ) * (D.twisted_determinant (le_pow_base_bound β) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (transpose_2 β y) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
        ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
  fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ 𝒜 (3 * M), 𝓕.Finite ∧ ∀ y, has_good_index v C y → ∃ a ∈ 𝓕, ∃ x E, a.is_pull_family x y E
  valuation_condition : ∀ (e : ℕ) i y, 0 < e → matrix_inverse_data v C i y → (∀ j, v.V.valuation ((C.θ 3 y j / C.θ 3 y i) ^ p ^ e - C.θ 3 y j / C.θ 3 y i) < 1) →
    ∃ a ∈ 𝒜 3, ∃ x E, a.is_pull_family x y E ∧ ∀ f, v.V.valuation ((x f : ℂ) ^ p ^ e - x f) < 1
  eta : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, total_variable_type a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale
  property_downward : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ x y E x' y' E', a.is_pull_family x y E → b.is_pull_family x' y' E' →
    ∃ g ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), E' = g * E
  existence_of_commuting_projection : height_or_linear_form_lower_bound C → ∃ π : Matrix (Fin (s.m + 1)) (Fin (C.r 3)) ℤ, (∀ y ∈ D.X, ∃ k, (¬ has_good_index v C y → k.1 + 3 ≤ s.m) ∧
                                    ∀ j, v.V.valuation (C.θ 3 y j) ≤ v.V.valuation ((π.map (Int.cast : ℤ → ℂ) *ᵥ C.θ 3 y) k)) ∧
    ∃ a ∈ 𝒜 3, ∃ i f, total_variable_type a i f ∧ IsUnit ((π.map (Int.cast : ℤ → a.R) *ᵥ f) 0) ∧
      ∀ k, a.t k * (π.map (Int.cast : ℤ → a.R) *ᵥ f) 0 = (π.map (Int.cast : ℤ → a.R) *ᵥ f) k.succ
def existence_of_splitting_data_implies_etale_structure (S : zeta_measure_structure) : Prop := ∀ D c 𝔱, growth_param_conditions D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : CoefficientData) (l : ℕ) (H : frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (f : Polynomial ℤ), s.L = H.L ∧ algebraic_group_decomposition.Std H ∧ (∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : transcendental_witness p, (∀ M ∈ admissible_moduli D.n p, ramification_controlled_set v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, span_condition_with_coprimality_and_red v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, big_structure_with_etale_algebras_and_frobenius_conditions v (S.C D) s H δ 𝒜 Φ))

end almost_complex_lattice_automorphic.matrix_degree_bounded
