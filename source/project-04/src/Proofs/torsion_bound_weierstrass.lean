module
public import Proofs.height_bound_conditions
public import Proofs.weierstrass_eisenstein_invariants
public import Proofs.galois_surjectivity_bound

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

def torsion_bound_from_degree (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → cm_by_integer_multiplication W →
    p.Prime → B (finrank ℚ F) < p → galois_equivariant_torsion_embedding W p

def add_order_bound_j_invariant_torsion (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (T : weierstrass_points_algebraic_closure W) (m : ℕ),
    W.Δ ≠ 0 → cm_by_integer_multiplication W → finrank ℚ F ≤ m → (∀ σ, galois_action_morphism_group W σ T ∈ AddSubgroup.zmultiples T) →
      addOrderOf T ≤ B m

def good_reduction_condition_j_invariant_torsion {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  W.Δ ≠ 0 ∧ cm_by_integer_multiplication W ∧ IntermediateField.adjoin ℚ {j_invariant_variant W} = ⊤ ∧ supersingular_reduction_condition W p

def descent_to_good_reduction : Prop :=
  ∀ B, add_order_bound_j_invariant_torsion B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ),
    W.Δ ≠ 0 → cm_by_integer_multiplication W → p.Prime → 5 ≤ p → 2 * finrank ℚ F < p → B (60 * finrank ℚ F ^ 2) < p →
    ¬ galois_equivariant_torsion_embedding W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (V : WeierstrassCurve K),
      finrank ℚ K ≤ finrank ℚ F ∧ good_reduction_condition_j_invariant_torsion V p

def main_hypothesis_bundle_j_invariant_torsion_3 : Prop :=
  p_torsion_product_number_field_valuation_height_bounds_5_3 → variable_change_x_scaling → galois_group_eigenvalue_or_full → galois_image_classification → descent_to_good_reduction

def discriminant_log_bound_j_invariant_torsion : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤
    finrank ℚ F * log (radical_diophantine_approximation_height_bounds (discr F).natAbs) + (finrank ℚ F : ℝ) ^ 2 * log (finrank ℚ F)

def j_invariant_height_bound_j_invariant_torsion : Prop :=
  ∀ B, add_order_bound_j_invariant_torsion B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ),
    good_reduction_condition_j_invariant_torsion W p → p.Prime → finrank ℚ F ≤ d → 10 ^ 40 ≤ p → 6 * d < p → 1000 * B (60 * d ^ 2) < p →
      log (radical_diophantine_approximation_height_bounds (discr F).natAbs) ≤ log (6 * p) + d * j_point_height (j_invariant_variant W) + 2 * d ^ 2 * log p +
        10 ^ 33 * d ^ 6 * (ht (j_invariant_variant W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)

def main_torsion_bound_theorem : Prop :=
  descent_to_good_reduction → discriminant_log_bound_j_invariant_torsion → j_invariant_height_bound_j_invariant_torsion → height_bound_under_conditions_valuation_height_bounds_5_3 → height_lower_bound_from_upper_valuation_height_bounds_5_3 →
    prime_polynomial_bound_in_height (10 ^ 700) 120 →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
      supersingular_reduction_condition W p →
        ¬ galois_equivariant_torsion_embedding W p ∧ j_point_height (j_invariant_variant W) ≤ 2 / (p + 1) * ht (j_invariant_variant W) + 80) →
    ∀ A B : ℕ → ℕ, Monotone A → (∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ cone_small_valuation d (1 / 6) (A d)) → add_order_bound_j_invariant_torsion B →
      torsion_bound_from_degree fun d => 1000 * B (60 * d ^ 2) + A d ^ 600

variable {p : ℕ} [Fact p.Prime]

def modular_matrix_vanishing (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁ τ₂ : ℍ) : Prop :=
  ∀ X, perm_preserves_agreement_sets X τ₁ τ₂ → ideal_supported_on_set ψ X → X.map ((↑) : ℤ → ZMod p) = 0

def analytic_order_comparison (t : ZMod p) (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Prop :=
  ∀ ψ ψ' τ₁ τ₂, ψ.det = t → ψ'.det = t → modular_matrix_vanishing ψ τ₁ τ₂ →
    analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂ ≠ ⊤ ∧
      analyticOrderAt (fun z => R ψ τ₁ (ofComplex z)) τ₂ ≤ analyticOrderAt (fun z => R ψ' τ₁ (ofComplex z)) τ₂

def existence_modular_data : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 1000 ≤ p → t ≠ 0 →
    ∃ N A r b β n m R, kohnen_structure t N A r b β n m R ∧ analytic_order_comparison t R

def main_height_inequality_statement_j_invariant_torsion : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (τ : Fin 2 → ℍ)
    (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ), 10 ^ 40 ≤ p →
    (∀ i, ι (j i) = modular_j_invariant_ratio (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = scaled_weierstrass_triple k p v (τ i)) →
    j 0 ≠ j 1 → ψ.det ≠ 0 → modular_matrix_vanishing ψ (τ 0) (τ 1) →
    (∀ w ∈ Z, valuation_log_at w (6 * p : L) = 0 ∧ 0 ≤ valuation_log_at w (j 0) ∧ 0 < g w ∧ g w ≤ valuation_log_at w (j 0 - j 1) ∧
      (∀ c : L, c = 0 ∨ c = 1728 → 0 < valuation_log_at w (j 0 - c) → g w ≤ valuation_log_at w (j 0 - c)) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
        ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) →
      (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
        4 * 10 ^ 30 * (ht (j 0) + ht (j 1) + log p ^ 3)

def main_statement_implication : Prop := existence_modular_data → main_height_inequality_statement_j_invariant_torsion

def is_scalar_matrix (α : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop := ∃ c : ZMod p, α = c • 1

def anti_commuting_matrix_cover : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (d : ℕ), trace_zero_nonsingular_det J → 5 ≤ p → 6 * d < p →
    (∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K)) ∧
    ∃ Φ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)), Φ.card ≤ 6 * d ^ 2 + 2 ∧
      (∀ φ ∈ Φ, φ.det ≠ 0 ∧ φ.trace ≠ 0 ∧ ¬ is_scalar_matrix φ) ∧
      ∀ (α : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ), α.det ≠ 0 → α * J = J * α ∨ α * J = -(J * α) →
        ¬ is_scalar_matrix α → 1 ≤ m → m ≤ d → is_scalar_matrix (α ^ (6 * m)) → ∃ φ ∈ Φ, (α.adjugate * φ).trace = 0

structure Frame {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
    [NumberField L] where
  ι : L →+* ℂ
  ζ : L
  τ : (F →+* L) → ℍ
  ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L
  J : (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  S : (L ≃ₐ[ℚ] L) → (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  exists_galois_extension_containing_all_shift_preimages : IsGalois ℚ L
  embeds : Nonempty (F →+* L)
  root : IsPrimitiveRoot ζ p
  invariant : ∀ a, ι (a (W.c₄ ^ 3 / W.Δ)) = modular_j_invariant_ratio (τ a)
  eq_scaled_weierstrass : ∀ a k v, ι (ξ a k v) = scaled_weierstrass_triple k p v (τ a)
  conjunction_of_three_properties_weierstrass_torsion_effective_bo : ∀ a, trace_zero_nonsingular_det (J a)
  galois_action_on_frame_coordinates : ∀ (s : L ≃ₐ[ℚ] L) a k v, s (ξ a k v) = ξ ((s : L →+* L).comp a) k ((S s a).mulVec v)
  det : ∀ (s : L ≃ₐ[ℚ] L) a, s ζ = ζ ^ (S s a).det.val
  sj_comm_or : ∀ (s : L ≃ₐ[ℚ] L) a, S s a * J a = J ((s : L →+* L).comp a) * S s a ∨
    S s a * J a = -(J ((s : L →+* L).comp a) * S s a)

def frame_existence_j_invariant_torsion_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], 1000 ≤ p →
    good_reduction_condition_j_invariant_torsion W p → ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (Frame W p L)

def galois_descent_bound_j_invariant_torsion_2 : Prop :=
  ∀ B, add_order_bound_j_invariant_torsion B → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p d : ℕ)
    [Fact p.Prime] (L : Type) [Field L] [NumberField L] (f : Frame W p L) (a b : F →+* L),
    good_reduction_condition_j_invariant_torsion W p → finrank ℚ F ≤ d → 1000 ≤ p → 1000 * B (60 * d ^ 2) < p → a ≠ b →
    (∃ X, perm_preserves_agreement_sets X (f.τ a) (f.τ b)) → ∃ (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (Y : Matrix (Fin 2) (Fin 2) (ZMod p))
      (M : ℕ), Y = X₀.map ((↑) : ℤ → ZMod p) ∧ (∀ X, perm_preserves_agreement_sets X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) ∧
      Y.det ≠ 0 ∧ (Y * f.J a = f.J b * Y ∨ Y * f.J a = -(f.J b * Y)) ∧ 0 < M ∧ M ≤ p ^ 2 ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), valuation_log_at w (6 * p * M : L) = 0 →
        0 ≤ valuation_log_at w (a (j_invariant_variant W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ¬ is_scalar_matrix (Y.adjugate * f.S s a) ∧
          ∃ m, 1 ≤ m ∧ m ≤ d ∧ is_scalar_matrix ((Y.adjugate * f.S s a) ^ (6 * m))

def ramified_prime_galois_split : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L] (l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)), Nonempty (F →+* L) → l.Prime → (l : ℤ) ∣ discr F →
    w.valuation L (l : L) < 1 → ∃ (s : L ≃ₐ[ℚ] L) (a : F →+* L),
      (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp a ≠ a

def main_theorem_conditional_j_invariant_torsion : Prop :=
  frame_existence_j_invariant_torsion_3 → ramified_prime_galois_split → galois_descent_bound_j_invariant_torsion_2 → anti_commuting_matrix_cover → main_height_inequality_statement_j_invariant_torsion → j_invariant_height_bound_j_invariant_torsion

end valuation_height_bounds_4.entropy_structure
