import Proofs.irreducibility_framework
import Proofs.presentation_norm_preservation

noncomputable section

open MvPolynomial derivation_frame_existence Matrix

namespace ideal_saturation_main_theorems.B

section Defs
variable {N n r m p : ℕ} {k E L J J' : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L]

def between_geodesic_inequality (G : J → exponential_map_posdef N E) (x : Fin N → L) : Prop :=
  is_pull_family (gen G) (algebraMap E L) x ∧ IntermediateField.adjoin E {w | ∃ i j, w = x i / x j} = ⊤

def valuation_bound_property_ambient_hypotheses_valuation_transfer {A T I : Type} [CommRing A] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → exponential_map_posdef N A) (x : I → Fin N → L)
    (D : T ⊕ I × Fin n → Derivation k L L) (M : ℕ) (g : L) (O : ValuationSubring L) : Prop :=
  ∀ (l : I → Fin N) (S : I → Fin n → Fin N) (ι : I → Fin (N - (n + 1)) → J) (κ : I → Fin (N - (n + 1)) → Fin N),
    (∀ i, (∀ j, j ∈ Set.range (κ i) ↔ j ≠ l i ∧ j ∉ Set.range (S i)) ∧ x i (l i) ≠ 0 ∧ (∀ j, x i j / x i (l i) ∈ O) ∧
      O.valuation (eval₂ φ ((x i (l i))⁻¹ • x i) (det_update_col_def G (ι i) (κ i))) = 1) → O.valuation g ≤ O.valuation
        (Matrix.of fun u v : I × Fin n => D (.inr u) (x v.1 (S v.1 v.2) / x v.1 (l v.1))).det ^ M

structure periodicity_data (κ : ℕ) (τ : Fin p → E) (y : Fin m → E) (η : Fin r × Fin n → L)
    (D : Fin p ⊕ Fin r × Fin n → Derivation k L L) (ω : L) : Prop where
  fg : (⊤ : IntermediateField E L).FG
  basis : IsTranscendenceBasis E η
  dual : ∀ u v, D u (Sum.elim (fun i => algebraMap E L (τ i)) η v) = if u = v then 1 else 0
  ne : ω ≠ 0
  reg : ∀ i, analytic_extension_into_cone D (ω * algebraMap E L (one_2 y i) ^ κ)

structure homogeneous_system_with_derivations (d : ℕ) (G : J → exponential_map_posdef N E) (x : Fin r → Fin N → L) (D : Fin p ⊕ Fin r × Fin n → Derivation k L L)
    (ω : L) : Prop where
  fg_implies_finite_span : homogeneous_effective_property n d 0 0 G
  on : ∀ i, is_pull_family (gen G) (algebraMap E L) (x i)
  main_existence_theorem_homogeneous_approximation_4 : ∀ u i j, u.1 ≠ i → D (.inr u) (x i j) = 0
  int : ∀ O, Over E O → valuation_bound_property_ambient_hypotheses_valuation_transfer (algebraMap E L) G x D 1 ω O

structure reduction_data_ambient_hypotheses_valuation_transfer {σ : monomial_kind} (G' : J' → exponential_map_posdef σ.N' E) (P : algebraic_patch_data σ E) (x : Fin σ.r → Fin σ.N → L)
    (D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L) (ω : L) (z : Fin σ.N' → L) : Prop where
  fg_implies_finite_span : homogeneous_effective_property (σ.r * σ.n) σ.d' 0 0 G'
  build_monic_poly : good_hypothesis G' z
  top : IntermediateField.adjoin E {w | ∃ i j, w = z i / z j} = ⊤
  pos : 0 < σ.e
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  cover : ∀ (K : Type) [Field K] (φ : E →+* K) w, is_pull_family (gen G') φ w → ∃ β, eval₂ φ w (P.h β) ≠ 0
  val : ∀ β, P.h β ≠ 0 → aeval z (P.h β) ≠ 0 ∧ (∀ i, P.scaled_y0 (algebraMap E L) β z i = (x i (σ.l β i))⁻¹ • x i) ∧
    aeval z (P.u β) / aeval z (P.h β) * (Matrix.of fun u v : Fin σ.r × Fin σ.n =>
      D (.inr u) (P.scaled_y0 (algebraMap E L) β z v.1 (σ.S β v.1 v.2))).det = ω

end Defs

def valuation_bound_under_adjoin : Prop := ∀ (N n d q M : ℕ) (k A L J T I : Type) [Field k] [CharZero k] [CommRing A] [Field L] [Algebra k L]
  [Fintype J] [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → exponential_map_posdef N A) (t : T → L)
  (η : I × Fin n → L) (y : Fin q → L) (x : I → Fin N → L) (D : T ⊕ I × Fin n → Derivation k L L) (g : L),
  (∀ j, (G j).IsHomogeneous d) → (∀ i, is_pull_family (gen G) φ (x i)) → (∀ c, φ c ∈ Algebra.adjoin k (Set.range y)) →
  (∀ i, (∀ u, D (.inl u) (y i) ∈ Algebra.adjoin k (Set.range y)) ∧ ∀ u, D (.inr u) (y i) = 0) →
  IntermediateField.adjoin k (Set.range y ∪ {w | ∃ i j j', w = x i j / x i j'}) = ⊤ → derivation_approximation_framework.tangent_space_structure (Sum.elim t η) D →
  derivation_approximation_framework.full_data_transcendence_bounded_freeness D M (fun _ => 1) g → ∀ O : ValuationSubring L, Over k O → (∀ i, y i ∈ O) → valuation_bound_property_ambient_hypotheses_valuation_transfer φ G x D M g O

def induction_scheme_ambient_hypotheses_valuation_transfer_2 (Q : ∀ (N _n _d p : ℕ) (E J H : Type) [Field E] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic E] [Fintype J] (_ : Fin p → E)
    (_ : Fin p → Derivation algebraic_closure_Q_galois_stabilizer_arithmetic E E) (_ : Option H → J → exponential_map_posdef N E), Prop) : Prop :=
  ∀ (N n d p : ℕ) (E R J H : Type) [Field E] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic E] [Field R] [Algebra E R] [Fintype J] [Fintype H]
    (τ : Fin p → E) (δ : Fin p → Derivation algebraic_closure_Q_galois_stabilizer_arithmetic E E) (G : Option H → J → exponential_map_posdef N E) (x : Option H → Fin N → R), hasse_deriv_lift_condition τ δ →
    Algebra.trdeg E R = n → derivation_approximation_framework.algebraic_elements_in_bottom E R → GT.transcendence_basis_derivation_property E R → algebraicity_property E R →
    (∀ h, homogeneous_effective_property n d 0 0 (G h) ∧ between_geodesic_inequality (G h) (x h)) → Q N n d p E J H τ δ G

def main_inductive_statement_ambient_hypotheses_valuation_transfer : Prop := induction_scheme_ambient_hypotheses_valuation_transfer_2 fun N n d p E _ H _ _ _ τ δ G => ∀ (m κ : ℕ) (y : Fin m → E) (A : Subalgebra algebraic_closure_Q_galois_stabilizer_arithmetic E),
  fraction_ring_subalgebra_with_derivations τ δ y A → (∀ j α, (G none j).coeff α ∈ A) → ∃ (r : ℕ) (L : Type) (_ : Field L) (_ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic L)
    (_ : Algebra E L) (_ : IsScalarTower algebraic_closure_Q_galois_stabilizer_arithmetic E L) (η : Fin r × Fin n → L) (D : Fin p ⊕ Fin r × Fin n → Derivation algebraic_closure_Q_galois_stabilizer_arithmetic L L)
    (ω : L) (x : Option H → Fin r → Fin N → L), periodicity_data κ τ y η D ω ∧ (∀ h, homogeneous_system_with_derivations d (G h) (x h) D ω) ∧
      ∀ O : ValuationSubring L, Over algebraic_closure_Q_galois_stabilizer_arithmetic O → (∀ i, algebraMap E L (y i) ∈ O) → valuation_bound_property_ambient_hypotheses_valuation_transfer (algebraMap E L) (G none) (x none) D 1 ω O

def complex_induction_scheme (Q : ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    (n r m p _κ : ℕ) (_ : Fin p → E) (_ : Fin m → E) (_ : Subalgebra k E)
    (_ : Fin p ⊕ Fin r × Fin n → Derivation k L L) (_ : L), Prop) : Prop :=
  ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] [Fintype J] (n r m p κ : ℕ) (τ : Fin p → E) (δ : Fin p → Derivation k E E) (y : Fin m → E)
    (A : Subalgebra k E) η D ω, hasse_deriv_lift_condition τ δ → fraction_ring_subalgebra_with_derivations τ δ y A → periodicity_data κ τ y η D ω → Q k E L J n r m p κ τ y A D ω

def complex_reduction_statement : Prop := complex_induction_scheme fun _ E L J _ _ _ _ _ _ _ n r _ _ _ _ _ _ D ω => ∀ (N d : ℕ) (H : Type) [Fintype H]
  (G : H → J → exponential_map_posdef N E) (x : H → Fin r → Fin N → L), (∀ h, homogeneous_system_with_derivations d (G h) (x h) D ω) →
  ∃ (N' d' q e q' : ℕ) (l : _) (S : _) (G' : Fin q' → exponential_map_posdef N' E) (P : H → algebraic_patch_data ⟨N, n, d, N', d', r, q, e, l, S⟩ E)
    (z : Fin N' → L), ∀ h, reduction_data_ambient_hypotheses_valuation_transfer G' (P h) (x h) D ω z

def descent_induction_scheme (Q : ∀ (k A J J' : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (σ : monomial_kind) (m p _κ : ℕ)
    (_ : Fin p → A) (_ : Fin m → A) (_ : J → exponential_map_posdef σ.N A) (_ : J' → exponential_map_posdef σ.N' A) (_ _ : algebraic_patch_data σ A) (_ : Prop), Prop) : Prop :=
  complex_induction_scheme fun k E L J _ _ _ _ _ _ _ n r m p κ τ y A₀ D ω => ∀ (N d N' d' q e q' : ℕ) (l : _) (S : _) (G : J → exponential_map_posdef N E)
    (x x₂ : Fin r → Fin N → L) (G' : Fin q' → exponential_map_posdef N' E) (P P₂ : algebraic_patch_data ⟨N, n, d, N', d', r, q, e, l, S⟩ E) (z : Fin N' → L),
    homogeneous_system_with_derivations d G x D ω → reduction_data_ambient_hypotheses_valuation_transfer G' P x D ω z → reduction_data_ambient_hypotheses_valuation_transfer G' P₂ x₂ D ω z → ∃ T : Set E, T.Finite ∧
      ∀ (A : Subalgebra k E) (τ₁ : Fin p → A) (y₁ : Fin m → A) (G₁ : J → exponential_map_posdef N A) (galois_group_eq : Fin q' → exponential_map_posdef N' A)
        (P₁ P₃ : algebraic_patch_data ⟨N, n, d, N', d', r, q, e, l, S⟩ A), A.FG → T ⊆ A → (∀ i, (τ₁ i : E) = τ i) →
        (∀ i, (y₁ i : E) = y i) → span_2 (A.val : A →+* E) G₁ = G → span_2 (A.val : A →+* E) galois_group_eq = G' →
        P₁.span_2 (A.val : A →+* E) = P → P₃.span_2 (A.val : A →+* E) = P₂ → Q k A J (Fin q') _ m p κ τ₁ y₁ G₁ galois_group_eq P₁ P₃
          ((∃ G₀ : J → exponential_map_posdef N A₀, span_2 (A₀.val : A₀ →+* E) G₀ = G ∧ homogeneous_effective_property n d 0 0 G₀) ∧ ∀ O : ValuationSubring L, Over k O →
            (∀ i, algebraMap E L (y i) ∈ O) → valuation_bound_property_ambient_hypotheses_valuation_transfer (algebraMap E L) G x D 1 ω O)

def descent_conclusion : Prop := descent_induction_scheme fun _ _ _ _ _ _ _ _ σ _ _ _ _ _ G G' P P₂ _ =>
  homogeneous_effective_property (σ.r * σ.n) σ.d' 0 0 G' ∧ patching_condition G G' P ∧ same_exterior_form G' P P₂

def bounded_valuation_condition_prop : Prop := descent_induction_scheme fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' P _ _ => nonvanishing_at_complex_points k G' P

def bounded_valuation_with_parameters_prop : Prop := descent_induction_scheme fun k _ _ _ _ _ _ _ _ _ _ κ τ y _ G' P _ _ => integral_bound_on_analytic_charts k κ τ y G' P

def bounded_integral_family_bilinear_form_shift_operator : Prop := ∀ (k L ι κ : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L] [Finite ι] [Finite κ] (y : ι → L)
  (f : L) (g : κ → L), (∀ O : ValuationSubring L, Over k O → (∀ i, y i ∈ O) → ∃ j, O.valuation f ≤ O.valuation (g j)) →
  ∃ (B : ℝ) (c : ℕ), ∀ (C : Subalgebra k L) (φ : C →ₐ[k] ℂ) (y' : ι → C) (f' : C) (g' : κ → C) (R : ℝ),
    (∀ i, (y' i : L) = y i) → (f' : L) = f → (∀ j, (g' j : L) = g j) → 1 ≤ R → (∀ i, ‖φ (y' i)‖ ≤ R) →
      ∃ j, ‖φ f'‖ ≤ B * R ^ c * ‖φ (g' j)‖

def conditional_bounded_valuation_property_prop : Prop := descent_induction_scheme fun k _ _ _ _ _ _ _ _ _ _ _ _ y G G' P _ h => h → bounded_growth_of_ratios k y G G' P

end ideal_saturation_main_theorems.B
