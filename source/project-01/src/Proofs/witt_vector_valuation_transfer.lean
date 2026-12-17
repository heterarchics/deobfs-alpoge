import Proofs.valuation_transfer_induction

noncomputable section

open MvPolynomial derivation_frame_existence Matrix IntermediateField

namespace ideal_saturation_main_theorems.B

section Defs
variable {N p : ℕ} {A L J : Type} [CommRing A] [Field L]

def eval_coeff_hom_ambient_hypotheses_valuation_transfer (G : J → exponential_map_posdef N A) : MvPolynomial (J × (Fin N →₀ ℕ)) ℤ →+* A :=
  eval₂Hom (Int.castRingHom A) fun u => (G u.1).coeff u.2

def exists_lift_with_bounded_coeff (c : ℕ) (O : ValuationSubring L) (G : J → exponential_map_posdef N L) : Prop := ∃ G₀ : J → exponential_map_posdef N O, span_2 O.subtype G₀ = G ∧ frobenius_energy_measure c G₀

def generates_over_adjoin_tower (n : ℕ) {Ω : Type} (R : Type) [Field Ω] [Field R] [Algebra Ω R] (τ : Fin p → Ω) : Prop :=
  ∃ (m : ℕ) (w : Fin m → R) (η : Fin n → R), adjoin Ω (Set.range w) = ⊤ ∧
    ∀ i, IsAlgebraic (Subring.closure (Set.range (algebraMap Ω R ∘ τ) ∪ Set.range η)) (w i)

def min_transcendence_degree_bound (n p : ℕ) (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] : Prop := ∀ (q : ℕ) (τ : Fin q → Ω), generates_over_adjoin_tower n R τ → p ≤ q

end Defs

structure axiom_structure_for_bounding (N c d : ℕ) (J : Type) where
  t : ℕ
  φ : Fin t → MvPolynomial (J × (Fin N →₀ ℕ)) ℤ
  good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (G : J → exponential_map_posdef N L), (∀ j, (G j).IsHomogeneous d) →
    (exists_lift_with_bounded_coeff c O G ↔ (∀ j α, (G j).coeff α ∈ O) ∧ ∃ l, O.valuation (eval_coeff_hom_ambient_hypotheses_valuation_transfer G (φ l)) = 1)
  arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (l) (G : J → hermitian_complex_structure N) (R : ℝ), (∀ j, (G j).IsHomogeneous d) → 1 ≤ R →
    (∀ j α, ‖(G j).coeff α‖ ≤ R) → ∀ x ∈ span_set G, ‖x‖ = 1 → ∃ (ι : Fin c → J) (κ : Fin c → Fin N),
      ‖eval_coeff_hom_ambient_hypotheses_valuation_transfer G (φ l)‖ ≤ B * R ^ e * ‖eval x (det_update_col_def G ι κ)‖

def axiom_structure_exists : Prop := ∀ (N c d : ℕ) (J : Type) [Fintype J], Nonempty (axiom_structure_for_bounding N c d J)

def inductive_step_bound_ambient_hypotheses_valuation_transfer : Prop := ∀ (N n d u u' : ℕ) (J : Type) [Fintype J] (e : axiom_structure_for_bounding N (N - (n + 1)) d J), ∃ u₁ : ℕ,
  universal_property_quantifier_ideal_saturation_main_theorems fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (N' d' r q e' : ℕ) (l S) (J' : Type) [Fintype J'] θ ϑ ν (G : J → exponential_map_posdef N A) G'
    (P : algebraic_patch_data ⟨N, n, d, N', d', r, q, e', l, S⟩ A), iterative_bound_structure (J' := J') k u u' θ ϑ ν G G' P → ∃ B : ℝ,
    ∀ (φ : A →ₐ[k] ℂ) (t : Fin e.t) (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 < ρ →
      (∀ m α, ‖φ ((G m).coeff α)‖ ≤ R ∧ ∀ i, ‖∑ a, v i a * φ (δ a ((G m).coeff α))‖ ≤ ρ) →
      ‖iterate_bounded_function_transfer ϑ δ G' P φ v‖ * ‖φ (eval_coeff_hom_ambient_hypotheses_valuation_transfer G (e.φ t))‖ ^ (u' * j) ≤ (B * R ^ u₁ * ρ) ^ j * ‖iterate_bounded_function_transfer ϑ δ G' P φ ![]‖

def integrality_condition_ambient_hypotheses_valuation_transfer : Prop := universal_property_quantifier_ideal_saturation_main_theorems fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (σ : monomial_kind) (J J' : Type) [Fintype J] [Fintype J']
  u u' θ ϑ ν (e : axiom_structure_for_bounding σ.N (σ.N - (σ.n + 1)) σ.d J) (G G₂ : J → exponential_map_posdef σ.N A) (G' : J' → exponential_map_posdef σ.N' A) (P P₂ : algebraic_patch_data σ A)
  (t : Fin e.t) (M : Matrix (Fin p) (Fin p) A), iterative_bound_structure k u u' θ ϑ ν G G' P → iterative_bound_structure k u u' θ ϑ ν G₂ G' P₂ →
  norm_preservation_under_presentation_change J ϑ → same_exterior_form G' P P₂ → ∃ (m : ℕ) (a : Fin m → A),
    (∀ C : Subring A, (∀ j α, (G₂ j).coeff α ∈ C ∧ ∀ i, ∑ c, M i c * δ c ((G₂ j).coeff α) ∈ C) → ∀ β, a β ∈ C) ∧
      matrix_norm_bound_ideal_saturation_main_theorems ϑ ν δ G' P M a (eval_coeff_hom_ambient_hypotheses_valuation_transfer G₂ (e.φ t) ^ u')

def main_approximation_property_ambient_hypotheses_valuation_transfer : Prop := induction_scheme_ambient_hypotheses_valuation_transfer_2 fun N n d p E J H _ _ _ τ δ G => ∀ [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ], ∃ (N' d' r q e q' u u' : ℕ) (l : _) (S : _)
  (c : ℝ) (θ : V_sum N' (Fin q')) (ϑ : multilinear_map_type ⟨N, n, d, N', d', r, q, e, l, S⟩ (Fin q')) (ν : _) (G' : Fin q' → exponential_map_posdef N' E),
  admissible_form_structure (r * n) d' 0 0 c θ ∧ homogeneous_effective_property (r * n) d' 0 0 G' ∧ norm_preservation_under_presentation_change J ϑ ∧ ∀ T : Set E, T.Finite → ∃ (m : ℕ)
    (A : Subalgebra algebraic_closure_Q_galois_stabilizer_arithmetic E) (τ₁ : Fin p → A) (y : Fin m → A) (δ₁ : Fin p → Derivation algebraic_closure_Q_galois_stabilizer_arithmetic A A)
    (G₀ : Option H → J → exponential_map_posdef N A) (G₁ : Fin q' → exponential_map_posdef N' A) (P : Option H → algebraic_patch_data ⟨N, n, d, N', d', r, q, e, l, S⟩ A) (B : ℝ),
    (fun i => (τ₁ i : E)) = τ ∧ fraction_ring_subalgebra_with_derivations τ δ (fun i => (y i : E)) A ∧ T ⊆ A ∧ (∀ i (x : A), (δ₁ i x : E) = δ i x) ∧
    span_2 (A.val : A →+* E) G₁ = G' ∧ (∀ h, span_2 (A.val : A →+* E) (G₀ h) = G h ∧ iterative_bound_structure algebraic_closure_Q_galois_stabilizer_arithmetic u u' θ ϑ ν (G₀ h) G₁ (P h) ∧
      same_exterior_form G₁ (P none) (P h)) ∧ ∀ φ : A →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] ℂ, ‖iterate_bounded_function_transfer ϑ δ₁ G₁ (P none) φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ₁ i)‖ ^ 2) ≤ B

def nonvanishing_with_valuation_control : Prop := induction_scheme_ambient_hypotheses_valuation_transfer_2 fun N n _ p E J _ _ _ _ τ δ G => 0 < p →
  (∀ h (D : Derivation algebraic_closure_Q_galois_stabilizer_arithmetic E E), (∀ j α, D ((G h j).coeff α) = 0) → D = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over algebraic_closure_Q_galois_stabilizer_arithmetic O →
    (∃ (z : Fin p → E) (M' : Matrix (Fin p) (Fin p) E), M' * (Matrix.of fun a b => δ a (z b) / z b) = 1 ∧
      ∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (fun t => M' (I t)) ∈ O) ∧
    ∀ h, exists_lift_with_bounded_coeff (N - (n + 1)) O (G h) → ∃ (α : Fin p → J × (Fin N →₀ ℕ)) (M' : Matrix (Fin p) (Fin p) E),
      M' * (Matrix.of fun a b => δ a ((G h (α b).1).coeff (α b).2)) = 1 ∧
        ∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (fun t => M' (I t)) ∈ O

def descent_scheme_ambient_hypotheses_valuation_transfer (Q : ∀ (E Ω R R' : Type) [Field E] [Field Ω] [Field R] [Field R'] [Algebra E Ω] [Algebra E R] [Algebra Ω R'],
    Prop) : Prop := ∀ (E Ω R R' : Type) [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Field R] [Field R']
  [Algebra E Ω] [Algebra E R] [Algebra Ω R'] (j : R →+* R'), derivation_approximation_framework.field_extension_finitely_generated E R → ramification_index_def (algebraMap E Ω) j → Q E Ω R R'

def Spec : Prop := descent_scheme_ambient_hypotheses_valuation_transfer fun E Ω R R' _ _ _ _ _ _ _ => ∀ (ι κ : Type) [Finite ι] [Finite κ] (x : ι → R')
  (U : κ → Set ι), (∀ u, adjoin Ω (x '' U u) = ⊤) → ∃ T : Set Ω, T.Finite ∧ ∀ (B : Subalgebra E Ω) (σ : B →ₐ[E] E),
    T ⊆ B → ∃ x' : ι → R, (∀ u, adjoin E (x' '' U u) = ⊤) ∧ ∀ P : MvPolynomial ι B,
      eval₂ ((algebraMap Ω R').comp (B.val : B →+* Ω)) x P = 0 → eval₂ ((algebraMap E R).comp (σ : B →+* E)) x' P = 0

def transfer_of_degree_bound : Prop := descent_scheme_ambient_hypotheses_valuation_transfer fun E Ω R R' _ _ _ _ _ _ _ => ∀ (n p : ℕ), (min_transcendence_degree_bound n p E R ↔ min_transcendence_degree_bound n p Ω R') ∧
  ∀ τ : Fin p → Ω, min_transcendence_degree_bound n p E R → generates_over_adjoin_tower n R' τ → ∀ a, IsAlgebraic E (τ a)

def ramification_height : Prop := ∀ (n p : ℕ) (E Ω R' : Type) [Field E] [CharZero E] [Field Ω] [Field R'] [Algebra E Ω] [Algebra Ω R']
  (τ : Fin p → E), Algebra.trdeg Ω R' = n → generates_over_adjoin_tower n R' (algebraMap E Ω ∘ τ) → ∃ (R : Type) (_ : Field R) (_ : Algebra E R)
    (j : R →+* R'), derivation_approximation_framework.field_extension_finitely_generated E R ∧ ramification_index_def (algebraMap E Ω) j ∧ generates_over_adjoin_tower n R τ ∧ (GT.transcendence_basis_derivation_property Ω R' → GT.transcendence_basis_derivation_property E R)

def ratio_bounded_by_infimum : Prop := ∀ (n : ℕ) (K R R' : Type) [Field K] [CharZero K] [Field R] [Field R'] [Algebra K R]
  [Algebra (AlgebraicClosure K) R'] (j : R →+* R'), derivation_approximation_framework.field_extension_finitely_generated K R → derivation_approximation_framework.algebraic_elements_in_bottom K R → Algebra.trdeg K R = n →
  ramification_index_def (algebraMap K (AlgebraicClosure K)) j → ∃ (p : ℕ) (τ : Fin p → K), AlgebraicIndependent ℚ τ ∧
    generates_over_adjoin_tower n R' (algebraMap K (AlgebraicClosure K) ∘ τ) ∧ min_transcendence_degree_bound n p (AlgebraicClosure K) R'

def transfer_to_algebraically_closed : Prop := ∀ (n p : ℕ) (E Ω R R' : Type) [Field E] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic E] [Field Ω] [IsAlgClosed Ω] [Field R] [Field R']
  [Algebra E Ω] [Algebra.IsAlgebraic E Ω] [Algebra E R] [Algebra Ω R'] (j : R →+* R') (τ : Fin p → E), derivation_approximation_framework.field_extension_finitely_generated algebraic_closure_Q_galois_stabilizer_arithmetic E →
  IsTranscendenceBasis algebraic_closure_Q_galois_stabilizer_arithmetic τ → derivation_approximation_framework.algebraic_elements_in_bottom E R → Algebra.trdeg E R = n → ramification_index_def (algebraMap E Ω) j → min_transcendence_degree_bound n p Ω R' →
    algebraicity_property E R

def valuation_bound_with_derivations_ambient_hypotheses_valuation_transfer : Prop := ∀ (N n d p : ℕ) (E L R J H : Type) [Field E] [CharZero E] [IsAlgClosed E] [Field L] [CharZero L]
  [Algebra E L] [Field R] [Algebra E R] [Fintype J] [Fintype H] [Nonempty H] (τ : Fin p → E) (G : H → J → exponential_map_posdef N E)
  (x : H → Fin N → R), 0 < p → IsTranscendenceBasis ℚ τ → Algebra.trdeg E R = n → GT.transcendence_basis_derivation_property E R → min_transcendence_degree_bound n p E R →
  (∀ h, homogeneous_effective_property n d 0 0 (G h) ∧ between_geodesic_inequality (G h) (x h)) → ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧
    ∀ O : ValuationSubring L, Over ℚ O → (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (algebraMap E L (τ a)) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), algebraMap E L (one_2 τ i) * rel_prod_x π (fun t => M' (I t)) ∈ O) ∧
      ∀ h (D : Fin m → Derivation ℚ L L), exists_lift_with_bounded_coeff (N - (n + 1)) O (span_2 (algebraMap E L) (G h)) →
        (∀ t j α, D t (algebraMap E L ((G h j).coeff α)) ∈ O) →
          ∀ i, algebraMap E L (one_2 τ i) * rel_prod_x π (fun t a => D t (algebraMap E L (τ a))) ∈ O

def intermediate_field_property (Q : ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] (_ : IntermediateField ℚ Ω),
    Prop) : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω] (p : ℕ)
  (τ : Fin p → K) (E : IntermediateField ℚ Ω), derivation_approximation_framework.field_extension_finitely_generated ℚ K → AlgebraicIndependent ℚ τ →
  (∀ z, z ∈ E ↔ IsAlgebraic (adjoin ℚ (Set.range (algebraMap K Ω ∘ τ))) z) → Q K Ω E

def transcendence_basis_valuation_condition : Prop := intermediate_field_property fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring Ω)
  (u : σ → K) (i : σ), derivation_approximation_framework.transcendence_basis_special_element ℚ (O.comap (algebraMap K Ω)) u i → (E : Set Ω) ⊆ O ∨ ∃ (q : ℕ) (w : Fin q → Ω) (θ : Ω)
    (V : Subring E) (χ : Polynomial (MvPolynomial (Fin q) V)) (ev : MvPolynomial (Fin q) V →+* Ω),
    ev = eval₂Hom ((E.val : E →+* Ω).comp V.subtype) w ∧ IsTranscendenceBasis E w ∧ (∀ a : V, ((a : E) : Ω) ∈ O) ∧
    (∀ P, O.valuation (ev P) < 1 ↔ ∀ α, O.valuation ((P.coeff α : E) : Ω) < 1) ∧ (∀ j, w j ∈ O) ∧ χ.Monic ∧
    Irreducible (χ.map (map V.subtype)) ∧ χ.eval₂ ev θ = 0 ∧ O.valuation (χ.derivative.eval₂ ev θ) = 1 ∧
    (∀ s : K, algebraMap K Ω s ∈ O → ∃ a b : Polynomial (MvPolynomial (Fin q) V), O.valuation (b.eval₂ ev θ) = 1 ∧
      algebraMap K Ω s * b.eval₂ ev θ = a.eval₂ ev θ) ∧ ∀ D : Derivation ℚ Ω Ω,
      derivation_approximation_framework.good_matrix_predicate D O (Set.range (algebraMap K Ω)) → ∀ a : V, D ((a : E) : Ω) ∈ O

def descent_data_frobenius_lifting : Prop := intermediate_field_property fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring Ω)
  (u : σ → K) (i : σ) (B : Subalgebra E Ω) (ι : Type) [Finite ι] (s : ι → B), B.FG →
  derivation_approximation_framework.transcendence_basis_special_element ℚ (O.comap (algebraMap K Ω)) u i → (∀ a, (s a : Ω) ∈ O ∧ (s a : Ω) ∈ Set.range (algebraMap K Ω)) →
    ∃ φ : B →ₐ[E] E, ∀ a, (φ (s a) : Ω) ∈ O ∧
      ∀ D : Derivation ℚ Ω Ω, derivation_approximation_framework.good_matrix_predicate D O (Set.range (algebraMap K Ω)) → D (φ (s a) : Ω) ∈ O

def scaled_increment_density : Prop := intermediate_field_property fun K Ω _ _ _ _ _ E => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (A : Subalgebra ℚ K)
  [IsFractionRing A K] (z : σ → K) (D : σ → Derivation ℚ K K) (D' : σ → Derivation ℚ Ω Ω) (B : Subalgebra E Ω) (ι : Type)
  [Finite ι] (s : ι → B), A.FG → B.FG → derivation_approximation_framework.tangent_space_structure z D → (∀ b, ∀ a ∈ A, D b a ∈ A) →
  (∀ b a, D' b (algebraMap K Ω a) = algebraMap K Ω (D b a)) → (∀ a, (s a : Ω) ∈ algebraMap K Ω '' A) →
    ∃ (q : ℕ) (φ : Fin q → B →ₐ[E] E), ∀ c : Ω, (∀ (O : ValuationSubring Ω) h, algebraMap K Ω '' A ⊆ O →
      (∀ a, (φ h (s a) : Ω) ∈ O ∧ ∀ b, D' b (φ h (s a) : Ω) ∈ O) → c ∈ O) →
        ∀ O : ValuationSubring Ω, algebraMap K Ω '' A ⊆ O → c ∈ O

def finite_adjoin_valuation_covering : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (T : Set K), T.Finite →
  adjoin k T = ⊤ → ∃ (q P : ℕ) (A : Fin q → Subalgebra k K) (z : Fin q → Fin P → K)
    (D : Fin q → Fin P → Derivation k K K), (∀ ν, (A ν).FG ∧ T ⊆ A ν ∧ derivation_approximation_framework.tangent_space_structure (z ν) (D ν) ∧
      ∀ i, z ν i ∈ A ν ∧ (z ν i)⁻¹ ∈ A ν ∧ ∀ a ∈ A ν, D ν i a ∈ A ν) ∧
    ∀ O : ValuationSubring K, Over k O → T ⊆ O → ∃ ν, (A ν : Set K) ⊆ O

def dual_valuation_transfer_consequence : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] (p m P : ℕ)
  (O : ValuationSubring L) (Z : Set K) (τ : Fin p → K) (π : (Fin m → Fin p) → L) (z : Fin P → K)
  (D : Fin P → Derivation ℚ K K), AlgebraicIndependent ℚ τ → derivation_approximation_framework.tangent_space_structure z D → (∀ i, z i ∈ Z ∧ algebraMap K L (z i) ∈ O) →
  (∀ i (I : Fin m → Fin P), algebraMap K L (one_2 τ i) * rel_prod_x π (fun t a => algebraMap K L (D (I t) (τ a))) ∈ O) →
    integral_condition_over_extension ℚ O Z τ π

def transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer : Prop := ∀ (N n d : ℕ) (K R R' J ι : Type) [Field K] [CharZero K] [Field R] [Field R'] [Algebra K R]
  [Algebra (AlgebraicClosure K) R'] [Fintype J] [Finite ι] (y : ι → K) (G : J → exponential_map_posdef N K) (x : Fin N → R) (j : R →+* R'),
  adjoin ℚ (Set.range y) = ⊤ → homogeneous_effective_property n d 0 0 G → between_geodesic_inequality G x → Algebra.trdeg K R = n → derivation_approximation_framework.algebraic_elements_in_bottom K R →
  GT.transcendence_basis_derivation_property K R → ramification_index_def (algebraMap K (AlgebraicClosure K)) j → ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K),
    AlgebraicIndependent ℚ τ ∧ π ≠ 0 ∧ generates_over_adjoin_tower n R' (algebraMap K (AlgebraicClosure K) ∘ τ) ∧ ∀ O : ValuationSubring K,
      Over ℚ O → integral_condition_over_base ℚ O {z | (∀ i, y i ∈ O) ∧ exists_lift_with_bounded_coeff (N - (n + 1)) O G → O.valuation z = 1} τ π

end ideal_saturation_main_theorems.B
