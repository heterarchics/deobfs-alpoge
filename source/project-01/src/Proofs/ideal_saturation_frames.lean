import Proofs.transcendence_dual_derivations
import Proofs.derivation_approximation

noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems

structure frame_structure_ideal_saturation_main_theorems {N n : ℕ} {E R J : Type} [Field E] [Field R] [Algebra E R] (G : J → exponential_map_posdef N E) (l : Fin N)
    (S : Fin n → Fin N) (x : Fin N → R) (D : Fin n → Derivation E R R) : Prop where
  build_monic_poly : good_hypothesis G x
  one : x l = 1
  top : IntermediateField.adjoin E (Set.range x) = ⊤
  frame : derivation_approximation_framework.tangent_space_structure (x ∘ S) D

def is_prime_variety : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : approximate_eigen_valuation s N K), good_polynomial_structure_ideal_saturation_main_theorems n d a b F →
  entropy_axioms_full n d a b (witt_ideal d F)

def valuation_reduction_lift : Prop := ∀ (N n d a b : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G : J → exponential_map_posdef N E),
  (∀ j, (G j).IsHomogeneous d) → entropy_axioms_full n d a b (saturation_2 (gen G)) → ∃ (R : Type) (_ : Field R) (_ : Algebra E R) (l : Fin N)
    (S : Fin n → Fin N) (x : Fin N → R) (D : Fin n → Derivation E R R), frame_structure_ideal_saturation_main_theorems G l S x D

def induction_scheme_ideal_saturation_main_theorems (Q : ∀ (N n _d : ℕ) (E R J : Type) [Field E] [Field R] [Algebra E R] (_ : J → exponential_map_posdef N E) (_ : Fin N)
    (_ : Fin n → Fin N) (_ : Fin N → R) (_ : Fin n → Derivation E R R), Prop) : Prop :=
  ∀ (N n d : ℕ) (E R J : Type) [Field E] [CharZero E] [Field R] [Algebra E R] [Fintype J] (G : J → exponential_map_posdef N E) l S
    (x : Fin N → R) D, (∀ j, (G j).IsHomogeneous d) → frame_structure_ideal_saturation_main_theorems G l S x D → Q N n d E R J G l S x D

def derivation_frame_implies_property : Prop := induction_scheme_ideal_saturation_main_theorems fun _ n d E R _ _ _ _ G _ _ _ _ => ∀ a b, entropy_axioms_full n d a b (saturation_2 (gen G)) → derivation_approximation_framework.algebraic_elements_in_bottom E R

def bounded_degree_growth_ideal_saturation_main_theorems : Prop := induction_scheme_ideal_saturation_main_theorems fun N n _ E R _ _ _ _ G l S x D => ∀ a b e γ, exists_good_kahler_form n a b e (gen G) γ →
  (∀ (k : ℕ) (f : exponential_map_posdef N E) (O : ValuationSubring R), f.IsHomogeneous (b * k) → Over E O →
    derivation_approximation_framework.tale_point_data D O (a * k) (aeval x f / aeval x (norm_tuple γ l S) ^ k) 1) ∧ (0 < a → 0 < b → GT.transcendence_basis_derivation_property E R)

def subalgebra_induction_scheme (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (_ : Subalgebra k L), Prop) : Prop :=
  ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (B : Subalgebra k L) [IsFractionRing B L], B.FG → Q k L B

def noetherian_property_ideal_saturation_main_theorems : Prop := subalgebra_induction_scheme fun _ L _ _ _ B => Module.Finite B (integralClosure B L)

def derivation_preserves_integral : Prop := subalgebra_induction_scheme fun k L _ _ _ B => ∀ D : Derivation k L L, (∀ x ∈ B, D x ∈ B) →
  ∀ x, IsIntegral B x → IsIntegral B (D x)

def structure_differentiable_at_zero : Prop := subalgebra_induction_scheme fun k L _ _ _ B => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (D : σ → Derivation k L L) (m : ℕ)
  (g : L), (∀ i, ∀ x ∈ B, D i x ∈ B) → derivation_approximation_framework.full_data_transcendence_bounded_freeness D m (fun _ => 1) g → IsIntegral B g

def Integral : Prop := ∀ (N n d a b e q m : ℕ) (k A L J T I : Type) [Field k] [CharZero k] [CommRing A] [Field L]
  [Algebra k L] [Fintype J] [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → exponential_map_posdef N A)
  (γ : atom_collection N n a A) (l : Fin N) (S : Fin n → Fin N) (t : T → L) (y : Fin q → L) (x : I → Fin N → L)
  (D : T ⊕ I × Fin n → Derivation k L L) (g : L), (∀ j, (G j).IsHomogeneous d) → exists_good_kahler_form n a b e (gen G) γ →
  (∀ i, is_pull_family (gen G) φ (x i) ∧ x i l = 1) → (∀ c, φ c ∈ Algebra.adjoin k (Set.range y)) →
  (∀ i, (∀ u, D (.inl u) (y i) ∈ Algebra.adjoin k (Set.range y)) ∧ ∀ u, D (.inr u) (y i) = 0) →
  IntermediateField.adjoin k (Set.range y ∪ Set.range fun u : I × Fin N => x u.1 u.2) = ⊤ →
  derivation_approximation_framework.tangent_space_structure (Sum.elim t fun u => x u.1 (S u.2)) D → derivation_approximation_framework.full_data_transcendence_bounded_freeness D m (fun _ => 1) g →
    ∀ (O : ValuationSubring L) (l' : I → Fin N), Over k O → (∀ i, y i ∈ O) →
      (∀ i, x i (l' i) ≠ 0 ∧ ∀ j, x i j / x i (l' i) ∈ O) →
        g ^ a * (∏ i, eval₂ φ (x i) (norm_tuple γ l S) / x i (l' i) ^ b) ^ m ∈ O

def eventual_homogeneous_representation : Prop := induction_scheme_ideal_saturation_main_theorems fun N n _ E _ _ _ _ _ G l S x D => ∀ a b e γ, 0 < a → 0 < b →
  strong_effective_nullstellensatz_c (N - (n + 1)) G → exists_good_kahler_form n a b e (gen G) γ → ∃ k₀, ∀ k ≥ k₀, ∀ g, derivation_approximation_framework.full_data_transcendence_bounded_freeness D (a * k) (fun _ => 1) g →
    ∃ f : exponential_map_posdef N E, f.IsHomogeneous (b * k) ∧ aeval x f = g * aeval x (norm_tuple γ l S) ^ k

def is_universal_admissible : Prop := ∀ (s N n d a b : ℕ) (k E R : Type) [Field k] [CharZero k] [Field E] [Field R] [Algebra k E]
  [Algebra E R] (F F' : approximate_eigen_valuation s N E) (l l' : Fin N) (S S' : Fin n → Fin N) (x x' : Fin N → R) D D' (δ : Derivation k E E),
  0 < a → 0 < b → good_polynomial_structure_ideal_saturation_main_theorems n d a b F → good_polynomial_structure_ideal_saturation_main_theorems n d a b F' → frame_structure_ideal_saturation_main_theorems (logHeight_sum_bound d F) l S x D → frame_structure_ideal_saturation_main_theorems (logHeight_sum_bound d F') l' S' x' D' →
    derivation_coefficient_map_ideal_saturation_main_theorems δ F = 0 → ∃ Y, derivation_coefficient_map_ideal_saturation_main_theorems δ F' = matrix_differential_operator_ideal_saturation_main_theorems Y F'

def ramification_index_def {E R Ω R' : Type} [Field E] [Field R] [Field Ω] [Field R'] [Algebra E R] [Algebra Ω R'] (φ : E →+* Ω)
    (j : R →+* R') : Prop := (∀ c, j (algebraMap E R c) = algebraMap Ω R' (φ c)) ∧
  IntermediateField.adjoin Ω (Set.range j) = ⊤ ∧ Algebra.trdeg Ω R' = Algebra.trdeg E R

def residue_map_valuation_subring : Prop := ∀ (E R : Type) [Field E] [CharZero E] [Field R] [Algebra E R] (r : ℕ) (ψ : Fin r → R),
  derivation_approximation_framework.algebraic_elements_in_bottom E R → derivation_approximation_framework.psi_conditions E ψ → ∃ s₀, ∀ (L Ω I : Type) [Field L] [Algebra E L] [Field Ω] [Fintype I]
    (ι : I → R →ₐ[E] L) (i j : L →+* Ω) (g : Matrix (Fin r) (Fin r) Ω), s₀ ≤ Fintype.card I → derivation_approximation_framework.good_reduction_existence ι → g.det ≠ 0 →
    (∀ z, ∃ c : Ω, (fun u => j (ι z (ψ u))) = c • g.mulVec fun u => i (ι z (ψ u))) →
      ∃ (R' : Type) (_ : Field R') (_ : Algebra Ω R') (i' j' : R →+* R'),
        ramification_index_def (i.comp (algebraMap E L)) i' ∧ ramification_index_def (j.comp (algebraMap E L)) j'

def diophantine_approximation_transfer_ideal_saturation_main_theorems : Prop := induction_scheme_ideal_saturation_main_theorems fun _ _ _ E R _ _ _ _ G l S x _ => ∀ (Ω R' : Type) [Field Ω] [Field R'] [Algebra Ω R']
  (φ : E →+* Ω) (j : R →+* R'), derivation_approximation_framework.algebraic_elements_in_bottom E R → ramification_index_def φ j → ∃ D', frame_structure_ideal_saturation_main_theorems (span_2 φ G) l S (j ∘ x) D'

def algebraicity_property (E R : Type) [Field E] [Field R] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic E] [Algebra E R] : Prop := ∀ (r : ℕ) (ψ : Fin r → R),
  derivation_approximation_framework.psi_conditions E ψ → ∃ s₀, derivation_approximation_framework.universal_embedding_property algebraic_closure_Q_galois_stabilizer_arithmetic E R (Fin s₀ × Fin r) fun L _ _ _ _ ι =>
    ∀ w : E, IsAlgebraic (derivation_approximation_framework.Φ algebraic_closure_Q_galois_stabilizer_arithmetic ψ ι) (algebraMap E L w)

def diophantine_to_algebraicity_implication : Prop := main_implication_hypothesis_ideal_saturation_main_theorems fun _ N n d _ _ _ E _ _ _ _ F => ∀ (R : Type) [Field R] [Algebra E R] (l : Fin N)
  (S : Fin n → Fin N) (x : Fin N → R) D, frame_structure_ideal_saturation_main_theorems (logHeight_sum_bound d F) l S x D → derivation_approximation_framework.algebraic_elements_in_bottom E R → algebraicity_property E R

def valuation_bound_for_adjoin : Prop := ∀ (k K ι κ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] (z : ι → K) (w : κ → K),
  (∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range z)) (w i)) → ∃ (P : MvPolynomial ι k) (l : ℕ), 0 < l ∧
    aeval z P ≠ 0 ∧ ∀ O : ValuationSubring K, Over k O → O.valuation (aeval z P) * derivation_approximation_framework.ht w O ≤ derivation_approximation_framework.ht z O ^ l

def scalar_tower_divisibility : Prop := derivation_approximation_framework.universal_over_base algebraic_closure_Q_galois_stabilizer_arithmetic fun E R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => algebraicity_property E R → ∀ (q κ : ℕ) (w : Fin q → E),
  ∃ (r M : ℕ) (L : Type) (_ : Field L) (_ : Algebra E L) (_ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic L) (_ : IsScalarTower algebraic_closure_Q_galois_stabilizer_arithmetic E L)
    (ι : Fin r → R →ₐ[E] L) (s : L), 0 < M ∧ derivation_approximation_framework.good_reduction_existence ι ∧ s ≠ 0 ∧ ∀ D, derivation_approximation_framework.tangent_space_structure (k := algebraic_closure_Q_galois_stabilizer_arithmetic) (derivation_approximation_framework.Z t y ι) D →
      ∀ i, derivation_approximation_framework.full_data_transcendence_bounded_freeness D M (fun _ => 1) (s * (algebraMap E L (one_2 w i) ^ κ) ^ M)

def local_solution_data_group_action_analytic_solution : Prop := derivation_approximation_framework.for_all_tuples_derivations fun k L σ _ _ _ _ _ _ D => ∀ (M : ℕ) (s : L), 0 < M → ∃ (L' : Type) (_ : Field L')
  (_ : Algebra L L') (_ : Algebra k L') (_ : IsScalarTower k L L') (D' : σ → Derivation k L' L') (ω : L'),
    FiniteDimensional L L' ∧ ω ^ M = algebraMap L L' s ∧ (∀ i x, D' i (algebraMap L L' x) = algebraMap L L' (D i x)) ∧
      ∀ h : L, derivation_approximation_framework.full_data_transcendence_bounded_freeness D M (fun _ => 1) (s * h ^ M) → analytic_extension_into_cone D' (ω * algebraMap L L' h)

end ideal_saturation_main_theorems
