import Proofs.derivation_filtration

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Submodule Set
open Fintype (card)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
section feasible_set_def
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ]
def type_g (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) (m : ℕ) (w : ∀ O : ValuationSubring K, O.ValueGroup) (g : K) : Prop :=
  ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → ∀ π, proper_analytic_action_data O π → tale_point_data D O m (g * π ^ (m - m ⌈/⌉ μ O)) (w O)
def uniform_derivation_bound (D : σ → Derivation k K K) (m : ℕ) (g : K) : Prop := type_g D (fun _ => m) m (fun _ => 1) g
def abelian_module_periodicity_structure (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) : Prop := ∀ n (x : Fin n → K), ∃ m > 0, ∃ g ≠ 0, ∀ a ∈ insert 1 (range x), type_g D μ m (fun _ => 1) (g * a) ∧ uniform_derivation_bound D m (g * a)
def matrix_determinant_valuation_condition (y : σ → K) (D : σ → K → K) {M n : ℕ} (x : Fin M → K) (m : ℕ) (s : Fin n → K) {b l : ℕ} (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → σ → K) (N : ℕ) : Prop :=
  insert 1 (range y) ⊆ range x ∧ (∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ (∀ j, X i * e i j ∈ range x) ∧ ∃ o, s o ≠ 0 ∧ (∀ j, X i * s j / s o ∈ range x) ∧
    s o = (∏ j, e i j) * ((Matrix.of fun a c => D a (h i c)).det / ∏ c, h i c) ^ m) ∧ card_product_bound_T k x ^ (l + 2 + N) ≤ card_product_bound_T k (X ^ (l + 2)) * card_product_bound_T k x ^ N
end feasible_set_def
abbrev valuation_function_type (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] := ∀ (I L : Type) [Field L] [Algebra Ω L], (I → R →ₐ[Ω] L) → ValuationSubring L → ℕ
section
variable (k : Type) {Ω R L κ τ I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] (μ : valuation_function_type Ω R) (t : τ → Ω) (y : κ → R)
def valuation_function_type.one_2 : ValuationSubring R → ℕ := μ Unit R fun _ => .id Ω R
def derivation_compatibility_condition_derivation_approximation_framework [Algebra Ω L] [Fintype I] [DecidableEq I] [Algebra k L] (ι : I → R →ₐ[Ω] L) (m c : ℕ) {l : ℕ} (b : Fin l → Ω) (g : L) : Prop :=
  ∀ D, tangent_space_structure (k := k) (Z t y ι) D → type_g D (μ I L ι) m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) g
structure graded_system [Algebra k Ω] (D : κ → Derivation Ω R R) : Prop where
  inv : ∀ (I I' L L' : Type) [Field L] [Algebra Ω L] [Field L'] [Algebra Ω L'] [Fintype I] (ι : I → R →ₐ[Ω] L) (e : I' ≃ I) (α : L ≃ₐ[Ω] L') O, good_reduction_existence ι →
    μ I' L' (fun i => (α : L →ₐ[Ω] L').comp (ι (e i))) O = μ I L ι (O.comap (α : L →+* L'))
  fin : ∃ (n : ℕ) (x : Fin n → R), ∀ O, derivation_on_ideal_derivation_extension_algebraic Ω O → (∀ i, x i ∈ O) → μ.one_2 O = 1
  sigma_tendsto_at_top : abelian_module_periodicity_structure D μ.one_2
  leading_exponent : ∀ m > 0, ∀ n (g : Fin n → R), (∀ i, type_g D μ.one_2 m (fun _ => 1) (g i) ∧ uniform_derivation_bound D m (g i)) → ∃ (l : ℕ) (b : Fin l → Ω),
    ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, universal_embedding_property k Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, derivation_compatibility_condition_derivation_approximation_framework k μ t y ι m c b (∏ i, ι i (g (J i)))
end
def induction_on_setup (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → valuation_function_type Ω R → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D μ, field_extension_finitely_generated k Ω → IsTranscendenceBasis k t → tangent_space_structure y D → algebraic_elements_in_bottom Ω R → graded_system k μ t y D → p Ω R τ κ t y D μ
def def_differential_ideal_condition : Prop := for_all_tuples_derivations fun k K _ _ _ _ _ _ _ D => ∀ μ m w, (∃ U : Submodule k K, ∀ g, g ∈ U ↔ type_g D μ m w g) ∧ (∀ g, full_data_transcendence_bounded_freeness D m w g → type_g D μ m w g) ∧
  ∀ g, type_g D μ m w g → (∀ m' w' g', type_g D μ m' w' g' → type_g D μ (m + m') (fun O => w O * w' O) (g * g')) ∧ (∀ w' μ', (∀ O, w O ≤ w' O ∧ (μ' O = 0 ∨ 0 < μ O ∧ μ O ≤ μ' O)) → type_g D μ' m w' g) ∧
    ∀ n (x : Fin n → K), (∀ O, derivation_on_ideal_derivation_extension_algebraic k O → (∀ i, x i ∈ O) → μ O = 1) → full_data_transcendence_bounded_freeness D m (fun O => w O * ht x O ^ m) g
def def_factorization_condition : Prop := for_all_tuples_derivations fun F K κ _ _ _ _ _ _ D => ∀ m > 0, ∀ s ≠ 0, uniform_derivation_bound D m s → ∀ O : ValuationSubring K, Over F O → ∃ (l : ℕ) (e : Fin l → K) (h : κ → K),
  (∀ j, e j ∈ O) ∧ (∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j) ∧ s = (∏ j, e j) * (wronskian_2x2 D h / ∏ c, h c) ^ m
def def_integral_closure_condition : Prop := for_all_tuples_derivations fun F K κ _ _ _ _ _ y D => ∀ m > 0, ∀ n (s : Fin n → K), s ≠ 0 → (∀ i, uniform_derivation_bound D m (s i)) → quotients_generate_top F (range s) →
  ∃ (M b l N c : ℕ) (x : Fin M → K) (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → κ → K) (θ : K), matrix_determinant_valuation_condition (k := F) y (D ·) x m s X e h N ∧ adjoin F (range x) = ⊤ ∧
    θ ≠ 0 ∧ 0 < c ∧ (∀ i, θ * x i ∈ card_product_bound_T F s ^ c) ∧ ∀ i, ∀ d ≠ (0 : K), ∃ (P : MvPolynomial κ F) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧
      X i ^ A * (∏ j, e i j) ^ B * (MvPolynomial.aeval (h i) P / (d * ∏ a, h i a ^ γ a)) ∈ card_product_bound_T F x ^ A
def def_derivation_filter_condition : Prop := for_all_char_zero_fields fun Ω R _ _ _ => ∀ M (x : Fin M → R), ∀ θ ≠ (0 : R), 1 ∈ range x → adjoin Ω (range x) = ⊤ → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (V : Submodule Ω R) ρ,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → V.FG → ∃ c : ℕ, ∃ d ≠ (0 : R), ∀ l : ℕ, ∃ K : ℕ → Submodule Ω R, chain_of_boxes (δ ·) V K ρ ∧
    (∀ i ≤ ρ, K i ≤ span Ω {θ ^ l} * card_product_bound_T Ω x ^ c) ∧ θ ^ l * d ∈ K 0
def def_witness_condition_A : Prop := induction_on_setup dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), psi_conditions Ω ψ ∧ (∀ i, type_g D μ.one_2 m (fun _ => 1) (ψ i)) ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), universal_embedding_property dual_algebraic_closure_Q Ω R (Λ × Fin r) fun _ _ _ _ _ ι => derivation_compatibility_condition_derivation_approximation_framework dual_algebraic_closure_Q μ t y ι m c b (g • single_element ψ ι)
def def_witness_condition_B : Prop := induction_on_setup dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), (∀ i, type_g D μ.one_2 m (fun _ => 1) (ψ i)) ∧
  ∀ n, universal_embedding_property dual_algebraic_closure_Q Ω R (Fin n) fun _ _ _ _ _ ι => ∃ a : (Fin n → Fin r) → Ω, derivation_compatibility_condition_derivation_approximation_framework dual_algebraic_closure_Q μ t y ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0
end derivation_approximation_framework
