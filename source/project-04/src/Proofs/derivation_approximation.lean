import Proofs.valuation_wronskian_bound_2

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Submodule Set
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
section feasible_set_def
variable {k Ω R L κ τ ι I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
def derivative_matrix_determinant (D : κ → R → R) (f : Option κ → R) : R := (Matrix.of fun a b : Option κ => a.elim (f b) fun a => D a (f b)).det
variable (Ω) in
def span_of_images (x : ι → R) : Submodule Ω R := span Ω (range x)
variable (Ω) in
def bounded_growth_witness (D : κ → R → R) (x : ι → R) : Submodule Ω R := span_of_images Ω fun J : Option κ → ι => derivative_matrix_determinant D (x ∘ J)
variable (Ω) in
structure noetherian_condition (y : κ → R) (D : κ → R → R) (x : ι → R) (θ : R) (e N : ℕ) : Prop where
  mem : insert 1 (range y) ⊆ range x
  top : adjoin Ω (range x) = ⊤
  ne : θ ≠ 0
  pos : 0 < e
  cert : span Ω {θ} * span_of_images Ω x ^ (N + e * (Fintype.card κ + 1) + 1) ≤ bounded_growth_witness Ω D x ^ e * span_of_images Ω x ^ N
variable (Ω) in
def multiplicative_submultiplicative (D : κ → R → R) (x : ι → R) (θ : R) (a w : ℕ) : Submodule Ω R := span Ω {θ ^ a} * bounded_growth_witness Ω D x ^ w * span_of_images Ω x ^ (a - w * (Fintype.card κ + 1))
def chain_of_boxes (δ : τ → R → R) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) (ρ : ℕ) : Prop :=
  ∀ i < ρ, ∀ v ∈ V, ∀ η ∈ K i, v * η ∈ K (i + 1) ∧ ∀ a, δ a v * η ∈ K (i + 1) ∧ v * δ a η ∈ K (i + 1)
variable [Algebra Ω L] [Fintype I] [DecidableEq I]
def Z (t : τ → Ω) (y : κ → R) (ι : I → R →ₐ[Ω] L) : τ ⊕ I × κ → L := Sum.elim (algebraMap Ω L ∘ t) fun p => ι p.1 (y p.2)
variable (k) in
def good_function_structure_probabilistic_independence_bounds [Algebra k L] (t : τ → Ω) (y : κ → R) (ι : I → R →ₐ[Ω] L) (m c : ℕ) {l : ℕ} (b : Fin l → Ω) (g : L) : Prop :=
  ∀ D, tangent_space_structure (k := k) (Z t y ι) D → full_diophantine_data D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) g
variable {r : ℕ} (ψ : Fin r → R) {Λ : Type} [Fintype Λ] (j : Λ × Fin r → R →ₐ[Ω] L)
def single_element : L := ∏ l, (Matrix.of fun a b => j (l, a) (ψ b)).det
variable (k) in
def Φ [Algebra k L] : IntermediateField k L := adjoin k (range fun π : Equiv.Perm (Λ × Fin r) => single_element ψ (j ∘ π) / single_element ψ j)
variable (Ω) in
def psi_conditions : Prop := 0 < r ∧ LinearIndependent Ω ψ ∧ adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} = ⊤
end feasible_set_def
def inductive_property_wrapper (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D, field_extension_finitely_generated k Ω → IsTranscendenceBasis k t → tangent_space_structure y D → algebraic_elements_in_bottom Ω R → transcendence_basis_derivation_property Ω R → p Ω R τ κ t y D
def universal_embedding_property (k Ω R I : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Fintype I]
    (p : ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L], (I → R →ₐ[Ω] L) → Prop) : Prop :=
  ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] ι, derivation_extension_data ι → p L ι
def char_zero_quantifier (p : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [CharZero k], p k

def existence_of_approximation_data_derivation_approximation_framework : Prop := uniform_bound_forall fun Ω R _ _ _ _ _ _ y D => transcendence_basis_derivation_property Ω R → ∃ (M : ℕ) (x : Fin M → R) (θ : R) (e N : ℕ), noetherian_condition Ω y (D ·) x θ e N
def uniform_approximation_bound_derivation_approximation_framework : Prop := uniform_bound_forall fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N, noetherian_condition Ω y (D ·) x θ e N → transcendence_basis_derivation_property Ω R ∧
  ∀ a w, w * (Fintype.card κ + 1) ≤ a → ∀ g ∈ multiplicative_submultiplicative Ω (D ·) x θ a w, full_diophantine_data D (e * a + w) (fun _ => 1) g
def main_implication_chain_derivation_approximation_framework_6 : Prop := existence_of_approximation_data_derivation_approximation_framework → uniform_approximation_bound_derivation_approximation_framework → implies_full_data → height_reduction_statement → height_property_from_product_bound → height_property_from_algebraically_independent_set → height_property_simplified_transfer
def factorization_with_degree_bound : Prop := char_zero_quantifier fun k _ => inductive_property_wrapper k fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ M (x : Fin M → R) θ e N, noetherian_condition Ω y (D ·) x θ e N → ∀ a w, w * (Fintype.card κ + 1) ≤ a →
  ∀ U ≤ multiplicative_submultiplicative Ω (D ·) x θ a w, ∃ (l : ℕ) (b : Fin l → Ω) (n : ℕ) (g : Fin n → R), span_of_images Ω g = U ∧ range t ⊆ range b ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, universal_embedding_property k Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, good_function_structure_probabilistic_independence_bounds k t y ι (e * a + w) c b (∏ i, ι i (g (J i)))
def inductive_step_over_Q : Prop := uniform_bound_forall fun Ω R _ _ _ _ _ _ y D => ∀ (ι : Type) [Fintype ι] (x : ι → R), ∃ δ ≠ 0, ∃ (c n : ℕ) (μ : Fin n → R), ∀ m a g,
  full_diophantine_data D m (fun O => ht x O ^ a) g → δ ^ (m + a + 1) * g ∈ span Ω (insert 1 (range y)) ^ (c * (m + a + 1)) * span_of_images Ω μ
def frequently_rank_product_bound : Prop := uniform_bound_forall fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N, noetherian_condition Ω y (D ·) x θ e N → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (V : Submodule Ω R) m ρ,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → V.FG → 0 < m → ∃ (l : ℕ) (K : ℕ → Submodule Ω R), ρ * (Fintype.card κ + 1) ≤ l ∧ chain_of_boxes (δ ·) V K ρ ∧
    (∀ i ≤ ρ, K i ≤ multiplicative_submultiplicative Ω (D ·) x θ (m * l) (i * m)) ∧ ∃ d ∈ span_of_images Ω x ^ (m * l), d ≠ 0 ∧ θ ^ (m * l) * d ∈ K 0
def homogeneous_polynomial_factorization_derivation_approximation_framework : Prop := uniform_bound_forall fun Ω R κ _ _ _ _ _ _ D => ∀ M (x : Fin M → R) l (J : Option κ → Fin M), derivative_matrix_determinant (D ·) (x ∘ J) ≠ 0 → ∀ d ∈ span_of_images Ω x ^ l, d ≠ 0 →
  ∃ l', ∃ d' ∈ span_of_images Ω x ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) Ω), P.IsHomogeneous (l + l') ∧ d * d' = MvPolynomial.aeval (x ∘ J) P

def transcendence_basis_extension_derivation_approximation_framework : Prop := inductive_property_wrapper dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), psi_conditions Ω ψ ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), universal_embedding_property dual_algebraic_closure_Q Ω R (Λ × Fin r) fun _ _ _ _ _ ι => good_function_structure_probabilistic_independence_bounds dual_algebraic_closure_Q t y ι m c b (g • single_element ψ ι)
def field_extension_approximation_property (k : Type) [Field k] : Prop := inductive_property_wrapper k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), (∀ i, full_diophantine_data D m (fun _ => 1) (ψ i)) ∧
  ∀ n, universal_embedding_property k Ω R (Fin n) fun _ _ _ _ _ ι => ∃ a : (Fin n → Fin r) → Ω, good_function_structure_probabilistic_independence_bounds k t y ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0
def measurable_homomorphism_extension_exists : Prop := ∀ (Ω L S τ κ : Type) [Field Ω] [Field L] [Field S] [Algebra dual_algebraic_closure_Q Ω] [Algebra Ω L] [Algebra dual_algebraic_closure_Q L] [IsScalarTower dual_algebraic_closure_Q Ω L] [Algebra dual_algebraic_closure_Q S]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S), field_extension_finitely_generated dual_algebraic_closure_Q L →
  IsTranscendenceBasis dual_algebraic_closure_Q t → transcendence_basis_special_element dual_algebraic_closure_Q O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : dual_algebraic_closure_Q, ∃ h, φ ⟨algebraMap dual_algebraic_closure_Q L c, h⟩ = algebraMap dual_algebraic_closure_Q S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) →
  transcendence_basis_derivation_property (adjoin dual_algebraic_closure_Q (range s)) S → transcendence_basis_derivation_property Ω L

def godel_class_exists : Prop := uniform_bound_forall fun k L σ _ _ _ _ _ z D => ∀ (O : ValuationSubring L) i π D', transcendence_basis_special_element k O z i → uniform_random_variable O π → tangent_space_structure (k := k) (Function.update z i π) D' →
  (∃ e : ℕ, 0 < e ∧ O.valuation (wronskian_det_derivation_valuation_bounds_6 D' z * π / z i - e) < 1) ∧ ∀ (S : Type) [Field S] [Algebra k S] (φ : O →+* S) (w : {j // j ≠ i} → S) Δ, IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨z j.1, h⟩ = w j) → tangent_space_structure (k := k) w Δ → ∀ j (f : O), ∃ h, φ ⟨D j.1 f, h⟩ = Δ j (φ f)
def approximation_property_transfer_derivation_approximation_framework : Prop := field_extension_approximation_property dual_algebraic_closure_Q → ∀ (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F], field_extension_finitely_generated dual_algebraic_closure_Q F → field_extension_approximation_property F
def valuation_subring_membership_criterion_derivation_approximation_framework : Prop := char_zero_quantifier fun k _ => inductive_property_wrapper k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ (O : ValuationSubring R) i₀, transcendence_basis_special_element k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i₀) →
  ∀ n, universal_embedding_property k Ω R (Fin (n + 1)) fun L _ _ _ _ ι => let T := {O' : ValuationSubring L | transcendence_basis_special_element k O' (Z t y ι) (.inl i₀) ∧ ∀ i, O'.comap (ι i : R →+* L) = O}
    (∀ (A : Type) [Fintype A] (f : A → Fin (n + 1) → R), (∀ O' ∈ T, ∑ a, ∏ i, ι i (f a i) ∈ O') → ∑ a, ∏ i, f a i ∈ O) ∧
    (uniform_random_variable O (algebraMap Ω R (t i₀)) → ∀ O' ∈ T, ∀ D, tangent_space_structure (k := k) (Z t y ι) D → ∀ a, is_orthogonal_all_levels (D a) O' univ)
def algebraic_independence_transfer_derivation_approximation_framework : Prop := char_zero_quantifier fun k _ => field_extension_approximation_property k → inductive_property_wrapper k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => transcendence_basis_derivation_property k Ω → transcendence_basis_derivation_property k R
def main_conclusion_implication_derivation_approximation_framework : Prop := implies_full_data → height_transfer_through_algebraic_map_derivation_approximation_framework → height_property_simplified_transfer → (∀ (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F], field_extension_finitely_generated dual_algebraic_closure_Q F → field_extension_approximation_property F) → algebraic_independence_transfer_derivation_approximation_framework → transitivity_of_finitely_generated_property
def inductive_step_on_derivations (p : ∀ (k Ω R : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] (r : ℕ), (Fin r → R) → Prop) : Prop :=
  entropy_method_data fun k Ω R _ _ _ _ _ _ => field_extension_finitely_generated Ω R → algebraic_elements_in_bottom Ω R → ∀ r ψ, psi_conditions Ω ψ → p k Ω R r ψ
def matrix_rank_condition : Prop := inductive_step_on_derivations fun k Ω R _ _ _ _ _ r ψ => ∀ (Λ : Type) [Fintype Λ], universal_embedding_property k Ω R (Λ × Fin r) fun L _ _ _ _ ι => single_element ψ ι ≠ 0 ∧
  (∀ (Λ' : Type) [Fintype Λ'] (e : Λ' × Fin r ↪ Λ × Fin r), Φ k ψ (ι ∘ e) ≤ Φ k ψ ι) ∧ (4 ≤ Fintype.card Λ → ∀ e : Option (Fin r) ↪ Λ × Fin r,
    ∃ A : Matrix (Fin r) (Fin r) L, A.det ≠ 0 ∧ (∀ a b, A a b ∈ ⨆ i, (ι (e i)).fieldRange) ∧ ∀ z, ∃ (c : L) (ν : Fin r → L), (∀ a, ν a ∈ Φ k ψ ι) ∧ ι z ∘ ψ = c • A.mulVec ν)
def eventual_algebraicity : Prop := inductive_step_on_derivations fun k Ω R _ _ _ _ _ r ψ => transcendence_basis_derivation_property Ω R → ∃ s₀, ∀ s ≥ s₀, universal_embedding_property k Ω R (Fin s × Fin r) fun L _ _ _ _ ι =>
  Algebra.IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) L
def existence_algebraic_intermediate_field : Prop := inductive_property_wrapper dual_algebraic_closure_Q fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∃ n > 0, universal_embedding_property dual_algebraic_closure_Q Ω R (Fin n) fun L _ _ _ _ _ =>
  ∃ W : IntermediateField dual_algebraic_closure_Q L, transcendence_basis_derivation_property dual_algebraic_closure_Q W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def emptiness_of_extension : Prop := implies_full_data → height_function_diameter_properties_derivation_approximation_framework → multivariate_polynomial_vanishing_condition → steinberg_definition → height_property_from_product_bound → height_property_from_algebraically_independent_set → matrix_rank_condition → eventual_algebraicity → transcendence_basis_extension_derivation_approximation_framework → existence_algebraic_intermediate_field
def main_theorem_implication_chain_2_derivation_approximation_framework : Prop := implies_full_data → height_transfer_through_algebraic_map_derivation_approximation_framework → height_property_simplified_transfer → height_property_existence_and_transfer_derivation_approximation_framework → steinberg_definition → property_closed_under_supremum → torus_fourier_theta_series → existence_algebraic_intermediate_field → intermediate_field_existence_for_large_n_derivation_approximation_framework
def auxiliary_implication_chain_derivation_approximation_framework : Prop := valuation_extension_property_derivation_approximation_framework → height_transfer_through_algebraic_map_derivation_approximation_framework → height_property_simplified_transfer → measurable_homomorphism_extension_exists → valuation_subring_transfer_property_derivation_approximation_framework

def schanuel_style_algebraicity : Prop := ∀ (W : Type) [Field W] [CharZero W], transcendence_basis_derivation_property ℚ W → complex_points_of_subalgebra ℚ W → Algebra.IsAlgebraic ℚ W
def triviality_of_intermediate_fields : Prop := uniform_bound_alg_closed fun Ω R _ _ _ => ∀ [CharZero Ω], complex_points_of_subalgebra ℚ Ω → complex_points_of_subalgebra Ω R → algebraic_elements_in_bottom Ω R ∧ ∀ C : IntermediateField Ω R, transcendence_basis_derivation_property Ω C → C = ⊥
def transcendence_degree_inequality_derivation_approximation_framework : Prop := ∀ (L ι ν μ : Type) [Field L] [Algebra dual_algebraic_closure_Q L] [Fintype ι] [Fintype ν] [Fintype μ] (c : ι → L) (ξ : ν → L) (e : μ → ν), ∃ s ∉ witt_ideal dual_algebraic_closure_Q c,
  ∀ (c' : ι → dual_algebraic_closure_Q) (L' : Type) [Field L'] [Algebra dual_algebraic_closure_Q L'] (index_map_x : ν → L'), s ∉ witt_ideal dual_algebraic_closure_Q c' → witt_ideal dual_algebraic_closure_Q (Sum.elim c ξ) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim (algebraMap _ L' ∘ c') index_map_x) →
    (∀ x : ν → dual_algebraic_closure_Q, witt_ideal dual_algebraic_closure_Q (Sum.elim c ξ) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim c' x) → witt_ideal dual_algebraic_closure_Q index_map_x ≤ witt_ideal dual_algebraic_closure_Q x) → transcendence_basis_derivation_property dual_algebraic_closure_Q (adjoin dual_algebraic_closure_Q (range (index_map_x ∘ e))) →
    transcendence_basis_derivation_property (adjoin dual_algebraic_closure_Q (range c)) (adjoin (adjoin dual_algebraic_closure_Q (range c)) (range (ξ ∘ e)))
def exists_convergent_height_hom : Prop := height_transfer_through_algebraic_map_derivation_approximation_framework → torus_fourier_theta_series → triviality_of_intermediate_fields → transcendence_degree_inequality_derivation_approximation_framework → separating_polynomial_property_bounded_degree_variety_conjectures
def bounded_covering_number : Prop := ∀ N δ, ∃ B : ℕ, ∀ X : Set (Fin N → dual_algebraic_closure_Q), main_sieve_estimate δ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, special_subvariety_dynamical_conjectures.is_prime_variety X Z ∧ main_sieve_estimate B Z
def prop_covering_without_solutions : Prop := bounded_covering_number → separating_polynomial_property_bounded_degree_variety_conjectures → implicit_function_data_main_multivariable_approximation
def parametric_abhyankar_scholch : Prop := implicit_function_data_main_multivariable_approximation → noetherian_fiberwise_analysis
def implication_chain_6_derivation_approximation_framework : Prop := GT.squarefree_transcendental_property → height_transfer_through_algebraic_map_derivation_approximation_framework → noetherian_fiberwise_analysis → integral_valuation_height
end derivation_approximation_framework
