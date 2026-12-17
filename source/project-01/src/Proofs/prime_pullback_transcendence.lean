import Proofs.homogeneous_injective_descent
import Proofs.homogeneous_polynomial_grading
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial IntermediateField E291425 Matrix
open reduction_valuation_roth (ratio_in_field sqrt_eight_lambda_eta)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield reducible_to_good_system Lift torus_embedding_data valuation_span_membership derivative_integral_vanishing godel_class_exists existence_of_Hodge_point iterate_property_transfer)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]

def equivariant_projection (f : homogeneous_injective_system κ 2) (q : hermitian_complex_structure κ 2) : Prop := Prime q ∧ complex_structure_matrix q ∧ ∃ l, 0 < l ∧ q ∣ (f.pow l).pull q
def valuation_algebraic_dependence_2 (f : homogeneous_injective_system κ 2) (A : hermitian_complex_structure κ 2) : Prop := complex_structure_matrix A ∧ ∀ E, Prime E → E ∣ A → ∃ q m, equivariant_projection f q ∧ E ∣ (f.pow m).pull q
def n_fibering_set (f : homogeneous_injective_system κ 2) : Prop := ∀ G : hermitian_complex_structure κ 2, G ≠ 0 → ∃ E, Prime E ∧ valuation_algebraic_dependence_2 f E ∧ ¬ E ∣ G
def valuation_span_bounds (f : homogeneous_injective_system κ 2) : Prop := ∃ (l m : ℕ) (A : Fin 2 → hermitian_complex_structure κ 2) (ψ : homogeneous_injective_system κ 1), 0 < l ∧ 2 ≤ ψ.d ∧
  (∀ i, (A i).IsHomogeneous m) ∧ LinearIndependent κ A ∧ ∀ i, (f.pow l).pull (A i) = bind₁ A (ψ.F i)
structure valuation_compatible_data (f : homogeneous_injective_system κ 2) (x : Fin 3 → Ω) (φ : Ω →ₐ[κ] Ω) (u : Ω) : Prop where
  lift : Lift f.F x φ
  alg : IsAlgebraic (adjoin κ (ratio_in_field x)) u
  commutator_set : Transcendental κ u
  keep : IsAlgebraic κ⟮u⟯ (φ u)
def up (Ω : Type) [Field Ω] [Algebra κ Ω] (f : homogeneous_injective_system κ 2) : hermitian_complex_structure Ω 2 →ₐ[Ω] hermitian_complex_structure Ω 2 := bind₁ fun i => map (algebraMap κ Ω) (f.F i)
def divisibility_condition_construction_data (f : homogeneous_injective_system κ 2) (b : ℕ) (q : hermitian_complex_structure Ω 2) : Prop :=
  Prime q ∧ complex_structure_matrix q ∧ ∀ i, ∃ r, complex_structure_matrix r ∧ r.totalDegree ≤ b ∧ q ∣ up Ω (f.pow i) r
def eval_tuple (q : hermitian_complex_structure Ω 2) : Set Ω := {c | ∃ α β, c = q.coeff α / q.coeff β}
def Base (x : Fin 3 → Ω) (u : Ω) (y : Fin 3 → κ) : Prop := ∀ P : MvPolynomial (Option (Fin 3)) κ,
  aeval (fun o => o.elim u x) P = 0 → aeval (fun o => o.elim u fun i => algebraMap κ Ω (y i)) P = 0
structure homogeneous_prime_annihilator (m : ℕ) (ι : Fin 3 → hermitian_complex_structure κ 1) (q : hermitian_complex_structure κ 2) : Prop where
  hom : (∀ i, (ι i).IsHomogeneous m) ∧ q.IsHomogeneous m
  nz : ∀ t, (∀ i, eval t (ι i) = 0) → t = 0
  prime : Prime q
  on : bind₁ ι q = 0
def scaled_y0 (ι : Fin 3 → hermitian_complex_structure κ 1) (t : Fin 2 → Ω) : Fin 3 → Ω := fun i => aeval t (ι i)
abbrev zero_counting_open_domain : Type := Fin 3 ⊕ Fin 2
def weighted_homogeneous_approximation_germ_main (P : MvPolynomial zero_counting_open_domain κ) (e : ℕ × ℕ) : Prop :=
  P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1)) e
def isometry_structure (R : Finset (MvPolynomial zero_counting_open_domain κ)) (y : Fin 3 → Ω) (s : Fin 2 → Ω) : Prop := ∀ P ∈ R, aeval (Sum.elim y s) P = 0
structure forward_invariant_set_structure (f : homogeneous_injective_system κ 2) (l : ℕ) (ψ : homogeneous_injective_system κ 1) (R : Finset (MvPolynomial zero_counting_open_domain κ)) : Prop where
  pos : 0 < l ∧ 2 ≤ ψ.d
  weighted_approx_exists : ∀ P ∈ R, ∃ e, weighted_homogeneous_approximation_germ_main P e
  fwd : ∀ (y : Fin 3 → κ) s, isometry_structure R y s → isometry_structure R ((f.pow l).primrec_fst_of_tuple y) (ψ.primrec_fst_of_tuple s)
  base : ∀ y : Fin 3 → κ, (∀ s, isometry_structure R ((f.pow l).primrec_fst_of_tuple y) s) → ∀ s, isometry_structure R y s
def linear_dependence_dichotomy (f : homogeneous_injective_system κ 2) (Y : Set (zero_counting_open_domain → κ)) : Prop := ∀ l ψ R (A : Fin 2 → MvPolynomial zero_counting_open_domain κ) e, forward_invariant_set_structure f l ψ R →
  (∀ i, weighted_homogeneous_approximation_germ_main (A i) e) → (∀ z ∈ Y, isometry_structure R (z ∘ .inl) fun i => eval z (A i)) →
  (∀ z ∈ Y, ∀ s, isometry_structure R (z ∘ .inl) s) ∨ ∃ c : Fin 2 → κ, c ≠ 0 ∧ ∀ z ∈ Y, ∑ i, c i * eval z (A i) = 0
def eval_separating_set (Y : Set (zero_counting_open_domain → κ)) : Prop := ∀ G : hermitian_complex_structure κ 2, complex_structure_matrix G → ∃ z ∈ Y, eval (z ∘ .inl) G ≠ 0
def spectral_decomposition_core (f : homogeneous_injective_system κ 2) (kt : Subfield κ) (Y : Set (zero_counting_open_domain → κ)) : Prop := ∀ A B, valuation_algebraic_dependence_2 f A → valuation_algebraic_dependence_2 f B →
  A.totalDegree = B.totalDegree → ∀ z ∈ Y, ∀ z' ∈ Y,
    eval (z ∘ .inl) A * eval (z' ∘ .inl) B / (eval (z ∘ .inl) B * eval (z' ∘ .inl) A) ∈ kt

structure dynamical_system_structure (f : homogeneous_injective_system κ 2) {P : Type} (p : ℤ → P → Fin 3 → Ω) (φ : ℤ → P → P) (e : ℤ → ℕ) (N : ℤ → Set P → Prop)
    (Z₂ : ℤ → hermitian_complex_structure κ 2 → Set P) : Prop where
  ne : ∀ j a, p j a ≠ 0
  app : ∀ j a, ∃ c : Ω, p (j + 1) (φ j a) = c • f.primrec_fst_of_tuple (p j a)
  deg : (∀ j, 0 < e j ∧ e j ≤ f.d ^ 2) ∧ ∀ i : ℕ, f.d ^ i ≤ f.d * ∏ l ∈ Finset.range i, e l
  mono : ∀ j s s', s ⊆ s' → N j s' → N j s
  union : ∀ j s s', N j s → N j s' → N j (s ∪ s')
  pre : ∀ j s, N (j + 1) s ↔ N j (φ j ⁻¹' s)
  mapped_sub : ∀ j s, N j s → N (j + 1) (φ j '' s)
  card : ∀ j, N (j + 1) {a | (φ j ⁻¹' {a}).ncard ≠ e j}
  inj : ∀ j a a', φ j a = φ j a' → (∃ c : Ω, p j a' = c • p j a) → aeval (p j a) f.to_matrix ≠ 0 → a = a'
  sub : ∀ j A, ∀ a ∈ Z₂ j A, aeval (p j a) A = 0
  mul : ∀ j A B a, complex_structure_matrix A → complex_structure_matrix B →
    (a ∈ Z₂ j (A * B) ↔ a ∈ Z₂ j A ∨ a ∈ Z₂ j B ∨ aeval (p j a) A = 0 ∧ aeval (p j a) B = 0)
  pull : ∀ j, ∃ s, N j s ∧ ∀ A, complex_structure_matrix A → ∀ a ∉ s, (a ∈ Z₂ j (f.pull A) ↔ φ j a ∈ Z₂ (j + 1) A)
  frobenius_composition : ∀ j (A B : hermitian_complex_structure κ 2), complex_structure_matrix A → complex_structure_matrix B → IsRelPrime A B → N j {a | aeval (p j a) A = 0 ∧ aeval (p j a) B = 0}
  sq : ∀ j H, complex_structure_matrix H → (∀ u, Squarefree ((f.pow u).pull H)) → N j (Z₂ j H)
abbrev dual_basis_structure_galois_valuation_descent (κ : Type) [Field κ] : Type := FractionRing (hermitian_complex_structure κ 2)
def adjugate_matrix_from_b (A B : hermitian_complex_structure κ 2) : dual_basis_structure_galois_valuation_descent κ := algebraMap _ _ A / algebraMap _ _ B
def cross_ratio_field (κ : Type) [Field κ] : IntermediateField κ (dual_basis_structure_galois_valuation_descent κ) := adjoin κ (Set.range fun i : Fin 3 × Fin 3 => adjugate_matrix_from_b (X i.1) (X i.2))
structure good_intermediate_field (f : homogeneous_injective_system κ 2) (T : Set (hermitian_complex_structure κ 2)) (O : IntermediateField κ (dual_basis_structure_galois_valuation_descent κ)) : Prop where
  lt : O < cross_ratio_field κ
  orbit_set_is_closed : ∀ a ∈ cross_ratio_field κ, IsAlgebraic O a → a ∈ O
  pull : ∀ A B, adjugate_matrix_from_b A B ∈ O → adjugate_matrix_from_b (f.pull A) (f.pull B) ∈ O
  monotone_in_exponent_height_place_bounds_3 : ∀ (r m : ℕ) (A : Fin (r + 1) → hermitian_complex_structure κ 2), (∀ i, A i ∈ T ∧ A i ≠ 0 ∧ (A i).IsHomogeneous m) → ∑ i, A i = 0 →
    LinearIndependent κ (fun i : Fin r => A i.succ) → ∀ i, adjugate_matrix_from_b (A i) (A 0) ∈ O

structure degree_sequence_compatibility (f : homogeneous_injective_system κ 2) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → hermitian_complex_structure Ω 1) (q : ℕ → hermitian_complex_structure Ω 2) (φ : ℕ → homogeneous_injective_system Ω 1) : Prop where
  pr : ∀ j, m j ≤ b ∧ homogeneous_prime_annihilator (m j) (ι j) (q j)
  step : ∀ j, ∃ c : Ω, ∀ i, (φ j).pull (ι (j + 1) i) = C c * bind₁ (ι j) (map (algebraMap κ Ω) (f.F i))
def One (f : homogeneous_injective_system κ 2) (ι : Fin 3 → hermitian_complex_structure Ω 1) : Prop := ∀ (l : ℕ) (Z : Finset (hermitian_complex_structure κ 2)), 0 < l → Z.Nonempty →
  (∀ G ∈ Z, complex_structure_matrix G) → (∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).primrec_fst_of_tuple y) G = 0) →
  ∀ t t' : Fin 2 → Ω, t ≠ 0 → (∀ G ∈ Z, aeval (scaled_y0 ι t) G = 0 ∧ aeval (scaled_y0 ι t') G = 0) → ∃ c : Ω, t' = c • t
structure good_sequence_over_base (f : homogeneous_injective_system κ 2) (kt : Subfield κ) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → hermitian_complex_structure κ 1) (q : ℕ → hermitian_complex_structure κ 2)
    (φ : ℕ → homogeneous_injective_system κ 1) (Y : ℕ → Set (zero_counting_open_domain → κ)) : Prop where
  subgroup_closure_from_finite_rank : degree_sequence_compatibility f b m ι q φ
  valuation_uniform_small_multiple : ∀ j i, closure_under_ops_analytic_closure_operations kt ((φ j).F i)
  ne : ∀ i j, q i ∣ q j → i = j
  one : ∀ j, One f (ι j)
  co_decomposition_existence : ∀ j, (∀ z ∈ Y j, z ∘ .inl = scaled_y0 (ι j) (z ∘ .inr)) ∧ ∀ G : hermitian_complex_structure κ 1, complex_structure_matrix G → ∃ z ∈ Y j, eval (z ∘ .inr) G ≠ 0
  fx : ∀ j, linear_dependence_dichotomy f (Y j)
structure generic_point_structure (f : homogeneous_injective_system κ 2) (kt : Subfield κ) (subfield_omega : Subfield Ω) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → hermitian_complex_structure Ω 1)
    (q : ℕ → hermitian_complex_structure Ω 2) (φ : ℕ → homogeneous_injective_system Ω 1) : Prop where
  subgroup_closure_from_finite_rank : degree_sequence_compatibility f b m ι q φ
  orbit_set_is_closed : algebraically_closed_in_subfield subfield_omega
  valuation_uniform_small_multiple : ∀ j i, closure_under_ops_analytic_closure_operations subfield_omega ((φ j).F i)
  matrix_factorization_consequence : torus_embedding_data kt (Subtype.val : subfield_omega → Ω)
  gen : ∀ G : hermitian_complex_structure κ 2, q 0 ∣ map (algebraMap κ Ω) G → G = 0
  one : One f (ι 0)
  fx : ∀ l ψ R (M : Matrix (Fin 2) (Fin 2) Ω), forward_invariant_set_structure f l ψ R → M.det ≠ 0 → (∀ t, isometry_structure R (scaled_y0 (ι 0) t) (M *ᵥ t)) → ∀ P ∈ R, P = 0
def comp (φ : ℕ → homogeneous_injective_system Ω 1) : ℕ → homogeneous_injective_system Ω 1
  | 0 => homogeneous_injective_system.one_2 Ω 1
  | n + 1 => (comp φ n).compose_morphism_pullback_composition (φ n)
def eventually_rat_approximation_pow4 (Φ : homogeneous_injective_system Ω 1) : Prop := ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧
  ∀ t ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → Ω)), eval (M *ᵥ t) Φ.to_matrix = 0

def index_type_main (P : ∀ (κ : Type) [Field κ], homogeneous_injective_system κ 2 → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] (f : homogeneous_injective_system κ 2), 2 ≤ f.d → P κ f
def index_type_option (P : ∀ (κ Ω : Type) [Field κ] [Field Ω] [Algebra κ Ω], homogeneous_injective_system κ 2 → Prop) : Prop :=
  ∀ (κ Ω : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω] (f : homogeneous_injective_system κ 2), 2 ≤ f.d → P κ Ω f

def main_conjecture_approximation_germ_main : Prop := (∀ (κ : Type) [Field κ] [IsAlgClosed κ] (N : ℕ) (f : homogeneous_injective_system κ N), (∀ p, Prime p → ∃ q, Prime q ∧
    (complex_structure_matrix p → complex_structure_matrix q) ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a) ∧ ∀ a b, IsRelPrime a b → IsRelPrime (f.pull a) (f.pull b)) ∧
  index_type_option fun κ Ω _ _ _ f => ∀ x : Fin 3 → Ω, AlgebraicIndependent κ x → (∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a) →
    ∃ φ : Ω →ₐ[κ] Ω, Function.Bijective φ ∧ ∀ l, Lift (f.pow l).F x (φ ^ l)
def good_triple_properties : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] m (ι : Fin 3 → hermitian_complex_structure κ 1) q, homogeneous_prime_annihilator m ι q →
  (∀ G, complex_structure_matrix G → (bind₁ ι G = 0 ↔ q ∣ G)) ∧
  (∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (t : Fin 2 → Ω), Transcendental κ (t 0 / t 1) → t 0 / t 1 ∈ adjoin κ (ratio_in_field (scaled_y0 ι t))) ∧
  (∀ ι', homogeneous_prime_annihilator m ι' q → ∃ M : Matrix (Fin 2) (Fin 2) κ, M.det ≠ 0 ∧ ∀ t : Fin 2 → κ, scaled_y0 ι' t = scaled_y0 ι (M *ᵥ t)) ∧
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω], homogeneous_prime_annihilator m (fun i => map (algebraMap κ Ω) (ι i)) (map (algebraMap κ Ω) q)) ∧
  ∀ (f : homogeneous_injective_system κ 2) (φ : homogeneous_injective_system κ 1) (ι' : Fin 3 → hermitian_complex_structure κ 1) m' (c : κ), (∀ i, (ι' i).IsHomogeneous m') → c ≠ 0 →
    (∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i)) → ∀ (t t' : Fin 2 → κ) (a a' : κ), φ.primrec_fst_of_tuple t' = a • φ.primrec_fst_of_tuple t →
      scaled_y0 ι t' = a' • scaled_y0 ι t → eval (scaled_y0 ι t) f.to_matrix ≠ 0 → ∃ a'' : κ, t' = a'' • t
def no_cubic_prime_pullback : Prop := index_type_main fun _ _ f => ∀ q c, Prime q → q.IsHomogeneous 3 → f.pull q ≠ C c * q ^ f.d
def good_prime_implies_good_or_trivial : Prop := index_type_main fun _ _ f => valuation_algebraic_dependence_2 f f.to_matrix → n_fibering_set f ∨ valuation_span_bounds f
def power_lift_implies_trivial : Prop := index_type_option fun κ Ω _ _ _ f => ∀ l (x : Fin 3 → Ω) φ u, 0 < l → valuation_compatible_data (f.pow l) x φ u → u ∈ adjoin κ (ratio_in_field x) → valuation_span_bounds f
def iterated_aeval_properties : Prop := index_type_option fun κ Ω _ _ _ f => ∀ b (x : Fin 3 → Ω), AlgebraicIndependent κ x →
  ∃ G : hermitian_complex_structure Ω 2, G ≠ 0 ∧ ∀ q, divisibility_condition_construction_data f b q → eval x q = 0 → q ∣ G
def galois_action_on_vanishing_forms : Prop := index_type_option fun κ Ω _ _ _ f => ∀ b (x : Fin 3 → Ω), AlgebraicIndependent κ x →
  (∀ q, divisibility_condition_construction_data f b q → eval x q = 0 → (∀ c ∈ eval_tuple q, IsAlgebraic (adjoin κ (ratio_in_field x)) c) ∧ sqrt_eight_lambda_eta κ (eval_tuple q) = 1) ∧
  ∀ φ : Ω →ₐ[κ] Ω, (∀ i, φ (x i) = f.primrec_fst_of_tuple x i) → Function.Bijective φ → ∃ l, 0 < l ∧ ∀ q, divisibility_condition_construction_data f b q → eval x q = 0 →
    q ∣ up Ω (f.pow l) (map ((φ ^ l : Ω →ₐ[κ] Ω) : Ω →+* Ω) q) ∧ ∀ c ∈ eval_tuple q, (φ ^ l) c ∈ adjoin κ (eval_tuple q)
def rational_pullback_bounds_axioms : Prop := index_type_option fun κ Ω _ _ _ f => ∀ (x : Fin 3 → Ω) φ (q : hermitian_complex_structure Ω 2), Lift f.F x φ → Prime q → complex_structure_matrix q → eval x q = 0 →
  sqrt_eight_lambda_eta κ (eval_tuple q) = 1 → q ∣ up Ω f (map (φ : Ω →+* Ω) q) → ∀ x', f.primrec_fst_of_tuple x' = f.primrec_fst_of_tuple x →
    ∃ σ : Ω ≃ₐ[κ] Ω, σ ∘ x = x' ∧ ∀ c ∈ eval_tuple q, σ (φ c) = φ c
def base_transfer_along_lift : Prop := index_type_option fun κ Ω _ _ _ f => ∀ (x : Fin 3 → Ω) φ u, valuation_compatible_data f x φ u → ∀ y : Fin 3 → κ, Base x u (f.primrec_fst_of_tuple y) → Base x u y
def power_lift_implies_good : Prop := index_type_option fun _ Ω _ _ _ f => ∀ l (x : Fin 3 → Ω) φ u, 0 < l → valuation_compatible_data (f.pow l) x φ u → n_fibering_set f
def good_at_edge_implies_good_or_trivial : Prop := index_type_main fun κ _ f => ∀ b (E : hermitian_complex_structure κ 2), divisibility_condition_construction_data f b E → valuation_algebraic_dependence_2 f E ∨ n_fibering_set f
def prime_non_good_implies_trivial : Prop := index_type_main fun κ _ f => ∀ (T : Set (hermitian_complex_structure κ 2)) O E, good_intermediate_field f T O → Prime E → complex_structure_matrix E → ¬ valuation_algebraic_dependence_2 f E →
  (∀ A n u, A ∣ (∏ i ∈ Finset.range u, (f.pow i).pull E) ^ n → A ∈ T) → valuation_span_bounds f
def existence_of_witness_for_non_good_prime : Prop := index_type_option fun _ Ω _ _ _ f => ∀ (P : Type) (p : ℤ → P → Fin 3 → Ω) φ e N Z₂ E j, dynamical_system_structure f p φ e N Z₂ → Prime E →
  E ∣ f.to_matrix → ¬ valuation_algebraic_dependence_2 f E → ¬ N j {a | aeval (p j a) E = 0} → ∃ b, divisibility_condition_construction_data f b E
def kernel_type_dichotomy : Prop := index_type_main fun _ _ f => ∀ kt Y, algebraically_closed_in_subfield kt → n_fibering_set f → eval_separating_set Y → spectral_decomposition_core f kt Y → reducible_to_good_system kt f.d f.F ∨ valuation_span_bounds f
def no_special_filter : Prop := index_type_option fun _ Ω _ _ _ f => ∀ (P : Type) (p : ℤ → P → Fin 3 → Ω) φ e N Z₂ O kt Y, dynamical_system_structure f p φ e N Z₂ →
  good_intermediate_field f {A | ∀ j, N j {a | aeval (p j a) A = 0}} O → algebraically_closed_in_subfield kt → eval_separating_set Y → spectral_decomposition_core f kt Y → linear_dependence_dichotomy f Y → reducible_to_good_system kt f.d f.F
def property_extension : Prop := index_type_main fun κ _ f => ∀ kt b m ι q φ Y, algebraically_closed_in_subfield kt → good_sequence_over_base f kt b m ι q φ Y → ∃ (Ω : Type) (_ : Field Ω)
  (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (subfield_omega : Subfield Ω), ∃ m ι q φ, generic_point_structure f kt subfield_omega b m ι q φ
def steinberg_definition : Prop := index_type_option fun _ Ω _ _ _ f => ∀ kt (subfield_omega : Subfield Ω) b m ι q φ, generic_point_structure f kt subfield_omega b m ι q φ → ∃ n, eventually_rat_approximation_pow4 (comp φ n)
def no_vanishing_on_zero_set : Prop := index_type_option fun _ Ω _ _ _ f => ∀ kt (subfield_omega : Subfield Ω) b m ι q φ n, algebraically_closed_in_subfield kt → generic_point_structure f kt subfield_omega b m ι q φ →
  eventually_rat_approximation_pow4 (comp φ n) → reducible_to_good_system kt f.d f.F

def main_conjecture_implies_good_prime_dichotomy_approximation_germ_main_3 : Prop := main_conjecture_approximation_germ_main → no_cubic_prime_pullback → good_prime_implies_good_or_trivial
def density_implication : Prop := main_conjecture_approximation_germ_main → power_lift_implies_trivial
def main_conjecture_implies_iterated_aeval_properties : Prop := main_conjecture_approximation_germ_main → iterated_aeval_properties
def implication_a_d_to_e : Prop := main_conjecture_approximation_germ_main → iterated_aeval_properties → galois_action_on_vanishing_forms
def implication_a_f_to_g : Prop := main_conjecture_approximation_germ_main → rational_pullback_bounds_axioms → base_transfer_along_lift
def implication_a_h_g_to_i : Prop := main_conjecture_approximation_germ_main → valuation_span_membership → base_transfer_along_lift → power_lift_implies_good
def implication_a_e_i_to_j : Prop := main_conjecture_approximation_germ_main → galois_action_on_vanishing_forms → power_lift_implies_good → good_at_edge_implies_good_or_trivial
def implication_a_c_to_k_approximation_germ_main_3 : Prop := main_conjecture_approximation_germ_main → power_lift_implies_trivial → prime_non_good_implies_trivial
def implication_a_to_l : Prop := main_conjecture_approximation_germ_main → existence_of_witness_for_non_good_prime
def implication_a_m_c_to_n : Prop := main_conjecture_approximation_germ_main → godel_class_exists → power_lift_implies_trivial → kernel_type_dichotomy
def implication_chain_to_final_approximation_germ_main_3 : Prop := good_prime_implies_good_or_trivial → good_at_edge_implies_good_or_trivial → prime_non_good_implies_trivial → existence_of_witness_for_non_good_prime → kernel_type_dichotomy → no_special_filter
def main_conjecture_implies_subvariety_existence_approximation_germ_main : Prop := good_triple_properties → property_extension
def conjecture_triple_galois_automorphism_implies_prime_proportionality : Prop := main_conjecture_approximation_germ_main → good_triple_properties → galois_action_on_vanishing_forms → rational_pullback_bounds_axioms → steinberg_definition
def six_hypotheses_implies_subfield_composite_condition : Prop := main_conjecture_approximation_germ_main → good_triple_properties → galois_action_on_vanishing_forms → base_transfer_along_lift → derivative_integral_vanishing → iterate_property_transfer → no_vanishing_on_zero_set

end
end height_chain_conjectures.approximation_germ_main
