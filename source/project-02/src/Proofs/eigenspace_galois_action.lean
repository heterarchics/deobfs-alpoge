import Proofs.indexed_family_valuation
import Proofs.valuation_reduced_basis

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

section linear_constraints
variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]

def summand_weight (ζ : L) (T : End L V) (W : Submodule L V) (j : ℕ) : ℕ := finrank L ↥(W ⊓ T.eigenspace (ζ ^ j))

def weighted_eigenspace_rank_sum (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : ℝ := ∑ j ∈ range e, summand_weight ζ T W j * ((j : ℝ) / e)

def eigenspace_rank_sum_unweighted (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : ℝ := ∑ j ∈ Ico 1 e, (summand_weight ζ T W j : ℝ)

structure multiplicative_homomorphism_structure (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  fin : Module.Finite L W
  map : ∀ v ∈ W, T v ∈ W
  pow : ∀ v ∈ W, (T ^ e) v = v

variable (L) in
def grid_pairs {α : Type} (E : Finset α) (tail_span : α → α) : Submodule L (α → L) :=
  .span L {h | ∃ β ∈ E, h = Pi.single β 1 + Pi.single (tail_span β) 1}

end linear_constraints

section step_function_structure_matrix_step_filtration_foundations
variable {L K : Type} [Field L] [Field K] [Algebra L K]

def base_tag_true (φ : K ≃ₐ[L] K) (P : valuation_subring_data_reduced_basis_valuation L K) : valuation_subring_data_reduced_basis_valuation L K := P.map_3 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩

def galois_action_period (φ : K ≃ₐ[L] K) (P : valuation_subring_data_reduced_basis_valuation L K) : ℕ := Function.minimalPeriod (base_tag_true φ) P

def galois_ratio_value (φ : K ≃ₐ[L] K) (P : valuation_subring_data_reduced_basis_valuation L K) : L := P.val (φ P.frame_K_of_other_place / P.frame_K_of_other_place)

def pull (X : Frame L K) (φ : K ≃ₐ[L] K) : End L K := LinearMap.mulRight L (X.D (φ X.x) ^ 2) ∘ₗ φ.toLinearMap

structure extended_curve_data (X : Frame L K) (E : divisor_data L K) (φ : K ≃ₐ[L] K) (e : ℕ) (ζ : L) (d s : ℕ) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  pow : φ ^ e = 1
  red : ∀ P, E P = 0 ∨ E P = 1
  inv : ∀ P, E (base_tag_true φ P) = E P
  card : E.degree_2 = s
  deg : d + 2 = 2 * genus_2 L K + s
  upper_range_set_is_closed : 0 < d

end step_function_structure_matrix_step_filtration_foundations

def frame_predicate_universal_quantifier (p : ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (_ : Frame L K) (_ : divisor_data L K)
    (_ : K ≃ₐ[L] K) (_ : ℕ) (_ : L) (_ _ : ℕ), Prop) : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K] (X : Frame L K) (E : divisor_data L K) (φ : K ≃ₐ[L] K)
    (e : ℕ) (ζ : L) (d s : ℕ), extended_curve_data X E φ e ζ d s → p L K X E φ e ζ d s

section galois_frame_structure
variable {L : Type} [Field L]

structure galois_descent_data_lattice_reduction_main (S : galois_frame_structure L) where
  I : S.matroid_isomorphism S
  Φ : (∀ i, S.K i) ≃ₐ[L] (∀ i, S.K i)
  π : Equiv.Perm S.dependent_pair_type
  map : ∀ f i, Φ f (I.π i) = I.φ i (f i)
  single_element : ∀ β, π β = I.single_element β
  H_dominates_image : ∀ β, π (S.H_dominates_image β) = S.H_dominates_image (π β)

namespace galois_descent_data_lattice_reduction_main
variable {S : galois_frame_structure L} (G : galois_descent_data_lattice_reduction_main S)

def σ : Equiv.Perm S.ι := G.I.π

def T : End L (∀ i, S.K i) :=
  LinearMap.mulRight L ((fun i => (S.X i).D (G.Φ (fun j => (S.X j).x) i)) ^ 2) ∘ₗ G.Φ.toLinearMap

def solution_point_data (k : ℕ) (i : S.ι) (φ : S.K i ≃ₐ[L] S.K i) : Prop :=
  (G.σ ^ k) i = i ∧ (∀ f, (G.Φ ^ k) f i = φ (f i)) ∧ ∀ P, (G.π ^ k) ⟨i, P⟩ = ⟨i, base_tag_true φ P⟩

def stabilizer_of_fixed_point (i : S.ι) : Prop := G.solution_point_data 1 i 1

def normalized_aeval : Finset S.dependent_pair_type := S.two_element_finset.filter fun β => G.π β ≠ β ∧ G.π β ≠ S.tail_span β

def A (e : ℕ) (ζ : L) : ℝ := weighted_eigenspace_rank_sum e ζ G.T (S.poly_degree_bound_structure 2 0)

end galois_descent_data_lattice_reduction_main

def index_var (S : galois_frame_structure L) (i : S.ι) : Submodule L (∀ i, S.K i) :=
  ((S.X i).R 2 (S.indicator_divisor i)).map (LinearMap.single L S.K i)

def cross_rel (S : galois_frame_structure L) (e : ℕ) (lam : S.dependent_pair_type → ℕ) (β : S.dependent_pair_type) : ℝ := ((lam β + lam (S.tail_span β) : ℕ) : ℝ) / e

structure matrix_step_function_data_structure (S : galois_frame_structure L) (G : galois_descent_data_lattice_reduction_main S) (e : ℕ) (ζ : L) (lam : S.dependent_pair_type → ℕ) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  degree_parity_cond : S.degree_parity_condition
  conn : S.group_action_transitive
  pow : G.Φ ^ e = 1
  len : ∀ β ∈ S.count_in_N, 0 < lam β ∧ lam (G.π β) = lam β
  edge : ∀ β ∈ S.count_in_N, ∀ k φ φ', (G.π ^ k) β = β → G.solution_point_data k β.1 φ → G.solution_point_data k (S.H_dominates_image β).1 φ' →
    galois_ratio_value φ β.2 * galois_ratio_value φ' (S.H_dominates_image β).2 = ζ ^ (k * lam β)

def dominated_by_weights (S : galois_frame_structure L) (l : S.dependent_pair_type → ℝ) (p : ℝ) : Prop :=
  (∃ τ : S.dependent_pair_type → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ (∀ i, ∑ β ∈ S.two_element_finset with β.1 = i, τ β ≤ S.d i) ∧
    p ≤ ∑ β ∈ S.two_element_finset, (2 * τ β - τ β ^ 2) * l β / 2) ∨
  ∃ β ∈ S.two_element_finset, genus_2 L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ p ≤ 4 * l β

end galois_frame_structure

def descent_theorem_universal_quantifier (p : ∀ (L : Type) [Field L] (S : galois_frame_structure L) (_ : galois_descent_data_lattice_reduction_main S) (_ : ℕ) (_ : L) (_ : S.dependent_pair_type → ℕ), Prop) : Prop :=
  ∀ (L : Type) [Field L] (S : galois_frame_structure L) (G : galois_descent_data_lattice_reduction_main S) (e : ℕ) (ζ : L) (lam : S.dependent_pair_type → ℕ), matrix_step_function_data_structure S G e ζ lam → p L S G e ζ lam

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

def equivalence_instance (C : derivation_interpolation_data L F t) (γ : Ω ≃ₐ[C.N.1] Ω) : FieldIsomorphism Ω F F := ⟨C.ρ γ, γ.toRingEquiv, C.aeval_intertwining γ⟩

structure valuation_compatibility_lattice_reduction_main {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (j : FieldIsomorphism Ω F F) (G : galois_descent_data_lattice_reduction_main S) (k : ℕ) : Prop where
  v : ∀ i f, M.v ((G.σ ^ k) i) (j.σ f) = M.v i f
  red : ∀ i i' f (y : ∀ i, S.K i), (G.σ ^ k) i = i' → M.v i f ≤ 1 → y i = M.red i f →
    (G.Φ ^ k) y i' = M.red i' (j.σ f)
  cls : ∀ β x, M.Over (x.map_3 j) ((G.π ^ k) β) ↔ M.Over x β

def reduction_stability (C : derivation_interpolation_data L F t) (b : ring_hom_data L t) {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (N' : finite_intermediate_fields L t) : Prop :=
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.row_op_closed_property γ b → (∀ a ∈ N'.1, γ a = a) →
    ∀ i f, M.v i (C.ρ γ f) = M.v i f ∧ (M.v i f ≤ 1 → M.v i (C.ρ γ f - f) < 1)

structure admissible_growth (N N' : finite_intermediate_fields L t) (b : ring_hom_data L t) (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  size : 0 < neg_log (b.1 u) ∧ e * neg_log (b.1 u) = b.stdBasis_x N
  sieve_swap_invariance : b.row_op_closed_property γ b
  galois_action_on_resolvent_eigenvalue : γ u = algebraMap L Ω ζ * u
  pow : ∀ a ∈ N'.1, (γ ^ e) a = a
  int : ∀ a ∈ N'.1, ∃ n : ℤ, neg_log (b.1 a) = n * neg_log (b.1 u)
  gen : ∀ γ' : Ω ≃ₐ[N.1] Ω, b.row_op_closed_property γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a

structure eigenbasis_span_condition (C : derivation_interpolation_data L F t) (b : ring_hom_data L t) {r : ℕ} (q : Fin r → F) (c : Fin r → Ω) : Prop where
  span : Submodule.span Ω (Set.range q) = C.X.R 2 0
  inv : ∀ γ j, C.ρ γ (q j) = q j
  on : orthogonal_basis b.1 (C.ν 2 b) fun j => c j • q j
  size : ∀ j, 0 ≤ neg_log (b.1 (c j)) ∧ neg_log (b.1 (c j)) < b.stdBasis_x C.N

def defect_bound_expression (N : finite_intermediate_fields L t) (b : ring_hom_data L t) : ℝ := 1 - b.stdBasis_x N + 2 * min 0 (neg_log (b.1 t))

def derivative_product (X : Frame Ω F) {r : ℕ} (a₀ : Derivation ℤ F F) (a : Fin r → Derivation ℤ F F) (e : Fin (r + 1) → F) : Ω :=
  (Matrix.of fun i j => frame_deriv_sum X (Matrix.vecCons a₀ a i) (e j)).det

def negative_inner_sum (C : derivation_interpolation_data L F t) {r : ℕ} (a₀ : Derivation ℤ F F) (a : Fin r → Derivation ℤ F F) (e : Fin (r + 1) → F)
    (b : ring_hom_data L t) : ℝ := neg_log (atom_2 Ω (C.ν 2 b) e) - neg_log (b.1 (derivative_product C.X a₀ a e)) - defect_bound_expression C.N b

def inductive_predicate_on_curves (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω)
    (_ : derivation_interpolation_data L F t) (_ : ring_hom_data L t) (S : galois_frame_structure L), reduction_problem_data Ω F S → Prop) : Prop :=
  uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ (b : ring_hom_data L t) (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms C.X b.1 M →
    S.degree_parity_condition → C.is_fixed_by_group_element b M → p L Ω F t C b S M

def inductive_predicate_on_derivations (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω)
    (_ : derivation_interpolation_data L F t) (r : ℕ) (_ : Derivation ℤ Ω Ω) (_ : Fin r → Derivation ℤ Ω Ω) (_ : Derivation ℤ F F),
    (Fin r → Derivation ℤ F F) → Prop) : Prop :=
  uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, derivation_system_structure C d₀ d a₀ a →
    p L Ω F t C r d₀ d a₀ a

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
