import Proofs.prime_variety_dimension

set_option autoImplicit false
noncomputable section
namespace arc_relation_property
open MvPolynomial special_subvariety_dynamical_conjectures Filter Topology

section maps
variable {k : Type} [Field k] {N d : ℕ}

abbrev spanning_communicator_condition (N d : ℕ) : Type := Finset.finsuppAntidiag (Finset.univ : Finset (Fin (N + 1))) d
abbrev FiniteDimAlgebraicClosure (N d : ℕ) : Type := Fin (N + 1) × spanning_communicator_condition N d
def triple_from_pair (f : FiniteDimAlgebraicClosure N d → k) (i : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) k := ∑ α : spanning_communicator_condition N d, monomial α.1 (f (i, α))
def primrec_fst_of_tuple (f : FiniteDimAlgebraicClosure N d → k) (x : Fin (N + 1) → k) : Fin (N + 1) → k := fun i => eval x (triple_from_pair f i)
def weighted_family (N d : ℕ) (k : Type) [Field k] : Set (FiniteDimAlgebraicClosure N d → k) := {f | ∀ x, primrec_fst_of_tuple f x = 0 → x = 0}
def frobenius_data_unitary_approximation_setup (f g : FiniteDimAlgebraicClosure N d → k) : Prop :=
  ∃ γ : (Fin (N + 1) → k) ≃ₗ[k] (Fin (N + 1) → k), ∀ x, primrec_fst_of_tuple g (γ x) = γ (primrec_fst_of_tuple f x)
def to_matrix (f : FiniteDimAlgebraicClosure N d → k) : MvPolynomial (Fin (N + 1)) k := (Matrix.of fun i j => pderiv j (triple_from_pair f i)).det
def has_nontrivial_invariant_hypersurface (f : FiniteDimAlgebraicClosure N d → k) : Prop :=
  ∃ P : MvPolynomial (Fin (N + 1)) k, P ≠ 0 ∧ ∀ x, eval x (to_matrix f) = 0 → ∀ n, eval ((primrec_fst_of_tuple f)^[n] x) P = 0
def fiber_product_factorization (f : FiniteDimAlgebraicClosure N d → k) (P Q : MvPolynomial (Fin (N + 1)) k) : Prop :=
  ∀ x, (∀ y, primrec_fst_of_tuple f y = x → eval y (to_matrix f) ≠ 0) → eval x Q = ∏ᶠ y ∈ {y | primrec_fst_of_tuple f y = x}, eval y P
def push (f : FiniteDimAlgebraicClosure N d → k) (P : MvPolynomial (Fin (N + 1)) k) : MvPolynomial (Fin (N + 1)) k :=
  Classical.epsilon (fiber_product_factorization f P)
def spec (f : FiniteDimAlgebraicClosure N d → k) (n : ℕ) : Set k :=
  {J | ∃ x, x ≠ 0 ∧ (primrec_fst_of_tuple f)^[n] x = x ∧ J = ∏ i ∈ Finset.range n, eval ((primrec_fst_of_tuple f)^[i] x) (to_matrix f)}
def is_special_family (Y : Set (FiniteDimAlgebraicClosure N d → k)) : Prop :=
  is_prime_variety (weighted_family N d k) Y ∧ dim Y = 1 ∧ (∀ f ∈ Y, ∀ g ∈ Y, spec f = spec g) ∧ ∃ f ∈ Y, ∃ g ∈ Y, ¬ frobenius_data_unitary_approximation_setup f g
def special_locus (N d : ℕ) (k : Type) [Field k] : Set (FiniteDimAlgebraicClosure N d → k) := ⋃₀ {Y | is_special_family Y}
def shifted_n (N d : ℕ) (k : Type) [Field k] : FiniteDimAlgebraicClosure N d → k := fun p => if p.2.1 = Finsupp.single p.1 d then 1 else 0
def homogeneous_squarefree_condition (f : FiniteDimAlgebraicClosure 1 d → k) : Prop := ∃ q : MvPolynomial (Fin 2) k,
  q.IsHomogeneous 4 ∧ Squarefree q ∧ to_matrix f ^ 2 * q = C ((d : k) ^ 3) * bind₁ (triple_from_pair f) q
end maps

section filtration_shift_parameters
variable {N d : ℕ}
def normalized_coefficient_sum (f : FiniteDimAlgebraicClosure N d → dual_algebraic_closure_Q) (n : ℕ) : ℝ :=
  conductor_sum (fun α : ((push f)^[n] (to_matrix f)).support => ((push f)^[n] (to_matrix f)).coeff α) / (d : ℝ) ^ ((N + 1) * n)
def asymptotic_coefficient_limit (f : FiniteDimAlgebraicClosure N d → dual_algebraic_closure_Q) : ℝ := limUnder atTop (normalized_coefficient_sum f)
def infimum_related_value (f : FiniteDimAlgebraicClosure N d → dual_algebraic_closure_Q) : ℝ := sInf (conductor_sum '' {g | frobenius_data_unitary_approximation_setup f g})
def bounded_degree_ultraproduct_valuation_measure (f : FiniteDimAlgebraicClosure N d → dual_algebraic_closure_Q) (D : ℕ) : Prop := ∃ T : Fin D → FiniteDimAlgebraicClosure N d → dual_algebraic_closure_Q, ∀ σ : dual_algebraic_closure_Q ≃+* dual_algebraic_closure_Q, ∃ j, frobenius_data_unitary_approximation_setup (σ ∘ f) (T j)
end filtration_shift_parameters

def has_basis_decomposition : Prop := ∀ N d, 2 ≤ d → ∀ f ∈ weighted_family N d dual_algebraic_closure_Q, (∀ P, ∃! Q, fiber_product_factorization f P Q) ∧
  Tendsto (normalized_coefficient_sum f) atTop (𝓝 (asymptotic_coefficient_limit f)) ∧ (∀ g, frobenius_data_unitary_approximation_setup f g → asymptotic_coefficient_limit g = asymptotic_coefficient_limit f) ∧ (has_nontrivial_invariant_hypersurface f → asymptotic_coefficient_limit f = 0)
def ratio_bounded_by_infimum : Prop := ∀ N d, 2 ≤ d → ∀ (m : ℕ) (P : Fin (m + 1) → MvPolynomial (FiniteDimAlgebraicClosure N d) dual_algebraic_closure_Q),
  (∀ f ∈ weighted_family N d dual_algebraic_closure_Q, eval f (P 0) ≠ 0 ∧ (∀ g, frobenius_data_unitary_approximation_setup f g → ∀ j, eval g (P j) / eval g (P 0) = eval f (P j) / eval f (P 0)) ∧
    ∃ T : Finset (FiniteDimAlgebraicClosure N d → dual_algebraic_closure_Q), ∀ g ∈ weighted_family N d dual_algebraic_closure_Q,
      (∀ j, eval g (P j) / eval g (P 0) = eval f (P j) / eval f (P 0)) → ∃ t ∈ T, frobenius_data_unitary_approximation_setup g t) →
  ∃ C : ℝ, ∀ f ∈ weighted_family N d dual_algebraic_closure_Q,
    infimum_related_value f ≤ C * conductor_sum (fun j => eval f (P j)) + C ∧ conductor_sum (fun j => eval f (P j)) ≤ C * infimum_related_value f + C
def system_data : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d : ℕ), 2 ≤ d →
  ring_like_structure_on_relation (weighted_family N d k) (special_locus N d k) ∧ shifted_n N d k ∈ weighted_family N d k \ special_locus N d k
def limit_infimum_equivalence : Prop := ∀ N d, 2 ≤ d → ∃ C : ℝ, ∀ f ∈ weighted_family N d dual_algebraic_closure_Q,
  asymptotic_coefficient_limit f ≤ C * infimum_related_value f + C ∧ (f ∉ special_locus N d dual_algebraic_closure_Q → infimum_related_value f ≤ C * asymptotic_coefficient_limit f + C)
def adelic_transcendence_setup : Prop := ∀ N d, 2 ≤ d → ∀ Y : Set (FiniteDimAlgebraicClosure N d → dual_algebraic_closure_Q), is_special_family Y → ∀ C : ℝ, {f ∈ Y | C * asymptotic_coefficient_limit f + C < infimum_related_value f}.Infinite
def finite_witness_bounded_limit : Prop := ∀ N d, 2 ≤ d → ∀ (D : ℕ) (b : ℝ), ∃ T : Finset (FiniteDimAlgebraicClosure N d → dual_algebraic_closure_Q),
  ∀ f ∈ weighted_family N d dual_algebraic_closure_Q \ special_locus N d dual_algebraic_closure_Q, bounded_degree_ultraproduct_valuation_measure f D → (asymptotic_coefficient_limit f ≤ b ∨ has_nontrivial_invariant_hypersurface f) → ∃ t ∈ T, frobenius_data_unitary_approximation_setup f t

def field_galois_approximation : Prop := has_basis_decomposition ∧ ratio_bounded_by_infimum ∧ system_data ∧ limit_infimum_equivalence ∧ adelic_transcendence_setup ∧ finite_witness_bounded_limit

def partial_fraction_series_convergence : Prop := ∀ d, 2 ≤ d → ∀ f ∈ weighted_family 1 d dual_algebraic_closure_Q, ∀ (c : Fin (2 * d - 2) → Fin 2 → dual_algebraic_closure_Q),
  to_matrix f = ∏ j, (C (c j 1) * X 0 - C (c j 0) * X 1) →
  Tendsto (fun n : ℕ => ∑ j, conductor_sum ((primrec_fst_of_tuple f)^[n] (c j)) / (d : ℝ) ^ n) atTop (𝓝 (asymptotic_coefficient_limit f))
def main_theorems_and_valuation_conditions : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ), 2 ≤ d → ∀ f ∈ special_locus 1 d k, homogeneous_squarefree_condition f

end arc_relation_property
