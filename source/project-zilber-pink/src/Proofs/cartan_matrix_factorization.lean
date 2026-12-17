import Mathlib

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive
open Matrix Finset
abbrev integer_vector (r : ℕ) := Fin r → ℤ
abbrev algebraic_structure_data_centralizer_adjoin_approximation (ι : Type) := Matrix ι ι ℂ

section
variable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (integer_vector r)) (ϖ : integer_vector r)
def triangular_group_structure (I : Finset (Fin r)) (v : integer_vector r) : Prop := v ⬝ᵥ A *ᵥ v = 2 ∧ ∀ i ∉ I, v i = 0
def col_defect_vanishes (I : Finset (Fin r)) (v : integer_vector r) : ℤ := ∑ i ∈ Iᶜ, v i
def mask_deterministic (I : Finset (Fin r)) : Prop := 2 ≤ #I ∧ ∀ S ⊆ I, S.Nonempty → (∀ i ∈ S, ∀ j ∈ I, A i j ≠ 0 → j ∈ S) → S = I
def wt (m : integer_vector r) : integer_vector r := ϖ - m ᵥ* A
structure partition_data (I : Finset (Fin r)) (I' : Fin 2 → Finset (Fin r)) (β : Finset (integer_vector r)) : Prop where
  sub : ∀ i, I' i ⊆ I ∧ mask_deterministic A (I' i)
  compose_power_map : ∀ b ∈ β, triangular_group_structure A I b ∧ (∀ μ ∈ 𝓜, b ⬝ᵥ μ = 0) ∧ (∀ i, Odd (col_defect_vanishes (I' i) b)) ∧ ∀ b' ∈ β, b ≠ b' → b ⬝ᵥ A *ᵥ b' = 0
  tag_of : ∀ i v, ∀ μ ∈ 𝓜, triangular_group_structure A I v → v ⬝ᵥ μ ≠ 0 → Even (col_defect_vanishes (I' i) v) → triangular_group_structure A (I' i) v
  tr : ∀ v, ∀ μ ∈ 𝓜, triangular_group_structure A I v → v ⬝ᵥ μ ≠ 0 → (∀ b ∈ β, v ⬝ᵥ A *ᵥ b = 0) → ∃ i, Even (col_defect_vanishes (I' i) v)
  nd : ∀ i, ∃ μ ∈ 𝓜, (∃ j ∈ I' i, μ j ≠ 0) ∧ ∀ u u', u = 0 ∨ triangular_group_structure A I u → u' = 0 ∨ triangular_group_structure A I u' →
    (∀ j ∈ I' i, (A *ᵥ u) j = (A *ᵥ u') j) → u ⬝ᵥ μ = u' ⬝ᵥ μ
structure cartan_positive_definite_data (s : Finset (integer_vector r)) (col : Finset (Fin r)) : Prop where
  sym : Aᵀ = A
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∀ v : integer_vector r, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v
  con : mask_deterministic A univ
  z : 0 ∈ s ∧ ϖ ≠ 0
  zeta_norm_bounds : ∀ m ∈ s, ∀ i, m + Pi.single i (wt A ϖ m i) ∈ s
  extract_witness_from_existential_bounded_field_degree_framework : ∀ m ∈ s, ∀ i, |wt A ϖ m i| ≤ 1
  bounded_of_succ : ∀ m ∈ s, m ≠ 0 → ∃ i, wt A ϖ m i = -1
  col : ∀ i j, i ≠ j → A i j ≠ 0 → (i ∈ col ↔ j ∉ col)
def Std {n : ℕ} (g : Fin n → Fin r) (k : Fin (n + 1)) (m : integer_vector r) : Prop :=
  ∀ i, wt A ϖ m (g i) = (if i.castSucc = k then 1 else 0) - if i.succ = k then 1 else 0
structure matrix_inverse_data (s : Finset (integer_vector r)) (I' : Finset (Fin r)) (π : ℤ) {n : ℕ} (g : Fin n → Fin r) : Prop where
  eval_shift_hom : A.submatrix g g = CartanMatrix.A n ∧ 2 ≤ n ∧ ∀ i, g i ∈ I'
  ex : ∃ m ∈ s, Even (col_defect_vanishes I' m + π) ∧ Std A ϖ g 0 m
  sep : ∀ m ∈ s, ∀ m' ∈ s, (∀ j ∈ I', wt A ϖ m j = wt A ϖ m' j) → Even (col_defect_vanishes I' m + col_defect_vanishes I' m')
  iso : ∀ μ ∈ 𝓜, ∀ m ∈ s, ∀ m' ∈ s, Even (col_defect_vanishes I' m + π) → Even (col_defect_vanishes I' m' + π) → Std A ϖ g 0 m → Std A ϖ g 0 m' →
    m ⬝ᵥ μ = m' ⬝ᵥ μ
structure full_partition_conditions (s : Finset (integer_vector r)) (col : Finset (Fin r)) (I' : Fin 2 → Finset (Fin r)) (β : Finset (integer_vector r)) (π : Fin 2 → ℤ) :
    Prop where
  ws : cartan_positive_definite_data A ϖ s col
  matrix_entry_bound_conjTranspose : partition_data A 𝓜 univ I' β
  mu : ∀ μ ∈ 𝓜, (∀ v, triangular_group_structure A univ v → |v ⬝ᵥ μ| ≤ 1) ∧ ∃ n, ∀ i, ∀ m ∈ s, Even (col_defect_vanishes (I' i) m + π i) → m ⬝ᵥ μ = n ∨ m ⬝ᵥ μ = n + 1
  cd : #{m ∈ s | Even (col_defect_vanishes (I' 0) m + π 0)} = #{m ∈ s | Even (col_defect_vanishes (I' 1) m + π 1)}
  pr : ∃ o N, 0 < N ∧ ∀ i, o ∈ I' i ∧ #{m ∈ s | Even (col_defect_vanishes (I' i) m + π i) ∧ wt A ϖ m o = 1} = N
  cr : (I' 0 = I' 1 ∧ π 0 = π 1 ∧ 2 * #{m ∈ s | Even (col_defect_vanishes (I' 0) m + π 0)} ≠ #s) ∨ ∀ m ∈ s, ∀ m' ∈ s,
    (∀ b ∈ β, b ⬝ᵥ wt A ϖ m = 0 ∧ b ⬝ᵥ wt A ϖ m' = 0) → (∀ i, Even (col_defect_vanishes (I' i) m + col_defect_vanishes (I' i) m')) → m = m'
  property_downward : ∀ i, ∃ (n : ℕ) (g : Fin n → Fin r) (β' : Finset (integer_vector r)), partition_data A 𝓜 (I' i) (fun _ => univ.image g) β' ∧
    matrix_inverse_data A 𝓜 ϖ s (I' i) (π i) g
def root_system_properties_root_system_killing_form : Prop := ∃ ϖ s col I' β π, full_partition_conditions A 𝓜 ϖ s col I' β π

variable (s : Finset (integer_vector r)) (col : Finset (Fin r))
def reindexed_product_function (v m : integer_vector r) : ℂ := (-1) ^ ∑ i ∈ col, v i * (wt A ϖ m i - 1)
def def_height_bounds_and_constructions_4 (v : integer_vector r) : algebraic_structure_data_centralizer_adjoin_approximation s := of fun p q => if q.1 = p.1 + v then reindexed_product_function A ϖ col v p else 0
def factorial_power_bound_inductive_growth_and_conjugacy_bounds (I : Finset (Fin r)) : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation s) :=
  Submodule.span ℂ (def_height_bounds_and_constructions_4 A ϖ s col '' {v | triangular_group_structure A I v} ∪ (fun i => diagonal fun p : s => (wt A ϖ p i : ℂ)) '' I)
def p_adic_field_data (I : Finset (Fin r)) (π : ℤ) : Finset s := {p | Even (col_defect_vanishes I p.1 + π)}
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : IntermediateField ℚ ℂ) (h : ι → ℂ) {T : Type} (ν : T → ι → ℤ)
  (𝔪 h_move_result : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι))
def entries_in_ring {a b : Type} (X : Matrix a b ℂ) : Prop := ∀ p q, X p q ∈ E
def digit_weighted_with_piecewise_gamma (ν : ι → ℤ) : algebraic_structure_data_centralizer_adjoin_approximation ι := diagonal fun p => (ν p : ℂ)
def linear_map_lift (U : Finset ι) : algebraic_structure_data_centralizer_adjoin_approximation ι := diagonal fun p => if p ∈ U then 1 else 0
def trace_sequence (U : Finset ι) : algebraic_structure_data_centralizer_adjoin_approximation ι := diagonal fun p => if p ∈ U then -1 else 1
def good_tuple_structure_polynomial_representation_and_determinant_solvers (X : algebraic_structure_data_centralizer_adjoin_approximation ι) (W : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι)) : Prop := ∀ Z ∈ W, X * Z - Z * X ∈ W
def eigenvector_equation (ν : ι → ℤ) (X : algebraic_structure_data_centralizer_adjoin_approximation ι) : Prop := ∀ p q, X p q ≠ 0 → (ν q - ν p) ^ 2 = 1
def main_structure_valuation_subgroup_factorization (C : algebraic_structure_data_centralizer_adjoin_approximation ι) : Prop := ∀ X ∈ 𝔪, C * X = X * C
structure theta_function_properties_trace_identities_and_valuation_bounds : Prop where
  lie : ∀ X ∈ 𝔪, good_tuple_structure_polynomial_representation_and_determinant_solvers X 𝔪
  ne : ∃ X ∈ 𝔪, ¬ main_structure_valuation_subgroup_factorization 𝔪 X
  min : ∀ W ≤ 𝔪, (∀ X ∈ 𝔪, good_tuple_structure_polynomial_representation_and_determinant_solvers X W) → W = ⊥ ∨ W = 𝔪
structure kl_pair_conditions (K K' : algebraic_structure_data_centralizer_adjoin_approximation ι) : Prop where
  inv : K * K' = 1 ∧ entries_in_ring E K ∧ entries_in_ring E K' ∧ Kᴴ * diagonal h * K = diagonal h
  mapped_G_satisfies_condition : ∀ σ, K * digit_weighted_with_piecewise_gamma (ν σ) = digit_weighted_with_piecewise_gamma (ν σ) * K
  top_divides_y0 : ∀ X ∈ 𝔪, K * X * K' ∈ 𝔪 ∧ K' * X * K ∈ 𝔪
structure OpSubgroupStructure (U : Finset ι) : Prop where
  first_coord_increases : kl_pair_conditions E h ν 𝔪 (trace_sequence U) (trace_sequence U)
  submatrix_2 : theta_function_properties_trace_identities_and_valuation_bounds h_move_result ∧ h_move_result ≤ 𝔪 ∧ main_structure_valuation_subgroup_factorization h_move_result (linear_map_lift U)
  tag_of : ∀ σ, ∀ X ∈ 𝔪, eigenvector_equation (ν σ) X → linear_map_lift U * X = X * linear_map_lift U → X ∈ h_move_result
  nd : ∃ σ, ∀ W ≤ 𝔪, (∀ X ∈ h_move_result, eigenvector_equation (ν σ) X → good_tuple_structure_polynomial_representation_and_determinant_solvers X W) → good_tuple_structure_polynomial_representation_and_determinant_solvers (digit_weighted_with_piecewise_gamma (ν σ)) W
  gen : ∃ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℤ) (e : Fin k → algebraic_structure_data_centralizer_adjoin_approximation ι) (c : Fin k → ℂ) (μ : T → Fin k → ℤ), 2 ≤ k ∧ Bᵀ = B ∧
    B.PosDef ∧ (∀ S : Set (Fin k), S.Nonempty → (∀ i ∈ S, ∀ j, B i j ≠ 0 → j ∈ S) → S = Set.univ) ∧ (∃ σ, μ σ ≠ 0) ∧
    (∀ i, B i i = 2 ∧ e i ≠ 0 ∧ entries_in_ring E (e i) ∧ (e i)ᴴ * diagonal h + c i • (diagonal h * (e i)ᵀ) = 0 ∧
      (∀ σ, e i * digit_weighted_with_piecewise_gamma (ν σ) - digit_weighted_with_piecewise_gamma (ν σ) * e i = μ σ i • e i) ∧ ∀ j, (i ≠ j → B i j ≤ 0 ∧ e i * (e j)ᵀ = (e j)ᵀ * e i) ∧
        (e j * (e j)ᵀ - (e j)ᵀ * e j) * e i - e i * (e j * (e j)ᵀ - (e j)ᵀ * e j) = B i j • e i) ∧
    IsLeast {W : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι) | (∀ X ∈ W, good_tuple_structure_polynomial_representation_and_determinant_solvers X W) ∧ ∀ i, e i ∈ W ∧ (e i)ᵀ ∈ W} h_move_result
def type_one_condition (U : Fin 2 → Finset ι) (K K' : algebraic_structure_data_centralizer_adjoin_approximation ι) : Prop := ∀ σ, ∀ X ∈ 𝔪, eigenvector_equation (ν σ) X → trace_sequence (U 0) * X = -(X * trace_sequence (U 0)) →
  trace_sequence (U 1) * (K' * X * K) = -(K' * X * K * trace_sequence (U 1)) → X = 0
def main_hypothesis_bundle_derivations_valuations_frobenius (U : Fin 2 → Finset ι) (K' : algebraic_structure_data_centralizer_adjoin_approximation ι) : Prop := #(U 0) = #(U 1) ∧ ∀ V : Fin 2 → Finset ι,
  (∀ i, V i = U i ∨ (V i = (U i)ᶜ ∧ #(V i) = #(U i))) → #(U 0) ≤ (linear_map_lift (V 1) * K' * linear_map_lift (V 0)).rank + 1
structure submodule_extension_structure (twist_data : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι)) (U U' : Finset ι) : Prop where
  sub : U' ⊆ U ∧ main_structure_valuation_subgroup_factorization twist_data (linear_map_lift U') ∧ (∀ C, main_structure_valuation_subgroup_factorization h_move_result C → C * linear_map_lift U' = linear_map_lift U' * C) ∧ ∀ X ∈ twist_data, X * linear_map_lift U' = 0 → X = 0
  iso : ∀ σ C, main_structure_valuation_subgroup_factorization twist_data C → linear_map_lift U' * C * linear_map_lift U' * digit_weighted_with_piecewise_gamma (ν σ) = digit_weighted_with_piecewise_gamma (ν σ) * (linear_map_lift U' * C * linear_map_lift U')
  ext : ∃ Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ), let G := fun g : algebraic_structure_data_centralizer_adjoin_approximation ι => Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)
    G 1 = 1 ∧ ∀ g : algebraic_structure_data_centralizer_adjoin_approximation ι, g * (1 - linear_map_lift U') = 1 - linear_map_lift U' → (∀ C, main_structure_valuation_subgroup_factorization twist_data C → linear_map_lift U' * C * linear_map_lift U' * g = g * (linear_map_lift U' * C * linear_map_lift U')) →
      g.det = 1 → (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → G g * linear_map_lift U' = g * linear_map_lift U' ∧
        (∀ C, main_structure_valuation_subgroup_factorization twist_data C → C * G g = G g * C) ∧ (∀ W : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι), (∀ X ∈ twist_data, good_tuple_structure_polynomial_representation_and_determinant_solvers X W) → ∃ G', G' * G g = 1 ∧
          ∀ X ∈ W, G g * X * G' ∈ W) ∧ ∀ g', g'ᵀ * diagonal h * g = diagonal h → (G g')ᵀ * diagonal h * G g = diagonal h
end

def conclusion_holds (P : ∀ {r : ℕ} (_ : Matrix (Fin r) (Fin r) ℤ) (_ : Set (integer_vector r)) (_ : integer_vector r) (s : Finset (integer_vector r)),
    IntermediateField ℚ ℂ → (s → ℂ) → ((ℂ ≃+* ℂ) → s → ℤ) → (Finset (Fin r) → Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation s)) → Prop) : Prop :=
  ∀ r A ϖ s col (E : IntermediateField ℚ ℂ) (η : Fin r → ℝ) (μ : (ℂ ≃+* ℂ) → integer_vector r), cartan_positive_definite_data A ϖ s col →
    (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ μ (.refl ℂ) i) → (∀ σ v, triangular_group_structure A univ v → |v ⬝ᵥ μ σ| ≤ 1) →
    P A (Set.range μ) ϖ s E (fun p => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ μ σ) (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col)
def theta_abelian_variety_heights : Prop := conclusion_holds fun A 𝓜 ϖ s E h ν 𝔪 => theta_function_properties_trace_identities_and_valuation_bounds (𝔪 univ) ∧ (∀ C, main_structure_valuation_subgroup_factorization (𝔪 univ) C → ∃ c : ℂ, C = c • 1) ∧
  (∀ (U : Finset s) C, (∀ X ∈ 𝔪 univ, X * linear_map_lift U = linear_map_lift U * X → C * X = X * C) → C * linear_map_lift U = linear_map_lift U * C) ∧ ∀ I I' β, partition_data A 𝓜 I I' β →
    ∀ i π, OpSubgroupStructure E h ν (𝔪 I) (𝔪 (I' i)) (p_adic_field_data s (I' i) π) ∧ ∀ o ∈ I' i, ∀ X ∈ 𝔪 (I' i),
      (X * X * linear_map_lift (p_adic_field_data s (I' i) π)).trace * #{m ∈ s | wt A ϖ m o = 1} =
        (X * X).trace * #{m ∈ s | Even (col_defect_vanishes (I' i) m + π) ∧ wt A ϖ m o = 1}
def def_main_inductive_step : Prop := conclusion_holds fun A 𝓜 ϖ s E h ν 𝔪 => ∀ I I' β π, partition_data A 𝓜 I I' β → ∃ K K', (∀ I₁, I ⊆ I₁ → kl_pair_conditions E h ν (𝔪 I₁) K K') ∧
  (∀ C, main_structure_valuation_subgroup_factorization (𝔪 I) C → C * K = K * C) ∧ type_one_condition ν (𝔪 I) (fun i => p_adic_field_data s (I' i) (π i)) K K' ∧
  ∀ col, full_partition_conditions A 𝓜 ϖ s col I' β π → main_hypothesis_bundle_derivations_valuations_frobenius (fun i => p_adic_field_data s (I' i) (π i)) K'
def extension_step_statement : Prop := conclusion_holds fun A 𝓜 ϖ s _ h ν 𝔪 => ∀ I' π n (g : Fin n → _), matrix_inverse_data A 𝓜 ϖ s I' π g → mask_deterministic A (univ.image g) →
  ∃ U', submodule_extension_structure h ν (𝔪 I') (𝔪 (univ.image g)) (p_adic_field_data s I' π) U'

end almost_complex_lattice_automorphic.matrix_factorization_inductive
