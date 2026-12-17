import Proofs.witt_vector_minkowski

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

def left_mul_matrix_block_algebraic_number_theory_minkowski_3 {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
    (b : Basis n R S)
    (t : Matrix κ ι S) : Matrix (κ × n) (ι × n) R :=
        Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

def scalar_block_matrix_algebraic_number_theory_minkowski_3 {R ι κ : Type} [CommRing R] (n : Type) [DecidableEq n] (t : Matrix κ ι R) :
    Matrix (κ × n) (ι × n) R :=
  Matrix.of fun k i => if k.2 = i.2 then t k.1 i.1 else 0

structure lattice_homomorphism_data (T T' : ring_like_structure_on_relation) (n : Type) [Fintype n] [DecidableEq n] where
  e : ∀ (ι : Type) [Fintype ι], T'.Sub ι ≃o T.Sub (ι × n)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e κ (S.map t) =
      (e ι S).map (scalar_block_matrix_algebraic_number_theory_minkowski_3 n t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e ι (S.reindex_T t) =
      (e κ S).reindex_T (scalar_block_matrix_algebraic_number_theory_minkowski_3 n t)
  rel : ∀ {ι} [Fintype ι] (S S' : T'.Sub ι), Fintype.card n * T'.rel S S' = T.rel (e ι S) (e ι S')
  o : ∀ ι [Fintype ι], e ι (T'.o.pow ι) = T.o.pow (ι × n)
  mem : ∀ {ι} [Fintype ι] (S : T'.Sub ι), S ∈ T'.C ι ↔ e ι S ∈ T.C (ι × n)
  power_2 : ∀ t {ι} [Fintype ι] (S : T'.Sub ι), e ι (T'.power_2 t S) = T.power_2 t (e ι S)

def existence_of_equivariant_transfer_algebraic_number_theory_minkowski_3 : Prop := ∀ (T : ring_like_structure_on_relation) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
  ∃ T' : ring_like_structure_on_relation, Nonempty (lattice_homomorphism_data T T' n)

def lattice_homomorphism_galois_compatible : Prop := ∀ (T T' : ring_like_structure_on_relation) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (h : lattice_homomorphism_data T T' n)
  (a : T.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)), ∃ a' : T'.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant), ∀ g ι [Fintype ι] (S : T'.Sub ι),
      h.e ι (a'.app g S) = a.app g (h.e ι S)

structure bounded_lattice_extension_data {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽) (M : finite_strict_complete_distance.{0} ℚ)
    (N : finite_strict_complete_distance.{0} 𝔽) where
  e : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (N.Sub ι) (M.Sub (ι × n))
  log_cubed_bound : ∀ {ι} [Fintype ι] (S : N.Sub ι), finite_strict_complete_distance.log_cubed_bound (e ι S) = Fintype.card n * finite_strict_complete_distance.log_cubed_bound S
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e κ (S.map t) =
      (e ι S).map (left_mul_matrix_block_algebraic_number_theory_minkowski_3 b t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e ι (S.reindex_T t) =
      (e κ S).reindex_T (left_mul_matrix_block_algebraic_number_theory_minkowski_3 b t)
  surjective_cover : ∀ {ι} [Fintype ι] [DecidableEq ι] (S : M.Sub (ι × n)),
    (∀ a : 𝔽, S.map (left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (a • (1 : Matrix ι ι 𝔽))) ≤ S) → ∃ S', e ι S' = S

def bounded_lattice_extension_exists : Prop := ∀ (𝔽 n : Type) [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽)
  (M : finite_strict_complete_distance.{0} ℚ), ∃ N : finite_strict_complete_distance.{0} 𝔽, Nonempty (bounded_lattice_extension_data b M N)

structure number_field_lattice_compatibility (A : admissible_structure_entropy_decomposition_determinant ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  B : admissible_structure_entropy_decomposition_determinant 𝔽
  st : bounded_lattice_extension_data b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) =
      (A.act.hom g).app _ (st.e ι S)
  ext : ∀ (ι : Type) [Fintype ι], A.M.Sub ι →o B.M.Sub ι
  poly_eq_of_sum_type : ∀ ι [Fintype ι] (U : A.M.Sub ι), st.e ι (ext ι U) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ => U
  step : ∀ x a, (B.F x).step a = ext Unit ((A.F x).step a)

def nonempty_reduction_data_exists : Prop := bounded_lattice_extension_exists →
    ∀ (A : admissible_structure_entropy_decomposition_determinant ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)), Nonempty (number_field_lattice_compatibility A 𝔽 ω)

section birational_geometry_bundle_main_estimates_and_descent
variable {A : adelic_structure} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : number_field_lattice_compatibility A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω)

def number_field_lattice_compatibility.density_and_approximation : Prop :=
  (∀ ι [Fintype ι] (S : E.B.M.Sub ι), E.B.sub_module_closure_inductive S → A.sub_module_closure_inductive (E.st.e ι S)) ∧
  (∀ ι [Fintype ι] (U : A.M.Sub ι), A.sub_module_closure_inductive U → E.B.sub_module_closure_inductive (E.ext ι U)) ∧
  ∀ ι [Fintype ι] (S : E.B.M.Sub ι), ∀ ε > 0, ∃ S', E.B.sub_module_closure_inductive S' ∧ valued_lattice.join_meet_val_diff S S' < ε

def number_field_lattice_compatibility.padic_valuation_formula_algebraic_number_theory_minkowski (ok : ∀ (ι : Type) [Fintype ι], E.B.M.Sub ι → Prop) : Prop :=
  ∀ (ℓ : Nat.Primes) ι [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) (a : 𝓞 𝔽), ok ι S → a ≠ 0 →
    A.local_relation_at_prime ℓ (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * finite_strict_complete_distance.log_cubed_bound S)

def embedding_matrix (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (π : Pair 𝔽) (ι : Type) :
    Matrix ι (ι × Fin (finrank ℚ 𝔽)) (algebraic_closure_zmod π.1) := by
  classical exact Matrix.of fun k i => if k = i.1 then π.project_x (ω i.2) else 0

def number_field_lattice_compatibility.subgroup_map (π : Pair 𝔽) {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) : (A.res π.1).M.Sub ι :=
  (A.red π.1 (E.st.e ι S)).map (embedding_matrix ω π ι)

def number_field_lattice_compatibility.rank_preservation : Prop := ∀ (π : Pair 𝔽) ι [Fintype ι] (S : E.B.M.Sub ι),
  finite_strict_complete_distance.log_cubed_bound (M := (A.res π.1).M) (E.subgroup_map π S) = finite_strict_complete_distance.log_cubed_bound S

def number_field_lattice_compatibility.reduction_data_compatibility : Prop := ∀ π : Pair 𝔽,
  (∀ g ι [Fintype ι] (S : E.B.M.Sub ι), E.subgroup_map π ((E.B.act.hom g).app ι S) =
      ((A.res π.1).act.hom g).app ι (E.subgroup_map π S)) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ),
    E.subgroup_map π (S.Sub_sum S' : E.B.M.Sub (ι ⊕ κ)) = (E.subgroup_map π S).Sub_sum (E.subgroup_map π S')) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι),
    (E.subgroup_map π S).map (t.map π.project_x) ≤ E.subgroup_map π (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t))) ∧
  ∀ U, E.subgroup_map π (E.ext Unit U) = A.red π.1 U

def number_field_lattice_compatibility.reduction_data_trace_bound : Prop :=
  ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* witt_vector_over_Zp P)) ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
      (S : E.B.M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (E.subgroup_map ⟨P, τ⟩ (S.map (matrix_map_int_to_ring 𝔽 t))) ((E.subgroup_map ⟨P, τ⟩ S).map (matrix_map_int_to_ring _ t)) ≤
      A.local_relation_at_prime P (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)
end birational_geometry_bundle_main_estimates_and_descent

def forall_reduction_data_satisfies (Q : ∀ {A : adelic_structure} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)},
    number_field_lattice_compatibility A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω → Prop) : Prop :=
  ∀ (A : adelic_structure) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (E : number_field_lattice_compatibility A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω), Q E

def quasi_character_uniqueness : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (χ : 𝓞 𝔽 → ℝ) (c C : ℝ), 0 ≤ c →
  (∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) → (∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * log_house a + C) →
  (∀ q : ℤ, q ≠ 0 → χ q = c * negation_vector q) → ∀ a, a ≠ 0 → χ a = c * normalized_norm a

def unramified_embedding_separation_algebraic_number_theory_minkowski_2 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes),
  (∀ τ : 𝓞 𝔽 →+* witt_vector_over_Zp P, ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.project_x ⟨P, τ⟩) ^ 2) ∧
  ∀ τ τ' : 𝓞 𝔽 →+* witt_vector_over_Zp P, (∀ a, (τ a).coeff 0 = (τ' a).coeff 0) → τ = τ'

def prime_lift_factorization_through_square : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* algebraic_closure_zmod P),
  ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2 → ∃ τ : 𝓞 𝔽 →+* witt_vector_over_Zp P, Pair.project_x ⟨P, τ⟩ = ψ

def main_implication_with_prime_lift : Prop := unramified_embedding_separation_algebraic_number_theory_minkowski_2 → prime_lift_factorization_through_square → prime_splitting_finiteness
def existence_of_base_change_algebraic_number_theory_minkowski_2 : Prop := forall_reduction_data_satisfies fun E => E.density_and_approximation
def reduction_preserves_generating_set_algebraic_number_theory_minkowski_3 : Prop := quasi_character_uniqueness → existence_of_base_change_algebraic_number_theory_minkowski_2 → forall_reduction_data_satisfies fun E =>
    E.padic_valuation_formula_algebraic_number_theory_minkowski fun _ _ S => E.B.sub_module_closure_inductive S
def strengthen_generating_to_trivial_algebraic_number_theory_minkowski_3 : Prop := existence_of_base_change_algebraic_number_theory_minkowski_2 →
    (forall_reduction_data_satisfies fun E => E.padic_valuation_formula_algebraic_number_theory_minkowski fun _ _ S => E.B.sub_module_closure_inductive S) →
  forall_reduction_data_satisfies fun E => E.padic_valuation_formula_algebraic_number_theory_minkowski fun _ _ _ => True
def trivial_word_implies_surjectivity_algebraic_number_theory_minkowski_2 : Prop := unramified_embedding_separation_algebraic_number_theory_minkowski_2 → (forall_reduction_data_satisfies fun E => E.padic_valuation_formula_algebraic_number_theory_minkowski fun _ _ _ => True) →
  forall_reduction_data_satisfies fun {A} _ _ _ _ E => frobenius_map_preserves_rank A → E.rank_preservation
def existence_of_injectivity : Prop := forall_reduction_data_satisfies fun E => E.reduction_data_compatibility
def prime_implies_bijectivity_algebraic_number_theory_minkowski_2 : Prop := unramified_embedding_separation_algebraic_number_theory_minkowski_2 → forall_reduction_data_satisfies fun E => E.reduction_data_trace_bound

structure structure_with_basis_and_compatibility {A : adelic_structure} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    (B : witt_vector_structure_algebraic_number_theory_minkowski A 𝔽) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  st : bounded_lattice_extension_data b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) =
      (A.act.hom g).app _ (st.e ι S)
  word : ∀ ι [Fintype ι] (S : B.M.Sub ι), B.sub_module_closure_inductive S → A.sub_module_closure_inductive (st.e ι S)
  poly_eq_of_sum_type : ∀ U, st.e Unit (B.ext U) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ => U
  tau : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι),
    finrank ℚ 𝔽 * B.local_relation_at_prime ℓ t S = A.local_relation_at_prime ℓ (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t) (st.e ι S)

end bounded_height_framework.algebraic_number_theory_minkowski
