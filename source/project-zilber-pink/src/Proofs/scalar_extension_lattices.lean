import Proofs.witt_vector_tate_data

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

def left_mul_matrix_block_algebraic_number_theory_minkowski_2 {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] (b : Basis n R S)
    (t : Matrix κ ι S) : Matrix (κ × n) (ι × n) R := Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

def scalar_block_matrix_algebraic_number_theory_minkowski_2 {R ι κ : Type} [CommRing R] (n : Type) [DecidableEq n] (t : Matrix κ ι R) : Matrix (κ × n) (ι × n) R :=
  Matrix.of fun k i => if k.2 = i.2 then t k.1 i.1 else 0

structure tensor_extension_data (T T' : ring_like_structure_on_relation) (n : Type) [Fintype n] [DecidableEq n] where
  e : ∀ (ι : Type) [Fintype ι], T'.Sub ι ≃o T.Sub (ι × n)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e κ (S.map t) = (e ι S).map (scalar_block_matrix_algebraic_number_theory_minkowski_2 n t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e ι (S.preimage_2 t) = (e κ S).preimage_2 (scalar_block_matrix_algebraic_number_theory_minkowski_2 n t)
  rel : ∀ {ι} [Fintype ι] (S S' : T'.Sub ι), Fintype.card n * T'.rel S S' = T.rel (e ι S) (e ι S')
  o : ∀ ι [Fintype ι], e ι (T'.o.pow ι) = T.o.pow (ι × n)
  mem : ∀ {ι} [Fintype ι] (S : T'.Sub ι), S ∈ T'.C ι ↔ e ι S ∈ T.C (ι × n)
  nat_poly_bound_growth_bound_predicates : ∀ t {ι} [Fintype ι] (S : T'.Sub ι), e ι (T'.nat_poly_bound_growth_bound_predicates t S) = T.nat_poly_bound_growth_bound_predicates t (e ι S)

def existence_of_equivariant_transfer_algebraic_number_theory_minkowski_3 : Prop := ∀ (T : ring_like_structure_on_relation) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
  ∃ T' : ring_like_structure_on_relation, Nonempty (tensor_extension_data T T' n)

def equivariant_section_property : Prop := ∀ (T T' : ring_like_structure_on_relation) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (h : tensor_extension_data T T' n)
  (a : T.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)), ∃ a' : T'.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant), ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a'.app g S) = a.app g (h.e ι S)

structure scalar_extension_data {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (M : finite_strict_complete_distance.{0} ℚ)
    (N : finite_strict_complete_distance.{0} 𝔽) where
  e : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (N.Sub ι) (M.Sub (ι × n))
  theta_log_map : ∀ {ι} [Fintype ι] (S : N.Sub ι), finite_strict_complete_distance.theta_log_map (e ι S) = Fintype.card n * finite_strict_complete_distance.theta_log_map S
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e κ (S.map t) = (e ι S).map (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e ι (S.preimage_2 t) = (e κ S).preimage_2 (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b t)
  surj_onto_image : ∀ {ι} [Fintype ι] [DecidableEq ι] (S : M.Sub (ι × n)),
    (∀ a : 𝔽, S.map (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (a • (1 : Matrix ι ι 𝔽))) ≤ S) → ∃ S', e ι S' = S

def scalar_extension_exists : Prop := ∀ (𝔽 n : Type) [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : finite_strict_complete_distance.{0} ℚ), ∃ N : finite_strict_complete_distance.{0} 𝔽, Nonempty (scalar_extension_data b M N)

structure filter_extension_data (A : admissible_structure_entropy_decomposition_determinant ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  B : admissible_structure_entropy_decomposition_determinant 𝔽
  st : scalar_extension_data b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  ext : ∀ (ι : Type) [Fintype ι], A.M.Sub ι →o B.M.Sub ι
  poly_eq_of_sum_type : ∀ ι [Fintype ι] (U : A.M.Sub ι), st.e ι (ext ι U) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ => U
  step : ∀ x a, (B.F x).step a = ext Unit ((A.F x).step a)

def filter_extension_exists_algebraic_number_theory_minkowski : Prop := scalar_extension_exists → ∀ (A : admissible_structure_entropy_decomposition_determinant ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)), Nonempty (filter_extension_data A 𝔽 ω)

section birational_geometry_bundle_main_implication_chain_2
variable {A : matroid_structure_entropy_decomposition_determinant_3} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : filter_extension_data A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω)

def filter_extension_data.density_and_approximation : Prop :=
  (∀ ι [Fintype ι] (S : E.B.M.Sub ι), E.B.sub_module_closure_inductive S → A.sub_module_closure_inductive (E.st.e ι S)) ∧
  (∀ ι [Fintype ι] (U : A.M.Sub ι), A.sub_module_closure_inductive U → E.B.sub_module_closure_inductive (E.ext ι U)) ∧
  ∀ ι [Fintype ι] (S : E.B.M.Sub ι), ∀ ε > 0, ∃ S', E.B.sub_module_closure_inductive S' ∧ valued_lattice.D1_lt_d S S' < ε

def filter_extension_data.padic_valuation_formula_algebraic_number_theory_minkowski (ok : ∀ (ι : Type) [Fintype ι], E.B.M.Sub ι → Prop) : Prop :=
  ∀ (ℓ : Nat.Primes) ι [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) (a : 𝓞 𝔽), ok ι S → a ≠ 0 →
    A.local_relation_at_prime ℓ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * finite_strict_complete_distance.theta_log_map S)

def embedding_matrix (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (π : Pair 𝔽) (ι : Type) :
    Matrix ι (ι × Fin (finrank ℚ 𝔽)) (algebraic_closure_zmod π.1) := by
  classical exact Matrix.of fun k i => if k = i.1 then π.lift_zmod_equidistribution_approximation (ω i.2) else 0

def filter_extension_data.truncated_composition_in_kernel (π : Pair 𝔽) {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) : (A.res π.1).M.Sub ι :=
  (A.red π.1 (E.st.e ι S)).map (embedding_matrix ω π ι)

def filter_extension_data.rank_preservation : Prop := ∀ (π : Pair 𝔽) ι [Fintype ι] (S : E.B.M.Sub ι),
  finite_strict_complete_distance.theta_log_map (M := (A.res π.1).M) (E.truncated_composition_in_kernel π S) = finite_strict_complete_distance.theta_log_map S

def filter_extension_data.rescale_compat_conditions : Prop := ∀ π : Pair 𝔽,
  (∀ g ι [Fintype ι] (S : E.B.M.Sub ι), E.truncated_composition_in_kernel π ((E.B.act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (E.truncated_composition_in_kernel π S)) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ),
    E.truncated_composition_in_kernel π (S.sum_submodule S' : E.B.M.Sub (ι ⊕ κ)) = (E.truncated_composition_in_kernel π S).sum_submodule (E.truncated_composition_in_kernel π S')) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι),
    (E.truncated_composition_in_kernel π S).map (t.map π.lift_zmod_equidistribution_approximation) ≤ E.truncated_composition_in_kernel π (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t))) ∧
  ∀ U, E.truncated_composition_in_kernel π (E.ext Unit U) = A.red π.1 U

def filter_extension_data.reduction_inequality : Prop :=
  ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* witt_vector_over_Zp P)) ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (E.truncated_composition_in_kernel ⟨P, τ⟩ (S.map (matrix_map_int_to_ring 𝔽 t))) ((E.truncated_composition_in_kernel ⟨P, τ⟩ S).map (matrix_map_int_to_ring _ t)) ≤
      A.local_relation_at_prime P (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)
end birational_geometry_bundle_main_implication_chain_2

def universal_property_quantifier_algebraic_number_theory_minkowski (Q : ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)},
    filter_extension_data A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω → Prop) : Prop :=
  ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (E : filter_extension_data A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω), Q E

def quasi_character_uniqueness : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (χ : 𝓞 𝔽 → ℝ) (c C : ℝ), 0 ≤ c →
  (∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) → (∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * log_house a + C) →
  (∀ q : ℤ, q ≠ 0 → χ q = c * one_le_pow_2 q) → ∀ a, a ≠ 0 → χ a = c * local_height_weight a

def unramified_embedding_separation_algebraic_number_theory_minkowski_2 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes),
  (∀ τ : 𝓞 𝔽 →+* witt_vector_over_Zp P, ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.lift_zmod_equidistribution_approximation ⟨P, τ⟩) ^ 2) ∧
  ∀ τ τ' : 𝓞 𝔽 →+* witt_vector_over_Zp P, (∀ a, (τ a).coeff 0 = (τ' a).coeff 0) → τ = τ'

def prime_lift_factorization_through_square : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* algebraic_closure_zmod P),
  ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2 → ∃ τ : 𝓞 𝔽 →+* witt_vector_over_Zp P, Pair.lift_zmod_equidistribution_approximation ⟨P, τ⟩ = ψ

def main_implication_with_prime_lift : Prop := unramified_embedding_separation_algebraic_number_theory_minkowski_2 → prime_lift_factorization_through_square → prime_splitting_finiteness
def existence_of_base_change_algebraic_number_theory_minkowski_2 : Prop := universal_property_quantifier_algebraic_number_theory_minkowski fun E => E.density_and_approximation
def existence_with_char_and_word : Prop := quasi_character_uniqueness → existence_of_base_change_algebraic_number_theory_minkowski_2 → universal_property_quantifier_algebraic_number_theory_minkowski fun E => E.padic_valuation_formula_algebraic_number_theory_minkowski fun _ _ S => E.B.sub_module_closure_inductive S
def word_condition_weakening : Prop := existence_of_base_change_algebraic_number_theory_minkowski_2 → (universal_property_quantifier_algebraic_number_theory_minkowski fun E => E.padic_valuation_formula_algebraic_number_theory_minkowski fun _ _ S => E.B.sub_module_closure_inductive S) →
  universal_property_quantifier_algebraic_number_theory_minkowski fun E => E.padic_valuation_formula_algebraic_number_theory_minkowski fun _ _ _ => True
def trivial_word_implies_surjectivity_algebraic_number_theory_minkowski_2 : Prop := unramified_embedding_separation_algebraic_number_theory_minkowski_2 → (universal_property_quantifier_algebraic_number_theory_minkowski fun E => E.padic_valuation_formula_algebraic_number_theory_minkowski fun _ _ _ => True) →
  universal_property_quantifier_algebraic_number_theory_minkowski fun {A} _ _ _ _ E => frobenius_compatible A → E.rank_preservation
def existence_of_injectivity : Prop := universal_property_quantifier_algebraic_number_theory_minkowski fun E => E.rescale_compat_conditions
def prime_implies_bijectivity_algebraic_number_theory_minkowski_2 : Prop := unramified_embedding_separation_algebraic_number_theory_minkowski_2 → universal_property_quantifier_algebraic_number_theory_minkowski fun E => E.reduction_inequality

structure compatible_basis_structure {A : matroid_structure_entropy_decomposition_determinant_3} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    (B : structure_tate_data A 𝔽) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  st : scalar_extension_data b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  word : ∀ ι [Fintype ι] (S : B.M.Sub ι), B.sub_module_closure_inductive S → A.sub_module_closure_inductive (st.e ι S)
  poly_eq_of_sum_type : ∀ U, st.e Unit (B.ext U) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ => U
  tau : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι),
    finrank ℚ 𝔽 * B.local_relation_at_prime ℓ t S = A.local_relation_at_prime ℓ (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t) (st.e ι S)

def arithmetic_main_existence : Prop := existence_of_equivariant_transfer_algebraic_number_theory_minkowski_3 → equivariant_section_property → universal_property_quantifier_algebraic_number_theory_minkowski fun {A} {𝔽} _ _ {ω} E => E.density_and_approximation →
  (E.padic_valuation_formula_algebraic_number_theory_minkowski fun _ _ _ => True) → E.rank_preservation → E.rescale_compat_conditions → E.reduction_inequality →
  ∃ B : structure_tate_data A 𝔽, Nonempty (compatible_basis_structure (ω := ω) B)

def degree_nonempty_construction : Prop := ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (B : structure_tate_data A 𝔽), good_basis 𝔽 ω → compatible_basis_structure (ω := ω) B →
  Nonempty (degree_function_axioms d B)

theorem main_theorem_algebraic_number_theory_minkowski_5 (basis : good_basis_exists) (power : existence_of_equivariant_transfer_algebraic_number_theory_minkowski_3) (act : equivariant_section_property) (u_range_countable : scalar_extension_exists)
    (ring_component_def : filter_extension_exists_algebraic_number_theory_minkowski) (char : quasi_character_uniqueness) (prime : unramified_embedding_separation_algebraic_number_theory_minkowski_2) (feasible_set_def : existence_of_base_change_algebraic_number_theory_minkowski_2) (swap_flag : existence_with_char_and_word)
    (property_B_monotone_in_R : word_condition_weakening) (nat_literal_bound : trivial_word_implies_surjectivity_algebraic_number_theory_minkowski_2) (rw : existence_of_injectivity) (real_span_lie : prime_implies_bijectivity_algebraic_number_theory_minkowski_2) (arith : arithmetic_main_existence)
    (degree : degree_nonempty_construction) : degree_function_existence := by
  intro A d 𝔽 _ _ frob
  obtain ⟨ω, good⟩ := basis 𝔽
  obtain ⟨E⟩ := ring_component_def u_range_countable A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω
  have all := property_B_monotone_in_R feasible_set_def (swap_flag char feasible_set_def)
  obtain ⟨B, ⟨valuation_frame_bundle⟩⟩ := arith power act A 𝔽 ω E (feasible_set_def A 𝔽 ω E) (all A 𝔽 ω E) (nat_literal_bound prime all A 𝔽 ω E frob) (rw A 𝔽 ω E)
    (real_span_lie prime A 𝔽 ω E)
  exact ⟨B, degree A d 𝔽 ω B good valuation_frame_bundle⟩

end bounded_height_framework.algebraic_number_theory_minkowski
