import Proofs.scalar_extension_lattices

open scoped NNReal ENNReal nonZeroDivisors
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module number_field_data

def log_discr_bound (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2

def good_pair_condition_algebraic_number_theory_minkowski_2 {F : Type} [Field F] [NumberField F] (x : mixedEmbedding.mixedSpace F) (ε : ℝ)
    (I : FractionalIdeal (𝓞 F)⁰ F) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, (a ≠ 0 ∨ b ≠ 0) → ∃ w : InfinitePlace F, √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) ≤
    (6 * max (ε * w a) (mixedEmbedding.normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F

def simultaneous_approximation_conjecture_algebraic_number_theory_minkowski_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I I' : FractionalIdeal (𝓞 F)⁰ F), I ≠ 0 → I' ≠ 0 →
  ∃ x, ∃ ε > (0 : ℝ), good_pair_condition_algebraic_number_theory_minkowski_2 x ε I ∧ good_pair_condition_algebraic_number_theory_minkowski_2 x ε I'

def integral_span_approximation : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (b : Fin n → E) (ρ ρ' : ℝ), LinearIndependent ℝ b →
    (∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 1 ≤ ρ * ‖x‖) →
    (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → integer_inner_product (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖) →
    ∃ b' : Fin n → E, Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      (∀ j, ‖b' j‖ ≤ (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ') ∧ ∀ (c : Fin n → ℝ) i, |c i| ≤
        (n : ℝ) ^ (Nat.clog 2 n + 1) * Real.exp (Real.log n * (1 + Real.log n / 2)) * ρ * ‖∑ j, c j • b' j‖

def house_bound_for_basis {F n : Type} [Field F] [NumberField F] (e : Basis n ℤ (𝓞 F × 𝓞 F)) : Prop :=
  ∀ (a : 𝓞 F) i j, |(e.repr (a • e j) i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)

def house_bound_existence : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), house_bound_for_basis e

section Laws
variable {A : adelic_structure} {F : Type} [Field F] [NumberField F]

structure graded_module_with_power_structure {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (B : structure_tate_data A F) extends compatible_basis_structure (ω := ω) B where
  pow : ∀ ℓ, tensor_extension_data (A.pl ℓ).T (B.pl ℓ).T (Fin (finrank ℚ F))
  pow_e_comm : ∀ ℓ ι [Fintype ι] (S : B.M.Sub ι), (pow ℓ).e ι (B.d_minus ℓ S) = A.d_minus ℓ (st.e ι S)
  e_op : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X,
    (pow ℓ).e κ (B.op ℓ t X) = ((pow ℓ).e ι X).map (patched_algebra_field_extension ω t)

namespace structure_tate_data
variable (B : structure_tate_data A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def relation_defect (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.d_minus ℓ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t))) (B.op ℓ t (B.d_minus ℓ S))
def scalar_operator_bounded (ℓ : Nat.Primes) (n : B.X ℓ) : Prop := ∀ a : 𝓞 F, B.op ℓ (Matrix.of fun _ _ : Unit => a) n.pt.1 ≤ n.pt.1
end structure_tate_data

structure well_behaved_module (B : structure_tate_data A F) : Prop where
  rel : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X Y,
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y
  det_is_unit_5 : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι] (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ), t' * t = 1 →
    B.scalar_operator_bounded ℓ n → B.prime_eval_at_point ℓ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t) : B.M.Sub ι) n = B.prime_eval_at_point ℓ S n
  nu : ∀ ℓ (y : B.M.F), B.finite_step_range_condition y → B.scalar_operator_bounded ℓ ((B.pl ℓ).nonunit_iff_has_zero y)

def degree_bound_condition_algebraic_number_theory_minkowski {d : entropy_structure A} {B : structure_tate_data A F} (dg : degree_function_axioms d B) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ) (s : Finset Nat.Primes), B.sub_module_closure_inductive S →
    0 ≤ c → (∀ k i, log_house (t k i) ≤ c) → (∀ ℓ, B.relation_defect ℓ t S ≠ ∞) ∧
    dg.deg S - dg.deg (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (quotient_alg_hom_cyclotomic_quotient_ring_construction t) (⊥ : B.M.Sub κ)) - dg.deg (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t) : B.M.Sub κ) +
      ∑ ℓ ∈ s, Real.log ℓ * (B.relation_defect ℓ t S).toReal ≤ finite_strict_complete_distance.r_log_bound (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t) : B.M.Sub κ) * (c + log_discr_bound F) +
      2 * (entropy_bound_m (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log (finrank ℚ F)))
end Laws

def existence_of_well_behaved_module_with_bound : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (F : Type) [Field F] [NumberField F], frobenius_map_preserves_rank A →
  ∃ (B : structure_tate_data A F) (dg : degree_function_axioms d B), well_behaved_module B ∧ degree_bound_condition_algebraic_number_theory_minkowski dg

def lattice_reduction_implies_approximation_algebraic_number_theory_minkowski_2 : Prop := reduced_basis_exists → gram_schmidt_bound_via_rho_algebraic_number_theory_minkowski_2 → gram_schmidt_ratio_bound_algebraic_number_theory_minkowski_2 → unitriangular_integer_factorization_algebraic_number_theory_minkowski_3 →
  integral_span_approximation
def approximation_implies_house_bound_algebraic_number_theory_minkowski_2 : Prop := simultaneous_approximation_conjecture_algebraic_number_theory_minkowski_2 → integral_span_approximation → house_bound_existence
def existence_of_graded_module_structure : Prop := existence_of_equivariant_transfer_algebraic_number_theory_minkowski_3 → equivariant_section_property → universal_property_quantifier_algebraic_number_theory_minkowski fun {A} {𝔽} _ _ {ω} E => E.density_and_approximation →
  (E.padic_valuation_formula_algebraic_number_theory_minkowski fun _ _ _ => True) → E.rank_preservation → E.rescale_compat_conditions → E.reduction_inequality →
  ∃ B : structure_tate_data A 𝔽, Nonempty (graded_module_with_power_structure (ω := ω) B)
def degree_bound_implies_property_algebraic_number_theory_minkowski_2 : Prop := ∀ (A : adelic_structure) (F : Type) [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (B : structure_tate_data A F), graded_module_with_power_structure (ω := ω) B → well_behaved_module B
def degree_decomposition_exists_algebraic_number_theory_minkowski_2 : Prop := ∀ (A : adelic_structure) (d : entropy_structure A) (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) (e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F))
  (B : structure_tate_data A F), house_bound_for_basis e → graded_module_with_power_structure (ω := ω) B → ∃ dg : degree_function_axioms d B, degree_bound_condition_algebraic_number_theory_minkowski dg

theorem main_theorem_algebraic_number_theory_minkowski_4 (half_module : house_bound_existence) (power : existence_of_equivariant_transfer_algebraic_number_theory_minkowski_3) (act : equivariant_section_property) (E_element_sum_zero : scalar_extension_exists)
    (ring_component_def : filter_extension_exists_algebraic_number_theory_minkowski) (char : quasi_character_uniqueness) (prime : unramified_embedding_separation_algebraic_number_theory_minkowski_2) (feasible_set_def : existence_of_base_change_algebraic_number_theory_minkowski_2) (swap_flag : existence_with_char_and_word)
    (multi_index_sub_add_single : word_condition_weakening) (range_x_subset_elim_x_y : trivial_word_implies_surjectivity_algebraic_number_theory_minkowski_2) (rw : existence_of_injectivity) (real_span_lie : prime_implies_bijectivity_algebraic_number_theory_minkowski_2) (powers : existence_of_graded_module_structure)
    (h_degree_bound_46 : degree_bound_implies_property_algebraic_number_theory_minkowski_2) (degree : degree_decomposition_exists_algebraic_number_theory_minkowski_2) : existence_of_well_behaved_module_with_bound := by
  intro A d F _ _ frob
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  obtain ⟨E⟩ := ring_component_def E_element_sum_zero A.toadmissible_structure_entropy_decomposition_determinant F ω
  have index := multi_index_sub_add_single feasible_set_def (swap_flag char feasible_set_def)
  obtain ⟨B, ⟨valuation_frame_bundle⟩⟩ := powers power act A F ω E (feasible_set_def A F ω E) (index A F ω E) (range_x_subset_elim_x_y prime index A F ω E frob)
    (rw A F ω E) (real_span_lie prime A F ω E)
  obtain ⟨e, he⟩ := half_module F
  obtain ⟨dg, main_theorem_assembly_3⟩ := degree A d F ω e B he valuation_frame_bundle
  exact ⟨B, dg, h_degree_bound_46 A F ω B valuation_frame_bundle, main_theorem_assembly_3⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski
