import Proofs.semisimple_lie_structure
import Proofs.frobenius_height_conjecture_2
import Proofs.transfer_structure_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
open Matrix Complex
open Lie (commutator_x)
open E (vector_field_and_frame_conditions rep_pair_admissibility valuation_det_bounds)

structure transcendental_witness (l : ℕ) [Fact l.Prime] where
  j : ℚ_[l] →+* ℂ
  O : ValuationSubring ℂ
  int : ∀ a, j a ∈ O ↔ ‖a‖ ≤ 1
  alg : ∀ z : ℂ, IsAlgebraic j.fieldRange z
def structure_good_function {l : ℕ} [Fact l.Prime] {ι : Type} (u : ℕ → Matrix ι ι ℤ) (g : Matrix ι ι ℚ_[l]) : Prop :=
  ∀ k a b, ‖g a b - u (l ^ k) a b‖ ≤ ((l : ℝ) ^ k)⁻¹
def ramification_controlled_set (r : ℕ) (a : ℂ) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ), q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → (∀ b ∈ O, IsAlgebraic ℚ b → O.valuation (σ b - b) < 1) → σ a = a
section
variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (k : vector_field_and_frame_conditions) (y : vec_2 D.n ℝ) {l : ℕ} [Fact l.Prime] (P : transcendental_witness l)
def twist_unit : nat_le_mul_class D.n := D.minimal_sub_object y ⊓ D.exists_commute (D.minimal_sub_object y)
def h_nonzero : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ := Submodule.span ℂ {z | ∃ u g x, rep_pair_admissibility C k y u ∧ structure_good_function u g ∧ auxiliary_structure_hypotheses_transcendence_flatness_framework g (ad D.L ℚ_[l] x) ∧ z = P.j ∘ x}
def at_5 : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ := cons_bit (D.shift_deriv (D.minimal_sub_object y)) ⊓ (h_nonzero C k y P ⊔ cons_bit (twist_unit y))
variable (U : nat_le_mul_class D.n)
def is_toric_image_set {m : ℕ} (σ : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m ℂ) : Prop := ∀ x ∈ cons_bit U, (∀ x' ∈ cons_bit U, σ (commutator_x D.L ℂ x x') = σ x * σ x' - σ x' * σ x) ∧
  (D.filter_add_step y *ᵥ x = x ∨ D.pm y *ᵥ x = x → ∀ τ : ℂ ≃+* ℂ, σ (τ ∘ x) ^ 2 = 0)
def structure_block_decomposition (𝔢 : nat_le_mul_class D.n) : Prop := valuation_det_bounds D 𝔢 y ∧ D.stewart_theorem_identity U y ∧ 𝔢 ⊔ U = D.shift_deriv (D.minimal_sub_object y) ∧ 𝔢 ≤ D.exists_commute U ∧
  ∃ (m : ℕ) (σ : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m ℂ), is_toric_image_set y U σ ∧ Set.InjOn σ (cons_bit U)
variable {g : ℕ} (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.matrix_over g ℚ)
def ext (R : Type) [Field R] [CharZero R] (x : vec_2 D.n R) : matrix_quadratic_form_bounds.matrix_over g R := ∑ i, x i • (ρ (Pi.single i 1)).map Rat.cast
structure submodule_extension_structure (τ : matrix_quadratic_form_bounds.triplet_structure g) (i : matrix_quadratic_form_bounds.matrix_over g ℚ) : Prop where
  re : Real D U ρ y τ
  im : i * i = -1 ∧ matrix_quadratic_form_bounds.anti_commutes_with_J i ∧ ∀ x ∈ U, i * ρ x = ρ x * i
  un : ∀ m (σ : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m ℂ), is_toric_image_set y U σ → ∀ ε : ℤˣ, ∀ p : FreeAlgebra ℂ U, (1 + (ε • I) • i.map Rat.cast) *
    FreeAlgebra.lift ℂ (fun x : U => (ρ x).map (Rat.cast : ℚ → ℂ)) p = 0 → FreeAlgebra.lift ℂ (fun x : U => σ (unit_conjugate (int_to_rat_coe x))) p = 0
  cast_to_complex : ∀ a ∈ real_span_lie U, y - a ∈ real_span_lie (D.exists_commute U) → matrix_quadratic_form_bounds.cast_to_complex τ ∈ Algebra.adjoin ℝ {ext ρ ℝ a, matrix_quadratic_form_bounds.toR i}
def bounded_spectrum_degree (r : ℕ) : Prop := 0 < r ∧ ∀ A ∈ Algebra.adjoin ℚ (ρ '' U), (∀ x ∈ U, A * ρ x = ρ x * A) →
  ∀ a ∈ spectrum ℂ (A.map (Rat.cast : ℚ → ℂ)), ramification_controlled_set r a
def approx_agreement_structure (u : ℕ → sq_matrix D.n ℤ) (v : ℕ → matrix_quadratic_form_bounds.matrix_over g ℤ) : Prop := ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : matrix_quadratic_form_bounds.matrix_over g ℤ),
  cast_vec_int_to_rat a ∈ U → cast_vec_int_to_rat b ∈ U → (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → matrix_quadratic_form_bounds.omega_is_good A = (d : ℚ) • ρ (cast_vec_int_to_rat a) →
    matrix_quadratic_form_bounds.omega_is_good B = (d : ℚ) • ρ (cast_vec_int_to_rat b) → matrix_quadratic_form_bounds.approx_mod_integer N (v N * A) (B * v N)
end
variable (S : zeta_measure_structure)
def universal_property_over_primes (Q : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : vec_2 D.n ℝ) (_ : vector_field_and_frame_conditions) (l : ℕ) [Fact l.Prime], transcendental_witness l → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) y k (l : ℕ) [Fact l.Prime] (P : transcendental_witness l), (S.C D).monotone_predicate_le k y → Q D y k l P
def triplet_structure (Q : ∀ D : data_bundle_almost_complex_lattice_automorphic, vec_2 D.n ℝ → vector_field_and_frame_conditions → ℝ → Prop) : Prop := ∀ D U₀, Top.good_subspace_with_prime_rank D U₀ → ∃ c : ℕ, ∀ y ∈ real_span_lie U₀, ∀ k η,
  (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → Q D y k ((Module.finrank ℚ k + η + 2) ^ c)
def eigenvector_linear_independence {D : data_bundle_almost_complex_lattice_automorphic} (y : vec_2 D.n ℝ) (V : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ) : Prop := V ≤ cons_bit (D.minimal_sub_object y) ∧ ∀ (s : ℕ) (m : Fin s → ℤ) (w : Fin s → vec_2 D.n ℂ)
  (ω : Fin s → vec_2 D.n ℂ →ₗ[ℂ] ℂ), (∀ i, w i ≠ 0 ∧ ∀ z ∈ cons_bit (twist_unit y), commutator_x D.L ℂ z (w i) = ω i z • w i) →
    (∀ z ∈ cons_bit (twist_unit y) ⊓ (V ⊔ cons_bit (D.shift_deriv (D.minimal_sub_object y))), ∑ i, m i * ω i z = 0) → ∀ z ∈ cons_bit (twist_unit y), ∑ i, m i * ω i z = 0

def subgroup_intersection_property : Prop := universal_property_over_primes S fun D y k _ _ P => Top.is_zero_or_monomial D → D.matrix_entrywise_bounded_analytic y → eigenvector_linear_independence y (h_nonzero (S.C D) k y P)

def arith_frob_at_existence : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (transcendental_witness l) ∧ ∀ (P : transcendental_witness l) (τ : ℂ ≃+* ℂ), ∃ v : frobenius_lift_framework.rule_entry l,
  ∀ a, v.ν (τ (P.j a)) = ‖a‖
def domain_structural_conditions : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y ∈ D.X, (∃ 𝔢 U, structure_block_decomposition y U 𝔢) ∧ D.minimal_sub_object y = twist_unit y ⊔ D.shift_deriv (D.minimal_sub_object y) ∧
  cons_bit (twist_unit y) ≤ Submodule.span ℂ {z ∈ cons_bit (twist_unit y) | bounded_representation_data c (ad D.L ℂ z)} ∧ ∀ 𝔢 U, structure_block_decomposition y U 𝔢 → splits_at_roots D.L (cons_bit 𝔢) ∧ splits_at_roots D.L (cons_bit U) ∧
    ∀ N N' N'', D.valuation_divisibility_property_bounded_integer_matrix_constructions (twist_unit y) N → D.valuation_divisibility_property_bounded_integer_matrix_constructions 𝔢 N' → D.valuation_divisibility_property_bounded_integer_matrix_constructions U N'' → D.bound_predicate y (N * N' * N'')
def unitary_finite_order_is_real : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y U 𝔢, structure_block_decomposition (D := D) y U 𝔢 → ∃ g ≤ c, ∃ ρ, ∃ (τ : matrix_quadratic_form_bounds.triplet_structure g), ∃ i r, submodule_extension_structure y U ρ τ i ∧ bounded_spectrum_degree U ρ r
def Over {g : ℕ} (k : vector_field_and_frame_conditions) (τ : matrix_quadratic_form_bounds.triplet_structure g) : Prop := FiniteDimensional ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) →
  ∃ v, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v
def hypothesis_pairwise : Prop := ∀ g, ∃ c : ℕ, ∀ (k : vector_field_and_frame_conditions) (τ : matrix_quadratic_form_bounds.triplet_structure g) (𝔩 : matrix_quadratic_form_bounds.Lie g), Over k τ → matrix_quadratic_form_bounds.stewart_theorem_identity 𝔩 τ → 𝔩 ≤ matrix_quadratic_form_bounds.minimal_sub_object τ →
  ∃ b : ℕ, b ≤ (Module.finrank ℚ k + 2) ^ c ∧ matrix_quadratic_form_bounds.valuation_divisibility_property_bounded_integer_matrix_constructions (𝔩 : Set (matrix_quadratic_form_bounds.matrix_over g ℚ)) b ∧ ∀ A, matrix_quadratic_form_bounds.omega_is_good A ∈ 𝔩 → ∀ N, 0 < N →
    ∃ B ∈ AddSubgroup.closure {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ v ∧ matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 ∧ w = v N},
      matrix_quadratic_form_bounds.approx_mod_integer N (b • A) B
def bounded_degree_extension_property_lie_adjoint_and_bilinear_forms : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) g, ∃ c : ℕ, ∀ y k U N ρ (τ : matrix_quadratic_form_bounds.triplet_structure g) i r, (S.C D).monotone_predicate_le k y → submodule_extension_structure y U ρ τ i → bounded_spectrum_degree U ρ r → D.valuation_divisibility_property_bounded_integer_matrix_constructions U N →
  ∃ g' ≤ c, ∃ ρ', ∃ (τ' : matrix_quadratic_form_bounds.triplet_structure g'), ∃ i', ∃ k' : vector_field_and_frame_conditions, submodule_extension_structure y U ρ' τ' i' ∧ k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * c ^ N.primeFactors.card * (r + 2) ^ c ∧
    (∀ a, cast_vec_int_to_rat a ∈ U → ∃ A, matrix_quadratic_form_bounds.omega_is_good A = (c.factorial : ℚ) • ρ' (cast_vec_int_to_rat a)) ∧ ∀ σ u, (∀ a ∈ k', σ a = a) →
      (S.C D).is_Galois_equivariant_pair σ y y u → ∃ v, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ' τ' v ∧ matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 ∧ approx_agreement_structure U ρ' u v
def stable_subalgebra_property : Prop := universal_property_over_primes S fun D y k _ _ P => eigenvector_linear_independence y (h_nonzero (S.C D) k y P) ∧ Lie.Sub D.L (h_nonzero (S.C D) k y P) ∧
  ∀ k', k ≤ k' → FiniteDimensional ℚ k' → h_nonzero (S.C D) k' y P = h_nonzero (S.C D) k y P
def adjoin_closure_property : Prop := universal_property_over_primes S fun D y k _ _ P => ∀ U 𝔢, structure_block_decomposition y U 𝔢 → let 𝔰 := at_5 (S.C D) k y P
  splits_at_roots D.L 𝔰 ∧ 𝔰 ≤ h_nonzero (S.C D) k y P ∧ (∀ a, commutes_with_all_tovs D.L a (cons_bit (twist_unit y) ⊔ cons_bit 𝔢 ⊔ 𝔰) → commutes_with_all_tovs D.L a (cons_bit U)) ∧
    ∀ m (σ : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix m ℂ), is_toric_image_set y U σ → ∀ x ∈ cons_bit U, σ x ∈ Algebra.adjoin ℂ (σ '' ↑(cons_bit U ⊓ (𝔰 ⊔ cons_bit 𝔢)))
def existence_x : Prop := triplet_structure S fun D y k X => ∀ p₀, ∃ (p b : ℕ) (s : Set ℂ), p.Prime ∧ p ≠ p₀ ∧ 0 < b ∧ (p * b : ℝ) ≤ X ∧
  (∀ a ∈ s, IsAlgebraic ℚ a ∧ ramification_controlled_set b a) ∧ ∀ (l : ℕ) [Fact l.Prime] (P : transcendental_witness l), l ≠ p → ∃ e,
    toroidal_decomposition_data D.L P.O b (cons_bit (twist_unit y)) (at_5 (S.C D) k y P) e ∧ ∀ χ i j, e χ i j ∈ Subfield.closure (Set.range P.j ∪ s)
def bounded_set_finiteness : Prop := triplet_structure S fun _ y _ X => ∀ U 𝔢 g ρ (τ : matrix_quadratic_form_bounds.triplet_structure g), structure_block_decomposition y U 𝔢 → Real _ U ρ y τ → ∃ r : ℕ, bounded_spectrum_degree U ρ r ∧ (r : ℝ) ≤ X
def bounded_norm_at_origin_property : Prop := triplet_structure S fun D y _ X => ∃ N, D.valuation_divisibility_property_bounded_integer_matrix_constructions (twist_unit y) N ∧ (N : ℝ) ≤ X
def existence_of_galois_span_family : Prop := triplet_structure S fun D y _ X => ∀ U 𝔢, structure_block_decomposition y U 𝔢 → ∃ N, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N ∧ (N : ℝ) ≤ X

def main_bounded_degree_implication : Prop := killing_implies_complemented_lattice → transfer_carlson_bound → real_transfer_property → transfer_structure_congruence.relation_preservation_under_U → bounded_degree_extension_property_lie_adjoint_and_bilinear_forms S
def stable_subalgebra_implication : Prop := p_adic_log_spectrum_bound → lie_lattice_transfer_property_matrix_quadratic_form_bounds → homomorphism_compatibility → ring_homomorphism_properties → transfer_structure_congruence.relation_preservation_under_U → Top.reduction_existence → subgroup_intersection_property S → stable_subalgebra_property S
def adjoin_closure_implication : Prop := killing_implies_complemented_lattice → representation_nilpotent_and_derived_complement → uniform_conjugation_bound → p_adic_log_spectrum_bound → arith_frob_at_existence → domain_structural_conditions → unitary_finite_order_is_real → hypothesis_pairwise → real_transfer_property → transfer_structure_congruence.valid_pair_exists_for_all_g → uniform_diophantine_structural_data.unipotent_approximation_property S → E.vanishing_limit_property S → bounded_degree_extension_property_lie_adjoint_and_bilinear_forms S →
  stable_subalgebra_property S → adjoin_closure_property S
def approximation_implication_lie_adjoint_and_bilinear_forms : Prop := p_adic_log_spectrum_bound → E.arc_relation_property → E.congruence_subgroup_bound → uniform_diophantine_structural_data.prime_existence_in_cover → E.existence_of_c_n S → E.discriminant_log_bound_frobenius_height_conjectures S → E.base_data_existence_prop S → E.bounded_norm_at_origin_property S → domain_structural_conditions → stable_subalgebra_property S → adjoin_closure_property S → existence_x S
def radius_bound_implication : Prop := killing_implies_complemented_lattice → arith_frob_at_existence → adjoin_closure_property S → existence_x S → bounded_set_finiteness S
def ext_implies_property_a : Prop := arith_frob_at_existence → domain_structural_conditions → existence_x S → bounded_norm_at_origin_property S
def long_hypothesis_chain_2 : Prop := arith_frob_at_existence → domain_structural_conditions → unitary_finite_order_is_real → hypothesis_pairwise → jet_extension_local → transfer_structure_congruence.relation_preservation_under_U → E.definition_coefficient_bounds_4 S → bounded_degree_extension_property_lie_adjoint_and_bilinear_forms S → adjoin_closure_property S → existence_x S → bounded_set_finiteness S → existence_of_galois_span_family S
def conditional_main_property_a : Prop := domain_structural_conditions → E.definition_coefficient_bounds_4 S → bounded_norm_at_origin_property S → existence_of_galois_span_family S → Top.prop_universe_bound S

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
