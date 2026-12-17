import Proofs.automorphic_transfer_hypotheses_4
import Proofs.triangular_lie_ideal

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.R
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic NumberField
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial fraction_ring_embedding lift_zmod_equidistribution_approximation)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point good_set_conditions multiplicative_submultiplicative)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (scaling_factor_existence ht p_adic_condition inner_derivation_mod)
abbrev transcendental_witness := ValuationSubring ℂ → Prop
def algebraic_element (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (v : sq_matrix D.n ℤ) : Submodule ℤ (sq_matrix D.n ℤ) := Submodule.span ℤ {w | lie_bracket_decomposition D y v w}
def finite_chart_decomposition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (g : main_structure_unitary_approximation_setup) (R : e7_structure D g) (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (full_point g (Option d) e)) (Γ : Subgroup (multiplicative_submultiplicative g)), 2 ≤ X → size_bound_class X h →
  MvPolynomial.X none ∣ h → good_set_conditions (int_to_complex_polynomial h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, congruent_mod_n 4 (R.ρ j γ).1.1 1) → finite_covering_number X S Γ →
  growth_and_diophantine_condition R c₀ X S → ∃ r y n β affine_transform T, hypothesis_data R (int_to_complex_polynomial h) S Γ X r y n β affine_transform T ∧
    ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ) (κ : Fin n → D.tag_of 3), unimodular_closure_property D U (R.pt false s.2.1) → D.projection_structure_step_filtration_projection U N v →
      choice_admissibility D (R.pt false s.2.1) (X ^ c) ∨ ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → ∃ w ∈ algebraic_element D (R.pt false s.2.1) v, ∀ i v',
          ((∃ b, structure_good_function D (fun u => R.pt false (β i u).1) b ∧ structure_good_function D (fun u => R.pt true (β i u).1) (multiplicative_action_instance (κ i).1 b)) →
            R.pt true s.2.1 ≠ multiplicative_action_instance (κ i).1 (R.pt false s.2.1) → fraction_ring_embedding K c fun γ : Γ => lam R l (gamma_existence_2 l w) v' (κ i) (T i) γ true) ∧
          (R.ρ false (T i) ≠ 1 → fraction_ring_embedding K c fun γ : Γ => lam R l (gamma_existence_2 l w) v' (κ i) (T i) γ false)
def theta_abelian_variety_heights : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ m n, bounded_truncation_existence C → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : index_data_structure C m) x S X Z (T : Fin (n + 1) → L) ξ ev N U N₀ v (K : ℕ), quaternion_structure I ζ x S X Z T ξ ev N → X ^ c ≤ Z →
  unimodular_closure_property D U (x false) → D.projection_structure_step_filtration_projection U N₀ v →
  choice_admissibility D (x false) (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (sc_reaches_class : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < sc_reaches_class ∧ sc_reaches_class ≤ 2 ^ (X + K) ^ c ∧ ∀ m₀ l Y (Λ : AuxiliaryDataStructure C ζ m₀ l Y), l.Prime → ¬ l ∣ sc_reaches_class → 2 ≤ Y → ∃ w ∈ algebraic_element D (x false) v,
    ∃ (G : TransferData Λ L) (eval2_vanishing_specialized : integral_closure_with_rationals T →+* ℂ) (O : ValuationSubring L), quaternion_structure I ζ x S X Z T ξ eval2_vanishing_specialized N ∧ G.base_change_data I ξ ∧ G.compat_2 I (val eval2_vanishing_specialized) x ∧
      good_element_structure_valuation_integral_closure_convergence T (G.K T ξ) (T 0 * aeval T J) ∧ matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) O ∧
      (I.t → ∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ (ξ I.z)) < 1 → ∃ g, projection_pair_data Λ G.U (matrix_quadratic_form_bounds.number_theoretic_transfer.filter_add_step O σ) g) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[kernel_sub T] L), B.card * K ≤ c * Module.finrank (kernel_sub T) (G.K T ξ) ∧ truncation_cone_approximation O B ∧
        ∀ σ : L ≃ₐ[kernel_sub T] L, O.valuation (σ (ξ I.z)) < 1 → matroid_structure_entropy_decomposition_determinant_4 Λ (gamma_existence_2 l w) v' ξ G.U (matrix_quadratic_form_bounds.number_theoretic_transfer.filter_add_step O σ) I.t → lift_zmod_equidistribution_approximation (G.K T ξ) σ ∈ B
def prime_set_valuation_condition {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {m : ℕ} (I : index_data_structure C m) (ζ : ℂ) (m₀ c₁ P : ℕ) (x : Bool → vec_2 D.n ℝ) {k : vector_field_and_frame_conditions} (y : Fin m → k) (𝒬 : transcendental_witness) : Prop :=
  (∀ O, 𝒬 O → (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1) ∧
  ∀ l Y (Λ : AuxiliaryDataStructure C ζ m₀ l Y), l.Prime → P < l → 2 ≤ Y → ∃ N₁ : ℕ, 0 < N₁ ∧ N₁ ≤ 2 ^ (P + Y) ^ c₁ ∧ ∀ v, finite_type_cartan_matrix C (x false) v → ∃ v',
    ∀ O O' : ValuationSubring ℂ, 𝒬 O → (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → O.valuation (N₁ : ℂ) = 1 →
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → symplectic_family_condition I Λ (gamma_existence_2 l v) v' P x (fun i => y i) O' I.t
def list_extension_existence : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ m₀ m c₁, bounded_truncation_existence C → existence_of_zeta_m_c C ζ m₀ → commutativity_under_transfer C → ∃ c : ℕ, ∀ (I : index_data_structure C m) x (k : vector_field_and_frame_conditions) [NumberField k]
  (y : Fin m → k) (P : ℕ) 𝒬, shift_le_x I ζ x (fun i => y i) → Is I P y → y I.z ≠ 0 → 2 ≤ P → prime_set_valuation_condition I ζ m₀ c₁ P x y 𝒬 →
  choice_admissibility D (x false) (P ^ c) ∨ p_adic_condition k 𝒬 (ht y / P + P ^ c)
open Classical in
def bounded_degree_bound_property_equivariant_pair_congruence : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ (m₀ n N e M : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (proportional_entries_from (C.θ 3) c₀ p)) → ∃ c : ℕ,
  ∀ a m (I : index_data_structure C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : vector_field_and_frame_conditions) [NumberField k] (y : Fin m → k) (P : ℕ) (𝒬 : transcendental_witness),
    coeff_ratio_eq Ψ N e a t → I.c₀ = c₀ → ¬ I.t → shift_le_x I ζ x (fun i => y i) → c ≤ P → y I.z ≠ 0 →
    (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ O, 𝒬 O → let w := O.comap (algebraMap k ℂ); (∀ i, y i ∈ w) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ w.valuation (y (s ψ)) = w.valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        w.valuation π < 1 ∧ (∀ z, w.valuation z < 1 → w.valuation z ≤ w.valuation π) ∧ w.valuation (y I.z) = w.valuation π ^ i) →
    prime_set_valuation_condition I ζ m₀ c P x y 𝒬
def def_family_of_subgroups (t : Bool) : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ m₀, ∃ m c : ℕ, ∀ y y' (k : vector_field_and_frame_conditions) [NumberField k] ξ (P : ℕ), conjugate_root_condition C y k ξ → C.monotone_predicate_le k y' → 2 ≤ P →
  ∃ ℱ : Finset transcendental_witness, ℱ.card ≤ P ^ c ∧ p_adic_condition k (fun O => (diophantine_triple_conditions C y O ↔ ¬ t) ∧
      (t → inner_derivation_mod (scaling_factor_existence (C.θ 3 y)) (scaling_factor_existence (C.θ 3 y')) O ∧ y' ∉ jet_universe_contains_special_set (D.tag_of 3) {y}) ∧ ∀ 𝒬 ∈ ℱ, ¬ 𝒬 O) (ht ξ / P + P ^ c) ∧
    ∀ 𝒬 ∈ ℱ, ∃ (I : index_data_structure C m) (x : _) (k' : vector_field_and_frame_conditions) (_ : NumberField k') (η : Fin m → k'), k ≤ k' ∧ x false = y ∧ shift_le_x I ζ x (fun i => η i) ∧
      η I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c * Module.finrank ℚ k ∧ ht η ≤ P ^ c * (ht ξ + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' η ∧ prime_set_valuation_condition I ζ m₀ c P' x η 𝒬
def main_convergence_implication : Prop := bounded_prime_divisibility → finite_chart_decomposition
def main_to_algebraic_independence : Prop := finite_chart_decomposition → theta_abelian_variety_heights
def secondary_theorem_implication : Prop := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber → theta_series_lie_algebra.height_bounds_and_theta_series_approximation.schmidt_subspace_bound_height_bounds_and_theta_series_approximation → commutation_preservation → theta_abelian_variety_heights → list_extension_existence
def false_case_hypothesis_bundle : Prop := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber → theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range → bounded_degree_bound_property_equivariant_pair_congruence → def_family_of_subgroups false
def main_conjecture_chain_3 : Prop := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.flat_instance_indexed_norm_entropy_fiber → list_extension_existence → def_family_of_subgroups true → def_family_of_subgroups false → ∀ S : zeta_measure_structure, (∀ D, commutativity_under_transfer (S.C D)) → condition_one_x S → bounded_N_property S → satisfies_height_bound S
end automorphic_transfer_framework.R
