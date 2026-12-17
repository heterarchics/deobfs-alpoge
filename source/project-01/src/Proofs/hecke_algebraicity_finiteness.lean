import Mathlib
import Proofs.analytic_foundation_beta
import Proofs.analytic_germ_valuation
import Proofs.matrix_content_modular_forms
import Proofs.hecke_zero_set_factorization
import Proofs.cm_elliptic_torsion

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.C

noncomputable section

def bounded_degree_algebraic_set_abc_hecke_algebraicity (m : ℕ) : Set ℂ :=
  {x | is_algebraic_conjugate x ∧ x ∈ algebraicClosure ℚ ℂ ∧ (minpoly ℚ x).natDegree ≤ m}

def pairwise_separation_condition {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then is_algebraic_conjugate (x i) else ¬ is_algebraic_conjugate (x i) ∧ ∃ N : ℕ, j_related_by_hecke N (x i) (x k)

def embed_fin_to_complex {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun a => algebraMap K ℂ (y a)

def hecke_j_invariant_diagonal_finiteness : Prop := ∀ N : ℕ, 2 ≤ N → {x : ℂ | j_related_by_hecke N x x}.Finite

def ring_hom_invariance : Prop :=
  ∀ (N : ℕ) (σ : ℂ →+* ℂ) (x : ℂ), j_related_by_hecke N x x → j_related_by_hecke N (σ x) (σ x)

def solutions_are_algebraic_abc_hecke_algebraicity_3 : Prop := ∀ N : ℕ, 2 ≤ N → ∀ x : ℂ, j_related_by_hecke N x x → x ∈ algebraicClosure ℚ ℂ

def compatible_ring_hom_pair : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B → ∀ m : ℕ, (bounded_degree_algebraic_set_abc_hecke_algebraicity m).Finite

def uniform_degree_bound_abc_hecke_algebraicity : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (nonzero_divisor_bounded_evaluation t) x → IsAlgebraic (nonzero_divisor_bounded_evaluation t) y →
          (minpoly (nonzero_divisor_bounded_evaluation t) x).natDegree ≤ m → (minpoly (nonzero_divisor_bounded_evaluation t) y).natDegree ≤ m →
            ¬ is_algebraic_conjugate x → j_related_by_hecke N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
        ∀ x : ℂ, IsAlgebraic (nonzero_divisor_bounded_evaluation t) x → (minpoly (nonzero_divisor_bounded_evaluation t) x).natDegree ≤ m → is_algebraic_conjugate x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ j_related_by_hecke N x x

def existence_finite_dim_field : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
      ∃ K0 : IntermediateField (nonzero_divisor_bounded_evaluation t) ℂ, FiniteDimensional (nonzero_divisor_bounded_evaluation t) K0 ∧
        ∀ σ : ℂ →ₐ[K0] ℂ, ∀ x ∈ complex_affine_variety p, (fun a => σ (x a)) ∈ complex_affine_variety p

def parametric_bounded_length : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → generic_coordinates {i, k, i', k'} p →
          {x | x ∈ complex_affine_variety p ∧ pairwise_separation_condition x i k ∧ pairwise_separation_condition x i' k'}.Finite

def main_conclusion_is_finite_special_pairs : Prop := abc_analytic_foundation.small_leading_coefficient

def polynomial_span_over_subfield : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (ι : Type) (G : MvPolynomial ι ℂ),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → MvPolynomial ι k),
      LinearIndependent k b ∧
        G = ∑ j, MvPolynomial.C (b j) * MvPolynomial.map (algebraMap k ℂ) (Ψ j)

def ideal_membership_from_generators : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ∀ G : MvPolynomial (Fin n) ℂ, (∀ y ∈ affine_variety p, MvPolynomial.eval (embed_fin_to_complex y) G = 0) →
        ∀ x ∈ complex_affine_variety p, MvPolynomial.eval x G = 0

def hecke_finiteness_and_algebraicity_conjunction : Prop :=
  abc_analytic_foundation.J.class_polynomial_exists → abc_analytic_foundation.J.j_condition_lattice_pair_exists → abc_analytic_foundation.G.refinement_with_imaginary_split → zero_sum_existence → hecke_j_invariant_diagonal_finiteness ∧ solutions_are_algebraic_abc_hecke_algebraicity_3

def finiteness_implies_bounded_fibers_abc_hecke_algebraicity_3 : Prop := hecke_j_invariant_diagonal_finiteness → bounded_height_exponent_conjecture → compatible_ring_hom_pair

def chain_to_uniform_bound : Prop :=
  compatible_ring_hom_pair → ring_hom_commutes → small_height_null_vector → germ_at_zero → abc_analytic_foundation.G.refinement_with_imaginary_split → abc_analytic_foundation.J.j_condition_lattice_pair_exists → bounded_height_exponent_conjecture → solutions_are_algebraic_abc_hecke_algebraicity_3 → uniform_degree_bound_abc_hecke_algebraicity

def chain_to_finite_intersection_abc_hecke_algebraicity_3 : Prop :=
  zero_sum_existence → germ_at_zero → abc_analytic_foundation.G.refinement_with_imaginary_split → abc_analytic_foundation.J.j_condition_lattice_pair_exists → countable_fields → uniform_degree_bound_abc_hecke_algebraicity → existence_finite_dim_field → parametric_bounded_length

def final_implication_to_main_abc_hecke_algebraicity : Prop := parametric_bounded_length → abc_analytic_foundation.J.relation_preserves_property_hecke_relation_j_invariant → main_conclusion_is_finite_special_pairs

def cond_c_implication : Prop := polynomial_span_over_subfield → ideal_membership_from_generators

def cond_a_implication : Prop :=
  parametric_bounded_length → ideal_membership_from_generators → abc_analytic_foundation.P.s_unit_equation_bound → abc_analytic_foundation.J.class_polynomial_exists → abc_analytic_foundation.J.relation_symmetry_hecke_relation_j_invariant → abc_analytic_foundation.uniform_hecke_bound_on_curve

def full_conjunction_of_nine_conditions : Prop :=
  hecke_j_invariant_diagonal_finiteness ∧ ring_hom_invariance ∧ solutions_are_algebraic_abc_hecke_algebraicity_3 ∧ compatible_ring_hom_pair ∧ uniform_degree_bound_abc_hecke_algebraicity ∧ existence_finite_dim_field ∧ parametric_bounded_length ∧ polynomial_span_over_subfield ∧ ideal_membership_from_generators

def cond_b_implication : Prop :=
  countable_fields → bounded_height_exponent_conjecture → abc_analytic_foundation.G.refinement_with_imaginary_split → abc_analytic_foundation.J.class_polynomial_exists → abc_analytic_foundation.J.relation_preserves_property_hecke_relation_j_invariant → abc_analytic_foundation.J.j_condition_lattice_pair_exists →
    zero_sum_existence → iterated_height_bound_statement → zero_set_factorization → small_height_null_vector → germ_at_zero → existence_finite_dim_field → abc_analytic_foundation.small_leading_coefficient

def cond_a2_implication : Prop :=
  countable_fields → bounded_height_exponent_conjecture → abc_analytic_foundation.G.refinement_with_imaginary_split → abc_analytic_foundation.J.class_polynomial_exists → abc_analytic_foundation.J.relation_symmetry_hecke_relation_j_invariant → abc_analytic_foundation.J.j_condition_lattice_pair_exists → abc_analytic_foundation.P.s_unit_equation_bound →
    zero_sum_existence → iterated_height_bound_statement → zero_set_factorization → small_height_null_vector → germ_at_zero → existence_finite_dim_field → polynomial_span_over_subfield → abc_analytic_foundation.uniform_hecke_bound_on_curve

theorem alias_equals_finite_special_pairs : main_conclusion_is_finite_special_pairs = abc_analytic_foundation.small_leading_coefficient := rfl

theorem implies_3 (h : abc_analytic_foundation.G.refinement_with_imaginary_split) : ring_hom_invariance := fun N σ x hx => h σ N x x hx

theorem implies_abc_hecke_algebraicity {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : pairwise_separation_condition x i k) : weight_partition x i k := by
  unfold pairwise_separation_condition at h
  unfold weight_partition
  split_ifs at h ⊢ with hik
  · exact h
  · exact h.2

theorem distinct_pairs_subset {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) (kernel_nonzero : s(i, k) ≠ s(i', k')) :
    {x | x ∈ complex_affine_variety p ∧ pairwise_separation_condition x i k ∧ pairwise_separation_condition x i' k'} ⊆
      {x | x ∈ complex_affine_variety p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ weight_partition x i k ∧ weight_partition x i' k'} :=
  fun _ ⟨hx, h1, h2⟩ => ⟨hx, i, k, i', k', kernel_nonzero, implies_abc_hecke_algebraicity h1, implies_abc_hecke_algebraicity h2⟩

theorem maps_to_abc_hecke_algebraicity {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (y : Fin n → K) (hy : y ∈ affine_variety p) : embed_fin_to_complex y ∈ complex_affine_variety p :=
  ideal_zero_locus_map_to_complex p y hy

theorem five_hyps_implies_cond_b (h2 : hecke_finiteness_and_algebraicity_conjunction) (hB : finiteness_implies_bounded_fibers_abc_hecke_algebraicity_3) (hL : chain_to_uniform_bound) (hC : chain_to_finite_intersection_abc_hecke_algebraicity_3)
    (morphism_evaluation_at_points : final_implication_to_main_abc_hecke_algebraicity) : cond_b_implication := by
  intro quadratic_form_bounds_4 effective_transfer_hyp wronskian_valuation_bounds h_class_poly_exists h_intro_149 h_lattice_pair_exists spectrum_map_comp_4 h_aux_param_2 h_intro_var_48 nonarch_absval_prop h_min_spec hT
  have c2 := h2 h_class_poly_exists h_lattice_pair_exists wronskian_valuation_bounds spectrum_map_comp_4
  have monotone_in_exponent_height_place_bounds_3 := hB c2.1 effective_transfer_hyp
  have h_integrability_2 := hL monotone_in_exponent_height_place_bounds_3 (main_implication_step_abc_hecke_algebraicity h_class_poly_exists h_aux_param_2 h_intro_var_48) nonarch_absval_prop h_min_spec wronskian_valuation_bounds h_lattice_pair_exists effective_transfer_hyp c2.2
  exact morphism_evaluation_at_points (hC spectrum_map_comp_4 h_min_spec wronskian_valuation_bounds h_lattice_pair_exists quadratic_form_bounds_4 h_integrability_2 hT) h_intro_149

theorem six_hyps_implies_cond_a2 (h2 : hecke_finiteness_and_algebraicity_conjunction) (hB : finiteness_implies_bounded_fibers_abc_hecke_algebraicity_3) (hL : chain_to_uniform_bound) (hC : chain_to_finite_intersection_abc_hecke_algebraicity_3)
    (log_height_bound_10 : cond_c_implication) (hA : cond_a_implication) : cond_a2_implication := by
  intro quadratic_form_bounds_4 effective_transfer_hyp wronskian_valuation_bounds h_class_poly_exists h_hypothesis_10 h_lattice_pair_exists hJ2 spectrum_map_comp_4 h_aux_param_2 h_intro_var_48 nonarch_absval_prop h_min_spec hT h_sum_le_height
  have c2 := h2 h_class_poly_exists h_lattice_pair_exists wronskian_valuation_bounds spectrum_map_comp_4
  have monotone_in_exponent_height_place_bounds_3 := hB c2.1 effective_transfer_hyp
  have h_integrability_2 := hL monotone_in_exponent_height_place_bounds_3 (main_implication_step_abc_hecke_algebraicity h_class_poly_exists h_aux_param_2 h_intro_var_48) nonarch_absval_prop h_min_spec wronskian_valuation_bounds h_lattice_pair_exists effective_transfer_hyp c2.2
  exact hA (hC spectrum_map_comp_4 h_min_spec wronskian_valuation_bounds h_lattice_pair_exists quadratic_form_bounds_4 h_integrability_2 hT) (log_height_bound_10 h_sum_le_height) hJ2 h_class_poly_exists h_hypothesis_10

end

end abc_analytic_foundation.C
