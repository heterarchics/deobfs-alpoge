import Proofs.valuation_transfer_height
import Proofs.valuation_poly_annihilation

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

def number_field_setup.def_derivation_height_main_2 (S : number_field_setup) (g : ℕ) (θ : S.k) : Prop :=
  S.setup_satisfies_conditions g θ ∧ ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
    (Z : S.G.pointed_stalk_hom K₀) (orthogonal_pair_l : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.good_tuple_condition_transcendence_setup g Z orthogonal_pair_l ζ T₀ ∧ S.frobenius_twisted_vector Z = Set.univ

def number_field_setup.integral_at_inverse_def (S : number_field_setup) (N : ℕ) (x : S.G.pointed_stalk_hom S.E) : Prop :=
  ∀ O : ValuationSubring S.E, (N : S.E)⁻¹ ∈ O → S.Integral O x

variable (G : ℕ → ℕ)

def def_derivation_height_main_3 : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.def_derivation_height_main_2 g θ → ∀ O : ValuationSubring S.E, S.nonarchimedean_absolute_value_condition O →
    (∀ u : S.G.pointed_stalk_hom S.E, IsOfFinAddOrder u → S.Integral O u) →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → q ≤ g → is_frobenius_approx O q σ → ∃ Φ : Polynomial ℤ, unit_sum_condition Φ ∧
      poly_valuation_lift (G g) Φ ∧ ∀ u : S.G.pointed_stalk_hom S.E, IsOfFinAddOrder u → S.congruent_mod_lattice_matrix_quadratic_forms_3 O (Polynomial.aeval (S.base_tag_true σ) Φ u) 0

def def_derivation_height_main_4 : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.def_derivation_height_main_2 g θ → ∃ V : Finset S.E, bounded_finset_derivation_height_main (G g) V ∧
    ∀ (m : ℕ) (u : S.G.pointed_stalk_hom S.E) y b, m ≠ 0 → m ≤ g → m • u = 0 → u.compatibility_condition_extension_data_boundedness y → y b = 1 → ∀ l, y l ∈ V

def def_derivation_height_main_5 : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.def_derivation_height_main_2 g θ → ∃ V : Finset S.E, bounded_finset_derivation_height_main (G g) V ∧
    ∀ O : ValuationSubring S.E, (∀ t ∈ V, t ∈ O) → S.nonarchimedean_absolute_value_condition O

def def_derivation_height_main_6 : Prop :=
  ∀ (g N : ℕ) (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (V : Finset E),
    N ≠ 0 → N.primeFactors.card ≤ g → bounded_finset_derivation_height_main g V → ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ ¬ p ∣ N ∧
      g < p ∧ p ≤ G g ∧ O.valuation (p : E) < 1 ∧
      (∀ t ∈ V, t ∈ O) ∧ ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ q ≤ p ^ (finrank ℚ k * finrank k F) ∧ is_frobenius_approx O q σ) ∧
          {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F.fixingSubgroup, is_frobenius_approx O 1 τ → τ a = a) ∧
            O.valuation a = γ}.encard ≤ (finrank ℚ k * finrank k F + 1 : ℕ)

def def_derivation_height_main_7 : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.def_derivation_height_main_2 g θ →
    ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.pointed_stalk_hom L) o b T (H : AddSubgroup (S.G.pointed_stalk_hom S.E)), S.good_tuple_condition_transcendence_setup g δ o b T → S.frobenius_twisted_vector δ = H →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.base_point_condition o e → (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E) (V : Finset S.E), n ≠ 0 ∧ n ≤ G g ∧
      bounded_finset_derivation_height_main (G g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ (p : S.G.pointed_stalk_hom S.E) x, p.compatibility_condition_extension_data_boundedness x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.pointed_stalk_hom S.E,
        p'.compatibility_condition_extension_data_boundedness (fun l => eval x (f l)) ∧ p' - n • p ∈ H ∧
          ∀ s ∈ H, ∀ y, (p + s).compatibility_condition_extension_data_boundedness y → y o = 1 → eval y (f o) ≠ 0 → p'.compatibility_condition_extension_data_boundedness fun l => eval y (f l)

def polynomial_galois_descent_condition : Prop :=
  ∀ (S : number_field_setup) (g N : ℕ) (θ : S.k), S.def_derivation_height_main_2 g θ → N ≠ 0 → N.primeFactors.card ≤ g → S.G.valuation_transfer_property_derivation_height_main_2 N →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.pointed_stalk_hom Ω) o ξ T (Ψ : S.valuation_data_structure_transcendence_setup g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ), bounded_finset_derivation_height_main (G g) V ∧ Ψ.V ⊆ V ∧
      σ ∈ F.fixingSubgroup ∧ (∀ t ∈ V, σ t = t) ∧ unit_sum_condition Φ ∧ poly_valuation_lift (G g) Φ ∧
      ∀ (x : S.G.pointed_stalk_hom S.E) w (n : ℕ), x.compatibility_condition_extension_data_boundedness w → not_algebraically_independent_wrt_bound (G g) ξ T w → n ≠ 0 → S.integral_at_inverse_def N x →
        (∀ τ ∈ F.fixingSubgroup, S.base_tag_true τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          Polynomial.aeval (S.base_tag_true σ) Φ (S.base_tag_true τ x - x) ∈ Ψ.H

def integer_multiplication_descent_condition : Prop :=
  ∀ (S : number_field_setup) (g N : ℕ) (θ : S.k), S.def_derivation_height_main_2 g θ → N ≠ 0 → N.primeFactors.card ≤ g → S.G.valuation_transfer_property_derivation_height_main_2 N →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.pointed_stalk_hom Ω) o ξ T (Ψ : S.valuation_data_structure_transcendence_setup g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (R : ℕ), bounded_finset_derivation_height_main (G g) V ∧ Ψ.V ⊆ V ∧ R ≠ 0 ∧ R ≤ G g ∧
      ∀ (x : S.G.pointed_stalk_hom S.E) w (n : ℕ), x.compatibility_condition_extension_data_boundedness w → not_algebraically_independent_wrt_bound (G g) ξ T w → n ≠ 0 → S.integral_at_inverse_def N x →
        (∀ τ ∈ F.fixingSubgroup, S.base_tag_true τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          R • (S.base_tag_true τ x - x) ∈ Ψ.H

def implication_chain_single_step : Prop := bounded_degree_span_2 → torsion_finite_condition → divisibility_closure_condition → close_integral_pairs →
  ∀ G G', level_relation 1 G G' → mzt_main_statement G → def_derivation_height_main_3 G'
def transitive_property_chain : Prop := ∀ G G' G'', level_relation 1 G G' → level_relation 1 G' G'' → derivation_height_bounds G → algebraic_independence_and_fast_growing_iterates G G' → iterated_function_field_independence G →
  transfer_of_algebraic_relation G → def_derivation_height_main_4 G''
def single_step_property_transfer : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → def_derivation_height_main_4 G → def_derivation_height_main_5 G'
def single_step_property_transfer_alt : Prop := ∀ G G', level_relation 1 G G' → prime_valuation_and_galois_condition G → def_derivation_height_main_6 G'
def multi_hypothesis_property_transfer : Prop :=
  ∀ G G', level_relation 1 G G' → derivation_height_bounds G → affine_linear_polynomial G → polynomial_root_transfer_derivation_height_main G → polynomial_characterization_of_relation G → def_derivation_height_main_7 G'
def main_implication_to_polynomial_condition : Prop := close_integral_pairs → local_ring_condition → iterate_fixed_point_torsion → ∀ G G', level_relation 1 G G' → derivation_height_bounds G →
  def_derivation_height_main_3 G → def_derivation_height_main_4 G → def_derivation_height_main_5 G → def_derivation_height_main_6 G → transfer_of_algebraic_relation G → def_derivation_height_main_7 G → polynomial_galois_descent_condition G'
def polynomial_to_integer_condition_transfer : Prop :=
  ∀ G G', level_relation 1 G G' → polynomial_galois_descent_condition G → galois_automorphism_periodic_point G → integer_multiplication_descent_condition G'
def three_step_chain_to_final_property : Prop := close_integral_pairs → ∀ G G' G'', level_relation 1 G G' → level_relation 1 G' G'' → derivation_height_bounds G →
  algebraic_independence_and_fast_growing_iterates G G' → existence_of_good_extension G → iterated_function_field_independence G → transcendence_basis_existence_derivation_height_main G → integer_multiplication_descent_condition G → intermediate_field_existence_derivation_height_main G →
  valuation_ring_witness G → place_transfer_via_polynomial G → def_derivation_height_main_5 G → schwarz_lemma_auxiliary_bound G → number_field_discriminant_bound_derivation_height_main G → bounded_height_solution_existence_derivation_height_main G''

end valuation_height_bounds_4.derivation_height_main
