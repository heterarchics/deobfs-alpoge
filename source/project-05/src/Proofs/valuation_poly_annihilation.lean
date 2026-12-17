module
public import Proofs.bounded_transcendence_setup

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
variable (G G' : ℕ → ℕ)

def mzt_main_statement : Prop :=
  ∀ (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (r n : ℕ)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V]
    (c : coordinate_function_structure law V) (q : ℕ) (π : Module.End ℤ V), 2 ≤ q → r + q ≤ g → (∀ j l, (law j l).totalDegree ≤ g) →
    (∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) →
    ∀ (W : Type) [AddCommGroup W] (s : Module.End ℤ W) (f : W →+ V), (∀ w, f (s w) = π (f w)) →
      divisible_subgroup (⊤ : AddSubgroup W) → (∀ w : W, IsOfFinAddOrder w) → (∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) →
      (∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ C * m ^ g) →
      ∃ Φ : Polynomial ℤ, unit_sum_condition Φ ∧ poly_valuation_lift (G g) Φ ∧ ∀ w, Polynomial.aeval π Φ (f w) = 0

def valuation_ring_polynomial_annihilation : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.good_element_transcendence_setup g θ → ∀ O : ValuationSubring S.E, S.nonarchimedean_absolute_value_condition O →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → q ≤ g → is_frobenius_approx O q σ → ∃ Φ : Polynomial ℤ, unit_sum_condition Φ ∧
      poly_valuation_lift (G g) Φ ∧ ∀ u : S.G.pointed_stalk_hom S.E, IsOfFinAddOrder u → S.congruent_mod_lattice_matrix_quadratic_forms_3 O (Polynomial.aeval (S.base_tag_true σ) Φ u) 0

def bounded_coefficient_finset_existence : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.good_element_transcendence_setup g θ → ∃ V : Finset S.E, bounded_finset_derivation_height_main (G g) V ∧
    ∀ (m : ℕ) (u : S.G.pointed_stalk_hom S.E) y b, m ≠ 0 → m ≤ g → m • u = 0 → u.compatibility_condition_extension_data_boundedness y → y b = 1 → ∀ l, y l ∈ V

def valuation_subring_from_finset : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.good_element_transcendence_setup g θ → ∃ V : Finset S.E, bounded_finset_derivation_height_main (G g) V ∧
    ∀ O : ValuationSubring S.E, (∀ t ∈ V, t ∈ O) → S.nonarchimedean_absolute_value_condition O

def prime_valuation_and_galois_condition : Prop :=
  ∀ (g : ℕ) (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (V : Finset E),
    bounded_finset_derivation_height_main g V → ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ g < p ∧ p ≤ G g ∧ O.valuation (p : E) < 1 ∧
      (∀ t ∈ V, t ∈ O) ∧ ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ q ≤ p ^ (finrank ℚ k * finrank k F) ∧ is_frobenius_approx O q σ) ∧
          {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F.fixingSubgroup, is_frobenius_approx O 1 τ → τ a = a) ∧
            O.valuation a = γ}.encard ≤ (finrank ℚ k * finrank k F + 1 : ℕ)

def polynomial_characterization_of_relation : Prop :=
  ∀ (g : ℕ) (ι τ E Ω : Type) [Fintype ι] [Fintype τ] [Field E] [CharZero E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ E]
    [Field Ω] [Algebra E Ω] (v : τ → Ω) (w : ι → Ω), Fintype.card ι + Fintype.card τ ≤ g → AlgebraicIndependent E v →
    (∀ l, bounded_dependence_with_constant g v (w l)) → ∃ (V : Finset E) (s : Finset (MvPolynomial ι E)), bounded_finset_derivation_height_main (G g) V ∧ s.card ≤ G g ∧
      (∀ q ∈ s, q.totalDegree ≤ G g ∧ ∀ α, q.coeff α ∈ V) ∧
      ∀ (L : Type) [Field L] [Algebra E L] (x : ι → L), (∀ q ∈ s, aeval x q = 0) ↔ def_specialization E w x

def transfer_of_algebraic_relation : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.pointed_stalk_hom K) o ξ T,
    S.r + 1 ≤ g → S.good_tuple_condition_transcendence_setup g P o ξ T → ∀ (ι : Type) [Fintype ι] (W : ι → Ω) (T' : Finset ι) (w : ι → S.E),
    Fintype.card ι ≤ g → AlgebraicIndependent S.E (fun t : T' => W t) → not_algebraically_independent_wrt_bound (G g) W T' w →
    ∀ (η : S.G.pointed_stalk_hom Ω) (y : S.G.pointed_stalk_hom S.E) (q : Fin (S.r + 1) → MvPolynomial ι S.E) (b : Fin (S.r + 1) → Ω),
      η.compatibility_condition_extension_data_boundedness (fun l => aeval W (q l)) → y.compatibility_condition_extension_data_boundedness (fun l => aeval w (q l)) → η.compatibility_condition_extension_data_boundedness b →
      (∀ l, bounded_dependence_with_constant g (fun t : T' => W t) (b l)) → y ∈ S.frobenius_twisted_vector P → P.structure_equivalence_under_substitution S.E η

def transcendence_basis_existence_derivation_height_main : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.setup_satisfies_conditions g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.pointed_stalk_hom Ω) o ξ T,
    S.good_tuple_condition_transcendence_setup g P o ξ T → IsTranscendenceBasis S.E (fun t : T => ξ t) → Nonempty (S.valuation_data_structure_transcendence_setup (G g) P o ξ T)

def polynomial_modulo_subgroup_condition : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.good_element_transcendence_setup g θ → ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.pointed_stalk_hom L) o b T (H : AddSubgroup (S.G.pointed_stalk_hom S.E)), S.good_tuple_condition_transcendence_setup g δ o b T → S.frobenius_twisted_vector δ = H →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.base_point_condition o e → (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E) (V : Finset S.E), n ≠ 0 ∧ n ≤ G g ∧
      bounded_finset_derivation_height_main (G g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ (p : S.G.pointed_stalk_hom S.E) x, p.compatibility_condition_extension_data_boundedness x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.pointed_stalk_hom S.E,
        p'.compatibility_condition_extension_data_boundedness (fun l => eval x (f l)) ∧ p' - n • p ∈ H ∧
          ∀ s ∈ H, ∀ y, (p + s).compatibility_condition_extension_data_boundedness y → y o = 1 → eval y (f o) ≠ 0 → p'.compatibility_condition_extension_data_boundedness fun l => eval y (f l)

def galois_action_on_difference_in_subgroup : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.good_element_transcendence_setup g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.pointed_stalk_hom Ω) o ξ T (Ψ : S.valuation_data_structure_transcendence_setup g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ), bounded_finset_derivation_height_main (G g) V ∧ Ψ.V ⊆ V ∧
      σ ∈ F.fixingSubgroup ∧ (∀ t ∈ V, σ t = t) ∧ unit_sum_condition Φ ∧ poly_valuation_lift (G g) Φ ∧
      ∀ (x : S.G.pointed_stalk_hom S.E) w (n : ℕ), x.compatibility_condition_extension_data_boundedness w → not_algebraically_independent_wrt_bound (G g) ξ T w → n ≠ 0 →
        (∀ τ ∈ F.fixingSubgroup, S.base_tag_true τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          Polynomial.aeval (S.base_tag_true σ) Φ (S.base_tag_true τ x - x) ∈ Ψ.H

def matrix_eigenvector_invariance : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (s : E ≃+* E), (∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℚ), IsUnit A → ∀ T : Submodule E (n → E),
      (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, (fun i => (s ^ (G (Fintype.card n)).factorial) (v i)) ∈ T

def galois_automorphism_periodic_point : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.setup_satisfies_conditions g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.pointed_stalk_hom Ω) o ξ T (Ψ : S.valuation_data_structure_transcendence_setup g P o ξ T),
    ∀ (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ) (x : S.G.pointed_stalk_hom S.E) w, (∀ t ∈ Ψ.V, σ t = t) → Φ ≠ 0 → poly_valuation_lift g Φ →
      x.compatibility_condition_extension_data_boundedness w → not_algebraically_independent_wrt_bound (G g) ξ T w → Polynomial.aeval (S.base_tag_true σ) Φ x ∈ Ψ.H →
        (S.base_tag_true σ ^ (G g).factorial) x - x ∈ Ψ.H

def iterated_function_field_independence : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.setup_satisfies_conditions g θ → ∀ (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (τ : Type) [Fintype τ] (v : τ → Ω) (n : ℕ) (η : Fin (n + 1) → S.G.pointed_stalk_hom Ω)
    (b : Fin (n + 1) → Fin (S.r + 1) → Ω) (a : Fin (n + 1) → ℤ), Fintype.card τ + n ≤ g → AlgebraicIndependent S.E v →
    (∀ i, (η i).compatibility_condition_extension_data_boundedness (b i) ∧ (a i).natAbs ≤ g ∧ ∀ l, bounded_dependence_with_constant g v (b i l)) →
    ∃ o y, S.ω.base_point_condition o y ∧ (∑ i, a i • η i).compatibility_condition_extension_data_boundedness y ∧ ∀ l, bounded_dependence_with_constant (G g) v (y l)

def number_field_discriminant_bound_derivation_height_main : Prop :=
  ∀ (g : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] (V : Finset E), bounded_finset_derivation_height_main g V →
    ∃ _ : NumberField (IntermediateField.adjoin F (V : Set E)), finrank F (IntermediateField.adjoin F (V : Set E)) ≤ G g ∧
      Real.log |(discr (IntermediateField.adjoin F (V : Set E)) : ℝ)| ≤
        G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def galois_fixed_subgroup_scalar_multiple : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.good_element_transcendence_setup g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.pointed_stalk_hom Ω) o ξ T (Ψ : S.valuation_data_structure_transcendence_setup g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (R : ℕ), bounded_finset_derivation_height_main (G g) V ∧ Ψ.V ⊆ V ∧ R ≠ 0 ∧ R ≤ G g ∧
      ∀ (x : S.G.pointed_stalk_hom S.E) w (n : ℕ), x.compatibility_condition_extension_data_boundedness w → not_algebraically_independent_wrt_bound (G g) ξ T w → n ≠ 0 →
        (∀ τ ∈ F.fixingSubgroup, S.base_tag_true τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          R • (S.base_tag_true τ x - x) ∈ Ψ.H

def torsion_annihilator_degree_bounds : Prop := bounded_degree_span_2 → ∀ G G', level_relation 1 G G' → mzt_main_statement G'
def galois_valuation_degree_bounds : Prop := bounded_degree_span_2 → torsion_finite_condition → divisibility_closure_condition → close_integral_pairs →
  ∀ G G', level_relation 1 G G' → mzt_main_statement G → valuation_ring_polynomial_annihilation G'
def transitive_implication : Prop := ∀ G G' G'', level_relation 1 G G' → level_relation 1 G' G'' → derivation_height_bounds G → algebraic_independence_and_fast_growing_iterates G G' → iterated_function_field_independence G →
  transfer_of_algebraic_relation G → bounded_coefficient_finset_existence G''
def implication_to_derivation_height_main_4 : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → valuation_subring_from_finset G'
def valuation_norm_bounds_2 : Prop := ∀ G G', level_relation 1 G G' → prime_valuation_and_galois_condition G'
def polynomial_encoding_degree : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → size_bound_class.submodule_power_decomposition G → affine_linear_polynomial G → polynomial_characterization_of_relation G'
def implication_to_derivation_height_main_6 : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → polynomial_characterization_of_relation G → transfer_of_algebraic_relation G'
def galois_torsion_and_derivations : Prop := divisibility_closure_condition → ∀ G G', level_relation 1 G G' → derivation_height_bounds G → intermediate_field_existence_derivation_height_main G → derivation_decomposition_derivation_height_main G →
  polynomial_characterization_of_relation G → transcendence_basis_existence_derivation_height_main G'
def bounded_dependence_approximation : Prop :=
  ∀ G G', level_relation 1 G G' → derivation_height_bounds G → affine_linear_polynomial G → polynomial_root_transfer_derivation_height_main G → polynomial_characterization_of_relation G → polynomial_modulo_subgroup_condition G'
def master_implication_to : Prop := close_integral_pairs → local_ring_condition → iterate_fixed_point_torsion → ∀ G G', level_relation 1 G G' → derivation_height_bounds G →
  valuation_ring_polynomial_annihilation G → bounded_coefficient_finset_existence G → valuation_subring_from_finset G → prime_valuation_and_galois_condition G → transfer_of_algebraic_relation G → polynomial_modulo_subgroup_condition G →
  galois_action_on_difference_in_subgroup G'
def matrix_minpoly_bounds : Prop := ∀ G G', level_relation 1 G G' → matrix_eigenvector_invariance G'
def transitive_chain_implication : Prop := polynomial_map_valuation → derivation_lie_algebra_galois → ∀ G G' G'', level_relation 1 G G' → level_relation 1 G' G'' → derivation_height_bounds G →
  algebraic_independence_and_fast_growing_iterates G G' → algebraic_dependence_transfer_derivation_height_main G → transfer_of_algebraic_relation G → iterated_function_field_independence G → matrix_eigenvector_invariance G → galois_automorphism_periodic_point G''
def single_step_preserves_derivation_height_main_2 : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → iterated_function_field_independence G'
def primitive_element_discriminant_bounds : Prop := ∀ G G', level_relation 1 G G' → number_field_discriminant_bound_derivation_height_main G'
def cyclotomic_coefficient_bounds : Prop :=
  ∀ G G', level_relation 1 G G' → galois_action_on_difference_in_subgroup G → galois_automorphism_periodic_point G → galois_fixed_subgroup_scalar_multiple G'
def schuel_schanuel_height_transfer : Prop := ∀ G G' G'', level_relation 1 G G' → level_relation 1 G' G'' → derivation_height_bounds G → algebraic_independence_and_fast_growing_iterates G G' →
  existence_of_good_extension G → iterated_function_field_independence G → transcendence_basis_existence_derivation_height_main G → galois_fixed_subgroup_scalar_multiple G → intermediate_field_existence_derivation_height_main G → valuation_ring_witness G →
  schwarz_lemma_auxiliary_bound G → number_field_discriminant_bound_derivation_height_main G → bounded_height_property_derivation_height_main G''

end valuation_height_bounds_4.derivation_height_main
