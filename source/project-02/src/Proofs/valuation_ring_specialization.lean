module
public import Proofs.ramification_galois_descent
public import Proofs.functor_localization_lift

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open NumberField MvPolynomial

def existence_of_good_prime : Prop :=
  ∀ S : number_field_setup, ∃ T : Finset S.E, ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O

def close_integral_pairs : Prop :=
  ∀ (S : number_field_setup) (O : ValuationSubring S.E), S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O → ∃ H H₁ : AddSubgroup (S.G.pointed_stalk_hom S.E),
    (∀ p, p ∈ H ↔ S.Integral O p) ∧ (∀ p, p ∈ H₁ ↔ S.congruent_mod_lattice_matrix_quadratic_forms_3 O p 0) ∧
      ∀ p ∈ H, ∀ q ∈ H, p - q ∈ H₁ ↔ S.congruent_mod_lattice_matrix_quadratic_forms_3 O p q

def local_ring_condition : Prop :=
  ∀ (S : number_field_setup) (O : ValuationSubring S.E), S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O →
    (∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.base_point_condition o e → (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e → (∀ l, e l ∈ O) →
      ∀ (p q : S.G.pointed_stalk_hom S.E) x y (γ γ' : O.ValueGroup), p.compatibility_condition_extension_data_boundedness x → q.compatibility_condition_extension_data_boundedness y → x o = 1 → y o = 1 → γ < 1 → γ' < 1 →
        (∀ l, O.valuation (x l - e l) ≤ γ) → (∀ l, O.valuation (y l - e l) ≤ γ') →
        ∃ z, (p + q).compatibility_condition_extension_data_boundedness z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ') ∧
    ∀ (u : S.G.pointed_stalk_hom S.E) (m : ℕ), S.congruent_mod_lattice_matrix_quadratic_forms_3 O u 0 → O.valuation (m : S.E) = 1 → m • u = 0 → u = 0

def valuation_ring_specialization_property : Prop :=
  ∀ (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (T : Finset E),
    ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ O.valuation (p : E) < 1 ∧ (∀ t ∈ T, t ∈ O) ∧
      ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ is_frobenius_approx O q σ) ∧
          fixed_value_set_finite O p {τ | τ ∈ F.fixingSubgroup ∧ is_frobenius_approx O 1 τ}

structure coordinate_function_structure {κ : Type} [Field κ] {r n : ℕ}
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V] where
  Has : V → (Fin (r + 1) → κ) → Prop
  common_zero_gives_projective_point : ∀ v, ∃ x, Has v x
  ne_zero : ∀ {v x}, Has v x → x ≠ 0
  torsor_equiv_characterization : ∀ {v x y}, Has v x → (Has v y ↔ ∃ c : κ, c ≠ 0 ∧ y = c • x)
  ext : ∀ {v w x}, Has v x → Has w x → v = w
  complete : ∀ {v w x y}, Has v x → Has w y → ∃ j l, eval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ {v w x y}, Has v x → Has w y → ∀ j l, eval (Sum.elim x y) (law j l) ≠ 0 →
    Has (v - w) fun l => eval (Sum.elim x y) (law j l)

def bounded_degree_span_2 : Prop :=
  ∀ (κ K n : Type) [Field κ] [Field K] [Algebra κ K] [Finite n] (ξ : n → K),
    IntermediateField.adjoin κ (Set.range ξ) = ⊤ → ∀ d : ℕ, Algebra.trdeg κ K = d → ∃ C : ℕ, ∀ (D : ℕ)
      (f : Option (Fin d) → MvPolynomial n κ), 0 < D → (∀ i, (f i).totalDegree ≤ D) →
      AlgebraicIndependent κ (fun i => aeval ξ (f (some i)) / aeval ξ (f none)) →
      Module.rank (IntermediateField.adjoin κ (Set.range fun i => aeval ξ (f (some i)) / aeval ξ (f none))) K ≤
        (C * D ^ d : ℕ)

def polynomial_annihilation_property_derivation_height_main (p : Polynomial ℤ → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (r n : ℕ)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V]
    (c : coordinate_function_structure law V) (q : ℕ) (π : Module.End ℤ V), 2 ≤ q → (∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) →
    ∀ (W : Type) [AddCommGroup W] (s : Module.End ℤ W) (f : W →+ V), (∀ w, f (s w) = π (f w)) →
      divisible_subgroup (⊤ : AddSubgroup W) → (∀ w : W, IsOfFinAddOrder w) → (∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) →
      ∃ F : Polynomial ℤ, p F ∧ ∀ w, Polynomial.aeval π F (f w) = 0

def bounded_polynomial_transfer : Prop := bounded_degree_span_2 → polynomial_annihilation_property_derivation_height_main (· ≠ 0)

def frobenius_rational_polynomial : Prop := polynomial_annihilation_property_derivation_height_main (· ≠ 0) → polynomial_annihilation_property_derivation_height_main unit_sum_condition

def galois_fixed_polynomial_vanishing : Prop :=
  ∀ (S : number_field_setup) (O : ValuationSubring S.E), S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O → (∀ u : S.G.pointed_stalk_hom S.E, IsOfFinAddOrder u → S.Integral O u) →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → is_frobenius_approx O q σ → ∃ F : Polynomial ℤ, unit_sum_condition F ∧
      ∀ u : S.G.pointed_stalk_hom S.E, IsOfFinAddOrder u → S.congruent_mod_lattice_matrix_quadratic_forms_3 O (Polynomial.aeval (S.base_tag_true σ) F u) 0

def valuation_residue_reduction : Prop :=
  torsion_finite_condition → divisibility_closure_condition → close_integral_pairs → polynomial_annihilation_property_derivation_height_main unit_sum_condition → galois_fixed_polynomial_vanishing

def box_kernel_gap_bound_condition : Prop :=
  ∀ (S : number_field_setup) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.pointed_stalk_hom K),
    S.is_denominator P → ∃ (F : IntermediateField S.k S.E) (T : Finset S.E), FiniteDimensional S.k F ∧
      ∀ O : ValuationSubring S.E, S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O → (∀ t ∈ T, t ∈ O) → ∀ p : ℕ, p.Prime → O.valuation (p : S.E) < 1 →
      ∀ I : Set (S.E ≃ₐ[S.k] S.E), (∀ τ ∈ I, τ ∈ F.fixingSubgroup ∧ is_frobenius_approx O 1 τ) → fixed_value_set_finite O p I →
        ∃ c : ℕ, c ≠ 0 ∧ ∀ u : S.G.pointed_stalk_hom S.E, IsOfFinAddOrder u → S.congruent_mod_lattice_matrix_quadratic_forms_3 O u 0 →
          (∀ τ ∈ I, S.base_tag_true τ u - u ∈ S.stabilizer_subgroup_transcendence_setup P) → c • u ∈ S.stabilizer_subgroup_transcendence_setup P

def valuation_subring_approximation_5 : Prop :=
  divisibility_closure_condition → homogeneous_vanishing_translation → prop_local_polynomial_lift → close_integral_pairs → local_ring_condition → box_kernel_gap_bound_condition

def iterate_fixed_point_torsion : Prop :=
  ∀ (W : Type) [AddCommGroup W] (τ : Module.End ℤ W) (p : ℕ), p.Prime → (∀ w, p ^ 2 • w = 0 → τ w = w) →
    ∀ (t : W) (m : ℕ), τ t ≠ t → p ^ m • (τ t - t) = 0 → ∃ j : ℕ, (τ ^ j) t ≠ t ∧ p • ((τ ^ j) t - t) = 0

def galois_stable_subgroup_construction : Prop :=
  ∀ (S : number_field_setup) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.pointed_stalk_hom K),
    S.G.valuation_transfer_property_derivation_height_main_3 → S.is_denominator P → ∀ Γ₀ : AddSubgroup (S.G.pointed_stalk_hom S.E), Γ₀.FG →
    S.vanishing_condition_transcendence_setup {p ∈ S.lifted_data_construction P | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P →
    ∀ F₀ : IntermediateField S.k S.E, FiniteDimensional S.k F₀ →
    ∃ (F : IntermediateField S.k S.E) (A : Set (S.G.pointed_stalk_hom S.E)) (Φ : Polynomial ℤ), F₀ ≤ F ∧ FiniteDimensional S.k F ∧
      S.is_dense_in P A ∧ (∀ t ∈ A, ∃ n : ℕ, n ≠ 0 ∧ n • t ∈ Γ₀) ∧ unit_sum_condition Φ ∧ ∃ σ ∈ F.fixingSubgroup,
        ∀ τ ∈ F.fixingSubgroup, (∀ γ ∈ Γ₀, S.base_tag_true τ γ = γ) ∧ ∀ t ∈ A, S.base_tag_true τ t ∈ A ∧
          Polynomial.aeval (S.base_tag_true σ) Φ (S.base_tag_true τ t - t) ∈ S.stabilizer_subgroup_transcendence_setup P

def galois_valuation_integrality_preservation : Prop :=
  torsion_finite_condition → divisibility_closure_condition → homogeneous_vanishing_translation → equivariant_polynomial_map → finite_dim_subfield_existence → existence_of_good_prime → close_integral_pairs →
    local_ring_condition → valuation_ring_specialization_property → galois_fixed_polynomial_vanishing → box_kernel_gap_bound_condition → iterate_fixed_point_torsion → galois_stable_subgroup_construction

def prime_difference_in_submodule : Prop :=
  ∀ (S : number_field_setup) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.pointed_stalk_hom K),
    S.G.valuation_transfer_property_derivation_height_main_3 → S.is_denominator P → ∀ Γ₀ : AddSubgroup (S.G.pointed_stalk_hom S.E), Γ₀.FG →
    S.vanishing_condition_transcendence_setup {p ∈ S.lifted_data_construction P | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P →
    ∀ c ∈ S.lifted_data_construction P, ∀ c' ∈ S.lifted_data_construction P, c - c' ∈ S.stabilizer_subgroup_transcendence_setup P

def galois_iterate_subgroup : Prop :=
  divisibility_closure_condition → homogeneous_vanishing_translation → equivariant_polynomial_map → conjugate_difference_condition → existence_of_good_prime → close_integral_pairs → galois_stable_subgroup_construction →
    prop_polynomial_fixed_point → (∀ R, R ≠ 0 → prop_integral_scaling_transfer R) → prime_difference_in_submodule

def torsion_and_empty_locus : Prop := prime_difference_in_submodule → finitely_generated_coset_decomposition_for_torque

def valuation_localization_tower : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), abelian_function_data ρ →
    ∀ T : functor_structure ρ, (∀ j, T.good_parametrization_structure j) → ∀ (t : ℕ) (X : functor_with_localization_lift T t) (r' : ℕ) (ι' : Type)
      (ρ' : ι' → MvPolynomial (Fin (r' + 1)) k), abelian_function_data ρ' → ∀ (T' : functor_structure ρ')
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.tree_truncation_data R ≃+ T'.tree_truncation_data R),
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.tree_truncation_data R),
        φ S (X.map f P) = T'.map f (φ R P)) →
      ∀ (ω : gluing_data_structure_derivation_height_main ρ') (G : ω.group_structure_data), (∀ b, ω.Λ b = ∅ ↔ T'.good_parametrization_structure b) →
      (∀ (L : Type) [Field L] [Algebra k L], ∃ e : T'.tree_truncation_data L ≃+ G.pointed_stalk_hom L, ∀ P x, (e P).compatibility_condition_extension_data_boundedness x ↔ T'.compatibility_condition_extension_data_boundedness P x) →
      G.valuation_transfer_property_derivation_height_main_3

end valuation_height_bounds_3.derivation_height_main
