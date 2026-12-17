module
public import Proofs.algebraic_height_bounds_setup

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_3
open bounded_height_framework.height_bound_implications.Core MvPolynomial IntermediateField

structure generator_data_structure (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : integral_closure_of_poly_in_alg_closure s
  hΘ : bounded_growth_embeddings X b Θ ∧ (minpoly (mv_poly_over_int s) Θ).natDegree ≤ b
  χ : integral_closure_of_poly_in_alg_closure s →+* ℂ
  hχ : ∀ i, χ (poly_to_integral_closure_map (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → integral_closure_of_poly_in_alg_closure s
  hy : ∀ i, (y i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ ∧ bounded_growth_embeddings X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : integral_closure_of_poly_in_alg_closure s
  hζ : (ζ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ ∧ ζ ^ d.factorial = 1 ∧ IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) / g₀) P = ((poly_to_integral_closure_map (MvPolynomial.X j) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)

def primitive_element_property (G : ℕ → ℕ) : Prop :=
  ∀ (X b s n : ℕ) (g : Fin n → integral_closure_of_poly_in_alg_closure s), 2 ≤ X → n ≤ b → (∀ k, bounded_growth_embeddings X b (g k)) →
    Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (adjoin (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Set.range fun k => (g k : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s))) ≤ b →
    ∃ Θ : integral_closure_of_poly_in_alg_closure s, bounded_growth_embeddings X (G b) Θ ∧ (minpoly (mv_poly_over_int s) Θ).natDegree ≤ b ∧
      ∀ k, (g k : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯

def number_field_generator_property (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : galois_descent_data_galois_descent_heights X b s r (charpoly_coeff_vector d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (generator_data_structure X (G b) s d S.coord_change_map fun i => σ i x₀)

structure integral_lift_structure (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : integral_closure_of_poly_in_alg_closure s) (f : Φ → (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯) where
  dl : mv_poly_over_int s
  δ : mv_poly_over_int s
  el : Φ → Polynomial (mv_poly_over_int s)
  small : choice_admissibility X b dl ∧ choice_admissibility X b δ ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (minpoly (mv_poly_over_int s) Θ) ∧
    ∀ φ, poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (el φ) ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (minpoly (mv_poly_over_int s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((poly_to_integral_closure_map dl : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) * (f φ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = (Polynomial.aeval Θ (el φ) : integral_closure_of_poly_in_alg_closure s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = variable_in_intermediate_field _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (tiling_type : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (mv_poly_over_int s) Θ).eval₂ (aeval T').toRingHom tiling_type = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom tiling_type) →
    IsUnit ((minpoly (mv_poly_over_int s) Θ).derivative.eval₂ (aeval T').toRingHom tiling_type) ∧
    (∀ φ, (minpoly (mv_poly_over_int s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom tiling_type) = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : integral_closure_of_poly_in_alg_closure s →+* ℂ, χ (poly_to_integral_closure_map δ) ≠ 0 → ∀ φ,
    ((minpoly (mv_poly_over_int s) (Polynomial.aeval Θ (el φ))).map (χ.comp poly_to_integral_closure_map)).Separable ∧
    ∀ c, ((minpoly (mv_poly_over_int s) (Polynomial.aeval Θ (el φ))).map (χ.comp poly_to_integral_closure_map)).IsRoot c →
      ∃ ϑ, ((minpoly (mv_poly_over_int s) Θ).map (χ.comp poly_to_integral_closure_map)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp poly_to_integral_closure_map) ϑ

def integral_lift_property_algebraic_height_bounds_5 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Φ : Type) [Fintype Φ] (Θ : integral_closure_of_poly_in_alg_closure s) (f : Φ → (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯), 2 ≤ X → s ≤ b →
    Fintype.card Φ ≤ b → bounded_growth_embeddings X b Θ → (minpoly (mv_poly_over_int s) Θ).natDegree ≤ b → (∀ φ, fraction_ring_embedding X b (f φ)) →
    Nonempty (integral_lift_structure X (G b) Θ f)

def option_elim_substitution {s : ℕ} {K : intermediate_field_algebraic_height_bounds_5 s} {pure_shimura_bounds_composite_structure : Type} (v : pure_shimura_bounds_composite_structure → K) (β : Fin s → Option pure_shimura_bounds_composite_structure) (i : Fin s) : K :=
  (β i).elim (variable_in_intermediate_field K i) v

def tree_existence_property (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (pure_shimura_bounds_composite_structure : Type) [Fintype pure_shimura_bounds_composite_structure] [DecidableEq pure_shimura_bounds_composite_structure] (Θ : integral_closure_of_poly_in_alg_closure s) (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯)
    (v : pure_shimura_bounds_composite_structure → (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯), 2 ≤ X → 0 < s → s ≤ b → bounded_growth_embeddings X b Θ →
    (minpoly (mv_poly_over_int s) Θ).natDegree ≤ b → (∀ a, fraction_ring_embedding X b (v a)) →
    ∃ (S : Finset (Fin s → Option pure_shimura_bounds_composite_structure)) (root : S) (par : S → S) (pos : S → Fin s)
      (P : S → MvPolynomial (Option (Fin s)) ℤ),
      root.1 = (fun _ => none) ∧ (∀ β : S, 𝒟.det (option_elim_substitution v β) ≠ 0 ∧ choice_admissibility X (G b) (P β)) ∧
      (∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧
        aeval (fun o => o.elim (variable_in_intermediate_field _ (pos β)) (option_elim_substitution v β)) (P β) = 0 ∧
        aeval (fun o => o.elim (variable_in_intermediate_field _ (pos β)) (option_elim_substitution v β)) (pderiv none (P β)) ≠ 0 ∧
        aeval (fun o => o.elim (variable_in_intermediate_field _ (pos β)) (option_elim_substitution v β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
        𝒟.det (option_elim_substitution v (par β)) * aeval (fun o => o.elim (variable_in_intermediate_field _ (pos β)) (option_elim_substitution v β)) (pderiv none (P β)) =
          -(aeval (fun o => o.elim (variable_in_intermediate_field _ (pos β)) (option_elim_substitution v β)) (pderiv (some (pos β)) (P β)) *
            𝒟.det (option_elim_substitution v β))) ∧
      ∀ H : Fin s → pure_shimura_bounds_composite_structure, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S

def subring_pair_closure_property_algebraic_height_bounds_5_2 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] (Γ : Subring (K × L)) {d s : ℕ} (ζ : K) (ζ' : L) (x : Fin d → K) (x' : Fin d → L)
    (g : Fin d → Fin s → K) (g' : Fin d → Fin s → L), (ζ, ζ') ∈ Γ →
    (∀ i, (x i, x' i) ∈ Γ ∧ ((x i)⁻¹, (x' i)⁻¹) ∈ Γ ∧ ∀ j, (g i j, g' i j) ∈ Γ) →
    (∀ b : branch_data d, (b.lift_to_extended_index ζ x, b.lift_to_extended_index ζ' x') ∈ Γ ∧ (b.val ζ x, b.val ζ' x') ∈ Γ ∧
      ∀ j, (b.braid_vector ζ x g j, b.braid_vector ζ' x' g' j) ∈ Γ) ∧
    ∀ H : Fin s → branch_data d, (∀ a, (((H a).lift_to_extended_index ζ x)⁻¹, ((H a).lift_to_extended_index ζ' x')⁻¹) ∈ Γ) →
      (det_ratio_def ζ x g H, det_ratio_def ζ' x' g' H) ∈ Γ

def derivation_determinant_formula_algebraic_height_bounds_5_2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] {d s : ℕ} (D : Fin s → Derivation ℤ K K) (ζ : K) (x : Fin d → K),
    ζ ^ d.factorial = 1 →
    (∀ (b : branch_data d) j, D j (b.lift_to_extended_index ζ x) = b.braid_vector ζ x (fun i j => D j (x i)) j) ∧
    ∀ H : Fin s → branch_data d, (∀ a, (H a).lift_to_extended_index ζ x ≠ 0) →
      (Matrix.of fun a j => D j ((H a).val ζ x)).det = (∏ a, (H a).val ζ x) * det_ratio_def ζ x (fun i j => D j (x i)) H

def polynomial_conjugate_expression_property (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (b : branch_data d), ∃ P P' : MvPolynomial (Option (Fin d × Bool)) ℤ, choice_admissibility 2 (G d) P ∧ choice_admissibility 2 (G d) P' ∧
    ∀ (K : Type) [Field K] (ζ : K) (x : Fin d → K),
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P = b.lift_to_extended_index ζ x ∧
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P' = b.val ζ x

def splitting_field_bound_property : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Polynomial ℚ), q ≠ 0 → ∃ L : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nat.card (L ≃ₐ[ℚ] L) ≤ (q.natDegree + Module.finrank ℚ F).factorial ∧
    (∀ z : ℂ, Polynomial.aeval z q = 0 → z ∈ L) ∧ ∀ (σ : F →ₐ[ℚ] ℂ) y, σ y ∈ L

def matrix_invertibility_from_spanning_algebraic_height_bounds_5_2 : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (g : Fin d → Fin s → L), (∀ j, ∃ c : Fin d → L, ∑ i, c i • g i = Pi.single j 1) →
    ∃ A : Fin s → Fin d, (Matrix.of fun a => g (A a)).det ≠ 0

def charpoly_factors_over_embeddings : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C (σ i x))

def charpoly_implies_main_theorem : Prop := charpoly_factors_over_embeddings → minimal_growth_property log_height_bound_property_algebraic_height_bounds_5

def chain_implies_generator_property : Prop :=
  charpoly_factors_over_embeddings → dual_number_derivation → height_axiom_system_algebraic_height_and_house_bound → root_height_bound_algebraic_height_bounds_5_2 → root_factorization_lift → minimal_growth_property primitive_element_property →
    minimal_growth_property number_field_generator_property

def auxiliary_chain_implies_main : Prop :=
  height_axiom_system_algebraic_height_and_house_bound → dual_number_derivation → height_coefficient_bound_algebraic_height_bounds_5 → number_field_height_bounds_algebraic_height_bounds_5 → minimal_growth_property separable_discriminant_bound

def congruence_condition_a : Prop :=
  mv_polynomial_height_axioms → height_axiom_system_algebraic_height_and_house_bound → number_field_height_bounds_algebraic_height_bounds_5 → laurent_series_derivative → minimal_growth_property height_bound_arithmetic

def congruence_condition_b : Prop :=
  height_axiom_system_algebraic_height_and_house_bound → dual_number_derivation → height_coefficient_bound_algebraic_height_bounds_5 → number_field_height_bounds_algebraic_height_bounds_5 → laurent_series_derivative → minimal_growth_property implicit_function_height_bound

def implies_tree : Prop := laurent_series_derivative → minimal_growth_property implicit_function_height_bound → minimal_growth_property tree_existence_property

def congruence_condition_c : Prop :=
  mv_polynomial_height_axioms → height_axiom_system_algebraic_height_and_house_bound → dual_number_derivation → root_height_bound_algebraic_height_bounds_5_2 → root_factorization_lift → root_existence_lift → height_coefficient_bound_algebraic_height_bounds_5 → number_field_height_bounds_algebraic_height_bounds_5 →
    minimal_growth_property separable_discriminant_bound → minimal_growth_property integral_lift_property_algebraic_height_bounds_5

def congruence_condition_d : Prop :=
  mv_polynomial_height_axioms → height_axiom_system_algebraic_height_and_house_bound → dual_number_derivation → root_height_bound_algebraic_height_bounds_5_2 → root_factorization_lift → root_existence_lift → height_coefficient_bound_algebraic_height_bounds_5 → number_field_height_bounds_algebraic_height_bounds_5 →
    minimal_growth_property step_down_property

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_3
