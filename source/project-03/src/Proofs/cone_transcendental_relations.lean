module

public import Proofs.cone_transcendence

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence

section
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

def cone_generator_sequence (C : transcendence_cone_existence.Cone s ρ w θ u T n) : Fin (n + 2) → L := triple_from_pair C.ℓ ρ θ u (cone_target_map T w)

def eval_at_derivation (C : transcendence_cone_existence.Cone s ρ w θ u T n) (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) : L :=
  P.eval₂ (aeval (cone_generator_sequence C)).toRingHom C.y

end

def valuation_subring_structure : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ n : ℕ) (ι α β : Type)
  [Fintype α] [Fintype β] (w : ι → K) (θ : α → ι) (u : β → ι) (T : L), Transcendental K T →
    ∀ C : transcendence_cone_existence.Cone s ρ w θ u T n, ∃ c : K, C.y = algebraMap K L c * T ^ C.wt

def integral_closure_bound : Prop := valuation_subring_structure → ∀ G, good_function_structure_probabilistic_independence_bounds G → bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.combined_conclusion_height_bound_roth_theorem G → ∀ (E : alg_indep_data_algebraic_independence_bounding) (s ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.good_tuple_structure_truncated_gauge_approximation s w → card α + card β + ρ ≤ s → Transcendental E.K X →
  ∀ C : transcendence_cone_existence.Cone s ρ w θ u X n, ∃ (D : MvPolynomial (Fin (n + 2)) ℤ) (N : ℕ)
    (coeff_invert_map eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (base : Fin (n + 2) → Fin N)
    (product : β × α × α → Fin N) (rel : ℕ → MvPolynomial (Fin N) ℤ),
    (main_estimates_and_descent (G^[2000] s) D ∧ N ≤ G^[2000] s ∧
      (∀ k, bounded_univariate_poly_of_mv (G^[2000] s) (coeff_invert_map k) ∧ bounded_univariate_poly_of_mv (G^[2000] s) (eqn k)) ∧
      (∀ i, main_estimates_and_descent (G^[2000] s) (rel i)) ∧ ∀ i, G^[2000] s ≤ i → rel i = 0) ∧
    D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧ Polynomial.C D ∈ Ideal.span {C.F, C.F.derivative} ∧
    (∀ k, (eqn k).Monic) ∧
    (∀ j, eval_at_derivation C (coeff_invert_map (base j)) = aeval (cone_generator_sequence C) D * cone_generator_sequence C j) ∧
    (∀ q, eval_at_derivation C (coeff_invert_map (product q)) = aeval (cone_generator_sequence C) D * ((C.lead : L) * weighted_product_term ρ θ u (cone_target_map X w) q)) ∧
    (∀ k, (eqn k).eval₂ (aeval (cone_generator_sequence C)).toRingHom (eval_at_derivation C (coeff_invert_map k) / aeval (cone_generator_sequence C) D) = 0) ∧
    RingHom.ker (aeval (R := ℚ) fun k => eval_at_derivation C (coeff_invert_map k) / aeval (cone_generator_sequence C) D) =
      Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∧
    IsIntegrallyClosed (bounded_integral_presentation.adjoin_range_bounded_integral_presentation fun k => eval_at_derivation C (coeff_invert_map k) / aeval (cone_generator_sequence C) D)

def lambda_data : Prop := valuation_subring_structure → ∀ G, good_function_structure_probabilistic_independence_bounds G → bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.combined_conclusion_height_bound_roth_theorem G → ∀ (E : alg_indep_data_algebraic_independence_bounding) (s ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.good_tuple_structure_truncated_gauge_approximation s w → card α + card β + ρ ≤ s → Transcendental E.K X →
  ∀ C : transcendence_cone_existence.Cone s ρ w θ u X n, ∃ (D : MvPolynomial (Fin (n + 2)) ℤ)
    (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
    main_estimates_and_descent (G^[2000] s) D ∧ (∀ o, bounded_univariate_poly_of_mv (G^[2000] s) (num o)) ∧ D ≠ 0 ∧ D.IsHomogeneous D.totalDegree ∧
    (∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * C.wt = D.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d) ∧
    ∀ o, eval_at_derivation C (num o) = aeval (cone_generator_sequence C) D * cone_target_map X w o

def cone_product_relation : Prop := valuation_subring_structure → ∀ G, good_function_structure_probabilistic_independence_bounds G → bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.combined_conclusion_height_bound_roth_theorem G → ∀ (E : alg_indep_data_algebraic_independence_bounding) (s g ρ n : ℕ)
  (ι α β L : Type) [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K)
  (θ : α → ι) (u : β → ι) (X : L), E.good_tuple_structure_truncated_gauge_approximation s w → card α + card β + ρ ≤ s → s ≤ g → Transcendental E.K X →
  ∀ (C : transcendence_cone_existence.Cone s ρ w θ u X n) (D : MvPolynomial (Fin (n + 2)) ℤ)
    (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
    main_estimates_and_descent g D → (∀ o, bounded_univariate_poly_of_mv g (num o)) → D ≠ 0 → D.IsHomogeneous D.totalDegree →
    (∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * C.wt = D.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d) →
    (∀ o, eval_at_derivation C (num o) = aeval (cone_generator_sequence C) D * cone_target_map X w o) →
    ∀ a b : ι, w a ≠ 0 → w b ≠ 0 → ∃ (D' : MvPolynomial (Fin (n + 2)) ℤ)
      (p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      main_estimates_and_descent (G^[2000] g) D' ∧ bounded_univariate_poly_of_mv (G^[2000] g) p ∧ D' ≠ 0 ∧ D'.IsHomogeneous D'.totalDegree ∧
      eval_at_derivation C p * (cone_target_map X w none * cone_target_map X w (some a) * cone_target_map X w (some b)) = aeval (cone_generator_sequence C) D'

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction
