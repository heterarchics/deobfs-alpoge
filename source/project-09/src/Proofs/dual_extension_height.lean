import Proofs.growth_tower_bounds

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem
open NumberField Height MvPolynomial Module elimination_height_bounds

def coeff_extraction_map_dual_extension_main_theorem {ι τ F : Type} [Field F] (ρ : ι → MvPolynomial τ F) : (Σ i, (ρ i).support) → F :=
  fun p => (ρ p.1).coeff p.2

def lift_poly_to_extended_vars {ι τ F : Type} [Field F] (ρ : ι → MvPolynomial τ F) (i : ι) :
    MvPolynomial ((Σ i, (ρ i).support) ⊕ τ) ℤ :=
  ∑ α : (ρ i).support, X (.inl ⟨i, α⟩) * monomial (Finsupp.mapDomain Sum.inr α.1) 1

def support_card_bound_and_degree : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] (ρ : ι → MvPolynomial τ F),
  Fintype.card ι ≤ n + 3 → Fintype.card τ ≤ n + 3 → (∀ i, ∃ δ ≤ n + 3, (ρ i).IsHomogeneous δ) →
    Fintype.card ((Σ i, (ρ i).support) ⊕ τ) ≤ shifted_poly_bound_height_bound_growth_functions n ∧ ∀ i, choice_admissibility Sum.isLeft (shifted_poly_bound_height_bound_growth_functions n) (lift_poly_to_extended_vars ρ i)

def aeval_eval_and_derivative_identity : Prop := ∀ (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] (ρ : ι → MvPolynomial τ F) (z : τ → F)
  (w : (Σ i, (ρ i).support) ⊕ τ → F) (i : ι),
  aeval (Sum.elim (coeff_extraction_map_dual_extension_main_theorem ρ) z) (lift_poly_to_extended_vars ρ i) = eval z (ρ i) ∧
    ((∀ k, w (.inl k) = 0) → ∑ l, w l * aeval (Sum.elim (coeff_extraction_map_dual_extension_main_theorem ρ) z) (pderiv l (lift_poly_to_extended_vars ρ i)) =
      ∑ l, w (.inr l) * eval z (pderiv l (ρ i)))

def sum_subtype_equivalences : Prop := ∀ (κ τ F : Type) [Fintype κ] [Fintype τ] [Field F] [NumberField F] (c : κ → F) (z : τ → F)
  (Λ : Set τ), log_height_by_label Sum.isLeft (Sum.elim c z) true = logHeight c ∧
    log_height_by_label Sum.isLeft (Sum.elim c z) false = logHeight z ∧
    defect_sum_over_finite_places Sum.isLeft (Sum.inr '' Λ) (Sum.elim c z) = defect_sum_over_finite_places (fun _ => ()) Λ z

def height_sum_bound_dual_extension_main_theorem : Prop := ∀ (κ τ F : Type) [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ] [Field F]
  [NumberField F] (c : κ → F) (z : τ → F) (D : Finset (κ ⊕ τ)) (q : ℕ), (Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) →
    ∑ s : {s // s ∉ D}, log_height_by_label Sum.isLeft (Sum.elim c z) (Sum.isLeft s.1) ≤
      Fintype.card κ * logHeight c + (q + 1) * logHeight z

def implies_height_sum_bound : Prop := sum_subtype_equivalences → height_sum_bound_dual_extension_main_theorem

def power_sum_coefficient_bounds : Prop := (∀ e U j, U ≤ iterate_grow e U j) ∧ (∀ e U j j', j ≤ j' → iterate_grow e U j ≤ iterate_grow e U j') ∧
  (∀ a b, a ≤ b → tower_exp_bound_height_bound_growth_functions a ≤ tower_exp_bound_height_bound_growth_functions b) ∧
  (∀ e (B : ℕ → ℕ → ℕ) n d j, j ≤ shifted_poly_bound_height_bound_growth_functions n → B (iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) j) d ≤ lift e B n d) ∧
  ∀ n, n + 3 ≤ shifted_poly_bound_height_bound_growth_functions n

def empty_configuration : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] (β : τ → Bool) (x : τ → F) (e : ℕ → ℕ)
  (U : ℕ), ∃ (j : ℕ) (S : galois_descent_data_galois_descent_heights β x (iterate_grow e U j)), S.D.card = j ∧
    ∀ S' : galois_descent_data_galois_descent_heights β x (iterate_grow e U (j + 1)), S'.D.card ≠ j + 1

def dual_extension_property_dual_extension_main_theorem : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool)
  (x : τ → F) (N E : ℕ) (S : galois_descent_data_galois_descent_heights β x N) (v : τ → τ → F) (H : MvPolynomial τ ℤ), S.Dual v → H ≠ 0 → choice_admissibility β E H →
    (∀ l ∈ H.vars, l ∉ S.D) → aeval x H = 0 → ∃ s, s ∉ S.D ∧ ∃ S' : galois_descent_data_galois_descent_heights β x (N + (E + 1) ^ (E + 1)), S'.D = insert s S.D

def dual_extension_implies_main : Prop := auxiliary_system_extend → derivative_nonvanishing_step_height_bound_growth_functions → dual_extension_property_dual_extension_main_theorem

def no_nonvanishing_polynomial_property : Prop := ∀ (τ F : Type) [Fintype τ] [DecidableEq τ] [Field F] [CharZero F] (β : τ → Bool)
  (x : τ → F) (e : ℕ → ℕ) (U j : ℕ) (S : galois_descent_data_galois_descent_heights β x (iterate_grow e U j)) (v : τ → τ → F) (ι : Type)
  (ρ : ι → MvPolynomial τ ℤ), S.Dual v → S.D.card = j → (∀ S' : galois_descent_data_galois_descent_heights β x (iterate_grow e U (j + 1)), S'.D.card ≠ j + 1) →
    (∀ i, choice_admissibility β U (ρ i)) → (∀ i, aeval x (ρ i) = 0) →
    (∀ s ∉ S.D, β s = false → ∀ i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) ∧
      ¬ ∃ H : MvPolynomial τ ℤ, H ≠ 0 ∧ choice_admissibility β (e (iterate_grow e U j)) H ∧ (∀ l ∈ H.vars, l ∉ S.D) ∧ aeval x H = 0

def iterate_monotonicity : Prop := auxiliary_system_extend → dual_extension_property_dual_extension_main_theorem → no_nonvanishing_polynomial_property

def number_field_inequalities : Prop := dual_exists → dual_support_property → relative_height_bound_statement → dual_basis_reindex_sum_decomposition → nonarchimedean_coefficient_bounds → support_card_bound_and_degree →
  aeval_eval_and_derivative_identity → sum_subtype_equivalences → height_sum_bound_dual_extension_main_theorem → power_sum_coefficient_bounds → empty_configuration → no_nonvanishing_polynomial_property →
  ∀ zero_and_unit_vectors 𝒟 e B C, main_height_bound_statement_height_bound_growth_functions_2 zero_and_unit_vectors 𝒟 e B C → main_height_bound_statement_height_bound_growth_functions_3 zero_and_unit_vectors 𝒟 e B C

end bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem
