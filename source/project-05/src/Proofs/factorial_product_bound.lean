module
public import Proofs.exponential_growth_contradiction
public import Proofs.threshold_primrec_bounds
public import Proofs.falling_factorial_contradiction
public import Proofs.succ_coprime_definability
public import Proofs.factorial_product_bounds
public import Proofs.bounded_poly_height

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

def degree_bound_formula_valuation_height_bounds_5 (degree_formula_local_embedding_approximation degree_formula : ℕ) : ℕ :=
  max (exponential_growth_function_valuation_height_bounds_5 degree_formula_local_embedding_approximation) (max (threshold_function_valuation_height_bounds_5 degree_formula) (max large_n_threshold 2))

theorem bound_fn_monotone {degree_formula_local_embedding_approximation action_intertwines_real degree_formula n_upper : ℕ} (h2 : degree_formula_local_embedding_approximation ≤ action_intertwines_real) (lam_ge_hundred : degree_formula ≤ n_upper) :
    degree_bound_formula_valuation_height_bounds_5 degree_formula_local_embedding_approximation degree_formula ≤ degree_bound_formula_valuation_height_bounds_5 action_intertwines_real n_upper :=
  max_le_max (exponential_growth_function_monotone h2) (max_le_max (threshold_function_monotone_valuation_height_bounds_5 lam_ge_hundred) le_rfl)

theorem bound_fn_primrec : Primrec₂ degree_bound_formula_valuation_height_bounds_5 :=
  Primrec.nat_max.comp (exponential_growth_function_primrec.comp Primrec.fst)
    (Primrec.nat_max.comp (threshold_function_primrec.comp Primrec.snd) (Primrec.const _))

theorem factorial_product_bound_valuation_height_bounds_5 {K : ℕ → ℕ → ℕ → ℕ} (hK : eval_height_bound_valuation_height_bounds_5_3 K) {n : ℕ} {l : List ℕ}
    (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n) (H_product_rule : (l.map Nat.factorial).prod = n.factorial) :
    n < degree_bound_formula_valuation_height_bounds_5 (K 2 2 1) (K 100 (Nat.factorial 100) 1) := by
  refine lt_of_not_ge fun hle => ?_
  simp only [degree_bound_formula_valuation_height_bounds_5, max_le_iff] at hle
  obtain ⟨h1, h2, h3, h4⟩ := hle
  obtain ⟨m, b, l', hm, hmn, -, main_result_assembled_ultrametric_germ_davenport, hbl, hl', h_dual_compatibility⟩ := factorial_product_descending_factorial_decomposition h4 hl H_product_rule
  have hp : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial m → p ≤ b := by
    intro p pp hd
    rw [← h_dual_compatibility] at hd
    exact prime_divides_factorial_product_bound (fun a ha => (hl' a ha).2) pp hd
  have hdvd : b.factorial ∣ n.descFactorial m := by
    rw [← h_dual_compatibility]
    exact List.dvd_prod (List.mem_map.2 ⟨b, hbl, rfl⟩)
  rcases lt_or_ge m 100 with h_m_lt_100 | h_m_lt_100
  · exact main_contradiction hK n m b h1 hm h_m_lt_100 hmn hp hdvd
  rcases le_or_gt (m : ℝ) (10 * Real.logb 2 n) with nonvanishing_log_representation | nonvanishing_log_representation
  · exact factorial_dividing_descfactorial_contradiction hK n m b h2 h_m_lt_100 hmn nonvanishing_log_representation hp hdvd
  · exact falling_factorial_factorization_impossible n m b l' h3 hmn main_result_assembled_ultrametric_germ_davenport nonvanishing_log_representation hl' hbl h_dual_compatibility

theorem eval_height_bound_implies_factorial_decomposition_finite {K : ℕ → ℕ → ℕ → ℕ} (hK : eval_height_bound_valuation_height_bounds_5_3 K) :
    factorial_product_decomposition_finite := by
  refine Set.Finite.subset
    (Finset.range (degree_bound_formula_valuation_height_bounds_5 (K 2 2 1) (K 100 (Nat.factorial 100) 1))).finite_toSet ?_
  rintro n ⟨l, hl, H_product_rule⟩
  simpa using factorial_product_bound_valuation_height_bounds_5 hK hl H_product_rule

theorem bound_fn_computable {α : Type} [Primcodable α] {degree_formula_local_embedding_approximation degree_formula : α → ℕ} (h2 : Computable degree_formula_local_embedding_approximation)
    (lam_ge_hundred : Computable degree_formula) : Computable fun x => degree_bound_formula_valuation_height_bounds_5 (degree_formula_local_embedding_approximation x) (degree_formula x) :=
  bound_fn_primrec.to_comp.comp h2 lam_ge_hundred

theorem bound_fn_K_computable {α : Type} [Primcodable α] {K : α → ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : α × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable fun x => degree_bound_formula_valuation_height_bounds_5 (K x 2 2 1) (K x 100 (Nat.factorial 100) 1) := by
  have h2 : Computable fun x => K x 2 2 1 :=
    hK.comp (Computable.pair Computable.id (Computable.const ((2, 2, 1) : ℕ × ℕ × ℕ)))
  have lam_ge_hundred : Computable fun x => K x 100 (Nat.factorial 100) 1 :=
    hK.comp (Computable.pair Computable.id
      (Computable.const ((100, Nat.factorial 100, 1) : ℕ × ℕ × ℕ)))
  exact bound_fn_computable h2 lam_ge_hundred

theorem polynomial_lower_bound_implies_factorial_product_finite : implies_factorial_product_finite := fun h =>
  (exists_bound_function_for_polynomial_value_lower_bound h).elim fun _ hK =>
    eval_height_bound_implies_factorial_decomposition_finite hK

end valuation_height_bounds_4
