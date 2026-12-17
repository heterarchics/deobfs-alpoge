import Proofs.growth_tower_bounds
import Proofs.system_height_dichotomy

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings
open elimination_height_bounds diophantine_approximation_height_bounds NumberField Height MvPolynomial Module V V.height_bound_system

def log_height_of_weighted_minor (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) : ℝ :=
  logHeight fun p : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} =>
    weighted_minor_determinant Λ x v p.1.1 p.1.2

def height_bound_property_height_bound_growth_functions (S : System) (Λ : Set (S.σ ⊕ S.ν)) (𝒟 : Set ℕ) (a b : ℕ) (ε : ℝ)
    (good : ∀ (F : Type) [Field F], (S.σ ⊕ S.ν → F) → Prop) : Prop :=
  ∃ (e : ℕ) (C : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    finrank ℚ F ∈ 𝒟 → (∀ l ∈ Λ, x l ≠ 0) → S.valid_induction_hypothesis x v → good F x → S.has_small_degree_annihilator e x ∨
      log_height_of_weighted_minor S Λ x v ≤ ∑ s, log_height_by_label S.β x (S.β (.inl s)) + ε * ∑ k, log_height_by_label S.β x k + defect_sum_over_finite_places S.β Λ x +
        a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|)

def trivial_good_implies_height_bound : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ),
  (∀ S Λ, ∀ ε > (0 : ℝ), height_bound_property_height_bound_growth_functions S Λ 𝒟 a b ε fun _ _ _ => True) →
    ∃ e C, main_height_bound_statement_height_bound_growth_functions_2 True 𝒟 e (fun n d => a + b * C n d) C

def scaled_height_invariance : Prop := ∀ (S : System) Λ 𝒟 a b, ∀ ε > (0 : ℝ),
  (∀ lead, S.lead_is_section lead → height_bound_property_height_bound_growth_functions S Λ 𝒟 a b ε fun _ _ x => S.is_normalized_x lead x) →
    height_bound_property_height_bound_growth_functions S Λ 𝒟 a b ε fun _ _ _ => True

def place_decomposition_height_bound_height_bound_growth_functions_2 : Prop := ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.lead_is_section lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), (∀ l ∈ Λ, x l ≠ 0) →
    S.valid_induction_hypothesis x v → S.is_normalized_x lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frame_determinant_system_frame lead x v (a w) ≠ 0 ∧ ∀ t, S.frame_ratio lead x (a w) t ≠ 0) ∧
      (∀ w, S.frame_determinant_system_frame lead x v (b w) ≠ 0 ∧ ∀ t, S.frame_ratio lead x (b w) t ≠ 0) ∧
      log_height_of_weighted_minor S Λ x v ≤ height_sum_diophantine_approximation_framework_2_2 (S.frame_determinant_system_frame lead x v) (S.frame_ratio lead x) a b +
        ∑ s, log_height_by_label S.β x (S.β (.inl s)) + defect_sum_over_finite_places S.β Λ x + c * finrank ℚ F

def approximation_height_bound_height_bound_growth_functions (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (M : S.generating_tuple_data lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : valuation_data_diophantine_approximation_framework_2 M.P.K F), S.valid_induction_hypothesis x v → S.is_normalized_x lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.frame_determinant_system_frame lead x v (a w) ≠ 0 ∧ ∀ t, S.frame_ratio lead x (a w) t ≠ 0) →
        (∀ w, S.frame_determinant_system_frame lead x v (b w) ≠ 0 ∧ ∀ t, S.frame_ratio lead x (b w) t ≠ 0) →
        height_sum_diophantine_approximation_framework_2_2 (S.frame_determinant_system_frame lead x v) (S.frame_ratio lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + err C (Real.log |(discr F : ℝ)|)

def implies_height_bound_growth_functions : Prop := ∀ 𝒟 err, height_upper_bound_property_diophantine_approximation_framework_2 𝒟 err → approximation_height_bound_height_bound_growth_functions 𝒟 err

def main_height_bound_chain_height_bound_growth_functions : Prop := (∀ (S : System) (lead : S.B → S.σ), S.lead_is_section lead → S.analytic_cone_surjectivity lead) →
  place_decomposition_height_bound_height_bound_growth_functions_2 → log_height_sum_bound_height_bound_system → vanishing_on_nonbranch → ∀ (𝒟 : Set ℕ) (a b : ℕ),
    approximation_height_bound_height_bound_growth_functions 𝒟 (fun C L => a * L + C * (1 + b * L)) → ∀ (S : System) Λ, ∀ ε > (0 : ℝ), ∀ lead, S.lead_is_section lead →
      height_bound_property_height_bound_growth_functions S Λ 𝒟 a b ε fun _ _ x => S.is_normalized_x lead x

def main_existence_statement_height_bound_growth_functions : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ), height_upper_bound_property_diophantine_approximation_framework_2 𝒟 (fun C L => a * L + C * (1 + b * L)) →
  ∃ e C, main_height_bound_statement_height_bound_growth_functions_2 True 𝒟 e (fun n d => a + b * C n d) C

theorem main_existence_from_hypotheses_height_bound_growth_functions (finite_search_yields_rational_solution : trivial_good_implies_height_bound) (normal : scaled_height_invariance) (option_eval_helper : place_decomposition_height_bound_height_bound_growth_functions_2)
    (frames : implies_height_bound_growth_functions) (bound : main_height_bound_chain_height_bound_growth_functions)
    (covering : ∀ (S : System) (lead : S.B → S.σ), S.lead_is_section lead → S.analytic_cone_surjectivity lead) (filtration_shift_parameters : log_height_sum_bound_height_bound_system)
    (euler : vanishing_on_nonbranch) : main_existence_statement_height_bound_growth_functions := fun 𝒟 a b h =>
  finite_search_yields_rational_solution 𝒟 a b fun S Λ ε hε => normal S Λ 𝒟 a b ε hε fun lead hl =>
    bound covering option_eval_helper filtration_shift_parameters euler 𝒟 a b (frames _ _ h) S Λ ε hε lead hl

def equal_sums_powers_main : Prop := ∀ zero_and_unit_vectors 𝒟 e B C, main_height_bound_statement_height_bound_growth_functions_2 zero_and_unit_vectors 𝒟 e B C →
  main_height_inequality_hypothesis zero_and_unit_vectors 𝒟 (ratio_mod_p e) (lift e B) (lift e C) ∧ generalized_height_bound_height_bound_growth_functions zero_and_unit_vectors 𝒟 (ratio_mod_p e) (lift e B) (lift e C)

theorem univ_case_consequence (named : equal_sums_powers_main) (cone_connection_matrix : main_existence_statement_height_bound_growth_functions) (h : height_upper_bound_property_diophantine_approximation_framework_2 Set.univ fun C L => C * (1 + L)) :
    decomposition_data_divisor_weight_renamings.bounded_height_for_all_epsilon := by
  obtain ⟨e, C, hG⟩ := cone_connection_matrix Set.univ 0 1 (by simpa using h)
  have hG' : main_height_bound_statement_height_bound_growth_functions_2 True Set.univ e C C := by simpa using hG
  exact ⟨_, _, named _ _ _ _ _ hG'⟩

theorem singleton_case_consequence (named : equal_sums_powers_main) (cone_connection_matrix : main_existence_statement_height_bound_growth_functions) (h : ∀ d, height_upper_bound_property_diophantine_approximation_framework_2 {d} fun C L => L + C) : adelic_transcendence_setup := by
  intro d
  obtain ⟨e, C, hG⟩ := cone_connection_matrix {d} 1 0 (by simpa using h d)
  have hG' : main_height_bound_statement_height_bound_growth_functions_2 True {d} e (fun _ _ => 1) C := by simpa using hG
  have one : lift e (fun _ _ => 1) = fun _ _ => 1 := by
    funext n d'
    exact Finset.sup_const ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ 1
  exact ⟨_, _, one ▸ named _ _ _ _ _ hG'⟩

theorem composite_consequence (named : equal_sums_powers_main) (plain : empty_set_weighted_determinant) (comp : computability_of_parameters) (h : exists_computable_pair_relation_with_computability) :
    reduction_axioms :=
  let ⟨e, C, he, hC, hG⟩ := h
  ⟨_, _, (comp e C he hC).1, (comp e C he hC).2, named _ _ _ _ _ (plain e C hG)⟩

theorem univ_witness_consequence (named : equal_sums_powers_main) {e B : ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (h : main_height_bound_statement_height_bound_growth_functions_2 True Set.univ e (fun n _ => B n) C) : algebraic_number_theory_minkowski := by
  have free : lift e (fun n _ => B n) = fun n _ => lift e (fun n _ => B n) n 0 := by
    funext n d
    simp only [lift, sup_over_iterates]
  have hN := named _ _ _ _ _ h
  rw [free] at hN
  exact ⟨ratio_mod_p e, fun n => lift e (fun n _ => B n) n 0, lift e C, hN⟩

end bounded_height_framework.decomposition_data_divisor_weight_renamings
