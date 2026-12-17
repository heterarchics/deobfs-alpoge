module
public import Proofs.index_type_convenience

@[expose] public section

noncomputable section
namespace bounded_height_framework
open height_bound_monomial_system

theorem problem_data.adjoin_simple_condition.mono {T : problem_data} {J₀ Q J₁ Q₁ : ℕ} (h : T.adjoin_simple_condition J₀ Q) (left_kernel_of_one_minus_eps : J₀ ≤ J₁) (hQ : Q ≤ Q₁) :
    T.adjoin_simple_condition J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 left_kernel_of_one_minus_eps) hJ') y ⟨hy.zero, hy.adm, fun v boolean_component_weight l => le_trans ?_ (hy.small v boolean_component_weight l), hy.wt, hy.index_to_variable⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

def cover_property_bounded_height_framework (tower_height : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List problem_data, (∀ T ∈ 𝒯, T.problem_valid ∧ T.k ≤ tower_height k) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.adjoin_simple_condition J₀ Q) → witt_vector_submodule_bounds ι κ φ n s k ((J₀ + Q + 1) * tower_height k) ((Q + 1) * tower_height k)

def oracle_property (combined_degree_bound_bounded_height_framework : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ combined_degree_bound_bounded_height_framework k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → witt_vector_submodule_bounds (ι × Fin d) (κ × Fin d) Unit n s (combined_degree_bound_bounded_height_framework k) J₀ Q →
    number_field_smoothness d ι κ n s k J₀ ((Q + 1) * combined_degree_bound_bounded_height_framework k)

def computable_solution_exists_bounded_height_framework : Prop := ∃ (s : ℕ) (coeff_lift_surjective kf : ℕ → ℕ), Computable coeff_lift_surjective ∧ Computable kf ∧ ∀ l, local_solvability_property s l (coeff_lift_surjective l) (kf l)

theorem solution_exists : ∃ s : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, local_solvability_property s l m κ :=
  entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.existence_of_homogeneous_polynomial_in_filtration

theorem lower_bounds_bounded_height_framework {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (finite_index_full_lattice r) ≤ threshold_k d r s l m κ ∧ 7 ≤ threshold_k d r s l m κ ∧ d + 1 ≤ threshold_k d r s l m κ ∧ m + 1 ≤ threshold_k d r s l m κ := by
  have h1 : m + 1 ≤ spectral_decomposition_core m * (l + s + 1) + exists_renaming_subgroup d κ (d + 1) := by
    have : m + 1 ≤ spectral_decomposition_core m := by unfold spectral_decomposition_core; nlinarith
    nlinarith [Nat.zero_le (exists_renaming_subgroup d κ (d + 1)), Nat.zero_le (spectral_decomposition_core m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (finite_index_full_lattice r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = spectral_decomposition_core m * (l + s + 1) + exists_renaming_subgroup d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [threshold_k, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have reduction_coordinate_height_dichotomy : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have z_sub_x_ne_zero : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h_sub_ne_zero : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem at_least_two_bounded_height_framework (d t : ℕ) : 2 ≤ rank_bound_height_bound_monomial_system d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold rank_bound_height_bound_monomial_system
  nlinarith

theorem main_composition_theorem_bounded_height_framework {tower_height combined_degree_bound_bounded_height_framework : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hC : cover_property_bounded_height_framework tower_height) (hO : oracle_property combined_degree_bound_bounded_height_framework) (hF : number_field_generator_property cF)
    (hA : main_theorem_statement_height_bound_monomial_system_2) (hG : field_structure_main_convergence) {s m κ d t : ℕ} (hd : 1 ≤ d) (hc : local_solvability_property s (s_eq_lam s d t) m κ) :
    ∃ 𝒯 : List problem_data, (∀ T ∈ 𝒯, T.problem_valid ∧ T.k ≤ tower_height (combined_degree_bound_bounded_height_framework (threshold_k d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ))) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.adjoin_simple_condition J₀ Q) → diophantine_approximation_height_bounds.solution_point_data d (1 / (t + 1)) (linear_factor_bound_expression_positivity cF d t
        ((J₀ + Q + 1) * tower_height (combined_degree_bound_bounded_height_framework (threshold_k d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ)))
        (((Q + 1) * tower_height (combined_degree_bound_bounded_height_framework (threshold_k d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ)) + 1) * combined_degree_bound_bounded_height_framework (threshold_k d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ))) := by
  obtain ⟨k, hk⟩ : ∃ k, k = threshold_k d (rank_bound_height_bound_monomial_system d t) s (s_eq_lam s d t) m κ := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := lower_bounds_bounded_height_framework s (s_eq_lam s d t) m κ hd (at_least_two_bounded_height_framework d t)
  rw [← hk] at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have degree_le_2 : k ≤ combined_degree_bound_bounded_height_framework k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (finite_index_full_lattice (rank_bound_height_bound_monomial_system d t) × Fin d) (Fin 7 × Fin d) Unit (m + 1) (d + 1) (combined_degree_bound_bounded_height_framework k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos m) (h4.trans degree_le_2) (h3.trans degree_le_2)
  refine ⟨𝒯, hT, fun J₀ Q hH => hG cF hF hA s m κ d t _ _ hd hc ?_⟩
  rw [← hk]
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos m) h4 h3 (h J₀ Q hH)

theorem nonneg_bounded_height_framework {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ diophantine_approximation_height_bounds.normalized_varying_places_height x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem indicator_prop_linear_zero (ε A : ℝ) : diophantine_approximation_height_bounds.solution_point_data 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

theorem eps_monotone {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : diophantine_approximation_height_bounds.solution_point_data d ε A) : diophantine_approximation_height_bounds.solution_point_data d ε' A := by
  intro F _ _ hF x h0 h1
  have h2 := h F hF x h0 h1
  have h3 := mul_le_mul_of_nonneg_right hε (nonneg_bounded_height_framework x)
  linarith

theorem uniform_J0Q_exists (hM : existence_of_smoothness_bounded_height_framework_3) (𝒯 : List problem_data) (h : ∀ T ∈ 𝒯, T.problem_valid) : ∃ J₀ Q, ∀ T ∈ 𝒯, T.adjoin_simple_condition J₀ Q := by
  induction 𝒯 with
  | nil => exact ⟨0, 0, by simp⟩
  | cons T l ih =>
    obtain ⟨J, Q, hl⟩ := ih fun T hT => h T (List.mem_cons_of_mem _ hT)
    obtain ⟨J', Q', hT⟩ := hM T (h T List.mem_cons_self)
    refine ⟨max J J', max Q Q', List.forall_mem_cons.2 ⟨hT.mono (le_max_right _ _) (le_max_right _ _), fun T' hT' => ?_⟩⟩
    exact (hl T' hT').mono (le_max_left _ _) (le_max_left _ _)

theorem holds_bounded_height_framework {tower_height combined_degree_bound_bounded_height_framework : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hM : existence_of_smoothness_bounded_height_framework_3) (hC : cover_property_bounded_height_framework tower_height) (hO : oracle_property combined_degree_bound_bounded_height_framework)
    (hF : number_field_generator_property cF) (hA : main_theorem_statement_height_bound_monomial_system_2) (hG : field_structure_main_convergence) : diophantine_approximation_height_bounds.bounded_height_for_all_epsilon := by
  intro ε hε d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, indicator_prop_linear_zero _ _⟩
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  obtain ⟨s, hs⟩ := solution_exists
  obtain ⟨m, κ, hc⟩ := hs (s_eq_lam s d t)
  obtain ⟨𝒯, hT, h⟩ := main_composition_theorem_bounded_height_framework hC hO hF hA hG hd hc
  obtain ⟨J₀, Q, hH⟩ := uniform_J0Q_exists hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, eps_monotone ht.le (h J₀ Q hH)⟩

end bounded_height_framework
