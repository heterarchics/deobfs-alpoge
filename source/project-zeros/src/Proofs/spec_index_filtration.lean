module

public import Proofs.filtration_partial_truncation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.spectral_index_splitting
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : main_structure_spectral_character_approximation L}

abbrev Spec (k r : ℕ) : Type := Fin k ⊕ Fin (r - k - 1)

def u0_lower_bound (k r : ℕ) : Option (Spec k r ⊕ Unit) → ℕ
  | none => k
  | some (.inr _) => k + 1
  | some (.inl (.inl i)) => i
  | some (.inl (.inr i)) => k + (i + 2)

def select_prime_by_index (F : E.filtration_data_diophantine_approximation_main_10) (k j : ℕ) : product_finite_type → vec_mod_q E.w.D (F.S.N j) :=
  if j < k then F.X.X' j else F.X.X j

abbrev split_module_type (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) : Type :=
  ((i : Fin k) → vec_mod_q E.w.D (F.S.N i)) × ((i : Fin (F.S.r - k - 1)) → vec_mod_q E.w.D (F.S.N (k + (i + 2))))

def T₀ (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) : product_finite_type → split_module_type F k :=
  fun ω => ((fun i => F.X.X' i ω), fun i => F.X.X (k + (i + 2)) ω)

def reindexed_Q (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : ℕ := F.S.N (u0_lower_bound k F.S.r (some γ))

instance norm_at_spec_index_ne_zero (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : NeZero (reindexed_Q F k γ) := by
  unfold reindexed_Q; infer_instance

def lift_to_Q (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : product_finite_type → vec_mod_q E.w.D (reindexed_Q F k γ) :=
  select_prime_by_index F k (u0_lower_bound k F.S.r (some γ))

def step_at_integer (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) : Option (Spec k F.S.r ⊕ Unit) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun p => F.e (u0_lower_bound k F.S.r p.1) p.2

def growth_bound_term (E : main_structure_spectral_character_approximation L) (i : ℕ) : ℝ := E.g.β * Real.exp ((((i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η)

theorem spec_index_bounded_by_r (F : E.filtration_data_diophantine_approximation_main_10) {k : ℕ} (hk : k < F.r) (α : Option (Spec k F.S.r ⊕ Unit)) :
    u0_lower_bound k F.S.r α ≤ F.r := by
  have hr := F.r_eq
  rcases α with _ | ((i | i) | u)
  · exact hk.le
  · have := i.isLt; simp only [u0_lower_bound]; omega
  · have := i.isLt; simp only [u0_lower_bound]; omega
  · simp only [u0_lower_bound]; omega

theorem helper_at_diagonal (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) : select_prime_by_index F k k = F.X.X k := by
  simp [select_prime_by_index]

theorem helper_at_offset_one (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) : select_prime_by_index F (k + 1) k = F.X.X' k := by
  simp [select_prime_by_index]

theorem helper_shift_invariance (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) :
    select_prime_by_index F (k + 1) (u0_lower_bound k F.S.r (some γ)) = select_prime_by_index F k (u0_lower_bound k F.S.r (some γ)) := by
  rcases γ with (i | i) | u
  · have h1 : (i : ℕ) < k := i.isLt
    have h2 : (i : ℕ) < k + 1 := by omega
    simp only [u0_lower_bound, select_prime_by_index, h1, h2, if_true]
  · have h1 : ¬ k + ((i : ℕ) + 2) < k := by omega
    have h2 : ¬ k + ((i : ℕ) + 2) < k + 1 := by omega
    simp only [u0_lower_bound, select_prime_by_index, h1, h2, if_false]
  · have h1 : ¬ k + 1 < k := by omega
    have h2 : ¬ k + 1 < k + 1 := by omega
    simp only [u0_lower_bound, select_prime_by_index, h1, h2, if_false]

theorem element_at_unit_component (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) : lift_to_Q F k (.inr ()) = F.X.X (k + 1) := by
  have h1 : ¬ k + 1 < k := by omega
  simp only [lift_to_Q, u0_lower_bound, select_prime_by_index, h1, if_false] <;> rfl

theorem element_at_fin_lower_component (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) (i : Fin k) : lift_to_Q F k (.inl (.inl i)) = F.X.X' i := by
  have h1 : (i : ℕ) < k := i.isLt
  simp only [lift_to_Q, u0_lower_bound, select_prime_by_index, h1, if_true] <;> rfl

theorem element_at_fin_upper_component (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) (i : Fin (F.S.r - k - 1)) :
    lift_to_Q F k (.inl (.inr i)) = F.X.X (k + ((i : ℕ) + 2)) := by
  have h1 : ¬ k + ((i : ℕ) + 2) < k := by omega
  simp only [lift_to_Q, u0_lower_bound, select_prime_by_index, h1, if_false] <;> rfl

end spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.spectral_index_splitting

end
