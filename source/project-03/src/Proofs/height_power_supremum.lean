module
public import Proofs.mahler_measure_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

private theorem sup_of_finite_attains_max {ι : Type} [Finite ι] {g : ι → ℝ} {M : ℝ} (hle : ∀ i, g i ≤ M)
    (i₀ : ι) (h : g i₀ = M) : ⨆ i, g i = M := by
  haveI : Nonempty ι := ⟨i₀⟩
  refine le_antisymm (ciSup_le hle) ?_
  rw [← h]
  exact Finite.le_ciSup_of_le i₀ le_rfl

variable {K : Type} [Field K]

private theorem sup_cons_powers_eq_max_pow (f : K → ℝ) (k : ℕ) (α : K) (h1 : f 1 = 1)
    (hp : ∀ j : ℕ, f (α ^ j) = f α ^ j) (h0 : 0 ≤ f α) :
    ⨆ i : Fin (k + 1 + 1), f ((Fin.cons 1 (power_vector k α) : Fin (k + 1 + 1) → K) i) = max (f α) 1 ^ k := by
  have hM : 1 ≤ max (f α) 1 := le_max_right _ _
  have hle : ∀ i : Fin (k + 1 + 1), f ((Fin.cons 1 (power_vector k α) : Fin (k + 1 + 1) → K) i) ≤ max (f α) 1 ^ k := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, h1]
      exact one_le_pow₀ hM
    | succ j =>
      rw [Fin.cons_succ]
      show f (α ^ (j : ℕ)) ≤ _
      rw [hp]
      calc f α ^ (j : ℕ) ≤ max (f α) 1 ^ (j : ℕ) := pow_le_pow_left₀ h0 (le_max_left _ _) _
        _ ≤ max (f α) 1 ^ k := pow_le_pow_right₀ hM (Nat.lt_succ_iff.mp j.isLt)
  rcases le_total (f α) 1 with hα | hα
  · refine sup_of_finite_attains_max hle 0 ?_
    rw [Fin.cons_zero, h1, max_eq_right hα, one_pow]
  · refine sup_of_finite_attains_max hle (Fin.last k).succ ?_
    rw [Fin.cons_succ]
    show f (α ^ ((Fin.last k : Fin (k + 1)) : ℕ)) = _
    rw [Fin.val_last, hp, max_eq_left hα]

private theorem sup_base_case (f : K → ℝ) (α : K) (h1 : f 1 = 1) :
    ⨆ i : Fin (1 + 1), f ((Fin.cons 1 ![α] : Fin (1 + 1) → K) i) = max (f α) 1 := by
  have hle : ∀ i : Fin (1 + 1), f ((Fin.cons 1 ![α] : Fin (1 + 1) → K) i) ≤ max (f α) 1 := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, h1]
      exact le_max_right _ _
    | succ j =>
      rw [Fin.cons_succ, Subsingleton.elim j 0]
      exact le_max_left _ _
  rcases le_total (f α) 1 with hα | hα
  · refine sup_of_finite_attains_max hle 0 ?_
    rw [Fin.cons_zero, h1, max_eq_right hα]
  · refine sup_of_finite_attains_max hle (0 : Fin 1).succ ?_
    rw [Fin.cons_succ, max_eq_left hα]
    rfl

private theorem max_absval_has_finite_support [NumberField K] (α : K) :
    (fun v : FinitePlace K => max (v α) 1).HasFiniteMulSupport := by
  rcases eq_or_ne α 0 with h0 | h0
  · simp only [h0, map_zero, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

theorem height_power_identity [NumberField K] (k : ℕ) (α : K) :
    height_product_height_and_lattice_definitions (Fin.cons 1 (power_vector k α) : Fin (k + 1 + 1) → K) = height_product_height_and_lattice_definitions (Fin.cons 1 ![α] : Fin (1 + 1) → K) ^ k := by
  have hI : ∀ w : InfinitePlace K,
      infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 (power_vector k α) : Fin (k + 1 + 1) → K) = max (w α) 1 ^ k := fun w =>
    sup_cons_powers_eq_max_pow w k α (map_one w) (map_pow w α) (apply_nonneg w α)
  have hI1 : ∀ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 ![α] : Fin (1 + 1) → K) = max (w α) 1 := fun w =>
    sup_base_case w α (map_one w)
  have hF : ∀ v : FinitePlace K,
      finite_place_sup_norm v (Fin.cons 1 (power_vector k α) : Fin (k + 1 + 1) → K) = max (v α) 1 ^ k := fun v =>
    sup_cons_powers_eq_max_pow v k α (map_one v) (map_pow v α) (apply_nonneg v α)
  have spectrum_map_composition_2 : ∀ v : FinitePlace K, finite_place_sup_norm v (Fin.cons 1 ![α] : Fin (1 + 1) → K) = max (v α) 1 := fun v =>
    sup_base_case v α (map_one v)
  unfold height_product_height_and_lattice_definitions
  simp only [hI, hI1, hF, spectrum_map_composition_2]
  rw [mul_pow, finprod_pow (max_absval_has_finite_support α), ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  ring

theorem callan_height_power_linear [NumberField K] (k : ℕ) (α : K) : height_with_unity_prepended (power_vector k α) = k * height_with_unity_prepended ![α] := by
  unfold height_with_unity_prepended degree_weight_finsupp
  rw [height_power_identity, Real.log_pow]
  ring

theorem product_formula_statement : power_vector_mahler_bound := fun _ _ _ k α => (callan_height_power_linear k α).le

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
