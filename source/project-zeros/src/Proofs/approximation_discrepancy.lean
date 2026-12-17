module

public import Proofs.twist_pair_transfer
public import Proofs.fiber_partition_decomp
public import Proofs.group_action_distance
public import Proofs.approximation_transfer_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.approximation_properties_and_discrepancy

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition
  spectral_character_approximation.sieve_equidistribution.twist_pair_equivalence

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

section corner_distance_structure

variable {Γ : Type} [Fintype Γ]

theorem approximation_symmetry {y y' : approximation_data_field_sieve_construction w Γ} {e : ℝ} (h : corner_distance_structure y y' e) : corner_distance_structure y' y e :=
  fun X hX => by rw [dist_comm]; exact h X hX

theorem distance_triangle {y y' y'' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : corner_distance_structure y y' e) (h' : corner_distance_structure y' y'' e') :
    corner_distance_structure y y'' (e + e') :=
  fun X hX => (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem equal_implies_zero_approximation {y y' : approximation_data_field_sieve_construction w Γ} (h : ∀ X, uniform_random_variable X → y.Y X = y'.Y X) : corner_distance_structure y y' 0 :=
  fun X hX => by rw [h X hX, dist_self]

theorem iterate_zero_approximation {t t' : ℕ → approximation_data_field_sieve_construction w Γ} (h : ∀ i, corner_distance_structure (t i) (t' i) 0) (n : ℕ) :
    corner_distance_structure (Z_F_property t n) (Z_F_property t' n) 0 := by
  induction n with
  | zero => exact equal_implies_zero_approximation fun _ _ => rfl
  | succ n ih =>
    have := corner_distance_structure.add ih (h n)
    rw [add_zero] at this
    exact this

end corner_distance_structure

theorem W_eq_of_mutual_equiv {Γ Δ Δ' : Type} (X : product_finite_type → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f (X o)) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => f' (X o)) := by
  unfold kernel_quotient_path_construction
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem zero_index_identity {m : ℕ} (Z : Fin (m + 1) → ℤ) : binomial_power_matrix (0 : ℤ) Z = Z := by
  funext i
  simp only [binomial_power_matrix, binomial_lower_triangular_matrix, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [Nat.choose_eq_zero_of_lt (Fin.lt_def.mp h)]
      simp
    · have : (l : ℕ) - i ≠ 0 := by
        have := Fin.lt_def.mp h
        omega
      rw [zero_pow this]
      simp
  · simp

section well_formed_decomposition_data

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem main_lemma_bound_approximation_properties_and_discrepancy (v : option_int_type) (T : Γ → Φ × Fin (r + 1) → ℤ) {ι : Type} (s : ι → Φ × Fin (r + 1))
    {tiling_type : Type} (ψ : Γ → tiling_type) (g : tiling_type → ι → ℤ) (hg : ∀ γ j, apply_sieve_equidistribution v (T γ) (s j) = g (ψ γ) j)
    {τ H : ℝ} (h_tau0_nonneg : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        correction_function v T p.1 p.2 ≠ 0).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ))
    (hH : Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        correction_function v T p.1 p.2).card) ≤ H) :
    Le (twist_pair_by_transfer v T) (fiber_indicator_fiber_partition_decomposition 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => fun j => p.2 (s j))
      (fiber_indicator_fiber_partition_decomposition 1 ψ : approximation_data_field_sieve_construction w Γ) (2 * sqrt_three_tau_power_plus_tau_h τ H) := by
  refine ⟨twist_pair_bijective v T, fun A X h_mul_le_16 => ?_⟩
  simp only [fiber_indicator_y_eval, one_smul]
  exact spectral_character_approximation.pairing_pattern_structure.group_action_distance.group_action_distance_bound_group_action_distance (twist_pair_bijective v T)
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => fun j => p.2 (s j)) ψ (correction_function v T)
    (fun e u x j => x j + ((u (s j) - g e j : ℤ) : ZMod (q (s j))))
    (fun e u x y hxy => funext fun j => by simpa using congrFun hxy j)
    (fun a d => by
      funext j
      simp only [twist_pair_by_transfer, add_int_to_zmod, correction_function, Pi.add_apply, Pi.sub_apply]
      rw [← hg]
      push_cast
      ring)
    0 _ (fun a d => Finset.mem_image_of_mem _ (Finset.mem_univ (a, d))) h_tau0_nonneg hτ hH A X h_mul_le_16

def sparsity_height_conditions (v : option_int_type) (T : Γ → Φ × Fin (r + 1) → ℤ) (q q' : Φ × Fin (r + 1) → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (τ H : ℝ) : Prop :=
  0 ≤ τ ∧
    ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        correction_function v T p.1 p.2 ≠ 0).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ) ∧
    Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        correction_function v T p.1 p.2).card) ≤ H

theorem factorized_bound_via_composition (v : option_int_type) (T : Γ → Φ × Fin (r + 1) → ℤ) {Θ : ℕ → Type}
    (h : ∀ i, (Φ × Fin (r + 1) → ℤ) → Θ i) (g : ∀ i, Θ i → Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ)
    (hg : ∀ i x, filter_truncation v i x = g i (h i x)) {τ H : ℝ} (hR : sparsity_height_conditions v T q q' τ H) :
    Le (twist_pair_by_transfer v T)
      (Z_F_property (fun i => fiber_indicator_fiber_partition_decomposition 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => restrict_zmod_family i p.2) r)
      (Z_F_property (fun i => fiber_indicator_fiber_partition_decomposition 1 fun γ => h i (T γ)) r : approximation_data_field_sieve_construction w Γ) (r * (2 * sqrt_three_tau_power_plus_tau_h τ H)) := by
  have := le_composition_bound (twist_pair_bijective v T) r fun i _ =>
    main_lemma_bound_approximation_properties_and_discrepancy (w := w) v T (fun j : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} => (j.1, j.2.1))
      (fun γ => h i (T γ)) (g i) (fun γ j => by rw [← hg]; rfl) hR.1 hR.2.1 hR.2.2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact this

theorem simple_discrepancy_bound (v : option_int_type) (T : Γ → Φ × Fin (r + 1) → ℤ) (ρ₀ : ℝ≥0) {τ H : ℝ}
    (hR : sparsity_height_conditions v T q q' τ H) :
    Le (twist_pair_by_transfer v T) (fiber_indicator_fiber_partition_decomposition ρ₀ fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2)
      (fiber_indicator_fiber_partition_decomposition ρ₀ T : approximation_data_field_sieve_construction w Γ) (ρ₀ * (2 * sqrt_three_tau_power_plus_tau_h τ H)) := by
  have h1 := smul_le_mono (main_lemma_bound_approximation_properties_and_discrepancy (w := w) v T (q := q) (q' := q') (fun j => j) T
    (fun e j => apply_sieve_equidistribution v e j) (fun _ _ => rfl) hR.1 hR.2.1 hR.2.2) ρ₀
  have h2 := le_approximate_triangle_y (le_approximate_triangle h1 (equal_implies_zero_approximation (y' := fiber_indicator_fiber_partition_decomposition ρ₀
    fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2) fun X _ => by
      simp only [approximation_data_field_sieve_construction.smul, fiber_indicator_y_eval, one_smul]))
    (equal_implies_zero_approximation (y' := fiber_indicator_fiber_partition_decomposition ρ₀ T) fun X _ => by simp only [approximation_data_field_sieve_construction.smul, fiber_indicator_y_eval, one_smul])
  simpa using h2

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q' α)] in
theorem eq_iff_eq_x (i : ℕ) (A B : ∀ α, ZMod (q α)) :
    restrict_zmod_family i A = restrict_zmod_family i B ↔ filter_truncation (some 0) i (lift A) = filter_truncation (some 0) i (lift B) := by
  have e : ∀ C : ∀ α, ZMod (q α), filter_truncation (some 0) i (lift C) = fun j => ((C (j.1, j.2.1)).val : ℤ) := by
    intro C
    funext j
    change binomial_power_matrix (0 : ℤ) (fun l => lift C (j.1, l)) j.2 = _
    rw [zero_index_identity]
    rfl
  rw [e, e]
  constructor
  · intro hAB
    funext j
    have : A (j.1, j.2.1) = B (j.1, j.2.1) := congrFun hAB j
    rw [this]
  · intro hAB
    funext j
    have := congrFun hAB j
    exact ZMod.val_injective _ (by exact_mod_cast this)

theorem combined_discrepancy_bound (v : option_int_type) (ρ₀ : ℝ≥0) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    {Θ : ℕ → Type} (h : ∀ i, (Φ × Fin (r + 1) → ℤ) → Θ i)
    (g : ∀ i, Θ i → Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ) (hg : ∀ i x, filter_truncation v i x = g i (h i x))
    {τ H : ℝ} (hR : sparsity_height_conditions v T q q' τ H) :
    Le (twist_pair_by_transfer v T) (mk_lifted_product_field (q' := q') v ρ₀ Y)
      (add (Z_F_property (fun i => fiber_indicator_fiber_partition_decomposition 1 fun γ => h i (T γ)) r) (fiber_indicator_fiber_partition_decomposition ρ₀ T) : approximation_data_field_sieve_construction w Γ)
      ((r + ρ₀) * (2 * sqrt_three_tau_power_plus_tau_h τ H)) := by
  have height_bound_bilinear : ∀ i, corner_distance_structure (w := w)
      (fiber_indicator_fiber_partition_decomposition 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => restrict_zmod_family i p.2)
      (fiber_indicator_fiber_partition_decomposition 1 fun p => filter_truncation (some 0) i (lift p.2)) 0 := fun i => equal_implies_zero_approximation fun X _ => by
    simp only [fiber_indicator_y_eval]
    rw [W_eq_of_mutual_equiv X _ _ fun a a' => eq_iff_eq_x i a.2 a'.2]
  have hC := distance_triangle (iterate_zero_approximation height_bound_bilinear r)
    (approximation_symmetry (main_decomposition_m r (some 0) fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => lift p.2))
  rw [add_zero] at hC
  have complexification_tensor_lift := corner_distance_structure.add (equal_implies_zero_approximation (y := lift_nonvanishing_to_product (q' := q') v Y) fun _ _ => rfl)
    (corner_distance_structure.add hC (equal_implies_zero_approximation (y := fiber_indicator_fiber_partition_decomposition ρ₀ fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2)
      fun _ _ => rfl))
  have hL2 : corner_distance_structure (add (lift_nonvanishing_to_product (q' := q') v Y) (add (make_filter_object r (some 0)
      fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => lift p.2) (fiber_indicator_fiber_partition_decomposition ρ₀ fun p => p.2)))
      (mk_lifted_product_field v ρ₀ Y) 0 := equal_implies_zero_approximation fun X _ => by
    simp only [add, approximation_data_field_sieve_construction.cycle_add, lift_nonvanishing_to_product, approximation_data_field_sieve_construction.preimage_2, pred_B, mk_lifted_product_field, lifted_mean_field, make_filter_object, filter_family_construction, fiber_indicator_y_eval]
    congr 2
    refine congrArg _ (funext fun i => ?_)
    exact W_eq_of_mutual_equiv X _ _ fun a a' => (eq_iff_eq_x i a.2 a'.2).symm
  have valuation_compat : corner_distance_structure (add (zero_2 : approximation_data_field_sieve_construction w Γ) (add (Z_F_property (fun i => fiber_indicator_fiber_partition_decomposition 1 fun γ => h i (T γ)) r) (fiber_indicator_fiber_partition_decomposition ρ₀ T)))
      (add (Z_F_property (fun i => fiber_indicator_fiber_partition_decomposition 1 fun γ => h i (T γ)) r) (fiber_indicator_fiber_partition_decomposition ρ₀ T)) 0 :=
    equal_implies_zero_approximation fun X _ => by simp [add, approximation_data_field_sieve_construction.cycle_add, zero_2]
  have hle := le_additivity (twist_lipschitz_bound v T Y) (le_additivity (factorized_bound_via_composition v T h g hg hR) (simple_discrepancy_bound v T ρ₀ hR))
  have := le_approximate_triangle_y (le_approximate_triangle hle (distance_triangle complexification_tensor_lift hL2)) valuation_compat
  exact le_monotone_in_delta this (le_of_eq (by ring))

end well_formed_decomposition_data

end spectral_character_approximation.sieve_equidistribution.approximation_properties_and_discrepancy
