module

public import Proofs.row_operation_weight_decomp
public import Proofs.cone_update_independence
public import Proofs.upper_triangular_shear

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

open Classical in
theorem one_point_weighted_sum_evaluation_identity {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (z : Fin k → W.M.F) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') (hz : ∀ v, z v = x (c v)) (u : ℤ) :
    one_point_weighted_sum_probabilistic_independence_bounds p c z u = fibonacci_map_zmod_p p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (one_point_elim_weight x)
      ((u : ZMod p) : OnePoint (ZMod p)) := by
  have h_injective_14 : Function.Injective (algebraMap (ZMod p) (positive_valuation_set p)) := (algebraMap (ZMod p) (positive_valuation_set p)).injective
  have hcast : ∀ n : ℤ, proportional_entries_from (K := positive_valuation_set p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : positive_valuation_set p) : OnePoint (positive_valuation_set p)) := by
    intro n
    simp [proportional_entries_from, map_intCast]
  unfold one_point_weighted_sum_probabilistic_independence_bounds fibonacci_map_zmod_p
  rw [hcast u]
  have hN : (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))).map (proportional_entries_from (K := positive_valuation_set p) p) =
      Finset.univ.image fun v => ((c v : positive_valuation_set p) : OnePoint (positive_valuation_set p)) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply sum_congr_probabilistic_independence_bounds
  intro v boolean_component_weight
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 boolean_component_weight
  have hex : ∃ i', ((c i' : positive_valuation_set p) : OnePoint (positive_valuation_set p)) = ((c i : positive_valuation_set p) : OnePoint (positive_valuation_set p)) := ⟨i, rfl⟩
  rw [dite_cond_eq_true (eq_true hex)]
  have hi : hex.choose = i := by
    apply hc
    have h2 : ((c hex.choose : positive_valuation_set p)) = (c i : positive_valuation_set p) := OnePoint.coe_injective hex.choose_spec
    apply h_injective_14
    simpa [map_intCast] using h2
  rw [hi, hz i]
  have hinv : Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) ((c i : positive_valuation_set p) : OnePoint (positive_valuation_set p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (proportional_entries_from (K := positive_valuation_set p) p).injective _
  simp only [hinv, one_point_elim_weight, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem dist_bound_with_transvections (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {T poly_bounded_at e₁ e : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    (j : σ₁) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (const_coeff_one : 1 ≤ poly_bounded_at) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) {k : ℕ}
    (hk : 3 ≤ k) (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ poly_bounded_at ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ n)) (hE : proper_analytic_action_data fun ω α => E α ω) (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.A.M.F)
    (almost_every : ∀ v, dist (w.A.field_map P (z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : ℤ) (x : w.A.M.F)
    (hx : dist (w.A.field_map P x) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (u : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => w.A.field_map P (z v)) u) (w.A.field_map P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * poly_bounded_at * T + k * e := by
  classical
  have := (w.core P).dense
  have transition_matrix_existence : 0 < k := by omega
  set x' : ℤ → (w.core P).W'.M.F := cone_construction_additive_combinatorics_sieve (w.sys P h7) n b E none (some (.inr j)) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have infty_not_in_good_set : OnePoint.infty ∉ N := by
    simp [hN]
  have one_le_inv_2 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → 1 ≤ μ := by
    intro m μ hd
    by_cases h0 : b none m μ = 0
    · have h1 : b (some (.inr j)) m μ ≠ 0 := by
        intro h1
        apply hd
        simp [h0, h1]
      exact (hsupp _ m μ h1).1.le
    · exact (hsupp _ m μ h0).1.le
  have hw := main_theorem_with_constraints (w.sys P h7) j b N w.implies_cohomological_bound_hypotheses_3 hT hn hcard hb b_le_approximation hsupp hint infty_not_in_good_set (hNcard ▸ hk)
    (lo := 1) (hi := poly_bounded_at) (fun m μ hd => ⟨⟨one_le_inv_2 m μ hd, (sieve_nonzero_cond m μ hd).1⟩, by rw [hNcard]; exact (sieve_nonzero_cond m μ hd).2.1,
      (sieve_nonzero_cond m μ hd).2.2⟩) one_pos const_coeff_one le_rfl E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, hw_remainder⟩ := hw
  have h_injective_14 : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have g_lt_encard : ∀ s : ℤ, w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).core_morphism_map (x' s) := by
    intro s
    rw [main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve w P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (almost_every ⟨0, transition_matrix_existence⟩)
  have e1 : dist (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => w.A.field_map P (z v)) u)
      (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => (w.core P).core_morphism_map (x' (c v))) u) ≤ k * e₁ := by
    unfold one_point_weighted_sum_probabilistic_independence_bounds
    refine (sum_dist_le_sum_dist _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v boolean_component_weight
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 boolean_component_weight
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← g_lt_encard]
          exact almost_every _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => (w.core P).core_morphism_map (x' (c v))) u)
      ((w.core P).core_morphism_map ((k : ℝ≥0) • x' u)) ≤ 2 * poly_bounded_at * T := by
    rw [← map_commutes_with_construction_probabilistic_independence_bounds (w.core P) c h_injective_14, (w.core P).core_map_is_isometry.dist_eq,
      one_point_weighted_sum_evaluation_identity c hc (fun v => x' (c v)) x' hcong (fun v => rfl) u]
    have h := hw_remainder u
    rwa [hNcard] at h
  have g_inverse_lipschitz : dist ((w.core P).core_morphism_map ((k : ℝ≥0) • x' u)) (w.A.field_map P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).core_morphism_map ((k : ℝ≥0) • x' u) = (k : ℝ≥0) • (w.core P).core_morphism_map (x' u) := by
      simp only [Core.core_morphism_map]
      exact finite_strict_complete_distance.map_preserves_smul _ _ _ _
    rw [hi, matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal, dist_comm, ← g_lt_encard]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => w.A.field_map P (z v)) u) (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => (w.core P).core_morphism_map (x' (c v))) u) +
        dist (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => (w.core P).core_morphism_map (x' (c v))) u) ((w.core P).core_morphism_map ((k : ℝ≥0) • x' u)) +
        dist ((w.core P).core_morphism_map ((k : ℝ≥0) • x' u)) (w.A.field_map P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * poly_bounded_at * T + k * e := by linarith

end additive_combinatorics_sieve
