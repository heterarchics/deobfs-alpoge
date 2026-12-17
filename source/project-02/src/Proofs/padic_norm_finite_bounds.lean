import Proofs.derivation_height_bundle

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle

open NumberField Matrix bounded_height_framework.V bounded_height_framework.V.adelic_transcendence_setup.weighted_family
open Fintype (card)

namespace matrix_height_transfer

variable {F : Type} [Field F] [NumberField F]

lemma norm_sum_le_sup {α : Type} (w : FinitePlace F) (s : Finset α) (f : α → F) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, w (f i) ≤ r) : w (∑ i ∈ s, f i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w.add_le _ _).trans (max_le (h _ (by simp)) (ih fun j hj => h j (by simp [hj])))

lemma finite_place_sum_lt_one {α : Type} (w : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ i ∈ s, w (f i) < 1) : w (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w.add_le _ _).trans_lt (max_lt (h _ (by simp)) (ih fun j hj => h j (by simp [hj])))

lemma fraction_representation_well_defined_quadratic_adjoin_valuation {Φ τ : Type} [Fintype Φ] [Fintype τ] (N : ℕ) (x : F) (hx : x ≠ 0) (ℓ : τ → F) (m : Φ → τ → ℚ)
    (e : Matrix τ τ ℚ) (γ : Φ → F) (hγ : ∀ b, ℓ b = ∑ φ, γ φ * (m φ b : F)) (a : τ) :
    ((N : F) * ∑ b, (e a b : F) * (x * ℓ b)) / x = ∑ φ, (N : F) * γ φ * ((e *ᵥ m φ) a : ℚ) := by
  have hM : ∀ φ, (((e *ᵥ m φ) a : ℚ) : F) = ∑ b, (e a b : F) * (m φ b : F) := fun φ => by
    rw [show (e *ᵥ m φ) a = ∑ b, e a b * m φ b from rfl, Rat.cast_sum]
    simp only [Rat.cast_mul]
  calc ((N : F) * ∑ b, (e a b : F) * (x * ℓ b)) / x = ∑ b, (N : F) * (e a b : F) * ℓ b := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => by rw [div_eq_iff hx]; ring
    _ = ∑ b, ∑ φ, (N : F) * (e a b : F) * (γ φ * (m φ b : F)) :=
        Finset.sum_congr rfl fun b _ => by rw [hγ b, Finset.mul_sum]
    _ = ∑ φ, (N : F) * γ φ * ((e *ᵥ m φ) a : ℚ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [hM φ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

lemma nat_le_exp_padic_norm_finite_place_bounds (n : ℕ) : (n : ℝ) ≤ Real.exp n := by
  linarith [Real.add_one_le_exp (n : ℝ)]

lemma padic_power_le_one {w : FinitePlace F} {q : Nat.Primes} {n : ℕ}
    (hw : ∀ x : ℚ, w (x : F) = ((padicNorm q x : ℚ) : ℝ) ^ n) {x : ℚ} (hx : padicNorm q x ≤ 1) :
    w (x : F) ≤ 1 := by
  rw [hw]
  exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg x) (by exact_mod_cast hx)

lemma padic_prime_determined_by_place {w : FinitePlace F} {q q' : Nat.Primes} {n : ℕ}
    (hw : ∀ x : ℚ, w (x : F) = ((padicNorm q' x : ℚ) : ℝ) ^ n) (hq : w ((q : ℕ) : F) < 1) : q' = q := by
  haveI := Fact.mk q'.2
  have h := hw ((q : ℕ) : ℚ)
  rw [Rat.cast_natCast] at h
  rw [h] at hq
  have hlt : padicNorm (q' : ℕ) ((q : ℕ) : ℚ) < 1 := by
    by_contra independent_on_Z
    have h1 : padicNorm (q' : ℕ) ((q : ℕ) : ℚ) = 1 :=
      le_antisymm (by exact_mod_cast padicNorm.of_nat (p := (q' : ℕ)) (q : ℕ)) (not_lt.1 independent_on_Z)
    rw [h1] at hq
    simp at hq
  rw [padicNorm.nat_lt_one_iff] at hlt
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q'.2 q.2).1 hlt)

lemma padic_val_zero_iff_unit {q : Nat.Primes} {x : ℚ} (hx : x ≠ 0) (h : padicNorm q x = 1) :
    padicValRat q x = 0 := by
  haveI := Fact.mk q.2
  rw [padicNorm.eq_zpow_of_nonzero hx] at h
  have hq : (1 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  exact neg_eq_zero.1 ((zpow_eq_one_iff_right₀ (by positivity) hq.ne').1 h)

end matrix_height_transfer

open matrix_height_transfer in
theorem matrix_height_implication_height_conjecture_bundle_2 : matrix_height_implication_height_conjecture_bundle_3 := by
  intro hP F ι Φ τ _ _ _ _ _ N E Λ x ℓ f m e hN hx hf hE degree_bound_eq_2 exp_nilpotent_intertiner
  obtain ⟨homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hloc⟩ := degree_bound_eq_2
  obtain ⟨h_perturbation, perturbation_weight, hw, -⟩ := hP F
  refine ⟨fun v a l => ?_, fun q => ?_⟩
  · dsimp only
    obtain ⟨γ, hγ, scaled_norm_sq_le⟩ := (exp_nilpotent_intertiner l).1 v
    rw [fraction_representation_well_defined_quadratic_adjoin_valuation N (x l) (hx l) (ℓ l) m e γ hγ a]
    have log_height_bound : ∀ φ, v ((N : F) * γ φ * ((e *ᵥ m φ) a : ℚ)) ≤ N * N * Real.exp Λ := fun φ => by
      rw [map_mul, map_mul, InfinitePlace.map_natCast, InfinitePlace.map_ratCast, ← Rat.norm_cast_real,
        Real.norm_eq_abs]
      gcongr
      exacts [scaled_norm_sq_le φ, homogeneous_poly_eval_bound_galois_valuation_analytic_structure φ a]
    calc v (∑ φ, (N : F) * γ φ * ((e *ᵥ m φ) a : ℚ))
        ≤ ∑ φ, v ((N : F) * γ φ * ((e *ᵥ m φ) a : ℚ)) := v.1.sum_le _ _
      _ ≤ ∑ _φ : Φ, (N : ℝ) * N * Real.exp Λ := Finset.sum_le_sum fun φ _ => log_height_bound φ
      _ = card Φ * (N * N * Real.exp Λ) := by simp
      _ ≤ Real.exp (card Φ) * (Real.exp N * Real.exp N * Real.exp Λ) := by
        gcongr <;> exact nat_le_exp_padic_norm_finite_place_bounds _
      _ = Real.exp (Λ + 2 * N + card Φ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · obtain ⟨ρ, jacobian_criterion_eq_ghost, h_rho_le_q, h_eval_bound_5⟩ := hloc q
    refine ⟨ρ, h_rho_le_q, fun w hwq l => ?_⟩
    dsimp only
    obtain ⟨γ, hγ, h_sq_norm_le⟩ := (exp_nilpotent_intertiner l).2 w
    obtain ⟨hn, hwr, -, -⟩ := hw w
    have hqw := padic_prime_determined_by_place hwr hwq
    subst hqw
    have log_height_rational_bound : ∀ r : ℚ, padicNorm (h_perturbation w) r ≤ 1 → w (r : F) ≤ 1 := fun r hr => padic_power_le_one hwr hr
    have hint : ∀ z : ℤ, w (z : F) ≤ 1 := fun z => by
      simpa using log_height_rational_bound z (padicNorm.of_int z)
    by_cases h_q_exists_10 : h_perturbation w ∈ E
    · refine ⟨0, by simp, fun _ => by simp, fun a => ?_⟩
      rw [fraction_representation_well_defined_quadratic_adjoin_valuation N (x l) (hx l) (ℓ l) m e γ (fun b => (hγ b)) a, jacobian_criterion_eq_ghost h_q_exists_10]
      simp only [Pi.zero_apply, Rat.cast_zero, mul_zero, zero_mul, sub_zero]
      refine norm_sum_le_sup w _ _ zero_le_one fun φ _ => ?_
      rw [map_mul]
      refine mul_le_one₀ (h_sq_norm_le φ).1 (by positivity) (log_height_rational_bound _ ?_)
      simpa [jacobian_criterion_eq_ghost h_q_exists_10] using h_eval_bound_5 φ a
    · set c : F := ∑ φ, (N : F) * γ φ * (padicValRat (h_perturbation w) (f φ) : F) with hc
      have hN1 : w (N : F) = 1 := by
        have h := hwr (N : ℚ)
        rw [Rat.cast_natCast] at h
        haveI := Fact.mk (h_perturbation w).2
        have : padicNorm (h_perturbation w : ℕ) (N : ℚ) = 1 :=
          (padicNorm.nat_eq_one_iff N).2 fun hd => h_q_exists_10 (hE (h_perturbation w) hd)
        rw [h, this]; simp
      refine ⟨c, ?_, fun hxl => ?_, fun a => ?_⟩
      · refine norm_sum_le_sup w _ _ zero_le_one fun φ _ => ?_
        rw [map_mul]
        exact mul_le_one₀ (h_sq_norm_le φ).1 (by positivity) (hint _)
      · refine finite_place_sum_lt_one w _ _ fun φ _ => ?_
        rcases (h_sq_norm_le φ).2 hN1 hxl with h1 | h1
        · have h2 : padicNorm (h_perturbation w) (f φ) = 1 := by
            have h3 := hwr (f φ)
            rw [h1] at h3
            have h4 := (pow_eq_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg (f φ)) hn.ne').1 h3.symm
            exact_mod_cast h4
          rw [padic_val_zero_iff_unit (hf φ) h2]
          simp
        · rw [map_mul, map_mul, hN1, one_mul]
          calc w (γ φ) * w (padicValRat (h_perturbation w) (f φ) : F) ≤ w (γ φ) * 1 := by gcongr; exact hint _
            _ < 1 := by rwa [mul_one]
      · rw [fraction_representation_well_defined_quadratic_adjoin_valuation N (x l) (hx l) (ℓ l) m e γ (fun b => (hγ b)) a, hc, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine norm_sum_le_sup w _ _ zero_le_one fun φ _ => ?_
        have h5 : (N : F) * γ φ * (((e *ᵥ m φ) a : ℚ) : F) - (N : F) * γ φ * (padicValRat (h_perturbation w) (f φ) : F) *
            (ρ a : F) = (N : F) * γ φ * (((e *ᵥ m φ) a - padicValRat (h_perturbation w) (f φ) * ρ a : ℚ) : F) := by
          push_cast; ring
        rw [h5, map_mul]
        exact mul_le_one₀ (h_sq_norm_le φ).1 (by positivity) (log_height_rational_bound _ (h_eval_bound_5 φ a))

end bounded_height_framework.height_conjecture_bundle
