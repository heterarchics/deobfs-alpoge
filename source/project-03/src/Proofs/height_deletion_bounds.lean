module
public import Proofs.siegel_lemma_height_bounds
public import Proofs.place_product_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem finite_mul_support_cons {m : ℕ} (y : Fin m → F) :
    (fun v : FinitePlace F => finite_place_sup_norm v (Fin.cons 1 y : Fin (m + 1) → F)).HasFiniteMulSupport := by
  have h : (fun v : FinitePlace F => finite_place_sup_norm v (Fin.cons 1 y : Fin (m + 1) → F)) =
      fun v => ⨆ i : Fin (m + 1), max (v ((Fin.cons 1 y : Fin (m + 1) → F) i)) 1 := by
    funext v
    apply le_antisymm
    · exact ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _
    · exact ciSup_le fun i => max_le (Finite.le_ciSup_of_le i le_rfl) (finite_place_max_ge_one v y)
  rw [h]
  refine Function.HasFiniteMulSupport.iSup fun i => ?_
  rcases eq_or_ne ((Fin.cons 1 y : Fin (m + 1) → F) i) 0 with h0 | h0
  · simp only [h0, map_zero]
    have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    simp only [this]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

theorem height_comparison_all_places {m k : ℕ} (l : Fin m → F) (α : Fin k → F)
    (hI : ∀ w : InfinitePlace F,
      infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 l : Fin (m + 1) → F) ≤ infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 α : Fin (k + 1) → F))
    (hF : ∀ v : FinitePlace F,
      finite_place_sup_norm v (Fin.cons 1 l : Fin (m + 1) → F) ≤ finite_place_sup_norm v (Fin.cons 1 α : Fin (k + 1) → F)) :
    height_with_unity_prepended l ≤ height_with_unity_prepended α := by
  have hR : height_product_height_and_lattice_definitions (Fin.cons 1 l : Fin (m + 1) → F) ≤ height_product_height_and_lattice_definitions (Fin.cons 1 α : Fin (k + 1) → F) := by
    unfold height_product_height_and_lattice_definitions
    refine mul_le_mul ?_ ?_ ?_ ?_
    · exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (zero_le_one.trans (infinite_place_max_ge_one w l)) _)
        (fun w _ => pow_le_pow_left₀ (zero_le_one.trans (infinite_place_max_ge_one w l)) (hI w) _)
    · exact finprod_le_finprod₀ (finite_mul_support_cons l)
        (fun v => zero_le_one.trans (finite_place_max_ge_one v l))
        (finite_mul_support_cons α) hF
    · exact finprod_nonneg fun v => zero_le_one.trans (finite_place_max_ge_one v l)
    · exact Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (infinite_place_max_ge_one w α)) _
  unfold height_with_unity_prepended degree_weight_finsupp
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le (house_cons_one_ge_one l)) hR) (Nat.cast_nonneg _)

theorem sup_removal_inequality (f : F → ℝ) (h1 : f 1 = 1) (hm : f (-1) ≤ 1) (h0 : f 0 ≤ 1)
    {n : ℕ} (α : Fin n → F) (i : Fin n) :
    ⨆ k : Fin (n + 1 + 1), f ((Fin.cons 1 (lift_vector α i.succ) : Fin (n + 1 + 1) → F) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) := by
  classical
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → F) k)).bddAbove
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) :=
    le_ciSup_of_le hb 0 (by simp [h1])
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · simpa [h1] using house_one_le_one_house_function_and_theta_polynomials
  · refine Fin.cases ?_ (fun j => ?_) k'
    · exact le_ciSup_of_le hb i.succ (by simp [lift_vector])
    · by_cases hj : j = i
      · subst hj
        simpa [lift_vector] using hm.trans house_one_le_one_house_function_and_theta_polynomials
      · simpa [lift_vector, Pi.single_apply, hj] using h0.trans house_one_le_one_house_function_and_theta_polynomials

theorem monoid_hom_neg_one_le_one {G : Type*} [FunLike G F ℝ] [MonoidWithZeroHomClass G F ℝ]
    [NonnegHomClass G F ℝ] (g : G) : g (-1) ≤ 1 := by
  have h : g (-1) * g (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  nlinarith [apply_nonneg g (-1 : F)]

theorem height_deletion_monotone {n : ℕ} (α : Fin n → F) (i : Fin n) :
    height_with_unity_prepended (lift_vector α i.succ) ≤ height_with_unity_prepended α := by
  refine height_comparison_all_places _ _ (fun w => ?_) (fun v => ?_)
  · exact sup_removal_inequality (fun y => w y) (by simp) (monoid_hom_neg_one_le_one w) (by simp) α i
  · exact sup_removal_inequality (fun y => v y) (by simp) (monoid_hom_neg_one_le_one v) (by simp) α i

theorem height_bounds_height_and_lattice_definitions_2 {n : ℕ} (α : Fin n → F) : sup_height_over_rows (lift_vector α) ≤ height_with_unity_prepended α := by
  unfold sup_height_over_rows
  refine ciSup_le fun r => ?_
  refine Fin.cases ?_ (fun i => ?_) r
  · have h0 : lift_vector α 0 = Pi.single 0 1 := by simp [lift_vector]
    rw [h0, height_singleton_formula]
    exact nonneg_quantity α
  · exact height_deletion_monotone α i

theorem height_bounds_height_and_lattice_definitions_3 {n : ℕ} (α : Fin n → F) : simplified_place_product_bound (lift_vector α) ≤ height_bound_alpha α := by
  unfold simplified_place_product_bound height_bound_alpha
  linarith [height_bounds_height_and_lattice_definitions_2 α]

theorem deletion_linear_independent {n : ℕ} (α : Fin n → F) :
    LinearIndependent F (fun i => lift_vector α (id i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ r, c r * lift_vector α r k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [id, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hs : ∀ j : Fin n, c j.succ = 0 := by
    intro j
    have h := key j.succ
    rw [Fin.sum_univ_succ] at h
    simpa [lift_vector, Pi.single_apply] using h
  have h0 : c 0 = 0 := by
    have h := key 0
    rw [Fin.sum_univ_succ] at h
    simpa [lift_vector, hs] using h
  intro r
  exact Fin.cases h0 hs r

theorem dual_basis_sum_zero_index (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (lift_vector α 0 j) * (round_scaled_embeddings σ α q j : ℂ) =
      (q : ℂ) := by
  rw [Fin.sum_univ_succ]
  simp [lift_vector, round_scaled_embeddings]

theorem dual_basis_sum_succ_index (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) (i : Fin n) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (lift_vector α i.succ j) * (round_scaled_embeddings σ α q j : ℂ) =
      (((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)) : ℝ) : ℂ) := by
  classical
  rw [Fin.sum_univ_succ]
  have hs : ∑ j : Fin n, (Complex.ofRealHom.comp σ) (lift_vector α i.succ j.succ) *
      (round_scaled_embeddings σ α q j.succ : ℂ) = -(round ((q : ℝ) * σ (α i)) : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [lift_vector, round_scaled_embeddings]
    · intro j _ hj
      simp [lift_vector, Pi.single_apply, hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hs]
  push_cast [lift_vector, round_scaled_embeddings, Fin.cons_zero, Fin.cons_succ, RingHom.comp_apply, Complex.ofRealHom_eq_coe]
  ring

theorem product_norm_identity (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (lift_vector α (id i) j) *
        (round_scaled_embeddings σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, distance_to_round (q * σ (α i)) := by
  rw [Fin.prod_univ_succ]
  simp only [id]
  rw [dual_basis_sum_zero_index, Complex.norm_intCast]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [dual_basis_sum_succ_index, Complex.norm_real, Real.norm_eq_abs, distance_to_round]

theorem main_result_72 : siegel_lemma_statement_height_and_lattice_definitions := fun _ _ _ _ α σ q =>
  ⟨deletion_linear_independent α, height_bounds_height_and_lattice_definitions_3 α, product_norm_identity σ α q⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
