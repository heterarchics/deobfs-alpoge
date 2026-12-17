import Proofs.height_product_formulation
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem infinite_place_weight_pos (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infinite_place_sup_norm_height_and_lattice_definitions w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi')
    (le_ciSup (Finite.bddAbove_range fun j => w (x j)) i)

private theorem finite_place_weight_pos (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finite_place_sup_norm v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi')
    (le_ciSup (Finite.bddAbove_range fun j => v (x j)) i)

private theorem finitary_prod_pos {f : FinitePlace K → ℝ} (h : ∀ v, 0 < f v) :
    0 < ∏ᶠ v, f v := by
  by_cases hf : Function.HasFiniteMulSupport f
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_pos fun v _ => h v
  · rw [finprod_of_infinite_mulSupport hf]
    exact one_pos

private theorem height_pos_height_and_lattice_definitions_3 {y : Fin n → K} (hy : y ≠ 0) : 0 < height_product_height_and_lattice_definitions y :=
  mul_pos (Finset.prod_pos fun w _ => pow_pos (infinite_place_weight_pos w hy) _)
    (finitary_prod_pos fun v => finite_place_weight_pos v hy)

private theorem finite_place_sum_bound_height_and_lattice_definitions_3 (v : FinitePlace K) {ι : Type} (s : Finset ι) (f : ι → K)
    {M : ℝ} (hM : 0 ≤ M) : (∀ i ∈ s, v (f i) ≤ M) → v (∑ i ∈ s, f i) ≤ M := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using hM
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

omit [NumberField K] in
private theorem tail_nonzero (hn : 1 ≤ n) {x : Fin (n + 1) → K} (hx : no_proper_subsum_vanishes x) :
    (fun j : Fin n => x j.succ) ≠ 0 := by
  intro h
  have kernel_nonzero : ({(⟨0, hn⟩ : Fin n).succ} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro hu
    have h0 : (0 : Fin (n + 1)) ∈ ({(⟨0, hn⟩ : Fin n).succ} : Finset (Fin (n + 1))) := by
      rw [hu]
      exact Finset.mem_univ _
    exact Fin.succ_ne_zero _ (Finset.mem_singleton.mp h0).symm
  have h1 := hx {(⟨0, hn⟩ : Fin n).succ} (Finset.singleton_nonempty _) kernel_nonzero
  rw [Finset.sum_singleton] at h1
  exact h1 (congrFun h ⟨0, hn⟩)

theorem height_drop_coordinate_bound_polynomial_system_degree_bounds : height_drop_coordinate_bound_height_and_lattice_definitions := by
  intro K _ _ n hn x hs hx
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hy0 : (fun j : Fin n => x j.succ) ≠ 0 := tail_nonzero hn hx
  have h_nonempty_3 : x ≠ 0 := fun h => hy0 (by funext j; simp [h])
  have hx0 : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hd : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hI1 : ∀ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (fun j : Fin n => x j.succ) ≤ infinite_place_sup_norm_height_and_lattice_definitions w x := by
    intro w
    simp only [infinite_place_sup_norm_height_and_lattice_definitions]
    exact ciSup_le fun j => le_ciSup (Finite.bddAbove_range fun i => w (x i)) j.succ
  have hI2 : ∀ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ≤ n * infinite_place_sup_norm_height_and_lattice_definitions w (fun j : Fin n => x j.succ) := by
    intro w
    simp only [infinite_place_sup_norm_height_and_lattice_definitions]
    have hb := Finite.bddAbove_range fun j : Fin n => w (x j.succ)
    have h0 : 0 ≤ ⨆ j : Fin n, w (x j.succ) := le_ciSup_of_le hb ⟨0, hn⟩ (w.1.nonneg _)
    refine ciSup_le fun i => ?_
    induction i using Fin.cases with
    | zero =>
      rw [hx0, show w (-∑ j : Fin n, x j.succ) = w (∑ j : Fin n, x j.succ) from w.1.map_neg _]
      calc w (∑ j : Fin n, x j.succ) ≤ ∑ j : Fin n, w (x j.succ) := w.1.sum_le _ _
        _ ≤ ∑ _j : Fin n, ⨆ j : Fin n, w (x j.succ) :=
          Finset.sum_le_sum fun j _ => le_ciSup hb j
        _ = n * ⨆ j : Fin n, w (x j.succ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    | succ j =>
      exact (le_ciSup hb j).trans (le_mul_of_one_le_left h0 (by exact_mod_cast hn))
  have hF : ∀ v : FinitePlace K, finite_place_sup_norm v x = finite_place_sup_norm v (fun j : Fin n => x j.succ) := by
    intro v
    simp only [finite_place_sup_norm]
    have hb := Finite.bddAbove_range fun j : Fin n => v (x j.succ)
    have h0 : 0 ≤ ⨆ j : Fin n, v (x j.succ) := le_ciSup_of_le hb ⟨0, hn⟩ (v.1.nonneg _)
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      induction i using Fin.cases with
      | zero =>
        rw [hx0, show v (-∑ j : Fin n, x j.succ) = v (∑ j : Fin n, x j.succ) from v.1.map_neg _]
        exact finite_place_sum_bound_height_and_lattice_definitions_3 v _ _ h0 fun j _ => le_ciSup hb j
      | succ j => exact le_ciSup hb j
    · exact ciSup_le fun j => le_ciSup (Finite.bddAbove_range fun i => v (x i)) j.succ
  have hP1 : ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (fun j : Fin n => x j.succ) ^ w.mult ≤
      ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_place_weight_pos w hy0).le _)
      (fun w _ => pow_le_pow_left₀ (infinite_place_weight_pos w hy0).le (hI1 w) _)
  have hP2 : ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult ≤
      (n : ℝ) ^ Module.finrank ℚ K * ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (fun j : Fin n => x
          j.succ) ^ w.mult := by
    calc ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult
        ≤ ∏ w : InfinitePlace K, ((n : ℝ) * infinite_place_sup_norm_height_and_lattice_definitions w (fun j : Fin n => x j.succ)) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_place_weight_pos w h_nonempty_3).le _)
            (fun w _ => pow_le_pow_left₀ (infinite_place_weight_pos w h_nonempty_3).le (hI2 w) _)
      _ = _ := by
          simp only [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have pair_weight_measure_pos : 0 < ∏ᶠ v : FinitePlace K, finite_place_sup_norm v (fun j : Fin n => x j.succ) :=
    finitary_prod_pos fun v => finite_place_weight_pos v hy0
  have hR : height_product_height_and_lattice_definitions x = (∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) *
      ∏ᶠ v : FinitePlace K, finite_place_sup_norm v (fun j : Fin n => x j.succ) := by
    unfold height_product_height_and_lattice_definitions
    rw [finprod_congr hF]
  have r_eq_aeval_ratio : height_product_height_and_lattice_definitions (fun j : Fin n => x j.succ) =
      (∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (fun j : Fin n => x j.succ) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finite_place_sup_norm v (fun j : Fin n => x j.succ) := rfl
  have h_height_pos_2 := height_pos_height_and_lattice_definitions_3 hy0
  have le_of_eq_translate : height_product_height_and_lattice_definitions (fun j : Fin n => x j.succ) ≤ height_product_height_and_lattice_definitions x := by
    rw [hR, r_eq_aeval_ratio]
    exact mul_le_mul_of_nonneg_right hP1 pair_weight_measure_pos.le
  have le_of_eq_negate_translate : height_product_height_and_lattice_definitions x ≤ (n : ℝ) ^ Module.finrank ℚ K * height_product_height_and_lattice_definitions (fun j : Fin n => x j.succ) := by
    rw [hR, r_eq_aeval_ratio, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hP2 pair_weight_measure_pos.le
  constructor
  · unfold degree_weight_finsupp
    exact div_le_div_of_nonneg_right (Real.log_le_log h_height_pos_2 le_of_eq_translate) hd.le
  · unfold degree_weight_finsupp
    have nonvanishing_log_representation : Real.log (height_product_height_and_lattice_definitions x) ≤
        (Module.finrank ℚ K : ℝ) * Real.log n + Real.log (height_product_height_and_lattice_definitions (fun j : Fin n => x j.succ)) := by
      calc Real.log (height_product_height_and_lattice_definitions x)
          ≤ Real.log ((n : ℝ) ^ Module.finrank ℚ K * height_product_height_and_lattice_definitions (fun j : Fin n => x j.succ)) :=
            Real.log_le_log (h_height_pos_2.trans_le le_of_eq_translate) le_of_eq_negate_translate
        _ = _ := by rw [Real.log_mul (pow_pos hn' _).ne' h_height_pos_2.ne', Real.log_pow]
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
