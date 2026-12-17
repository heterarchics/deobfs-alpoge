module
public import Proofs.height_lattice_reduction

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem abs_coord_le_max_norm {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ sup_norm_integer_vector x :=
  Finite.le_ciSup_of_le (f := fun j => |(x j : ℝ)|) i le_rfl

private theorem max_norm_ge_one_nonzero {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) : 1 ≤ sup_norm_integer_vector x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x j : ℝ)| := by
    have : (1 : ℤ) ≤ |x j| := Int.one_le_abs hj
    exact_mod_cast this
  exact h1.trans (abs_coord_le_max_norm x j)

private theorem n_times_max_norm_ge_one {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) :
    1 ≤ (n : ℝ) * sup_norm_integer_vector x := by
  obtain ⟨j, _⟩ := Function.ne_iff.mp hx
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Fin.pos j).ne')
  exact one_le_mul_of_one_le_of_one_le hn (max_norm_ge_one_nonzero hx)

private theorem infinite_place_norm_nonneg {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) : 0 ≤ infinite_place_sup_norm_height_and_lattice_definitions w y :=
  Real.iSup_nonneg fun i => apply_nonneg w (y i)

private theorem finite_place_max_nonneg_minkowski_bound_3 {m : ℕ} (v : FinitePlace K) (y : Fin m → K) : 0 ≤ finite_place_sup_norm v y :=
  Real.iSup_nonneg fun i => apply_nonneg v (y i)

private theorem infinite_place_max_ge_one {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) :
    1 ≤ infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp)

private theorem finite_place_max_ge_one {m : ℕ} (v : FinitePlace K) (y : Fin m → K) :
    1 ≤ finite_place_sup_norm v (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp)

private theorem infinite_place_coord_le_max_height_and_lattice_definitions {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) (i : Fin m) :
    w (y i) ≤ infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun j => w ((Fin.cons 1 y : Fin (m + 1) → K) j)) i.succ
    (by rw [Fin.cons_succ])

private theorem finite_place_coord_le_max_height_and_lattice_definitions {m : ℕ} (v : FinitePlace K) (y : Fin m → K) (i : Fin m) :
    v (y i) ≤ finite_place_sup_norm v (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun j => v ((Fin.cons 1 y : Fin (m + 1) → K) j)) i.succ
    (by rw [Fin.cons_succ])

private theorem infinite_place_linear_comb_bound {n : ℕ} (w : InfinitePlace K) (α : Fin n → K) {x : Fin n → ℤ}
    (hx : x ≠ 0) :
    infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      (n * sup_norm_integer_vector x) * infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hc := n_times_max_norm_ge_one hx
  have hM := infinite_place_max_ge_one w α
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, map_one]
    exact one_le_mul_of_one_le_of_one_le hc hM
  · simp only [Fin.cons_succ, Matrix.cons_val_fin_one]
    calc w (∑ i, α i * (x i : K)) ≤ ∑ i, w (α i * (x i : K)) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin n, infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 α : Fin (n + 1) → K) * sup_norm_integer_vector x := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_mul, InfinitePlace.map_intCast, Int.norm_eq_abs]
        exact mul_le_mul (infinite_place_coord_le_max_height_and_lattice_definitions w α i) (abs_coord_le_max_norm x i) (abs_nonneg _)
          (infinite_place_norm_nonneg _ _)
      _ = (n * sup_norm_integer_vector x) * infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 α : Fin (n + 1) → K) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem finite_place_linear_comb_bound {n : ℕ} (v : FinitePlace K) (α : Fin n → K) (x : Fin n → ℤ) :
    finite_place_sup_norm v (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → K) := by
  have boolean_component_weight : IsNonarchimedean (v : K → ℝ) := fun a b => FinitePlace.add_le v a b
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, map_one]
    exact finite_place_max_ge_one v α
  · simp only [Fin.cons_succ, Matrix.cons_val_fin_one]
    refine (IsNonarchimedean.apply_sum_univ_le boolean_component_weight).trans (Real.iSup_le (fun i => ?_)
      (finite_place_max_nonneg_minkowski_bound_3 _ _))
    have hxi : v ((x i : ℤ) : K) ≤ 1 :=
      IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v) (fun a => map_neg_eq_map v a) boolean_component_weight
    rw [map_mul]
    calc v (α i) * v ((x i : ℤ) : K) ≤ v (α i) * 1 :=
          mul_le_mul_of_nonneg_left hxi (apply_nonneg v _)
      _ ≤ finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → K) := by
        rw [mul_one]
        exact finite_place_coord_le_max_height_and_lattice_definitions v α i

private theorem finite_place_max_finite_mul_support {m : ℕ} (y : Fin m → K) :
    (fun v : FinitePlace K => finite_place_sup_norm v (Fin.cons 1 y : Fin (m + 1) → K)).HasFiniteMulSupport := by
  have h : (fun v : FinitePlace K => finite_place_sup_norm v (Fin.cons 1 y : Fin (m + 1) → K)) =
      fun v => ⨆ i : Fin (m + 1), max (v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 1 := by
    funext v
    apply le_antisymm
    · exact ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _
    · exact ciSup_le fun i => max_le (Finite.le_ciSup_of_le i le_rfl) (finite_place_max_ge_one v y)
  rw [h]
  refine Function.HasFiniteMulSupport.iSup fun i => ?_
  rcases eq_or_ne ((Fin.cons 1 y : Fin (m + 1) → K) i) 0 with h0 | h0
  · simp only [h0, map_zero]
    have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    simp only [this]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

private theorem height_positive_height_and_lattice_definitions {m : ℕ} (y : Fin m → K) :
    0 < height_product_height_and_lattice_definitions (Fin.cons 1 y : Fin (m + 1) → K) := by
  unfold height_product_height_and_lattice_definitions
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos ?_ _) ?_
  · exact lt_of_lt_of_le zero_lt_one (infinite_place_max_ge_one w y)
  · exact lt_of_lt_of_le zero_lt_one (one_le_finprod fun v => finite_place_max_ge_one v y)

private theorem height_linear_comb_bound {n : ℕ} (α : Fin n → K) {x : Fin n → ℤ} (hx : x ≠ 0) :
    height_product_height_and_lattice_definitions (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      ((n : ℝ) * sup_norm_integer_vector x) ^ Module.finrank ℚ K * height_product_height_and_lattice_definitions (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hc : 0 ≤ (n : ℝ) * sup_norm_integer_vector x := zero_le_one.trans (n_times_max_norm_ge_one hx)
  unfold height_product_height_and_lattice_definitions
  have gauss_theta_result : (∏ w : InfinitePlace K,
      infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ^ w.mult) ≤
      ((n : ℝ) * sup_norm_integer_vector x) ^ Module.finrank ℚ K *
        ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult := by
    calc (∏ w : InfinitePlace K,
          infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ^ w.mult)
        ≤ ∏ w : InfinitePlace K,
          ((n * sup_norm_integer_vector x) * infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 α : Fin (n + 1) → K)) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_place_norm_nonneg _ _) _)
            (fun w _ => pow_le_pow_left₀ (infinite_place_norm_nonneg _ _) (infinite_place_linear_comb_bound w α hx) _)
      _ = ((n : ℝ) * sup_norm_integer_vector x) ^ Module.finrank ℚ K *
          ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult := by
        rw [Finset.prod_congr rfl fun w _ => mul_pow _ _ _, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hfin : (∏ᶠ v : FinitePlace K,
      finite_place_sup_norm v (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K)) ≤
      ∏ᶠ v : FinitePlace K, finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → K) :=
    finprod_le_finprod₀ (finite_place_max_finite_mul_support _) (fun v => finite_place_max_nonneg_minkowski_bound_3 _ _)
      (finite_place_max_finite_mul_support _) (fun v => finite_place_linear_comb_bound v α x)
  calc _ ≤ (((n : ℝ) * sup_norm_integer_vector x) ^ Module.finrank ℚ K *
          ∏ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finite_place_sup_norm v (Fin.cons 1 α : Fin (n + 1) → K) :=
        mul_le_mul gauss_theta_result hfin (finprod_nonneg fun v => finite_place_max_nonneg_minkowski_bound_3 _ _)
          (mul_nonneg (pow_nonneg hc _)
            (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_place_norm_nonneg _ _) _))
    _ = _ := by ring

theorem height_sum_upper_bound_conclusion : height_sum_upper_bound := by
  intro F _ _ n α x hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hc : (0 : ℝ) < n * sup_norm_integer_vector x := zero_lt_one.trans_le (n_times_max_norm_ge_one hx)
  have hA := height_positive_height_and_lattice_definitions (K := F) α
  have hB := height_positive_height_and_lattice_definitions (K := F) ![∑ i, α i * (x i : F)]
  unfold height_with_unity_prepended degree_weight_finsupp
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  calc Real.log (height_product_height_and_lattice_definitions (Fin.cons 1 ![∑ i, α i * (x i : F)] : Fin (1 + 1) → F))
      ≤ Real.log (((n : ℝ) * sup_norm_integer_vector x) ^ Module.finrank ℚ F *
          height_product_height_and_lattice_definitions (Fin.cons 1 α : Fin (n + 1) → F)) :=
        Real.log_le_log hB (height_linear_comb_bound α hx)
    _ = Real.log (height_product_height_and_lattice_definitions (Fin.cons 1 α : Fin (n + 1) → F)) +
          Real.log ((n : ℝ) * sup_norm_integer_vector x) * Module.finrank ℚ F := by
        rw [Real.log_mul (pow_ne_zero _ hc.ne') hA.ne', Real.log_pow]
        ring

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
