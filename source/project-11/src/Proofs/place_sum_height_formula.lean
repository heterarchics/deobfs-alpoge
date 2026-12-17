import Proofs.height_lattice_inequality
import Proofs.determinant_bound_inequality
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

theorem infinite_place_sum_bound_height_and_lattice_definitions (w : InfinitePlace K) {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ)
    (_hB : 0 ≤ B) (h : ∀ i ∈ t, w.1 (f i) ≤ B) : w.1 (∑ i ∈ t, f i) ≤ (t.card : ℝ) * B :=
  (w.1.sum_le t f).trans ((Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))

theorem finite_place_sum_bound_height_and_lattice_definitions_3 (v : FinitePlace K) {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ i ∈ t, v.1 (f i) ≤ B) : v.1 (∑ i ∈ t, f i) ≤ 1 * B := by
  rw [one_mul]
  exact Finset.sum_induction _ (fun z => v.1 z ≤ B)
    (fun a b ha hb => (FinitePlace.add_le v a b).trans (max_le ha hb)) (by
        rw [v.1.map_zero]; exact hB) h

theorem product_formula_log_height_and_lattice_definitions {z : K} (hz : z ≠ 0) (U : Finset (FinitePlace K))
    (hU : ∀ v, v ∉ U → v z = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w z) + ∑ v ∈ U, Real.log (v z) = 0 := by
  have hsub : Function.mulSupport (fun v : FinitePlace K => v z) ⊆ (U : Set (FinitePlace K)) := by
    intro v boolean_component_weight
    by_contra h
    exact boolean_component_weight (hU v fun h' => h (Finset.mem_coe.mpr h'))
  have h := prod_abs_eq_one hz
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at h
  have h' := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ =>
      (pow_pos (InfinitePlace.pos_iff.mpr hz) _).ne')
    (Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr hz).ne'),
    Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr hz) _).ne',
    Real.log_prod fun v _ => (FinitePlace.pos_iff.mpr hz).ne'] at h'
  simpa only [Real.log_pow] using h'

theorem product_formula_poslog_symmetry (z : K) (U : Finset (FinitePlace K)) (hU : z ≠ 0 → ∀ v, v ∉ U → v z = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w z)⁻¹ + ∑ v ∈ U, Real.posLog (v z)⁻¹ =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w z) + ∑ v ∈ U, Real.posLog (v z) := by
  by_cases hz : z = 0
  · have hw0 : ∀ w : InfinitePlace K, w z = 0 := fun w => by rw [hz]; exact w.1.map_zero
    have cons_le_sum_pairs : ∀ v : FinitePlace K, v z = 0 := fun v => by rw [hz]; exact v.1.map_zero
    simp only [hw0, cons_le_sum_pairs, inv_zero]
  · have h := product_formula_log_height_and_lattice_definitions hz U (hU hz)
    have e1 : ∀ a : ℝ, Real.posLog a⁻¹ = Real.posLog a - Real.log a := fun a => by
      have := Real.posLog_sub_posLog_inv (x := a)
      linarith
    simp only [e1, mul_sub, Finset.sum_sub_distrib]
    linarith

theorem unit_valued_finite_place {n : ℕ} {y : Fin n → K} (hy : y ≠ 0) (v : FinitePlace K)
    (h : ∀ i, y i ≠ 0 → v (y i) = 1) : finite_place_sup_norm v y = 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have : Nonempty (Fin n) := ⟨i₀⟩
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · by_cases hi : y i = 0
    · rw [hi]; exact le_of_eq_of_le v.1.map_zero zero_le_one
    · exact le_of_eq (h i hi)
  · rw [← h i₀ hi₀]
    exact le_ciSup (Finite.bddAbove_range (fun i => v (y i))) i₀

theorem sum_place_logs_nonneg {n : ℕ} {y : Fin n → K} (hy : y ≠ 0)
    (U : Finset (FinitePlace K)) (hU : ∀ i, y i ≠ 0 → ∀ v, v ∉ U → v (y i) = 1) :
    0 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w y) +
      ∑ v ∈ U, Real.log (finite_place_sup_norm v y) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have h0 := product_formula_log_height_and_lattice_definitions hi₀ U (hU i₀ hi₀)
  rw [← h0]
  refine add_le_add (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (Finset.sum_le_sum fun v _ => ?_)
  · exact Real.log_le_log (InfinitePlace.pos_iff.mpr hi₀)
      (le_ciSup (Finite.bddAbove_range (fun i => w (y i))) i₀)
  · exact Real.log_le_log (FinitePlace.pos_iff.mpr hi₀)
      (le_ciSup (Finite.bddAbove_range (fun i => v (y i))) i₀)

theorem log_height_decomposition_polynomial_system_degree_bounds {n : ℕ} (y : Fin n → K) (U : Finset (FinitePlace K))
    (hI : ∀ w, 0 < infinite_place_sup_norm_height_and_lattice_definitions w y) (hF : ∀ v, 0 < finite_place_sup_norm v y) (hU : ∀ v, v ∉ U → finite_place_sup_norm v y = 1) :
    Real.log (height_product_height_and_lattice_definitions y) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w y) +
      ∑ v ∈ U, Real.log (finite_place_sup_norm v y) := by
  have hsub : Function.mulSupport (fun v : FinitePlace K => finite_place_sup_norm v y) ⊆ (U : Set (FinitePlace
      K)) := by
    intro v boolean_component_weight
    by_contra h
    exact boolean_component_weight (hU v fun h' => h (Finset.mem_coe.mpr h'))
  unfold height_product_height_and_lattice_definitions
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (hI w) _).ne')
    (Finset.prod_ne_zero_iff.mpr fun v _ => (hF v).ne'),
    Real.log_prod fun w _ => (pow_pos (hI w) _).ne', Real.log_prod fun v _ => (hF v).ne']
  simp only [Real.log_pow]

theorem sup_ge_one_with_cons (abv : AbsoluteValue K ℝ) {n : ℕ} (l : Fin n → K) :
    1 ≤ ⨆ i, abv ((Fin.cons 1 l : Fin (n + 1) → K) i) := by
  have h := le_ciSup (Finite.bddAbove_range fun i => abv ((Fin.cons 1 l : Fin (n + 1) → K) i)) 0
  rwa [Fin.cons_zero, abv.map_one] at h

theorem sup_norm_monotone_under_cons (abv : AbsoluteValue K ℝ) {n : ℕ} (hn : 1 ≤ n) (l : Fin n → K) :
    (⨆ i, abv (l i)) ≤ ⨆ i, abv ((Fin.cons 1 l : Fin (n + 1) → K) i) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ciSup_le fun i => ?_
  have h := le_ciSup (Finite.bddAbove_range fun i => abv ((Fin.cons 1 l : Fin (n + 1) → K)
      i)) i.succ
  rwa [Fin.cons_succ] at h

theorem log_max_one_sup_bound {q : ℕ} (a b : Fin q → ℝ) (hab : ∀ j, a j ≤ b j) (hb : ∀ j, 1 ≤ b
    j) :
    Real.log (max 1 (⨆ j, a j)) ≤ ∑ j, Real.log (b j) := by
  have hs : 0 ≤ ∑ j, Real.log (b j) := Finset.sum_nonneg fun j _ => Real.log_nonneg (hb j)
  rcases le_total (⨆ j, a j) 1 with h | h
  · rw [max_eq_left h, Real.log_one]
    exact hs
  · rw [max_eq_right h]
    rcases isEmpty_or_nonempty (Fin q) with hq | hq
    · rw [Real.iSup_of_isEmpty] at h
      norm_num at h
    · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := a)
      rw [← hj] at h ⊢
      calc Real.log (a j) ≤ Real.log (b j) := Real.log_le_log (by linarith) (hab j)
        _ ≤ ∑ j, Real.log (b j) :=
          Finset.single_le_sum (fun i _ => Real.log_nonneg (hb i)) (Finset.mem_univ j)

theorem height_bound_for_matrix_rows {n q : ℕ} (hn : 1 ≤ n) (L : Fin q → Fin n → K)
    (U : Finset (FinitePlace K)) (hU : ∀ j i, L j i ≠ 0 → ∀ v, v ∉ U → v (L j i) = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j))) +
      ∑ v ∈ U, Real.log (max 1 (⨆ j, finite_place_sup_norm v (L j))) ≤ q * ((Module.finrank ℚ K : ℝ) * sup_height_over_rows L) := by
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
  have moller_character_formula : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  set c : Fin q → Fin (n + 1) → K := fun j => Fin.cons 1 (L j) with hc
  have hIc : ∀ w j, 1 ≤ infinite_place_sup_norm_height_and_lattice_definitions w (c j) := fun w j => sup_ge_one_with_cons w.1 (L j)
  have hFc : ∀ v j, 1 ≤ finite_place_sup_norm v (c j) := fun v j => sup_ge_one_with_cons v.1 (L j)
  have h_choose_witness_3 : ∀ w j, infinite_place_sup_norm_height_and_lattice_definitions w (L j) ≤ infinite_place_sup_norm_height_and_lattice_definitions w (c j) := fun w j => sup_norm_monotone_under_cons w.1 hn (L j)
  have h_in_weight_submodule_3 : ∀ v j, finite_place_sup_norm v (L j) ≤ finite_place_sup_norm v (c j) := fun v j => sup_norm_monotone_under_cons v.1 hn (L j)
  have h_field_cond : ∀ v, v ∉ U → ∀ j, finite_place_sup_norm v (c j) = 1 := by
    intro v boolean_component_weight j
    refine le_antisymm (ciSup_le fun i => ?_) (hFc v j)
    refine Fin.cases ?_ (fun i => ?_) i
    · change v ((Fin.cons 1 (L j) : Fin (n + 1) → K) 0) ≤ 1
      rw [Fin.cons_zero]
      exact le_of_eq v.1.map_one
    · change v ((Fin.cons 1 (L j) : Fin (n + 1) → K) i.succ) ≤ 1
      rw [Fin.cons_succ]
      by_cases h : L j i = 0
      · rw [h]; exact le_of_eq_of_le v.1.map_zero zero_le_one
      · exact le_of_eq (hU j i h v boolean_component_weight)
  have hrel : ∀ j, d * height_with_unity_prepended (L j) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w (c j)) +
      ∑ v ∈ U, Real.log (finite_place_sup_norm v (c j)) := by
    intro j
    rw [← log_height_decomposition_polynomial_system_degree_bounds (c j) U (fun w => lt_of_lt_of_le one_pos (hIc w j))
      (fun v => lt_of_lt_of_le one_pos (hFc v j)) (fun v boolean_component_weight => h_field_cond v boolean_component_weight j)]
    have : height_with_unity_prepended (L j) = Real.log (height_product_height_and_lattice_definitions (c j)) / d := rfl
    rw [this]
    field_simp
  have hle : ∀ j, height_with_unity_prepended (L j) ≤ sup_height_over_rows L := fun j => le_ciSup (Finite.bddAbove_range (fun r =>
      height_with_unity_prepended (L r))) j
  calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infinite_place_sup_norm_height_and_lattice_definitions w (c j)) +
        ∑ v ∈ U, ∑ j, Real.log (finite_place_sup_norm v (c j)) := by
        refine add_le_add (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_
            (Nat.cast_nonneg _))
          (Finset.sum_le_sum fun v _ => ?_)
        · exact log_max_one_sup_bound _ _ (h_choose_witness_3 w) (hIc w)
        · exact log_max_one_sup_bound _ _ (h_in_weight_submodule_3 v) (hFc v)
    _ = ∑ j, d * height_with_unity_prepended (L j) := by
        simp only [hrel, Finset.mul_sum, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (InfinitePlace K))), Finset.sum_comm (s :=
            U)]
    _ ≤ ∑ _j : Fin q, d * sup_height_over_rows L := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle
        j) moller_character_formula.le
    _ = q * (d * sup_height_over_rows L) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem determinant_height_bound_polynomial_system_degree_bounds {n q : ℕ} (L : Fin q → Fin n → K) (s : Fin n → Fin q)
    (U : Finset (FinitePlace K))
    (hU : (Matrix.of fun i j => L (s i) j).det ≠ 0 → ∀ v, v ∉ U → v (Matrix.of fun i j => L (s i)
        j).det = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
      ∑ v ∈ U, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ ≤
      (Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j))) +
          ∑ v ∈ U, Real.log (max 1 (⨆ j, finite_place_sup_norm v (L j)))) := by
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (s i) j with hA
  rw [product_formula_poslog_symmetry A.det U hU]
  have h_p_divides : ∀ (abv : AbsoluteValue K ℝ) (i j : Fin n), abv (A i j) ≤ max 1 (⨆ r, ⨆ t, abv (L r
      t)) := by
    intro abv i j
    refine le_max_of_le_right ((le_ciSup (Finite.bddAbove_range (fun t => abv (L (s i) t)))
        j).trans ?_)
    exact le_ciSup (Finite.bddAbove_range (fun r => ⨆ t, abv (L r t))) (s i)
  have hM1 : ∀ (abv : AbsoluteValue K ℝ), 1 ≤ max 1 (⨆ r, ⨆ t, abv (L r
      t)) := fun _ => le_max_left _ _
  have hI : ∀ w : InfinitePlace K, Real.posLog (w A.det) ≤
      Real.log n.factorial + n * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j))) := by
    intro w
    have h := determinant_absolute_value_bound_height_and_lattice_definitions_3 w.1 (fun m => (m : ℝ)) (infinite_place_sum_bound_height_and_lattice_definitions w) A
      (le_trans zero_le_one (hM1 w.1)) (h_p_divides w.1)
    have hf : (1 : ℝ) ≤ n.factorial := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hp : 1 ≤ (n.factorial : ℝ) * max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L
        j)) ^ n := one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ (hM1 w.1))
    calc Real.posLog (w A.det) ≤ Real.posLog ((n.factorial : ℝ) * max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j)) ^ n) :=
          Real.posLog_le_posLog (by linarith [apply_nonneg w A.det]) h
      _ = Real.log n.factorial + n * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j))) := by
          rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hp),
            Real.log_mul (by positivity)
              (pow_pos (lt_of_lt_of_le one_pos (le_max_left 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j))))
                  n).ne', Real.log_pow]
  have hF : ∀ v : FinitePlace K, Real.posLog (v A.det) ≤ n * Real.log (max 1 (⨆ j, finite_place_sup_norm v (L
      j))) := by
    intro v
    have h := determinant_absolute_value_bound_height_and_lattice_definitions_3 v.1 (fun _ => (1 : ℝ)) (finite_place_sum_bound_height_and_lattice_definitions_3 v) A
      (le_trans zero_le_one (hM1 v.1)) (h_p_divides v.1)
    have hp : 1 ≤ max 1 (⨆ j, finite_place_sup_norm v (L j)) ^ n := one_le_pow₀ (hM1 v.1)
    calc Real.posLog (v A.det) ≤ Real.posLog (max 1 (⨆ j, finite_place_sup_norm v (L j)) ^ n) :=
          Real.posLog_le_posLog (by linarith [apply_nonneg v A.det]) (by rw [one_mul] at h; exact h)
      _ = n * Real.log (max 1 (⨆ j, finite_place_sup_norm v (L j))) := by
          rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hp), Real.log_pow]
  have h_nonzero_conductor : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (Real.log n.factorial + n * Real.log (max 1 (⨆ j,
         infinite_place_sup_norm_height_and_lattice_definitions w (L j)))) +
        ∑ v ∈ U, n * Real.log (max 1 (⨆ j, finite_place_sup_norm v (L j))) :=
        add_le_add (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hI w)
            (Nat.cast_nonneg _))
          (Finset.sum_le_sum fun v _ => hF v)
    _ = _ := by
        have e : ∀ w : InfinitePlace K, (w.mult : ℝ) * (Real.log n.factorial + n * Real.log (max 1
            (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w (L j)))) =
            (w.mult : ℝ) * Real.log n.factorial + n * ((w.mult : ℝ) * Real.log (max 1 (⨆ j, infinite_place_sup_norm_height_and_lattice_definitions w
                (L j)))) :=
          fun w => by ring
        rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib, ← Finset.sum_mul, h_nonzero_conductor,
            ← Finset.mul_sum,
          ← Finset.mul_sum]
        ring

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
