module

public import Proofs.normed_lattice_inner_product

@[expose] public section

open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.midpoint_convex_combination_bounds

theorem dist_averaged_product_points_bound {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E']
    [Module ℝ≥0 E'] [MetricSpace B] [katet_metric_space B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = katet_metric_space.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = katet_metric_space.mid (f' a) (f' b)) {e : ℝ} (j : ℕ)
    (w : ℕ → E) (w' : ℕ → E') (h : ∀ l < 2 ^ j, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w l))
      (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w' l)) ≤ e := by
  induction j generalizing w w' with
  | zero => simpa using h 0 (by norm_num)
  | succ j ih =>
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by ring] at h ⊢
    rw [pow_succ', Finset.sum_range_add, Finset.sum_range_add, mul_smul, mul_smul, smul_add, hf,
      smul_add, hf']
    refine (katet_metric_space.geodesic_convexity_inequality_convex_geometry_busemann_2 _ _ _ _ ⟨by norm_num, by norm_num⟩).trans ?_
    linarith [ih w w' fun l _ => h l (by omega), ih (w <| 2 ^ j + ·) (w' <| 2 ^ j + ·) fun l _ =>
      h _ (by omega)]

theorem midpoint_convex_combination_fin_distance_bound {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E']
    [Module ℝ≥0 E'] [MetricSpace B] [katet_metric_space B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = katet_metric_space.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = katet_metric_space.mid (f' a) (f' b)) {e : ℝ} (j : ℕ)
    (w : Fin (2 ^ j) → E) (w' : Fin (2 ^ j) → E') (h : ∀ l, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l, w l)) (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l, w' l)) ≤ e := by
  have := dist_averaged_product_points_bound hf hf' j (fun l => if hl : l < 2 ^ j then w ⟨l, hl⟩ else 0)
    (fun l => if hl : l < 2 ^ j then w' ⟨l, hl⟩ else 0) fun l hl => by simpa [hl] using h ⟨l, hl⟩
  simpa [Finset.sum_range] using this

variable {X : Type*} [normed_lattice_class X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : bilinear_embedding_structure X ι Γ)

theorem comb_norm_squared_additive {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (multidim_character_sum : Pairwise fun k l => fin_sum_inclusion (c.comb (b k)) (c.comb (b l)) = 0) :
    p_adic_norm_formula (c.comb (∑ k, b k)) ^ 2 = ∑ k, p_adic_norm_formula (c.comb (b k)) ^ 2 := by
  have hs : ∑ k, b k = ∑ k, (1 : ℝ≥0) • b k := by simp
  rw [normed_lattice_class.norm_sq_of_G_eq_j_times_v, hs, c.comb_bilinear_expand]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [normed_lattice_class.hermitian_trace_form_symmetric, c.comb_bilinear_expand, Fintype.sum_eq_single k fun l hl => by rw [multidim_character_sum hl, mul_zero],
    normed_lattice_class.norm_sq_of_G_eq_j_times_v]
  simp

theorem comb_convex_approximation_bound (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, p_adic_norm_formula (c.comb (b l)) ≤ N)
    (multidim_character_sum : Pairwise fun k l => fin_sum_inclusion (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have hsum : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    ext
    simp [Finset.sum_add_distrib, mul_add]
  rw [hsum, c.additive_cone_pairing_decomposition]
  refine (normed_lattice_class.dist_self_op_le_bound _ _).trans ((le_abs_self _).trans (Real.abs_le_sqrt ?_))
  rw [c.transform_smul_linear, normed_lattice_class.norm_smul_nnreal, mul_pow, comb_norm_squared_additive c b multidim_character_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    pow_le_pow_left₀ dist_nonneg (hN l) 2) (by positivity)).trans_eq ?_
  simp
  field_simp

end entropy_decomposition_determinant.measure_minkowski_constructions.midpoint_convex_combination_bounds
