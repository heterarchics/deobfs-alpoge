module

public import Proofs.normed_lattice_polarization

@[expose] public section

open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.midpoint_convex_combination_bounds

theorem midpoint_preserving_map_distance_bound_nat {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [katet_metric_space B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = katet_metric_space.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = katet_metric_space.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : ℕ → E)
    (w' : ℕ → E') (h : ∀ l < 2 ^ j, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w l))
      (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w' l)) ≤ e := by
  induction j generalizing w w' with
  | zero => simpa using h 0 Nat.one_pos
  | succ j ih =>
    have low := ih w w' fun l hl => h l (by omega)
    have high := ih (fun l => w (2 ^ j + l)) (fun l => w' (2 ^ j + l)) fun l hl => h _ (by omega)
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by omega, Finset.sum_range_add, Finset.sum_range_add, pow_succ', mul_smul,
      mul_smul, smul_add ((1 / 2 : ℝ≥0) ^ j), smul_add ((1 / 2 : ℝ≥0) ^ j), hf, hf']
    refine (katet_metric_space.geodesic_convexity_inequality_convex_geometry_busemann_2 _ _ _ _ (by norm_num)).trans ?_
    linarith

theorem midpoint_preserving_map_distance_bound_fin {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [katet_metric_space B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = katet_metric_space.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = katet_metric_space.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : Fin (2 ^ j) → E)
    (w' : Fin (2 ^ j) → E') (h : ∀ l, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l, w l)) (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l, w' l)) ≤ e := by
  have main := midpoint_preserving_map_distance_bound_nat hf hf' j (fun l => if hl : l < 2 ^ j then w ⟨l, hl⟩ else 0)
    (fun l => if hl : l < 2 ^ j then w' ⟨l, hl⟩ else 0) fun l hl => by simpa only [dite_eq_left hl] using h ⟨l, hl⟩
  simpa only [Finset.sum_range, Fin.is_lt, dite_eq_left, Fin.eta] using main

variable {X : Type*} [normed_lattice_class X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : bilinear_embedding_structure X ι Γ)

theorem orthogonal_comb_norm_squared_additive {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (greedy_orthogonal_outside : Pairwise fun k l => inner_product_form (c.comb (b k)) (c.comb (b l)) = 0) :
    norm_from_origin (c.comb (∑ k, b k)) ^ 2 = ∑ k, norm_from_origin (c.comb (b k)) ^ 2 := by
  have lin : ∀ a, inner_product_form (c.comb (∑ k, b k)) (c.comb a) = ∑ k, inner_product_form (c.comb (b k)) (c.comb a) := fun a => by
    simpa using c.comb_bilinear_expand 1 b a
  rw [normed_lattice_class.rep_norm_squared, lin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [normed_lattice_class.dist_symm_normed_cone_structure, lin, normed_lattice_class.rep_norm_squared]
  exact Finset.sum_eq_single k (fun l _ hl => greedy_orthogonal_outside hl) fun hk => absurd (Finset.mem_univ k) hk

theorem comb_orthogonal_distance_bound (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, norm_from_origin (c.comb (b l)) ≤ N) (greedy_orthogonal_outside : Pairwise fun k l => inner_product_form (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have one : (1 / 2 : ℝ≥0) ^ j * ((2 ^ j : ℕ) : ℝ≥0) = 1 := by
    rw [Nat.cast_pow, ← mul_pow]
    norm_num
  have split : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ≥0, ← mul_smul, one, one_smul]
  have sum : norm_from_origin (c.comb (∑ l, b l)) ^ 2 ≤ 2 ^ j * N ^ 2 := by
    rw [orthogonal_comb_norm_squared_additive c b greedy_orthogonal_outside]
    refine (Finset.sum_le_sum fun l _ => pow_le_pow_left₀ dist_nonneg (hN l) 2).trans_eq ?_
    simp
  rw [split, c.construction_additive, c.construction_scalar_mul]
  refine (normed_lattice_class.bilinear_form_dist_bound_inner_product_identities_2 _ _).trans (Real.le_sqrt_of_sq_le ?_)
  rw [normed_lattice_class.norm_smul_normed_cone_structure, mul_pow]
  refine (mul_le_mul_of_nonneg_left sum (sq_nonneg _)).trans_eq ?_
  push_cast
  rw [one_div, inv_pow]
  field_simp

end entropy_decomposition_determinant.measure_minkowski_constructions.midpoint_convex_combination_bounds
