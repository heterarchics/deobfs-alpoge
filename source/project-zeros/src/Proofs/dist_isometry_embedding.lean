module

public import Proofs.geodesic_distance_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace germ_geodesic_isometry
variable {P : Type}

theorem dist_sq_plane_formula (p q : euclidean_plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem dist_point_to_axis_sq (X : euclidean_plane) (t : ℝ) : dist X !₂[t, 0] ^ 2 = (X 0 - t) ^ 2 + X 1 ^ 2 := by
  simp [dist_sq_plane_formula]

theorem dist_convex_comb_sq (p q z : euclidean_plane) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [dist_sq_plane_formula, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem dist_axis_points (s t : ℝ) : dist (!₂[s, 0] : euclidean_plane) !₂[t, 0] = |s - t| := by
  rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem dist_to_convex_comb_from_p (p q : euclidean_plane) {r : ℝ} (hr : 0 ≤ r) :
    dist p ((1 - r) • p + r • q) = r * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_left_lineMap, Real.norm_of_nonneg hr]

theorem dist_to_convex_comb_from_q (p q : euclidean_plane) {r : ℝ} (hr : r ≤ 1) :
    dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.2 hr)]

def is_isometric_embedding (F : valuation_class_entropy_decomposition_determinant_3 P) (γ : ℝ → P) (x : P) (X : euclidean_plane) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem isometry_lower_bound_implies (F : valuation_class_entropy_decomposition_determinant_3 P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : euclidean_plane}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ)
    (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    is_isometric_embedding F γ x X := by
  intro t
  have e : t - (2 * s - t) = 2 * (t - s) := by ring
  have key := F.count_ones (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2)
    ⟨by norm_num, by norm_num⟩
    (by rw [hγ, hγ, e, abs_mul, abs_two]; ring)
    (by rw [hγ, hγ, e, show s - (2 * s - t) = t - s by ring, abs_mul, abs_two]; ring) x
  rw [F.distance_symmetric_cone_color_count _ x, F.distance_symmetric_cone_color_count _ x, F.distance_symmetric_cone_color_count _ x, hs, hγ, sq_abs] at key
  have h2 := hle (2 * s - t)
  refine (pow_left_inj₀ (F.d_is_nonneg _ _) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  rw [dist_point_to_axis_sq] at *
  nlinarith

variable (G : convex_space P) {γ : ℝ → P}

theorem is_isometric_embedding.convex_comb_preserved (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : euclidean_plane}
    (hq : is_isometric_embedding G.tovaluation_class_entropy_decomposition_determinant_3 γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    is_isometric_embedding G.tovaluation_class_entropy_decomposition_determinant_3 γ (G.convex_comb_preserved (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine isometry_lower_bound_implies G.tovaluation_class_entropy_decomposition_determinant_3 hγ (fun t => ?_) s ?_
  · have h := interior_point_squared_triangle G (γ s) q hl (γ t)
    rw [hγ, G.distance_symmetric_cone_color_count (γ s) q, hq, hq] at h
    rw [dist_convex_comb_sq, dist_axis_points, dist_comm _ Q]; exact h
  · rw [G.distance_symmetric_cone_color_count, interior_point_dist_from_p G _ _ hl, dist_comm, dist_to_convex_comb_from_p _ _ hl.1, dist_comm, ← hq, G.distance_symmetric_cone_color_count]

theorem is_isometric_embedding.dist_eq_2 {F : valuation_class_entropy_decomposition_determinant_3 P} {x y : P} {X Y : euclidean_plane} (hx : is_isometric_embedding F γ x X) (hy : is_isometric_embedding F γ y Y)
    (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  rw [dist_zero_implies_equal F (y := γ (X 0)) (by rw [hx, ← hX, dist_self]) y, F.distance_symmetric_cone_color_count, hy, dist_comm, ← hX]

theorem is_isometric_embedding.limit_is_lipschitz (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : euclidean_plane}
    (hx : is_isometric_embedding G.tovaluation_class_entropy_decomposition_determinant_3 γ x X)
    (hy : is_isometric_embedding G.tovaluation_class_entropy_decomposition_determinant_3 γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with h0 | h_log_height_nonneg_4
  · exact (is_isometric_embedding.dist_eq_2 hx hy h0.symm).ge
  rcases hY.eq_or_lt with h0 | log_height_nonneg
  · rw [G.distance_symmetric_cone_color_count, dist_comm]; exact (is_isometric_embedding.dist_eq_2 hy hx h0.symm).ge
  obtain ⟨σ, h_sigma_exists, hσ1, hs⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, (div_lt_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have hσ : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨h_sigma_exists.le, hσ1.le⟩
  have hw := is_isometric_embedding.convex_comb_preserved G hγ hy 0 hσ
  set w := G.convex_comb_preserved (γ 0) y σ
  have hW : (1 - σ) • X + σ • !₂[u, 0] = (1 - σ) • !₂[0, 0] + σ • Y := by
    ext i; fin_cases i <;> simp <;> linarith
  have h1 := interior_point_squared_triangle G x (γ u) hσ w
  have h2 := interior_point_squared_triangle G (γ 0) y hσ x
  have e1 := dist_convex_comb_sq X !₂[u, 0] ((1 - σ) • !₂[0, 0] + σ • Y) σ
  have e2 := dist_convex_comb_sq !₂[0, 0] Y X σ
  rw [G.distance_symmetric_cone_color_count (γ u), hw, hx] at h1
  rw [G.distance_symmetric_cone_color_count w, G.distance_symmetric_cone_color_count (γ 0) x, hx, G.distance_symmetric_cone_color_count y, G.distance_symmetric_cone_color_count (γ 0), hy] at h2
  rw [hW, dist_self, dist_comm !₂[u, 0]] at e1
  rw [dist_comm _ X, dist_comm !₂[0, 0] X, dist_comm Y, dist_comm !₂[0, 0] Y] at e2
  have ceiling_quotient_formula : 0 ≤ (1 - σ) * (G.d x w ^ 2 - dist X ((1 - σ) • !₂[0, 0] + σ • Y) ^ 2) := by
    nlinarith [sq_nonneg (G.d (G.convex_comb_preserved x (γ u) σ) w)]
  have unit_shift_lemma := (mul_nonneg_iff_of_pos_left (by linarith)).1 ceiling_quotient_formula
  have pair_four_eq_neg_2 : 0 ≤ G.d x y ^ 2 - dist X Y ^ 2 := (mul_nonneg_iff_of_pos_left h_sigma_exists).1 (by linarith)
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.d_is_nonneg x y) two_ne_zero).1 (by linarith)

theorem convex_comb_dist_eq (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : euclidean_plane} (hQ : 0 ≤ Q 1)
    (hq : is_isometric_embedding G.tovaluation_class_entropy_decomposition_determinant_3 γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.convex_comb_preserved (γ s) q l) (G.convex_comb_preserved (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : euclidean_plane) ((1 - m) • !₂[t, 0] + m • Q) := by
  have ha := is_isometric_embedding.convex_comb_preserved G hγ hq s hl
  refine le_antisymm ?_ (is_isometric_embedding.limit_is_lipschitz G hγ ha (is_isometric_embedding.convex_comb_preserved G hγ hq t hm)
    (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  rw [G.distance_symmetric_cone_color_count]
  refine dist_sq_le_implies_le _ dist_nonneg ?_
  have h := interior_point_squared_triangle G (γ t) q hm (G.convex_comb_preserved (γ s) q l)
  rw [G.distance_symmetric_cone_color_count (γ t), ha, G.distance_symmetric_cone_color_count q, interior_point_dist_to_q G _ _ hl, G.distance_symmetric_cone_color_count (γ s), hq, G.distance_symmetric_cone_color_count (γ t),
    hq] at h
  rw [dist_comm, dist_convex_comb_sq, dist_comm !₂[t, 0], dist_comm Q, dist_to_convex_comb_from_q _ _ hl.2,
    dist_comm !₂[s, 0], dist_comm !₂[t, 0]]
  exact h

theorem exists_isometry_embedding (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : euclidean_plane} (hQ : 0 < Q 1)
    (hq : is_isometric_embedding G.tovaluation_class_entropy_decomposition_determinant_3 γ q Q) : ∃ f : euclidean_plane → P,
      (∀ p ∈ {w : euclidean_plane | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : euclidean_plane | 0 ≤ w 1 ∧ w 1 < Q 1},
        G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.convex_comb_preserved (γ s) q l := by
  have hl (w : euclidean_plane) (h0 : 0 ≤ w 1) (h1 : w 1 < Q 1) : w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h0 hQ.le, ((div_lt_one hQ).2 h1).le⟩
  have key (p : euclidean_plane) (h1 : p 1 < Q 1) :
      (1 - p 1 / Q 1) • !₂[(p 0 - p 1 / Q 1 * Q 0) / (1 - p 1 / Q 1), 0] + (p 1 / Q 1) • Q = p := by
    have : Q 1 - p 1 ≠ 0 := (sub_pos.2 h1).ne'
    ext i; fin_cases i <;> simp [hQ.ne'] <;> field_simp <;> ring
  refine ⟨fun w => G.convex_comb_preserved (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_,
    fun s l h => ?_⟩
  · rintro p ⟨hp0, hp1⟩ p' ⟨h_pos_log_nonneg, eval_cone_eq_one⟩
    dsimp only
    rw [convex_comb_dist_eq G hγ hQ.le hq _ _ (hl p hp0 hp1) (hl p' h_pos_log_nonneg eval_cone_eq_one), key p hp1, key p' eval_cone_eq_one]
  · have h1 : 1 - l ≠ 0 := by linarith
    have e1 : ((1 - l) • !₂[s, 0] + l • Q : euclidean_plane) 1 / Q 1 = l := by simp [hQ.ne']
    dsimp only
    rw [e1]
    congr
    simp [h1]

theorem convex_comb_distance_ineq {ι : Type} [Fintype ι] (F : valuation_class_entropy_decomposition_determinant_3 P) (f : euclidean_plane → P) (H : Set euclidean_plane) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → euclidean_plane) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (l_ne_one : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤
      ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j
  have hc : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun a ha b hb α β hα hβ hαβ => ?_⟩
    obtain rfl : α = 1 - β := by linarith
    have hm := hH ha hb hα hβ hαβ
    have h := F.count_ones (x := f a) (v := f b) (c := f ((1 - β) • a + β • b)) ⟨hβ, by linarith⟩
      (by rw [hf _ ha _ hm, hf _ ha _ hb, dist_to_convex_comb_from_p _ _ hβ])
      (by rw [hf _ hm _ hb, hf _ ha _ hb, dist_to_convex_comb_from_q _ _ (by linarith)]) p
    rw [hf _ ha _ hb] at h
    have e := dist_convex_comb_sq a b w β
    simp only [smul_eq_mul]; linarith
  have : F.d (f w) p ^ 2 - dist w w ^ 2 ≤ _ := hc.map_sum_le (fun i _ => hl i) l_ne_one (fun i _ => hA i)
  simp only [dist_self, smul_eq_mul] at this
  simp only [F.distance_symmetric_cone_color_count p, dist_comm w]
  linarith

end germ_geodesic_isometry

end entropy_decomposition_determinant
