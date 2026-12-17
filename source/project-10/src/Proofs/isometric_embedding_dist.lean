module

public import Proofs.geodesic_distance_props

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace germ_geodesic_isometry
variable {P : Type}

theorem dist_sq_plane_formula (p q : euclidean_plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem dist_convex_comb_sq_identity (p q z : euclidean_plane) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [dist_sq_plane_formula, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem dist_axis_points_abs (s t : ℝ) : dist (!₂[s, 0] : euclidean_plane) !₂[t, 0] = |s - t| := by
  refine (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 ?_
  simp [dist_sq_plane_formula]

theorem dist_convex_comb_from_p (p q : euclidean_plane) {r : ℝ} (hr : 0 ≤ r) : dist p ((1 - r) • p + r • q) = r * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg hr dist_nonneg) two_ne_zero).1 ?_
  rw [dist_comm, dist_convex_comb_sq_identity, dist_self, dist_comm q p]
  ring

theorem dist_convex_comb_to_q (p q : euclidean_plane) {r : ℝ} (hr : r ≤ 1) : dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg (sub_nonneg.2 hr) dist_nonneg) two_ne_zero).1 ?_
  rw [dist_convex_comb_sq_identity, dist_self]
  ring

def is_isometric_embedding (F : valuation_class_entropy_decomposition_determinant_2 P) (γ : ℝ → P) (x : P) (X : euclidean_plane) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem is_isometric_embedding_of_le_and_eq (F : valuation_class_entropy_decomposition_determinant_2 P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : euclidean_plane}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ) (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    is_isometric_embedding F γ x X := fun t => by
  refine (pow_left_inj₀ (F.d_nonneg_cone_color_count ..) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  have h_integrable_4 : |t - (2 * s - t)| = 2 * |t - s| := by
    rw [show t - (2 * s - t) = 2 * (t - s) by ring, abs_mul, abs_two]
  have derivation_valuation_transfer_from_hypotheses := F.count_ones (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2) (by norm_num)
    (by rw [hγ, hγ, h_integrable_4]; ring)
    (by rw [hγ, hγ, h_integrable_4, show s - (2 * s - t) = t - s by ring]; ring) x
  have h_le_two_s_minus_t := hle (2 * s - t)
  rw [F.d_symm (γ s), F.d_symm (γ t), F.d_symm (γ _) x, hs, hγ, sq_abs] at derivation_valuation_transfer_from_hypotheses
  simp only [dist_sq_plane_formula, Matrix.cons_val_zero, Matrix.cons_val_one] at derivation_valuation_transfer_from_hypotheses h_le_two_s_minus_t ⊢
  linarith

variable (G : convex_space P) {γ : ℝ → P}

theorem is_isometric_embedding.is_isometric_embedding_convex_comb (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : euclidean_plane} (hq : is_isometric_embedding G.tovaluation_class_entropy_decomposition_determinant_2 γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    is_isometric_embedding G.tovaluation_class_entropy_decomposition_determinant_2 γ (G.is_isometric_embedding_convex_comb (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine is_isometric_embedding_of_le_and_eq _ hγ (fun t => ?_) s ?_
  · have := geodesic_convexity_inequality_germ_geodesic_isometry G (γ s) q hl (γ t)
    rwa [hγ, hq, G.d_symm (γ s) q, hq, ← dist_axis_points_abs, dist_comm Q !₂[s, 0], ← dist_convex_comb_sq_identity] at this
  · rw [G.d_symm, geodesic_left_distance G _ _ hl, G.d_symm, hq, dist_comm _ !₂[s, 0], dist_comm _ !₂[s, 0],
      dist_convex_comb_from_p _ _ hl.1]

theorem is_isometric_embedding.is_isometric_embedding_dist_eq {F : valuation_class_entropy_decomposition_determinant_2 P} {x y : P} {X Y : euclidean_plane} (hx : is_isometric_embedding F γ x X) (hy : is_isometric_embedding F γ y Y) (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  have hz : F.d x (γ (X 0)) = 0 := by rw [hx, ← hX, dist_self]
  rw [dist_zero_right_eq F hz, F.d_symm, hy, ← hX, dist_comm]

theorem is_isometric_embedding.tree_dist_le_step_dist (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : euclidean_plane} (hx : is_isometric_embedding G.tovaluation_class_entropy_decomposition_determinant_2 γ x X)
    (hy : is_isometric_embedding G.tovaluation_class_entropy_decomposition_determinant_2 γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with hX | hX
  · exact (hx.is_isometric_embedding_dist_eq hy hX.symm).ge
  rcases hY.eq_or_lt with hY | hY
  · rw [dist_comm, G.d_symm]; exact (hy.is_isometric_embedding_dist_eq hx hY.symm).ge
  obtain ⟨σ, h0, h1, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, by rw [div_lt_one (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have h_shift_degree_eq : (1 - σ) • X + σ • !₂[u, 0] = (1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : euclidean_plane) := by
    ext i; fin_cases i <;> simp [hσ, hu]
  have hσ1 : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  have hσ2 : 1 - σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have c0 := geodesic_convexity_inequality_germ_geodesic_isometry G x (γ u) hσ1 (G.is_isometric_embedding_convex_comb y (γ 0) (1 - σ))
  have c1 := mul_le_mul_of_nonneg_left (geodesic_convexity_inequality_germ_geodesic_isometry G y (γ 0) hσ2 x) hσ2.1
  have c2 := mul_le_mul_of_nonneg_left (geodesic_convexity_inequality_germ_geodesic_isometry G y (γ 0) hσ2 (γ u)) h0.le
  rw [G.d_symm x (G.is_isometric_embedding_convex_comb ..), G.d_symm (γ u), hx] at c0
  rw [G.d_symm (γ 0), hx, hy, G.d_symm y x] at c1
  rw [hy, hy, hγ, ← dist_axis_points_abs] at c2
  have e0 := dist_convex_comb_sq_identity X !₂[u, 0] ((1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : euclidean_plane)) σ
  rw [h_shift_degree_eq, dist_self, dist_comm X, dist_comm !₂[u, 0], dist_convex_comb_sq_identity, dist_convex_comb_sq_identity, dist_comm Y X, dist_comm _ X] at e0
  have h_ih_result_4 : 0 ≤ (1 - σ) * σ * (G.d x y ^ 2 - dist X Y ^ 2) := by
    have := sq_nonneg (G.d (G.is_isometric_embedding_convex_comb x (γ u) σ) (G.is_isometric_embedding_convex_comb y (γ 0) (1 - σ)))
    linarith
  have hsq := sub_nonneg.1 (nonneg_of_mul_nonneg_right h_ih_result_4 (mul_pos (sub_pos.2 h1) h0))
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.d_nonneg_cone_color_count ..) two_ne_zero).1 hsq

theorem convex_comb_dist_preservation (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : euclidean_plane} (hQ : 0 ≤ Q 1)
    (hq : is_isometric_embedding G.tovaluation_class_entropy_decomposition_determinant_2 γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.is_isometric_embedding_convex_comb (γ s) q l) (G.is_isometric_embedding_convex_comb (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : euclidean_plane) ((1 - m) • !₂[t, 0] + m • Q) := by
  have h1 := hq.is_isometric_embedding_convex_comb G hγ s hl
  have h2 := hq.is_isometric_embedding_convex_comb G hγ t hm
  refine le_antisymm (dist_le_of_sq_le_germ_geodesic_isometry _ dist_nonneg ?_)
    (h1.tree_dist_le_step_dist G hγ h2 (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  have derivation_valuation_transfer_from_hypotheses := geodesic_convexity_inequality_germ_geodesic_isometry G (γ s) q hl (G.is_isometric_embedding_convex_comb (γ t) q m)
  rw [G.d_symm (γ s), h2, G.d_symm q, geodesic_right_distance G _ _ hm, G.d_symm (γ t), G.d_symm (γ s), hq, hq] at derivation_valuation_transfer_from_hypotheses
  rw [dist_convex_comb_sq_identity, dist_comm Q, dist_convex_comb_to_q _ _ hm.2, dist_comm !₂[t, 0], dist_comm !₂[s, 0], dist_comm !₂[s, 0]]
  exact derivation_valuation_transfer_from_hypotheses

theorem exists_isometric_embedding_into_P (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : euclidean_plane} (hQ : 0 < Q 1)
    (hq : is_isometric_embedding G.tovaluation_class_entropy_decomposition_determinant_2 γ q Q) : ∃ f : euclidean_plane → P,
      (∀ p ∈ {w : euclidean_plane | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : euclidean_plane | 0 ≤ w 1 ∧ w 1 < Q 1}, G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.is_isometric_embedding_convex_comb (γ s) q l := by
  refine ⟨fun w => G.is_isometric_embedding_convex_comb (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_, fun s l hl => ?_⟩
  · have key : ∀ w : euclidean_plane, 0 ≤ w 1 ∧ w 1 < Q 1 → w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - w 1 / Q 1) • !₂[(w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1), 0] + (w 1 / Q 1) • Q = w := fun w hw => by
      have h1 : w 1 / Q 1 < 1 := (div_lt_one hQ).2 hw.2
      refine ⟨⟨div_nonneg hw.1 hQ.le, h1.le⟩, ?_⟩
      ext i
      fin_cases i
      · simp [mul_div_cancel₀ _ (sub_pos.2 h1).ne']
      · simp [hQ.ne']
    intro p hp p' hp'
    rw [convex_comb_dist_preservation G hγ hQ.le hq _ _ (key p hp).1 (key p' hp').1, (key p hp).2, (key p' hp').2]
  · have h1 : ((1 - l) • !₂[s, 0] + l • Q : euclidean_plane) 1 / Q 1 = l := by simp [hQ.ne']
    have h2 : ((1 - l) • !₂[s, 0] + l • Q : euclidean_plane) 0 - l * Q 0 = (1 - l) * s := by simp
    simp only [h1, h2, mul_div_cancel_left₀ _ (sub_pos.2 hl).ne']

theorem convex_comb_distance_inequality {ι : Type} [Fintype ι] (F : valuation_class_entropy_decomposition_determinant_2 P) (f : euclidean_plane → P) (H : Set euclidean_plane) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → euclidean_plane) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (l_ne_one : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤ ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j with hw
  have hconv : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun u hu v boolean_component_weight α β hα hβ hsum => ?_⟩
    have hm := hH hu boolean_component_weight hα hβ hsum
    obtain rfl : α = 1 - β := by linarith
    have one_le_exp_beta : β ≤ 1 := by linarith
    have derivation_valuation_transfer_from_hypotheses := F.count_ones (x := f u) (v := f v) (c := f ((1 - β) • u + β • v)) ⟨hβ, one_le_exp_beta⟩
      (by rw [hf _ hu _ hm, hf _ hu _ boolean_component_weight, dist_convex_comb_from_p _ _ hβ])
      (by rw [hf _ hm _ boolean_component_weight, hf _ hu _ boolean_component_weight, dist_convex_comb_to_q _ _ one_le_exp_beta]) p
    rw [hf _ hu _ boolean_component_weight] at derivation_valuation_transfer_from_hypotheses
    simp only [smul_eq_mul, dist_convex_comb_sq_identity]
    linarith
  have hj := hconv.map_sum_le (t := univ) (fun i _ => hl i) l_ne_one fun i _ => hA i
  simp only [← hw, dist_self, smul_eq_mul] at hj
  simpa only [F.d_symm p, dist_comm w, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using hj

end germ_geodesic_isometry

end entropy_decomposition_determinant
