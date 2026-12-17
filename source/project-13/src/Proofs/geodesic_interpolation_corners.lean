module

public import Proofs.geodesic_interpolation_distance

@[expose] public section

open Set Filter Topology

namespace entropy_decomposition_determinant

namespace geodesic_square_embedding

theorem ultrafilter_limit_approximation {P : ℕ → Type} (G : ∀ n, convex_space (P n)) (o : ∀ n, P n) (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : convex_space Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.is_isometric_embedding_convex_comb p q r) = (G n).is_isometric_embedding_convex_comb (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  classical
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  have bdd : ∀ p q : Q, ∃ b, ∀ n, (G n).d (p.1 n) (q.1 n) ≤ b := fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ =>
    ⟨b + b', fun n => ((G n).d_triangle_ineq _ (o n) _).trans (add_le_add ((G n).d_symm _ _ ▸ hb n) (hb' n))⟩
  obtain ⟨F, hF, -⟩ := valuation_class_entropy_decomposition_determinant_2.ultrafilter_limit_exists_rmk_norm_duality 𝒰 (fun n => (G n).reindex_T fun q : Q => q.1 n) fun p q =>
    (bdd p q).imp fun b hb => .of_forall fun n => by rw [valuation_class_entropy_decomposition_determinant_2.map_d_valuation]; exact hb n
  have lim : ∀ p q : Q, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 (F.d p q)) := fun p q => by
    simpa only [valuation_class_entropy_decomposition_determinant_2.map_d_valuation] using valuation_class_entropy_decomposition_determinant_2.val_convergence_implies_d_convergence hF p q
  have h_bounded_dist : ∀ p q : Q, ∀ r ∈ Icc (0 : ℝ) 1, ∃ b, ∀ n, (G n).d (o n) ((G n).is_isometric_embedding_convex_comb (p.1 n) (q.1 n) r) ≤ b :=
    fun p q r hr => by
      obtain ⟨b, hb⟩ := p.2
      obtain ⟨b', hb'⟩ := bdd p q
      refine ⟨b + b', fun n => ((G n).d_triangle_ineq _ (p.1 n) _).trans (add_le_add (hb n) ?_)⟩
      rw [((G n).d_convex_comb _ _ r hr).1]
      exact (mul_le_of_le_one_left ((G n).d_nonneg_cone_color_count _ _) hr.2).trans (hb' n)
  let is_isometric_embedding_convex_comb : Q → Q → ℝ → Q := fun p q r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n => (G n).is_isometric_embedding_convex_comb (p.1 n) (q.1 n) r, h_bounded_dist p q r hr⟩ else p
  have h_sum_bound_13 : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (is_isometric_embedding_convex_comb p q r).1 n = (G n).is_isometric_embedding_convex_comb (p.1 n) (q.1 n) r := fun n p q r hr => by
    simp only [is_isometric_embedding_convex_comb, dite_eq_left hr]
  refine ⟨Q, ⟨F, is_isometric_embedding_convex_comb, fun p q r hr => ⟨?_, ?_⟩⟩, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩, h_sum_bound_13, lim⟩
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul r).congr fun n => ?_)
    rw [h_sum_bound_13 n p q r hr, ((G n).d_convex_comb _ _ r hr).1]
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul (1 - r)).congr fun n => ?_)
    rw [h_sum_bound_13 n p q r hr, ((G n).d_convex_comb _ _ r hr).2]

variable {Λ P : Type} {pos : Λ → euclidean_plane} {R : ℝ} {c : Bool → Bool → Λ}

noncomputable def normalize_to_unit_interval (R t : ℝ) : ℝ := (t + R) / (2 * R)

theorem normalize_to_unit_interval_mem (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : normalize_to_unit_interval R t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [(abs_le.1 ht).1]) (by positivity),
    (div_le_one (by positivity)).2 (by linarith [(abs_le.1 ht).2])⟩

theorem normalize_to_unit_interval_sub_mul (hR : 0 < R) (s t : ℝ) : (normalize_to_unit_interval R s - normalize_to_unit_interval R t) * (2 * R) = s - t := by
  unfold normalize_to_unit_interval; field_simp; ring

theorem normalize_at_R (hR : 0 < R) : normalize_to_unit_interval R R = 1 := by
  unfold normalize_to_unit_interval; field_simp; ring

theorem normalize_at_neg_R_vanishes : normalize_to_unit_interval R (-R) = 0 := by simp [normalize_to_unit_interval]

theorem dist_sq_formula_geodesic_square_embedding (hR : 0 < R) (a b : euclidean_plane) :
    dist a b ^ 2 = (2 * R) ^ 2 * ((normalize_to_unit_interval R (a 0) - normalize_to_unit_interval R (b 0)) ^ 2 + (normalize_to_unit_interval R (a 1) - normalize_to_unit_interval R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, ← normalize_to_unit_interval_sub_mul hR (a 0),
    ← normalize_to_unit_interval_sub_mul hR (a 1)]
  ring

noncomputable def swap_pair_weight (G : convex_space P) (k : Bool → Bool → P) (R : ℝ) (a : euclidean_plane) : P :=
  double_geodesic_interpolation G (k false false) (k true false) (k true true) (k false true) (normalize_to_unit_interval R (a 0)) (normalize_to_unit_interval R (a 1))

def noncontracting_embedding (pos : Λ → euclidean_plane) (c : Bool → Bool → Λ) (G : convex_space P) (ι : Λ → P) : Prop :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem corner_injective {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h' := (hc i j).symm.trans ((congrArg pos h).trans (hc i' j'))
  have h0 : (if i then R else -R) = if i' then R else -R := congrArg (· 0) h'
  have h1 : (if j then R else -R) = if j' then R else -R := congrArg (· 1) h'
  constructor
  · cases i <;> cases i' <;> simp at h0 ⊢ <;> linarith
  · cases j <;> cases j' <;> simp at h1 ⊢ <;> linarith

theorem noncontracting_embedding.corner_pair {G : convex_space P} {ι : Λ → P} (h : noncontracting_embedding pos c G ι) (i j : Bool) {p : Λ} (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) := by
  refine h _ _ fun i' j' he => hp ?_
  obtain ⟨rfl, rfl⟩ := corner_injective hR hc (congrArg Prod.fst he)
  exact congrArg Prod.snd he

theorem dist_corner_formula (i j : Bool) (a : euclidean_plane) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 * (((if i then 1 else 0) - normalize_to_unit_interval R (a 0)) ^ 2 + ((if j then 1 else 0) - normalize_to_unit_interval R (a 1)) ^ 2) := by
  rw [dist_sq_formula_geodesic_square_embedding hR, hc]
  cases i <;> cases j <;> simp [normalize_at_R hR, normalize_at_neg_R_vanishes]

theorem noncontracting_embedding.cycle_depth_indicator {G : convex_space P} {ι : Λ → P} (h : noncontracting_embedding pos c G ι) {i j i' j' : Bool} (hij : (i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.corner_pair hR hc i j fun he => hij ?_).trans (le_of_sq_le_sq ?_ (by positivity))
  · obtain ⟨rfl, rfl⟩ := corner_injective hR hc he
    cases i <;> cases j <;> rfl
  · rw [dist_corner_formula hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [normalize_at_R hR, normalize_at_neg_R_vanishes] at hij ⊢

theorem noncontracting_embedding.interp_lipschitz_bound {G : convex_space P} {ι : Λ → P} (h : noncontracting_embedding pos c G ι) {a a' : euclidean_plane} (ha : ∀ i, |a i| ≤ R)
    (ha' : ∀ i, |a' i| ≤ R) :
    G.d (swap_pair_weight G (fun i j => ι (c i j)) R a) (swap_pair_weight G (fun i j => ι (c i j)) R a') ≤ |a 0 - a' 0| + |a 1 - a' 1| := by
  refine (param_map_lipschitz (L := 2 * R) (h.cycle_depth_indicator hR hc (by simp)) (h.cycle_depth_indicator hR hc (by simp)) (h.cycle_depth_indicator hR hc (by simp))
    (h.cycle_depth_indicator hR hc (by simp)) (normalize_to_unit_interval_mem hR (ha 0)) (normalize_to_unit_interval_mem hR (ha 1)) (normalize_to_unit_interval_mem hR (ha' 0))
    (normalize_to_unit_interval_mem hR (ha' 1))).trans_eq ?_
  rw [← normalize_to_unit_interval_sub_mul hR (a 0), ← normalize_to_unit_interval_sub_mul hR (a 1), abs_mul _ (2 * R), abs_mul _ (2 * R),
    abs_of_pos (show 0 < 2 * R by positivity)]

theorem noncontracting_embedding.morphism_a_b_formula {G : convex_space P} {ι : Λ → P} (h : noncontracting_embedding pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)))
    {a : euclidean_plane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (swap_pair_weight G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq : square_with_diagonals G.tovaluation_class_entropy_decomposition_determinant_2 (2 * R) (ι (c false false)) (ι (c true false)) (ι (c true true)) (ι (c false true)) :=
    square_from_side_and_diagonal_bounds _ (h.cycle_depth_indicator hR hc (by simp)) (h.cycle_depth_indicator hR hc (by simp)) (h.cycle_depth_indicator hR hc (by simp))
      (h.cycle_depth_indicator hR hc (by simp)) (by rw [G.d_symm (ι (c false false))]; linarith)
  have of_target : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 *
      (((if i then 1 else 0) - normalize_to_unit_interval R (pos p 0)) ^ 2 + ((if j then 1 else 0) - normalize_to_unit_interval R (pos p 1)) ^ 2) := fun i j => by
    by_cases he : p = c (!i) (!j)
    · have diag : G.d (ι (c i j)) (ι (c (!i) (!j))) ^ 2 = 2 * (2 * R) ^ 2 := by
        cases i <;> cases j
        exacts [sq.ac, G.d_symm _ _ ▸ sq.build_step_result, sq.build_step_result, G.d_symm _ _ ▸ sq.ac]
      rw [he, diag, hc]
      cases i <;> cases j <;> simp [normalize_at_R hR, normalize_at_neg_R_vanishes] <;> linarith
    · rw [← dist_corner_formula hR hc]
      exact pow_le_pow_left₀ (G.d_nonneg_cone_color_count _ _) (h.corner_pair hR hc i j he) 2
  refine (sq_eq_sq₀ (G.d_nonneg_cone_color_count _ _) dist_nonneg).1 ?_
  rw [dist_sq_formula_geodesic_square_embedding hR]
  exact sq.param_distance_exact_formula ⟨by simpa using of_target false false, by simpa using of_target true false, by simpa using of_target true true,
    by simpa using of_target false true⟩ (normalize_to_unit_interval_mem hR (hp 0)) (normalize_to_unit_interval_mem hR (hp 1)) (normalize_to_unit_interval_mem hR (ha 0)) (normalize_to_unit_interval_mem hR (ha 1))

theorem noncontracting_embedding.bound {G : convex_space P} {ι : Λ → P} (h : noncontracting_embedding pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases he : p = c true true
  · have := G.d_triangle_ineq (ι (c false false)) (ι (c true false)) (ι (c true true))
    have h₁ := h.cycle_depth_indicator hR hc (i := false) (j := false) (i' := true) (j' := false) (by simp)
    have h₂ := h.cycle_depth_indicator hR hc (i := true) (j := false) (i' := true) (j' := true) (by simp)
    rw [he]
    linarith [dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.corner_pair hR hc false false he]

theorem tendsto_approximation_convergence {P : ℕ → Type} (G : ∀ n, convex_space (P n)) (ι : ∀ n, Λ → P n) (h : ∀ n, noncontracting_embedding pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) + (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : euclidean_plane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (swap_pair_weight (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hsurj, h_sum_bound_13, hlim⟩ := ultrafilter_limit_approximation G (fun n => ι n (c false false)) (hyperfilter ℕ)
  choose ι' hι using fun p => hsurj (fun n => ι n p) ⟨_, fun n => (h n).bound hR hc p⟩
  have short : noncontracting_embedding pos c H ι' := fun p q hpq =>
    le_of_tendsto' (hlim _ _) fun n => by rw [hι, hι]; exact h n p q hpq
  have full : 4 * √2 * R - 0 ≤
      H.d (ι' (c true true)) (ι' (c false false)) + H.d (ι' (c true false)) (ι' (c false true)) :=
    le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
      ((hlim _ _).add (hlim _ _)) fun n => by simpa only [hι] using hd n
  rw [← short.morphism_a_b_formula hR hc (by linarith) ha hp]
  refine (hlim _ _).congr fun n => ?_
  simp only [swap_pair_weight, double_geodesic_interpolation, h_sum_bound_13 n _ _ _ (normalize_to_unit_interval_mem hR (ha 0)), h_sum_bound_13 n _ _ _ (normalize_to_unit_interval_mem hR (ha 1)), hι]

end

end geodesic_square_embedding

end entropy_decomposition_determinant
