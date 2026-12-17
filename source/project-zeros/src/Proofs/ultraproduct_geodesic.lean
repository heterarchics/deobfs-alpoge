module

public import Proofs.geodesic_square_embedding

@[expose] public section

open Set Filter Topology

namespace entropy_decomposition_determinant

namespace geodesic_square_embedding

theorem ultraproduct_metric_geodesic_exists {P : ℕ → Type} (G : ∀ n, convex_space (P n)) (o : ∀ n, P n)
    (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : convex_space Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.convex_comb_preserved p q r) = (G n).convex_comb_preserved (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  obtain ⟨F, hF, -⟩ := valuation_class_entropy_decomposition_determinant_3.ultrafilter_limit_of_bounded_family 𝒰 (fun n => (G n).tovaluation_class_entropy_decomposition_determinant_3.preimage_2 fun q : Q => q.1 n)
    fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ => ⟨b + b', Eventually.of_forall fun n => by
      have := (G n).distance_triangle_inequality_entropy_valuation_growth (p n) (o n) (q n)
      rw [(G n).distance_symmetric_cone_color_count (p n) (o n)] at this
      simp only [valuation_class_entropy_decomposition_determinant_3.pullback_distance_simp]
      linarith [hb n, hb' n]⟩
  have hg : ∀ (p q : Q) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      ∃ b, ∀ n, (G n).d (o n) ((G n).convex_comb_preserved (p.1 n) (q.1 n) r) ≤ b := by
    rintro ⟨p, b, hb⟩ ⟨q, b', hb'⟩ r hr
    refine ⟨b + (b + b'), fun n => ?_⟩
    have h1 := (G n).distance_triangle_inequality_entropy_valuation_growth (o n) (p n) ((G n).convex_comb_preserved (p n) (q n) r)
    have h2 := (G n).distance_triangle_inequality_entropy_valuation_growth (p n) (o n) (q n)
    have h3 := mul_le_of_le_one_left ((G n).d_is_nonneg (p n) (q n)) hr.2
    rw [((G n).d_convex_comb _ _ r hr).1] at h1
    rw [(G n).distance_symmetric_cone_color_count (p n) (o n)] at h2
    linarith [hb n, hb' n]
  let convex_comb_preserved : Q → Q → ℝ → Q := fun p q r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n => (G n).convex_comb_preserved (p.1 n) (q.1 n) r, hg p q r hr⟩ else p
  have hπ : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (convex_comb_preserved p q r).1 n = (G n).convex_comb_preserved (p.1 n) (q.1 n) r :=
    fun n p q r hr => by simp only [convex_comb_preserved, hr, ↓reduceDIte]
  have hd : ∀ p q, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 (F.d p q)) := fun p q => by
    simpa using valuation_class_entropy_decomposition_determinant_3.distance_continuity_under_limit hF p q
  refine ⟨Q, ⟨F, convex_comb_preserved, fun p q r hr => ?_⟩, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩,
    hπ, hd⟩
  have e := fun n => (G n).d_convex_comb (p.1 n) (q.1 n) r hr
  refine ⟨tendsto_nhds_unique (hd p (convex_comb_preserved p q r)) ?_, tendsto_nhds_unique (hd (convex_comb_preserved p q r) q) ?_⟩
  · simpa only [hπ _ p q r hr, fun n => (e n).1] using (hd p q).const_mul r
  · simpa only [hπ _ p q r hr, fun n => (e n).2] using (hd p q).const_mul (1 - r)

variable {Λ P : Type} {pos : Λ → euclidean_plane} {R : ℝ} {c : Bool → Bool → Λ}

noncomputable def normalize_to_unit_interval (R t : ℝ) : ℝ := (t + R) / (2 * R)

theorem clamp_in_unit_interval_geodesic_square_embedding (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : normalize_to_unit_interval R t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem clamp_difference_identity (hR : 0 < R) (s t : ℝ) : (normalize_to_unit_interval R s - normalize_to_unit_interval R t) * (2 * R) = s - t := by
  rw [normalize_to_unit_interval, normalize_to_unit_interval, ← sub_div, div_mul_cancel₀ _ (by positivity)]
  ring

theorem clamp_at_R_eq_one (hR : 0 < R) : normalize_to_unit_interval R R = 1 := by
  rw [normalize_to_unit_interval, div_eq_one_iff_eq (by positivity)]
  ring

theorem clamp_at_neg_R_equals_zero : normalize_to_unit_interval R (-R) = 0 := by
  simp [normalize_to_unit_interval]

theorem dist_sq_expansion_normed_cone_structure (hR : 0 < R) (a b : euclidean_plane) :
    dist a b ^ 2 =
      (2 * R) ^ 2 * ((normalize_to_unit_interval R (a 0) - normalize_to_unit_interval R (b 0)) ^ 2 + (normalize_to_unit_interval R (a 1) - normalize_to_unit_interval R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    ← clamp_difference_identity hR (a 0), ← clamp_difference_identity hR (a 1)]
  ring

noncomputable def transform_state (G : convex_space P) (k : Bool → Bool → P) (R : ℝ) (a : euclidean_plane) : P :=
  double_geodesic_interpolation G (k false false) (k true false) (k true true) (k false true) (normalize_to_unit_interval R (a 0)) (normalize_to_unit_interval R (a 1))

def noncontracting_embedding (pos : Λ → euclidean_plane) (c : Bool → Bool → Λ) (G : convex_space P) (ι : Λ → P) : Prop :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem corner_map_injective {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h0 := congrArg (fun x => pos x 0) h
  have h1 := congrArg (fun x => pos x 1) h
  cases i <;> cases j <;> cases i' <;> cases j' <;> simp [hc] at h0 h1 ⊢ <;> linarith

theorem noncontracting_embedding.corner_pair {G : convex_space P} {ι : Λ → P} (h : noncontracting_embedding pos c G ι) (i j : Bool) {p : Λ}
    (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) :=
  h _ _ fun i' j' he => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := corner_map_injective hR hc h1
    exact hp h2

theorem corner_position_squared_distance (i j : Bool) (a : euclidean_plane) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 *
      (((if i then 1 else 0) - normalize_to_unit_interval R (a 0)) ^ 2 + ((if j then 1 else 0) - normalize_to_unit_interval R (a 1)) ^ 2) := by
  rw [dist_sq_expansion_normed_cone_structure hR, hc]
  cases i <;> cases j <;> simp [clamp_at_R_eq_one hR, clamp_at_neg_R_equals_zero]

theorem noncontracting_embedding.implies_next {G : convex_space P} {ι : Λ → P} (h : noncontracting_embedding pos c G ι) {i j i' j' : Bool}
    (hij : (i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.corner_pair hR hc i j fun he => ?_).trans
    ((pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_)
  · obtain ⟨rfl, rfl⟩ := corner_map_injective hR hc he
    cases i <;> cases j <;> simp at hij
  · rw [corner_position_squared_distance hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [clamp_at_R_eq_one hR, clamp_at_neg_R_equals_zero] at hij ⊢

private theorem noncontracting_embedding.cross_corner_distance_bound_decidable {G : convex_space P} {ι : Λ → P} (h : noncontracting_embedding pos c G ι) (i j i' j' : Bool)
    (hij : (i == i') ≠ (j == j') := by decide) : G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R :=
  h.implies_next hR hc hij

theorem noncontracting_embedding.embedding_distance_bound_geodesic_square_embedding {G : convex_space P} {ι : Λ → P} (h : noncontracting_embedding pos c G ι) {a a' : euclidean_plane}
    (ha : ∀ i, |a i| ≤ R) (ha' : ∀ i, |a' i| ≤ R) :
    G.d (transform_state G (fun i j => ι (c i j)) R a) (transform_state G (fun i j => ι (c i j)) R a') ≤
      |a 0 - a' 0| + |a 1 - a' 1| := by
  have e : ∀ s t, |normalize_to_unit_interval R s - normalize_to_unit_interval R t| * (2 * R) = |s - t| := fun s t => by
    rw [← clamp_difference_identity hR s t, abs_mul, abs_of_pos (mul_pos two_pos hR)]
  rw [← e (a 0), ← e (a 1)]
  exact bilinear_map_lipschitz (h.cross_corner_distance_bound_decidable hR hc false false true false)
    (h.cross_corner_distance_bound_decidable hR hc true false true true) (h.cross_corner_distance_bound_decidable hR hc true true false true)
    (h.cross_corner_distance_bound_decidable hR hc false true false false) (clamp_in_unit_interval_geodesic_square_embedding hR (ha 0)) (clamp_in_unit_interval_geodesic_square_embedding hR (ha 1))
    (clamp_in_unit_interval_geodesic_square_embedding hR (ha' 0)) (clamp_in_unit_interval_geodesic_square_embedding hR (ha' 1))

theorem noncontracting_embedding.embedding_point_distance_eq_dist {G : convex_space P} {ι : Λ → P} (h : noncontracting_embedding pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) +
      G.d (ι (c true false)) (ι (c false true)))
    {a : euclidean_plane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (transform_state G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq := quadrilateral_diagonal_condition G.tovaluation_class_entropy_decomposition_determinant_3 (h.cross_corner_distance_bound_decidable hR hc false false true false)
    (h.cross_corner_distance_bound_decidable hR hc true false true true) (h.cross_corner_distance_bound_decidable hR hc true true false true)
    (h.cross_corner_distance_bound_decidable hR hc false true false false) (by rw [G.distance_symmetric_cone_color_count (ι (c false false))]; linarith)
  have key : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 * (((if i then 1 else 0) -
      normalize_to_unit_interval R (pos p 0)) ^ 2 + ((if j then 1 else 0) - normalize_to_unit_interval R (pos p 1)) ^ 2) := fun i j => by
    rw [← corner_position_squared_distance hR hc]
    by_cases hp' : p = c (!i) (!j)
    · subst hp'
      rw [corner_position_squared_distance hR hc, hc (!i) (!j)]
      cases i <;> cases j <;> simp [clamp_at_R_eq_one hR, clamp_at_neg_R_equals_zero, G.distance_symmetric_cone_color_count (ι (c true true)),
        G.distance_symmetric_cone_color_count (ι (c false true)), sq.ac, sq.norm_cone_card_bound] <;> nlinarith
    · exact pow_le_pow_left₀ (G.d_is_nonneg _ _) (h.corner_pair hR hc i j hp') 2
  simp only [Bool.forall_bool, Bool.false_eq_true, ↓reduceIte] at key
  obtain ⟨⟨bounding_sequence, determinant_nat_abs⟩, index_degree, unit_ball_embedding⟩ := key
  refine (sq_eq_sq₀ (G.d_is_nonneg _ _) dist_nonneg).1 ?_
  rw [dist_sq_expansion_normed_cone_structure hR]
  exact sq.parametrized_distance_squared_exact ⟨by linarith, by linarith, by linarith, by linarith⟩ (clamp_in_unit_interval_geodesic_square_embedding hR (hp 0))
    (clamp_in_unit_interval_geodesic_square_embedding hR (hp 1)) (clamp_in_unit_interval_geodesic_square_embedding hR (ha 0)) (clamp_in_unit_interval_geodesic_square_embedding hR (ha 1))

theorem noncontracting_embedding.bound {G : convex_space P} {ι : Λ → P} (h : noncontracting_embedding pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases hp : p = c true true
  · subst hp
    linarith [G.distance_triangle_inequality_entropy_valuation_growth (ι (c false false)) (ι (c true false)) (ι (c true true)),
      h.cross_corner_distance_bound_decidable hR hc false false true false, h.cross_corner_distance_bound_decidable hR hc true false true true,
      dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.corner_pair hR hc false false hp]

theorem embedding_distance_tendsto {P : ℕ → Type} (G : ∀ n, convex_space (P n)) (ι : ∀ n, Λ → P n)
    (h : ∀ n, noncontracting_embedding pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) +
        (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : euclidean_plane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (transform_state (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hlift, hπ, hlim⟩ := ultraproduct_metric_geodesic_exists G (fun n => ι n (c false false))
    (hyperfilter ℕ)
  choose ι' hι' using fun l => hlift (fun n => ι n l) ⟨_, fun n => (h n).bound hR hc l⟩
  have hd' : ∀ l m, Tendsto (fun n => (G n).d (ι n l) (ι n m)) (hyperfilter ℕ)
      (𝓝 (H.d (ι' l) (ι' m))) := fun l m => by
    simpa only [hι'] using hlim (ι' l) (ι' m)
  have hS : noncontracting_embedding pos c H ι' := fun l m hlm => le_of_tendsto' (hd' l m) fun n => h n l m hlm
  have hdiag := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := 4 * √2 * R)).sub
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop))
    ((hd' _ _).add (hd' _ _)) hd
  rw [sub_zero] at hdiag
  have key := hlim (transform_state H (fun i j => ι' (c i j)) R a) (ι' p)
  rw [hS.embedding_point_distance_eq_dist hR hc hdiag ha hp] at key
  simpa only [transform_state, double_geodesic_interpolation, hπ, hι', clamp_in_unit_interval_geodesic_square_embedding hR (ha 0), clamp_in_unit_interval_geodesic_square_embedding hR (ha 1)] using key

end

end geodesic_square_embedding

end entropy_decomposition_determinant
