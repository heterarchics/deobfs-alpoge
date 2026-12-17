module

public import Proofs.geodesic_distance_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace germ_geodesic_isometry
variable {P : Type} (G : convex_space P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def clamp_to_unit_interval (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem trunc_one_in_unit_interval (r : ℝ) : clamp_to_unit_interval r ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem trunc_one_id_on_unit_interval {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : clamp_to_unit_interval r = r :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hr)

theorem germ_scaled_distance_bounded (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.convex_comb_preserved (p.1 n) (q.1 n) (clamp_to_unit_interval r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hc := trunc_one_in_unit_interval r
  refine ⟨b + b', fun n => ?_⟩
  have h := convex_combination_triangle_ineq_germ_geodesic_isometry_3 G.tovaluation_class_entropy_decomposition_determinant_3 hc (G.d_convex_comb (p.1 n) (q.1 n) _ hc).1
    (G.d_convex_comb _ _ _ hc).2 z
  rw [G.distance_symmetric_cone_color_count (p.1 n), G.distance_symmetric_cone_color_count (q.1 n), G.distance_symmetric_cone_color_count] at h
  have h0 := hb 0
  have k_nonneg := hb' 0
  simp only [Nat.cast_zero, zero_mul] at h0 k_nonneg
  nlinarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n, hc.1, hc.2,
    mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 (hb n)), mul_nonneg hc.1 (sub_nonneg.2 (hb' n))]

noncomputable def germ_binary_op (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.convex_comb_preserved (p.1 n) (q.1 n) (clamp_to_unit_interval r), germ_scaled_distance_bounded G z p q r⟩

theorem germ_point_scaled_distance_bounded (p : P) (t : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.convex_comb_preserved z p (clamp_to_unit_interval (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [interior_point_dist_from_p G _ _ (trunc_one_in_unit_interval _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.d_is_nonneg _ _)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc (n : ℝ) * clamp_to_unit_interval (t / n) ≤ n * |t / n| := mul_le_mul_of_nonneg_left (by
        rw [clamp_to_unit_interval, Set.coe_projIcc]
        exact max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))) n.cast_nonneg
    _ = |t| := by rw [abs_div, Nat.abs_cast]; field_simp

noncomputable def upper_set (p : P) (t : ℝ) : Germ G z :=
  ⟨fun n => G.convex_comb_preserved z p (clamp_to_unit_interval (t / n)), germ_point_scaled_distance_bounded G z p t⟩

def germ_dilation (n : ℕ) : valuation_class_entropy_decomposition_determinant_3 (Germ G z) :=
  (G.preimage_2 fun p : Germ G z => p.1 n).scaling n (Nat.cast_nonneg n)

theorem germ_dilation_distance_formula (n : ℕ) (p q : Germ G z) : (germ_dilation G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  simp [germ_dilation]

theorem eventually_nonzero_and_ratio_in_unit_interval {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop ⌈t⌉₊),
    Nat.hyperfilter_le_atTop (eventually_ne_atTop 0)] with n hn h0
  exact ⟨Nat.cast_ne_zero.2 h0, div_nonneg ht n.cast_nonneg,
    div_le_one_of_le₀ (Nat.ceil_le.1 hn) n.cast_nonneg⟩

def convex_cone_with_addition {Q : Type} (G₁ : valuation_class_entropy_decomposition_determinant_3 Q) (upper_set : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t →
    Tendsto (fun n : ℕ => n * G.d (G.convex_comb_preserved z p (s / n)) (G.convex_comb_preserved z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (upper_set p s) (upper_set p' t)))

theorem cone_exists : ∃ (Q : Type) (G₁ : convex_space Q) (upper_set : P → ℝ → Q), (∀ O, G.valuation_ordering_property O → G₁.valuation_ordering_property O) ∧
    (∀ x : valuation_data_entropy_decomposition_determinant_3 P, G₁.val { x with y := fun v => upper_set (x.y v) 1 } ≤ G.val x) ∧
      convex_cone_with_addition G z G₁.tovaluation_class_entropy_decomposition_determinant_3 upper_set := by
  obtain ⟨F, hF, infimum_related_value⟩ := valuation_class_entropy_decomposition_determinant_3.ultrafilter_limit_of_bounded_family (hyperfilter ℕ) (germ_dilation G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', .of_forall fun n => ?_⟩
    have h := G.distance_triangle_inequality_entropy_valuation_growth (p.1 n) z (q.1 n)
    rw [G.distance_symmetric_cone_color_count (p.1 n) z] at h
    rw [germ_dilation_distance_formula]
    linarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n]
  have hd := valuation_class_entropy_decomposition_determinant_3.distance_continuity_under_limit hF
  refine ⟨Germ G z, ⟨F, germ_binary_op G z, fun p q r hr => ⟨tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul r).congr fun n => ?_), tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩⟩, upper_set G z,
    fun O hO => infimum_related_value O (.of_forall fun n => valuation_class_entropy_decomposition_determinant_3.valuation_ordering_property.scaling (hO.preimage_2 _) _ _), fun x => ?_,
    fun p p' s t hs ht => (hd _ _).congr' ?_⟩
  · simp only [germ_dilation_distance_formula, germ_binary_op, trunc_one_id_on_unit_interval hr, (G.d_convex_comb _ _ r hr).1]; ring
  · simp only [germ_dilation_distance_formula, germ_binary_op, trunc_one_id_on_unit_interval hr, (G.d_convex_comb _ _ r hr).2]; ring
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [eventually_nonzero_and_ratio_in_unit_interval zero_le_one] with n ⟨hn, h1⟩
    have := G.rescale_2 x.T (fun _ => z) x.y (fun v => G.convex_comb_preserved z (x.y v) (1 / n)) h1
      fun v => G.d_convex_comb _ _ _ h1
    rw [G.main_conclusion_from_eleven_hypotheses_integral_section_main x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at this
    show (n : ℝ) * G.val (mk_problem_instance x.T fun v => G.convex_comb_preserved z (x.y v) (clamp_to_unit_interval (1 / n))) ≤ _
    rw [trunc_one_id_on_unit_interval h1]
    refine (mul_le_mul_of_nonneg_left this n.cast_nonneg).trans_eq ?_
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul]
  · filter_upwards [eventually_nonzero_and_ratio_in_unit_interval hs, eventually_nonzero_and_ratio_in_unit_interval ht] with n hs' ht'
    rw [germ_dilation_distance_formula]
    show (n : ℝ) * G.d (G.convex_comb_preserved z p (clamp_to_unit_interval (s / n))) (G.convex_comb_preserved z p' (clamp_to_unit_interval (t / n))) = _
    rw [trunc_one_id_on_unit_interval hs'.2, trunc_one_id_on_unit_interval ht'.2]

namespace convex_cone_with_addition
variable {G z} {Q : Type} {G₁ : valuation_class_entropy_decomposition_determinant_3 Q} {upper_set : P → ℝ → Q} (h : convex_cone_with_addition G z G₁ upper_set)
include h

theorem cone_same_point_distance (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (upper_set p s) (upper_set p t) = |s - t| * G.d z p :=
  tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_nonzero_and_ratio_in_unit_interval hs, eventually_nonzero_and_ratio_in_unit_interval ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    rw [geodesic_distance_formula_germ_geodesic_isometry G _ _ hs' ht', ← sub_div, abs_div, Nat.abs_cast]
    field_simp))

theorem cone_origin_distance (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (upper_set p 0) (upper_set p' t) = t * G.d z p' :=
  tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_nonzero_and_ratio_in_unit_interval ht] with n ⟨hn, ht'⟩
    rw [zero_div, dist_zero_implies_equal _ (geodesic_zero_endpoint G z p), interior_point_dist_from_p G _ _ ht']
    field_simp))

theorem cone_unit_fiber_distance_bound (p p' : P) : G₁.d (upper_set p 1) (upper_set p' 1) ≤ G.d p p' :=
  le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) (by
    filter_upwards [eventually_nonzero_and_ratio_in_unit_interval zero_le_one] with n ⟨hn, h1⟩
    exact (mul_le_mul_of_nonneg_left (geodesic_lipschitz_in_q G z p p' h1) n.cast_nonneg).trans_eq
      (by field_simp))

theorem cone_collinear_distance {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : G₁.d (upper_set a s) (upper_set b t) = s * G.d z a + t * G.d z b :=
  tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_nonzero_and_ratio_in_unit_interval hs, eventually_nonzero_and_ratio_in_unit_interval ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    have h1 := G.distance_triangle_inequality_entropy_valuation_growth (G.convex_comb_preserved z a (s / n)) z (G.convex_comb_preserved z b (t / n))
    have h2 := G.distance_triangle_inequality_entropy_valuation_growth a (G.convex_comb_preserved z a (s / n)) b
    have h3 := G.distance_triangle_inequality_entropy_valuation_growth (G.convex_comb_preserved z a (s / n)) (G.convex_comb_preserved z b (t / n)) b
    rw [G.distance_symmetric_cone_color_count _ z, interior_point_dist_from_p G _ _ hs', interior_point_dist_from_p G _ _ ht'] at h1
    rw [hab, G.distance_symmetric_cone_color_count a, interior_point_dist_to_q G _ _ hs'] at h2
    rw [interior_point_dist_to_q G _ _ ht'] at h3
    rw [le_antisymm h1 (by linarith)]
    field_simp))

theorem cone_triangle_inequality_bound (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.convex_comb_preserved z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (upper_set q s) (upper_set p t) ^ 2 ≤
      (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hr := ((((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := s)).mul hi))
    |>.mul_const ((t * G.d z p) ^ 2)).add
      ((((he.pow 2).mul hi).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const
    ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hr ?_).trans_eq (by ring)
  filter_upwards [eventually_nonzero_and_ratio_in_unit_interval hs, eventually_nonzero_and_ratio_in_unit_interval ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have cn := interior_point_squared_triangle G z q hs' (G.convex_comb_preserved z p (t / n))
  rw [interior_point_dist_from_p G _ _ ht'] at cn
  calc _ = (n : ℝ) ^ 2 * G.d (G.convex_comb_preserved z q (s / n)) (G.convex_comb_preserved z p (t / n)) ^ 2 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left cn (sq_nonneg _)
    _ = _ := by field_simp; ring

end convex_cone_with_addition

end germ_geodesic_isometry

end entropy_decomposition_determinant
