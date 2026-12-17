module

public import Proofs.dist_isometry_embedding
public import Proofs.germ_scaled_distance

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace germ_geodesic_isometry
variable {P : Type} {G : convex_space P}

theorem derivative_difference_quotient_limit {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) (k : ℝ) :
    Tendsto (fun n : ℕ => n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  have hn : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) (hyperfilter ℕ) atTop := by
    simpa using tendsto_natCast_atTop_atTop.mono_left
      (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  simpa [div_eq_inv_mul] using h.hasFDerivAt.lim k hn

theorem geodesic_distance_composition_b (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.convex_comb_preserved (G.convex_comb_preserved a b r) b τ) = G.d q (G.convex_comb_preserved a b (r + τ * (1 - r))) := by
  have h1 := mul_le_mul_of_nonneg_right hτ.2 (sub_nonneg.2 hr.2)
  refine dist_zero_left_eq _ (geodesic_point_on_segment G ⟨by nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 hr.2), hr.1],
    by linarith [hr.2]⟩ ((G.distance_triangle_inequality_entropy_valuation_growth a (G.convex_comb_preserved a b r) _).trans_eq ?_) (le_of_eq ?_)) q
  · rw [interior_point_dist_from_p G a b hr, interior_point_dist_from_p G _ b hτ, interior_point_dist_to_q G a b hr]; ring
  · rw [interior_point_dist_to_q G _ b hτ, interior_point_dist_to_q G a b hr]; ring

theorem geodesic_distance_composition_a (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.convex_comb_preserved (G.convex_comb_preserved a b r) a τ) = G.d q (G.convex_comb_preserved a b (r - τ * r)) := by
  have hza : G.d (G.convex_comb_preserved a b r) a = r * G.d a b := by rw [G.distance_symmetric_cone_color_count, interior_point_dist_from_p G a b hr]
  have h1 := mul_le_mul_of_nonneg_right hτ.2 hr.1
  refine dist_zero_left_eq _ (geodesic_point_on_segment G
    ⟨by linarith [hr.1], by linarith [hr.2, mul_nonneg hτ.1 hr.1]⟩
    (le_of_eq ?_) ((G.distance_triangle_inequality_entropy_valuation_growth _ (G.convex_comb_preserved a b r) b).trans_eq ?_)) q
  · rw [G.distance_symmetric_cone_color_count, interior_point_dist_to_q G _ a hτ, hza]; ring
  · rw [G.distance_symmetric_cone_color_count _ (G.convex_comb_preserved a b r), interior_point_dist_from_p G _ a hτ, hza, interior_point_dist_to_q G a b hr]; ring

noncomputable def span_single {Q : Type} (upper_set : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then upper_set b (t / β) else upper_set a (-t / α)

namespace convex_cone_with_addition
variable {Q : Type} {G₁ : valuation_class_entropy_decomposition_determinant_3 Q} {upper_set : P → ℝ → Q}

theorem isometry_segment_distance {z a b : P} (h : convex_cone_with_addition G z G₁ upper_set) (hab : G.d a b = G.d z a + G.d z b)
    (ha : 0 < G.d z a) (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (span_single upper_set a b (G.d z a) (G.d z b) s) (span_single upper_set a b (G.d z a) (G.d z b) t) =
      |s - t| := by
  have key : ∀ u v : ℝ, 0 ≤ u → v < 0 →
      G₁.d (upper_set b (u / G.d z b)) (upper_set a (-v / G.d z a)) = |u - v| := fun u v hu boolean_component_weight => by
    rw [G₁.distance_symmetric_cone_color_count, h.cone_collinear_distance hab (div_nonneg (by linarith) ha.le) (div_nonneg hu hb.le),
      div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne', abs_of_nonneg (by linarith)]
    ring
  unfold span_single
  split_ifs with hs ht ht
  · rw [h.cone_same_point_distance _ (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div,
      abs_of_pos hb, div_mul_cancel₀ _ hb.ne']
  · exact key s t hs (not_le.1 ht)
  · rw [G₁.distance_symmetric_cone_color_count, key t s ht (not_le.1 hs), abs_sub_comm]
  · rw [h.cone_same_point_distance _ (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div,
      abs_div, abs_of_pos ha, div_mul_cancel₀ _ ha.ne', abs_sub_comm s t]
    congr 1; ring

theorem isometry_quadratic_bound {a b q : P} {r κ : ℝ} (h : convex_cone_with_addition G (G.convex_comb_preserved a b r) G₁ upper_set)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.convex_comb_preserved a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (upper_set q s) (span_single upper_set a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.convex_comb_preserved a b r)) * κ * t + (s * G.d q (G.convex_comb_preserved a b r)) ^ 2 := by
  obtain ⟨hr0, hr1⟩ := hr
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0.le, hr1.le⟩
  have hk := derivative_difference_quotient_limit hd (t / G.d a b)
  have h_witness_70 : G.d (G.convex_comb_preserved a b r) q = G.d q (G.convex_comb_preserved a b r) := G.distance_symmetric_cone_color_count ..
  have h1r : 1 - r ≠ 0 := (sub_pos.2 hr1).ne'
  unfold span_single
  split_ifs with ht
  · have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr1) hab
    refine (h.cone_triangle_inequality_bound b q hs (div_nonneg ht hβ.le) (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_nonzero_and_ratio_in_unit_interval (div_nonneg ht hβ.le)] with n ⟨hn, hm⟩
      rw [geodesic_distance_composition_b a b q hr' hm, h_witness_70]
      congr 4; field_simp
    · rw [interior_point_dist_to_q G a b hr', div_mul_cancel₀ _ hβ.ne', h_witness_70]; field_simp; ring
  · have hα : 0 < r * G.d a b := mul_pos hr0 hab
    have ht' : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) hα.le
    refine (h.cone_triangle_inequality_bound a q hs ht' (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_nonzero_and_ratio_in_unit_interval ht'] with n ⟨hn, hm⟩
      rw [geodesic_distance_composition_a a b q hr' hm, h_witness_70]
      congr 4; field_simp; ring
    · rw [G.distance_symmetric_cone_color_count _ a, interior_point_dist_from_p G a b hr', div_mul_cancel₀ _ hα.ne', h_witness_70]; field_simp; ring

theorem isometry_directional_derivative {a b q : P} {r θ : ℝ} (h : convex_cone_with_addition G (G.convex_comb_preserved a b r) G₁ upper_set)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.convex_comb_preserved a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (span_single upper_set a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (span_single upper_set a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    is_isometric_embedding G₁ (span_single upper_set a b (r * G.d a b) ((1 - r) * G.d a b)) (upper_set q s)
      (s • G.d q (G.convex_comb_preserved a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hX : ∀ t, dist (s • G.d q (G.convex_comb_preserved a b r) • !₂[Real.cos θ, Real.sin θ] : euclidean_plane) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.convex_comb_preserved a b r)) * Real.cos θ * t + (s * G.d q (G.convex_comb_preserved a b r)) ^ 2 :=
    fun t => by
      rw [dist_sq_plane_formula]; simp
      linear_combination (s * G.d q (G.convex_comb_preserved a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine isometry_lower_bound_implies G₁ hγ (fun t => (h.isometry_quadratic_bound hr hab hd hs t).trans_eq (hX t).symm) 0 ?_
  rw [← pow_left_inj₀ (G₁.d_is_nonneg ..) dist_nonneg two_ne_zero, hX, span_single, if_pos le_rfl, zero_div,
    G₁.distance_symmetric_cone_color_count, h.cone_origin_distance _ _ hs, G.distance_symmetric_cone_color_count]
  ring

end convex_cone_with_addition

theorem isometric_embedding_existence {Q₁ : Type} {G₁ : convex_space Q₁} {upper_set : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : convex_cone_with_addition G (G.convex_comb_preserved a b r) G₁.tovaluation_class_entropy_decomposition_determinant_3 upper_set) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.convex_comb_preserved a b s)) (-Real.cos θ * G.d a b) r) {A B Q : euclidean_plane}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.convex_comb_preserved a b r) • !₂[Real.cos θ, Real.sin θ]) (h_q_plus_one_bound : 0 < Q 1) {T : ℝ}
    (hT : 1 < T) :
    ∃ f : euclidean_plane → Q₁, (∀ p ∈ {w : euclidean_plane | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      ∀ p' ∈ {w : euclidean_plane | 0 ≤ w 1 ∧ w 1 < T * Q 1}, G₁.d (f p) (f p') = dist p p') ∧
        ∀ i, G₁.d (f (![A, B, Q] i)) (upper_set (![a, b, q] i) 1) = 0 := by
  have hr' := Set.Ioo_subset_Icc_self hr
  have hza : G.d (G.convex_comb_preserved a b r) a = r * G.d a b := by rw [G.distance_symmetric_cone_color_count, interior_point_dist_from_p G a b hr']
  have hzb := interior_point_dist_to_q G a b hr'
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have hγ := h.isometry_segment_distance (a := a) (b := b) (by rw [hza, hzb]; ring) (hza ▸ hα) (hzb ▸ hβ)
  rw [hza, hzb] at hγ
  have valuation_subring_integral : 0 < T := by linarith
  obtain ⟨f, hf, hf'⟩ := exists_isometry_embedding G₁ hγ (q := upper_set q T) (Q := T • Q) (mul_pos valuation_subring_integral h_q_plus_one_bound)
    (by rw [hQ]; exact h.isometry_directional_derivative hr hd hab hγ valuation_subring_integral.le)
  have e0 : ∀ s, f !₂[s, 0] = G₁.convex_comb_preserved (span_single upper_set a b _ _ s) (upper_set q T) 0 := fun s => by
    simpa using hf' s 0 zero_lt_one
  have analytic_approx : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · show G₁.d (f A) (upper_set a 1) = 0
    rw [hA, e0, span_single, if_neg (not_le.2 (by linarith)), neg_neg, div_self hα.ne']
    exact geodesic_zero_endpoint G₁ _ _
  · show G₁.d (f B) (upper_set b 1) = 0
    rw [hB, e0, span_single, if_pos hβ.le, div_self hβ.ne']
    exact geodesic_zero_endpoint G₁ _ _
  · have e := hf' 0 T⁻¹ analytic_approx
    rw [smul_smul, inv_mul_cancel₀ valuation_subring_integral.ne', one_smul,
      show (1 - T⁻¹) • (!₂[0, 0] : euclidean_plane) = 0 by ext j; fin_cases j <;> simp, zero_add] at e
    show G₁.d (f Q) (upper_set q 1) = 0
    rw [e, span_single, if_pos le_rfl, zero_div, G₁.distance_symmetric_cone_color_count]
    refine geodesic_point_on_segment G₁ ⟨(inv_pos.2 valuation_subring_integral).le, analytic_approx.le⟩ ?_ ?_
    · rw [h.cone_origin_distance _ _ zero_le_one, h.cone_origin_distance _ _ valuation_subring_integral.le, one_mul, inv_mul_cancel_left₀ valuation_subring_integral.ne']
    · rw [h.cone_same_point_distance _ zero_le_one valuation_subring_integral.le, h.cone_origin_distance _ _ valuation_subring_integral.le, abs_sub_comm,
        abs_of_pos (by linarith)]
      exact le_of_eq (by field_simp)

theorem halfplane_convex (h : ℝ) : Convex ℝ {w : euclidean_plane | 0 ≤ w 1 ∧ w 1 < h} :=
  have hl : IsLinearMap ℝ fun w : euclidean_plane => w 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  (convex_halfSpace_ge hl 0).inter (convex_halfSpace_lt hl h)

theorem halfplane_neighborhood {h : ℝ} {c : euclidean_plane} (h0 : 0 < c 1) (h1 : c 1 < h) :
    {w : euclidean_plane | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  mem_of_superset ((isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : euclidean_plane →L[ℝ] ℝ).continuous
    ).mem_nhds ⟨h0, h1⟩) fun _ hw => ⟨hw.1.le, hw.2⟩

theorem flat_approximation_bound_germ_geodesic_isometry (G : convex_space P) (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.convex_comb_preserved a b r))
    (hd : HasDerivAt (fun s => G.d q (G.convex_comb_preserved a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : euclidean_plane) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.convex_comb_preserved a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.diophantine_approximation_main_4 ∧ (∀ O, G.valuation_ordering_property O → F'.valuation_ordering_property O) ∧
      ∀ (x : valuation_data_entropy_decomposition_determinant_3 P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.bounded_support_condition N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N := by
  obtain ⟨Q₁, G₁, upper_set, infimum_related_value, complex_sign_to_zmod2, hcone⟩ := cone_exists G (G.convex_comb_preserved a b r)
  have h_q_plus_one_bound : 0 < Q 1 := by
    rw [hQ]; simpa using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  obtain ⟨f, hf, h_bound_115⟩ := isometric_embedding_existence hcone hr hab hd hA hB hQ h_q_plus_one_bound
    (lt_add_of_pos_right 1 (div_pos hc h_q_plus_one_bound))
  rw [show (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 by field_simp] at hf
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : euclidean_plane | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := by
    intro i; fin_cases i <;> simp [hA, hB, hc, h_q_plus_one_bound.le] <;> linarith
  obtain ⟨F', hhom, h_j_related, hle⟩ := G₁.flat_extension_from_isometric_embedding f _ (halfplane_convex _) c
    (halfplane_neighborhood hc (by linarith)) hf
  refine ⟨F', hhom, fun O hO => h_j_related O (infimum_related_value O hO), fun x N ε l hN hε hl h_homogeneous => ?_⟩
  calc _ ≤ G₁.val { x with y := fun v => f (∑ j, l v j • ![A, B, Q] j) } :=
        (hle _ fun v => by
          simpa using (halfplane_convex _).sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
          ).trans_eq (by simp)
    _ ≤ G₁.val { x with y := fun v => upper_set (x.y v) 1 } + ε * N :=
      G₁.perturbation_valuation_bound_entropy_valuation_growth (x := { x with y := fun v => upper_set (x.y v) 1 }) hN _ hε fun v => by
        refine dist_sq_le_implies_le _ hε ((convex_comb_distance_ineq _ f _ (halfplane_convex _) hf _ hmem _ (hl v).1 (hl v).2
          _).trans ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _)
            ((hl v).1 i)).trans (h_homogeneous v)))
        rw [dist_zero_left_eq _ (h_bound_115 i)]
        exact pow_le_pow_left₀ (G₁.d_is_nonneg ..) (hcone.cone_unit_fiber_distance_bound _ _) 2
    _ ≤ G.val x + ε * N := by linarith [complex_sign_to_zmod2 x]

end germ_geodesic_isometry

end entropy_decomposition_determinant
