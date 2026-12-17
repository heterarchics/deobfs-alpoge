module

public import Proofs.isometric_embedding_dist
public import Proofs.germ_geodesic_isometry

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace germ_geodesic_isometry
variable {P : Type} {G : convex_space P}

theorem tendsto_scaled_difference_quotient {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) (k : ℝ) :
    Tendsto (fun n : ℕ => n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  have hc : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop
  have := (h.hasFDerivAt.lim k hc).mono_left Nat.hyperfilter_le_atTop
  simpa [div_eq_inv_mul] using this

theorem geodesic_distance_composition (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.is_isometric_embedding_convex_comb (G.is_isometric_embedding_convex_comb a b r) b τ) = G.d q (G.is_isometric_embedding_convex_comb a b (r + τ * (1 - r))) := by
  have h0 : 0 ≤ τ * (1 - r) := mul_nonneg hτ.1 (sub_nonneg.2 hr.2)
  have hm : r + τ * (1 - r) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by nlinarith [hr.2, hτ.2]⟩
  refine (dist_zero_left_eq _ (geodesic_unique_characterization G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [geodesic_param_distance G a b hr hm, geodesic_right_distance G a b hr, sub_add_cancel_left, abs_neg, abs_of_nonneg h0, mul_assoc]
  · rw [geodesic_right_distance G a b hm, geodesic_right_distance G a b hr]; ring

theorem geodesic_distance_reverse_composition (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.is_isometric_embedding_convex_comb (G.is_isometric_embedding_convex_comb a b r) a τ) = G.d q (G.is_isometric_embedding_convex_comb a b (r - τ * r)) := by
  have h0 : 0 ≤ τ * r := mul_nonneg hτ.1 hr.1
  have hm : r - τ * r ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [hr.1, hτ.2], by linarith [hr.2]⟩
  refine (dist_zero_left_eq _ (geodesic_unique_characterization G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [geodesic_param_distance G a b hr hm, G.d_symm _ a, geodesic_left_distance G a b hr, sub_sub_cancel, abs_of_nonneg h0, mul_assoc]
  · rw [G.d_symm _ a, G.d_symm _ a, geodesic_left_distance G a b hm, geodesic_left_distance G a b hr]; ring

noncomputable def span_single {Q : Type} (upper_set : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then upper_set b (t / β) else upper_set a (-t / α)

namespace cone_structure_probabilistic_independence_bounds
variable {Q : Type} {G₁ : valuation_class_entropy_decomposition_determinant_2 Q} {upper_set : P → ℝ → Q}

theorem extension_d_map_identity {z a b : P} (h : cone_structure_probabilistic_independence_bounds G z G₁ upper_set) (hab : G.d a b = G.d z a + G.d z b) (ha : 0 < G.d z a)
    (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (span_single upper_set a b (G.d z a) (G.d z b) s) (span_single upper_set a b (G.d z a) (G.d z b) t) = |s - t| := by
  have H_dominates_image : ∀ s t : ℝ, 0 ≤ s → t < 0 → G₁.d (upper_set a (-t / G.d z a)) (upper_set b (s / G.d z b)) = s - t := fun s t hs ht => by
    rw [h.cone_distance_additive_on_geodesics hab (div_nonneg (by linarith) ha.le) (div_nonneg hs hb.le), div_mul_cancel₀ _ ha.ne',
      div_mul_cancel₀ _ hb.ne']
    ring
  unfold span_single
  split_ifs with hs ht ht
  · rw [h.cone_distance_same_point b (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div, abs_of_pos hb,
      div_mul_cancel₀ _ hb.ne']
  · rw [G₁.d_symm, H_dominates_image s t hs (not_le.1 ht), abs_of_nonneg (by linarith)]
  · rw [H_dominates_image t s ht (not_le.1 hs), abs_sub_comm, abs_of_nonneg (by linarith)]
  · rw [h.cone_distance_same_point a (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div, abs_div,
      abs_of_pos ha, div_mul_cancel₀ _ ha.ne', neg_sub_neg, abs_sub_comm]

theorem quadratic_bound_on_embedding_distance {a b q : P} {r κ : ℝ} (h : cone_structure_probabilistic_independence_bounds G (G.is_isometric_embedding_convex_comb a b r) G₁ upper_set) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : HasDerivAt (fun s => G.d q (G.is_isometric_embedding_convex_comb a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (upper_set q s) (span_single upper_set a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.is_isometric_embedding_convex_comb a b r)) * κ * t + (s * G.d q (G.is_isometric_embedding_convex_comb a b r)) ^ 2 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have h0 := hr.1
  have h1 := sub_pos.2 hr.2
  unfold span_single
  split_ifs with ht
  · have hτ : 0 ≤ t / ((1 - r) * G.d a b) := by positivity
    refine (h.cone_distance_squared_inequality b q hs hτ ((tendsto_scaled_difference_quotient        hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_n_nonzero_and_t_over_n_in_unit_interval hτ] with n         ⟨hn, hn'⟩
      rw [geodesic_distance_composition a b q hr' hn', G.d_symm       _ q]
      congr 4
      field_simp
    · rw [geodesic_right_distance G a b hr', G.d_symm _ q]
      field_simp
      ring
  · have hτ : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) (by positivity)
    refine (h.cone_distance_squared_inequality a q hs hτ ((tendsto_scaled_difference_quotient hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [eventually_n_nonzero_and_t_over_n_in_unit_interval hτ] with n ⟨hn, hn'⟩
      rw [geodesic_distance_reverse_composition a b q hr' hn', G.d_symm _ q]
      congr 4
      field_simp
      ring
    · rw [G.d_symm _ a, geodesic_left_distance G a b hr', G.d_symm _ q]
      field_simp
      ring

theorem smooth_curve_existence {a b q : P} {r θ : ℝ} (h : cone_structure_probabilistic_independence_bounds G (G.is_isometric_embedding_convex_comb a b r) G₁ upper_set) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.is_isometric_embedding_convex_comb a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (span_single upper_set a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (span_single upper_set a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    is_isometric_embedding G₁ (span_single upper_set a b (r * G.d a b) ((1 - r) * G.d a b)) (upper_set q s)
      (s • G.d q (G.is_isometric_embedding_convex_comb a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hdist : ∀ t : ℝ, dist (s • G.d q (G.is_isometric_embedding_convex_comb a b r) • !₂[Real.cos θ, Real.sin θ] : euclidean_plane) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.is_isometric_embedding_convex_comb a b r)) * Real.cos θ * t + (s * G.d q (G.is_isometric_embedding_convex_comb a b r)) ^ 2 := fun t => by
    simp only [dist_sq_plane_formula, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (s * G.d q (G.is_isometric_embedding_convex_comb a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine is_isometric_embedding_of_le_and_eq G₁ hγ (fun t => (h.quadratic_bound_on_embedding_distance hr hab hd hs t).trans_eq (hdist t).symm) 0 ?_
  refine (pow_left_inj₀ (G₁.d_nonneg_cone_color_count ..) dist_nonneg two_ne_zero).1 ?_
  rw [hdist, span_single, ite_eq_left le_rfl, zero_div, G₁.d_symm, h.cone_distance_from_origin b q hs, G.d_symm _ q]
  ring

end cone_structure_probabilistic_independence_bounds

theorem isometric_embedding_extension {Q₁ : Type} {G₁ : convex_space Q₁} {upper_set : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : cone_structure_probabilistic_independence_bounds G (G.is_isometric_embedding_convex_comb a b r) G₁.tovaluation_class_entropy_decomposition_determinant_2 upper_set) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.is_isometric_embedding_convex_comb a b s)) (-Real.cos θ * G.d a b) r) {A B Q : euclidean_plane}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.is_isometric_embedding_convex_comb a b r) • !₂[Real.cos θ, Real.sin θ]) (h_q_plus_one_bound : 0 < Q 1) {T : ℝ} (hT : 1 < T) :
    ∃ f : euclidean_plane → Q₁, (∀ p ∈ {w : euclidean_plane | 0 ≤ w 1 ∧ w 1 < T * Q 1}, ∀ p' ∈ {w : euclidean_plane | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      G₁.d (f p) (f p') = dist p p') ∧ ∀ i, G₁.d (f (![A, B, Q] i)) (upper_set (![a, b, q] i) 1) = 0 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have valuation_subring_integral_2 : 0 < T := one_pos.trans hT
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have ha : G.d (G.is_isometric_embedding_convex_comb a b r) a = r * G.d a b := by rw [G.d_symm, geodesic_left_distance G a b hr']
  have hb := geodesic_right_distance G a b hr'
  have hγ := h.extension_d_map_identity (a := a) (b := b) (by rw [ha, hb]; ring) (ha ▸ hα) (hb ▸ hβ)
  rw [ha, hb] at hγ
  have smooth_curve := h.smooth_curve_existence hr hd hab hγ valuation_subring_integral_2.le
  rw [← hQ] at smooth_curve
  obtain ⟨f, hf, h_sum_bound_10⟩ := exists_isometric_embedding_into_P G₁ hγ (Q := T • Q) (mul_pos valuation_subring_integral_2 h_q_plus_one_bound) smooth_curve
  have d_off_diag_zero : ∀ s, G₁.d (f !₂[s, 0]) (span_single upper_set a b (r * G.d a b) ((1 - r) * G.d a b) s) = 0 := fun s => by
    have := h_sum_bound_10 s 0 one_pos
    rw [sub_zero, one_smul, zero_smul, add_zero] at this
    rw [this, geodesic_at_zero]
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · have := d_off_diag_zero (-(r * G.d a b))
    rwa [span_single, ite_eq_right (by linarith), neg_neg, div_self hα.ne', ← hA] at this
  · have := d_off_diag_zero ((1 - r) * G.d a b)
    rwa [span_single, ite_eq_left hβ.le, div_self hβ.ne', ← hB] at this
  · have hl : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
    have hf := h_sum_bound_10 0 T⁻¹ hl
    have existence_special_eigenvector : ((1 - T⁻¹) • !₂[0, 0] + T⁻¹ • T • Q : euclidean_plane) = Q := by
      ext i; fin_cases i <;> simp [valuation_subring_integral_2.ne']
    rw [existence_special_eigenvector, span_single, ite_eq_left le_rfl, zero_div] at hf
    show G₁.d (f Q) (upper_set q 1) = 0
    rw [hf, G₁.d_symm]
    refine geodesic_unique_characterization G₁ ⟨inv_nonneg.2 valuation_subring_integral_2.le, hl.le⟩ (le_of_eq ?_) (le_of_eq ?_)
    · rw [h.cone_distance_from_origin b q zero_le_one, h.cone_distance_from_origin b q valuation_subring_integral_2.le]
      field_simp
    · rw [h.cone_distance_same_point q zero_le_one valuation_subring_integral_2.le, h.cone_distance_from_origin b q valuation_subring_integral_2.le, abs_of_nonpos (by linarith)]
      field_simp
      ring

theorem half_plane_convex (h : ℝ) : Convex ℝ {w : euclidean_plane | 0 ≤ w 1 ∧ w 1 < h} :=
  (convex_Ico (0 : ℝ) h).is_linear_preimage (f := fun w : euclidean_plane => w 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem half_plane_neighborhood {h : ℝ} {c : euclidean_plane} (h0 : 0 < c 1) (h1 : c 1 < h) : {w : euclidean_plane | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  (by fun_prop : Continuous fun w : euclidean_plane => w 1).continuousAt.preimage_mem_nhds (Ico_mem_nhds h0 h1)

theorem flat_approximation_existence_germ_geodesic_isometry (G : convex_space P) (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.is_isometric_embedding_convex_comb a b r))
    (hd : HasDerivAt (fun s => G.d q (G.is_isometric_embedding_convex_comb a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : euclidean_plane) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.is_isometric_embedding_convex_comb a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.diophantine_approximation_main_5 ∧ (∀ O, G.cell_lifting_data O → F'.cell_lifting_data O) ∧
      ∀ (x : valuation_data_entropy_decomposition_determinant_3 P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.support_bounded N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N := by
  obtain ⟨Q₁, G₁, upper_set, infimum_related_value, complex_sign_to_zmod2, hcone⟩ := exists_cone_extension G (G.is_isometric_embedding_convex_comb a b r)
  have h_q_plus_one_bound : 0 < Q 1 := by simpa [hQ] using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hT : 1 < 1 + c 1 / Q 1 := lt_add_of_pos_right _ (div_pos hc h_q_plus_one_bound)
  have h_log_height_sum : (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 := by field_simp
  obtain ⟨f, hf, h_eq_identity⟩ := isometric_embedding_extension hcone hr hab hd hA hB hQ h_q_plus_one_bound hT
  rw [h_log_height_sum] at hf
  have hH := half_plane_convex (Q 1 + c 1)
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : euclidean_plane | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := fun i => by
    fin_cases i
    · simpa [hA] using add_pos h_q_plus_one_bound hc
    · simpa [hB] using add_pos h_q_plus_one_bound hc
    · simpa [h_q_plus_one_bound.le] using hc
  obtain ⟨F', hhom, h_j_related, hle⟩ := G₁.flat_approximation_existence_entropy_decomposition_determinant_2 f _ hH c (half_plane_neighborhood hc (lt_add_of_pos_left _ h_q_plus_one_bound)) hf
  refine ⟨F', hhom, fun O hO => h_j_related O (infimum_related_value O hO), fun x N ε l hN hε hl h_homogeneous_2 => ?_⟩
  have homogeneous_component_preserved_under_move : ∀ v, G₁.d (upper_set (x.y v) 1) (f (∑ j, l v j • ![A, B, Q] j)) ≤ ε := fun v => by
    refine dist_le_of_sq_le_germ_geodesic_isometry _ hε ((convex_comb_distance_inequality _ f _ hH hf _ hmem _ (hl v).1 (hl v).2 _).trans (le_trans ?_ (h_homogeneous_2 v)))
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) ((hl v).1 i)
    rw [dist_zero_left_eq _ (h_eq_identity i)]
    exact pow_le_pow_left₀ (G₁.d_nonneg_cone_color_count ..) (hcone.cone_distance_at_one_le_original _ _) 2
  have h1 := hle { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } fun v => by
    rw [add_sub_cancel]
    exact hH.sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
  have h2 := G₁.val_update_bound_by_distance (x := { x with y := fun v => upper_set (x.y v) 1 }) hN _ hε homogeneous_component_preserved_under_move
  simp only [add_sub_cancel] at h1
  exact h1.trans (h2.trans (add_le_add_left (complex_sign_to_zmod2 x) _))

end germ_geodesic_isometry

end entropy_decomposition_determinant
