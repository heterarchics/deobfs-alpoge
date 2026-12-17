module

public import Proofs.geodesic_distance_props

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace germ_geodesic_isometry
variable {P : Type} (G : convex_space P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def clamp_to_unit_interval (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem clamp_in_unit_interval_germ_geodesic_isometry (r : ℝ) : clamp_to_unit_interval r ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem clamp_idempotent_on_interval {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : clamp_to_unit_interval r = r := by
  rw [clamp_to_unit_interval, Set.projIcc_of_mem _ hr]

theorem clamp_le_abs (r : ℝ) : clamp_to_unit_interval r ≤ |r| := by
  rw [clamp_to_unit_interval, Set.coe_projIcc]
  exact max_le (abs_nonneg r) ((min_le_right ..).trans (le_abs_self r))

theorem germ_binary_op_bounded (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.is_isometric_embedding_convex_comb (p.1 n) (q.1 n) (clamp_to_unit_interval r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hr := clamp_in_unit_interval_germ_geodesic_isometry r
  refine ⟨(1 - clamp_to_unit_interval r) * b + clamp_to_unit_interval r * b', fun n => ?_⟩
  have h := convex_combination_triangle_ineq_germ_geodesic_isometry_2 _ hr (geodesic_left_distance G (p.1 n) (q.1 n) hr) (geodesic_right_distance G _ _ hr) z
  rw [G.d_symm _ z, G.d_symm _ z, G.d_symm _ z] at h
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_left (hb n) (sub_nonneg.2 hr.2)
  have h3 := mul_le_mul_of_nonneg_left (hb' n) hr.1
  linarith

noncomputable def germ_binary_op (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.is_isometric_embedding_convex_comb (p.1 n) (q.1 n) (clamp_to_unit_interval r), germ_binary_op_bounded G z p q r⟩

theorem germ_scalar_op_bounded (p : P) (t : ℝ) : ∃ b, ∀ n : ℕ, n * G.d z (G.is_isometric_embedding_convex_comb z p (clamp_to_unit_interval (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [geodesic_left_distance G z p (clamp_in_unit_interval_germ_geodesic_isometry _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.d_nonneg_cone_color_count ..)
  refine (mul_le_mul_of_nonneg_left (clamp_le_abs _) (Nat.cast_nonneg n)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [abs_div, Nat.abs_cast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]

noncomputable def upper_set (p : P) (t : ℝ) : Germ G z := ⟨fun n => G.is_isometric_embedding_convex_comb z p (clamp_to_unit_interval (t / n)), germ_scalar_op_bounded G z p t⟩

def module_morphism_id (n : ℕ) : valuation_class_entropy_decomposition_determinant_2 (Germ G z) := (G.reindex_T fun p : Germ G z => p.1 n).loc_scale n (Nat.cast_nonneg n)

theorem evaluation_distance_formula (n : ℕ) (p q : Germ G z) : (module_morphism_id G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  rw [module_morphism_id, valuation_class_entropy_decomposition_determinant_2.scaling_d, valuation_class_entropy_decomposition_determinant_2.map_d_valuation]

theorem eventually_n_nonzero_and_t_over_n_in_unit_interval {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  refine Nat.hyperfilter_le_atTop ?_
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ).eventually_gt_atTop t] with n hn
  have h0 : (0 : ℝ) < n := ht.trans_lt hn
  exact ⟨h0.ne', div_nonneg ht h0.le, (div_le_one h0).2 hn.le⟩

def cone_structure_probabilistic_independence_bounds {Q : Type} (G₁ : valuation_class_entropy_decomposition_determinant_2 Q) (upper_set : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t → Tendsto (fun n : ℕ => n * G.d (G.is_isometric_embedding_convex_comb z p (s / n)) (G.is_isometric_embedding_convex_comb z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (upper_set p s) (upper_set p' t)))

theorem exists_cone_extension : ∃ (Q : Type) (G₁ : convex_space Q) (upper_set : P → ℝ → Q), (∀ O, G.cell_lifting_data O → G₁.cell_lifting_data O) ∧
    (∀ x : valuation_data_entropy_decomposition_determinant_3 P, G₁.val { x with y := fun v => upper_set (x.y v) 1 } ≤ G.val x) ∧ cone_structure_probabilistic_independence_bounds G z G₁.tovaluation_class_entropy_decomposition_determinant_2 upper_set := by
  obtain ⟨F, hF, infimum_related_value⟩ := valuation_class_entropy_decomposition_determinant_2.ultrafilter_limit_exists_rmk_norm_duality (hyperfilter ℕ) (module_morphism_id G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', Eventually.of_forall fun n => ?_⟩
    have t := mul_le_mul_of_nonneg_left (G.d_triangle_ineq (p.1 n) z (q.1 n)) (Nat.cast_nonneg (α := ℝ) n)
    rw [G.d_symm (p.1 n) z] at t
    rw [evaluation_distance_formula]
    linarith [hb n, hb' n]
  have hd := valuation_class_entropy_decomposition_determinant_2.val_convergence_implies_d_convergence hF
  have h_sum_bound_12 : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, F.d p (germ_binary_op G z p q r) = r * F.d p q ∧
      F.d (germ_binary_op G z p q r) q = (1 - r) * F.d p q := fun p q r hr => by
    refine ⟨tendsto_nhds_unique (hd _ _) (((hd p q).const_mul r).congr fun n => ?_),
      tendsto_nhds_unique (hd _ _) (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩
    · simp only [evaluation_distance_formula, germ_binary_op, clamp_idempotent_on_interval hr, geodesic_left_distance G _ _ hr]; ring
    · simp only [evaluation_distance_formula, germ_binary_op, clamp_idempotent_on_interval hr, geodesic_right_distance G _ _ hr]; ring
  refine ⟨Germ G z, ⟨F, germ_binary_op G z, h_sum_bound_12⟩, upper_set G z, fun O hO => ?_, fun x => ?_, fun p p' s t hs ht => ?_⟩
  · exact infimum_related_value O (Eventually.of_forall fun n => valuation_class_entropy_decomposition_determinant_2.cell_lifting_data.loc_scale (valuation_class_entropy_decomposition_determinant_2.cell_lifting_data.reindex_T hO _) _ _)
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [eventually_n_nonzero_and_t_over_n_in_unit_interval zero_le_one] with n ⟨hn, hr⟩
    have h := G.log_level_div x.T (fun _ => z) x.y (fun v => G.is_isometric_embedding_convex_comb z (x.y v) (1 / n)) hr fun v => G.d_convex_comb _ _ _ hr
    rw [G.main_conclusion_from_eleven_hypotheses_integral_section_main x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at h
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul] at h'
    refine le_of_eq_of_le ?_ h'
    show n * G.val (mk_valuation_data_entropy_decomposition_determinant x.T fun v => G.is_isometric_embedding_convex_comb z (x.y v) (clamp_to_unit_interval (1 / n))) = _
    rw [clamp_idempotent_on_interval hr]
  · refine (hd (upper_set G z p s) (upper_set G z p' t)).congr' ?_
    filter_upwards [eventually_n_nonzero_and_t_over_n_in_unit_interval hs, eventually_n_nonzero_and_t_over_n_in_unit_interval ht] with n hs' ht'
    simp only [evaluation_distance_formula, upper_set, clamp_idempotent_on_interval hs'.2, clamp_idempotent_on_interval ht'.2]

namespace cone_structure_probabilistic_independence_bounds
variable {G z} {Q : Type} {G₁ : valuation_class_entropy_decomposition_determinant_2 Q} {upper_set : P → ℝ → Q} (h : cone_structure_probabilistic_independence_bounds G z G₁ upper_set)
include h

theorem cone_distance_same_point (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : G₁.d (upper_set p s) (upper_set p t) = |s - t| * G.d z p := by
  refine tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_n_nonzero_and_t_over_n_in_unit_interval hs, eventually_n_nonzero_and_t_over_n_in_unit_interval ht] with n hs' ht'
  rw [geodesic_param_distance G z p hs'.2 ht'.2, ← sub_div, abs_div, Nat.abs_cast]
  field_simp [hs'.1]

theorem cone_distance_from_origin (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (upper_set p 0) (upper_set p' t) = t * G.d z p' := by
  refine tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_n_nonzero_and_t_over_n_in_unit_interval ht] with n ht'
  rw [zero_div, dist_zero_right_eq _ (geodesic_at_zero G z p), geodesic_left_distance G z p' ht'.2]
  field_simp [ht'.1]

theorem cone_distance_at_one_le_original (p p' : P) : G₁.d (upper_set p 1) (upper_set p' 1) ≤ G.d p p' := by
  refine le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) ?_
  filter_upwards [eventually_n_nonzero_and_t_over_n_in_unit_interval zero_le_one] with n ⟨hn, hr⟩
  refine (mul_le_mul_of_nonneg_left (geodesic_lipschitz_right G z p p' hr) (Nat.cast_nonneg n)).trans_eq ?_
  field_simp

theorem cone_distance_additive_on_geodesics {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (upper_set a s) (upper_set b t) = s * G.d z a + t * G.d z b := by
  refine tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_n_nonzero_and_t_over_n_in_unit_interval hs, eventually_n_nonzero_and_t_over_n_in_unit_interval ht] with n hs' ht'
  have t1 := G.d_triangle_ineq (G.is_isometric_embedding_convex_comb z a (s / n)) z (G.is_isometric_embedding_convex_comb z b (t / n))
  have t2 := G.d_triangle_ineq a (G.is_isometric_embedding_convex_comb z a (s / n)) b
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := G.d_triangle_ineq (G.is_isometric_embedding_convex_comb z a (s / n)) (G.is_isometric_embedding_convex_comb z b (t / n)) b
  rw [G.d_symm _ z, geodesic_left_distance G z a hs'.2, geodesic_left_distance G z b ht'.2] at t1
  rw [G.d_symm a (G.is_isometric_embedding_convex_comb ..), geodesic_right_distance G z a hs'.2] at t2
  rw [geodesic_right_distance G z b ht'.2] at bound_on_bind_one_pow_lie_lattice_entry_bounds
  have he : G.d (G.is_isometric_embedding_convex_comb z a (s / n)) (G.is_isometric_embedding_convex_comb z b (t / n)) = s / n * G.d z a + t / n * G.d z b := by linarith
  rw [he]
  field_simp [hs'.1]

theorem cone_distance_squared_inequality (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.is_isometric_embedding_convex_comb z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (upper_set q s) (upper_set p t) ^ 2 ≤ (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hlim := ((((hinv.const_mul s).const_sub 1).mul_const ((t * G.d z p) ^ 2)).add
    ((((he.pow 2).mul hinv).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hlim ?_).trans_eq (by ring)
  filter_upwards [eventually_n_nonzero_and_t_over_n_in_unit_interval hs, eventually_n_nonzero_and_t_over_n_in_unit_interval ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have derivation_valuation_transfer_from_hypotheses := mul_le_mul_of_nonneg_left (geodesic_convexity_inequality_germ_geodesic_isometry G z q hs' (G.is_isometric_embedding_convex_comb z p (t / n))) (sq_nonneg (n : ℝ))
  rw [geodesic_left_distance G z p ht'] at derivation_valuation_transfer_from_hypotheses
  rw [mul_pow]
  refine derivation_valuation_transfer_from_hypotheses.trans_eq ?_
  field_simp
  ring

end cone_structure_probabilistic_independence_bounds

end germ_geodesic_isometry

end entropy_decomposition_determinant
