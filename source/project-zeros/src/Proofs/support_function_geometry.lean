module

public import Proofs.support_function_mean_width

@[expose] public section

open Bornology Real
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.support_function_geometry

theorem add_support_function_geometry (θ : ℝ) (p q : euclidean_plane) : support_function_theta θ (p + q) = support_function_theta θ p + support_function_theta θ q := by
  simp only [support_function_theta, PiLp.add_apply]; ring

theorem sub_support_function_geometry (θ : ℝ) (p q : euclidean_plane) : support_function_theta θ (p - q) = support_function_theta θ p - support_function_theta θ q := by
  simp only [support_function_theta, PiLp.sub_apply]; ring

theorem smul_support_function_geometry (θ t : ℝ) (p : euclidean_plane) : support_function_theta θ (t • p) = t * support_function_theta θ p := by
  simp only [support_function_theta, PiLp.smul_apply, smul_eq_mul]; ring

theorem support_function_at_zero (θ : ℝ) : support_function_theta θ 0 = 0 := by
  simp [support_function_theta]

theorem support_function_of_interval (θ a b : ℝ) : support_function_theta θ !₂[a, b] = a * cos θ + b * sin θ := by
  simp [support_function_theta]

theorem shift_pi (θ : ℝ) (p : euclidean_plane) : support_function_theta (θ + π) p = -support_function_theta θ p := by
  simp only [support_function_theta, cos_add_pi, sin_add_pi]; ring

theorem norm_sq_eq_components (p : euclidean_plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem norm_eq_sqrt_sum_sq (p : euclidean_plane) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [← norm_sq_eq_components, sqrt_sq (norm_nonneg p)]

theorem support_function_bounded_by_norm (θ : ℝ) (p : euclidean_plane) : |support_function_theta θ p| ≤ ‖p‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [norm_sq_eq_components, support_function_theta]
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (p 0 * sin θ - p 1 * cos θ)]

theorem support_function_lipschitz_in_point_support_function_geometry_3 (θ : ℝ) (p q : euclidean_plane) : support_function_theta θ p ≤ support_function_theta θ q + dist p q := by
  have h := (abs_le.1 (support_function_bounded_by_norm θ (p - q))).2
  rw [sub_support_function_geometry] at h
  rw [dist_eq_norm]; linarith

theorem support_function_continuous_in_theta (p : euclidean_plane) : Continuous fun θ => support_function_theta θ p := by
  unfold support_function_theta; fun_prop

theorem support_function_continuous_in_point (θ : ℝ) : Continuous (support_function_theta θ) := by
  unfold support_function_theta; fun_prop

theorem support_function_lipschitz_in_angle_support_function_geometry_3 (θ θ' : ℝ) (p : euclidean_plane) :
    support_function_theta θ p ≤ support_function_theta θ' p + 2 * ‖p‖ * dist θ θ' := by
  have a := mul_le_mul (PiLp.norm_apply_le p 0) (abs_cos_sub_cos_le θ θ') (abs_nonneg _)
    (norm_nonneg p)
  have b := mul_le_mul (PiLp.norm_apply_le p 1) (abs_sin_sub_sin_le θ θ') (abs_nonneg _)
    (norm_nonneg p)
  rw [Real.norm_eq_abs, ← abs_mul] at a b
  rw [Real.dist_eq]; simp only [support_function_theta]
  linarith [le_abs_self (p 0 * (cos θ - cos θ')), le_abs_self (p 1 * (sin θ - sin θ'))]

section sets
variable {K K' : Set euclidean_plane} {θ : ℝ}

theorem support_function_image_bdd_above (hK : IsBounded K) (θ : ℝ) : BddAbove (support_function_theta θ '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  exact ⟨R, Set.forall_mem_image.2 fun p hp =>
    (le_abs_self _).trans ((support_function_bounded_by_norm θ p).trans (hR p hp))⟩

theorem support_function_le_support_function_of_set (hK : IsBounded K) {p : euclidean_plane} (hp : p ∈ K) (θ : ℝ) : support_function_theta θ p ≤ support_function_set K θ :=
  le_csSup (support_function_image_bdd_above hK θ) (Set.mem_image_of_mem _ hp)

theorem support_function_of_set_least_upper_bound (kernel_nonzero_2 : K.Nonempty) {c : ℝ} (h : ∀ p ∈ K, support_function_theta θ p ≤ c) : support_function_set K θ ≤ c :=
  csSup_le (kernel_nonzero_2.image _) (Set.forall_mem_image.2 h)

theorem support_function_empty_set : support_function_set ∅ = fun _ => 0 := by
  funext θ; simp [support_function_set]

theorem support_function_of_set_monotone (h : K ⊆ K') (kernel_nonzero_2 : K.Nonempty) (hK' : IsBounded K') (θ : ℝ) :
    support_function_set K θ ≤ support_function_set K' θ :=
  support_function_of_set_least_upper_bound kernel_nonzero_2 fun p hp => support_function_le_support_function_of_set hK' (h hp) θ

theorem support_function_of_singleton (p : euclidean_plane) (θ : ℝ) : support_function_set {p} θ = support_function_theta θ p := by
  simp [support_function_set]

theorem support_function_of_set_periodic (K : Set euclidean_plane) : Function.Periodic (support_function_set K) (2 * π) := fun θ => by
  have h : support_function_theta (θ + 2 * π) = support_function_theta θ := by funext p; simp [support_function_theta]
  simp only [support_function_set, h]

theorem support_function_of_set_continuous (hK : IsBounded K) : Continuous (support_function_set K) := by
  rcases K.eq_empty_or_nonempty with rfl | kernel_nonzero_2
  · rw [support_function_empty_set]; exact continuous_const
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' (2 * R) fun θ θ' =>
    support_function_of_set_least_upper_bound kernel_nonzero_2 fun p hp => ?_).continuous
  nlinarith [support_function_lipschitz_in_angle_support_function_geometry_3 θ θ' p, support_function_le_support_function_of_set hK hp θ', hR p hp, dist_nonneg (x := θ) (y := θ')]

open Pointwise in
theorem support_function_add (hK : IsBounded K) (hK' : IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty)
    (θ : ℝ) : support_function_set (K + K') θ = support_function_set K θ + support_function_set K' θ := by
  unfold support_function_set
  rw [← Set.image2_add, Set.image_image2_distrib (add_support_function_geometry θ), Set.image2_add]
  exact csSup_add (h.image _) (support_function_image_bdd_above hK θ) (h'.image _) (support_function_image_bdd_above hK' θ)

open Pointwise in
theorem support_function_smul (K : Set euclidean_plane) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : support_function_set (t • K) θ = t * support_function_set K θ := by
  have h : support_function_theta θ '' (t • K) = t • (support_function_theta θ '' K) := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    simp [smul_support_function_geometry]
  rw [support_function_set, h, Real.sSup_smul_of_nonneg ht, smul_eq_mul, support_function_set]

theorem support_function_convexHull (hK : IsBounded K) : support_function_set (convexHull ℝ K) = support_function_set K := by
  funext θ
  rcases K.eq_empty_or_nonempty with rfl | kernel_nonzero_2
  · simp
  refine le_antisymm (support_function_of_set_least_upper_bound (kernel_nonzero_2.mono (subset_convexHull ℝ K)) fun p hp => ?_)
    (support_function_of_set_monotone (subset_convexHull ℝ K) kernel_nonzero_2 (isBounded_convexHull.2 hK) θ)
  have hc : Convex ℝ {q : euclidean_plane | support_function_theta θ q ≤ support_function_set K θ} :=
    convex_halfSpace_le ⟨add_support_function_geometry θ, fun t q => smul_support_function_geometry θ t q⟩ _
  exact convexHull_min (fun q hq => support_function_le_support_function_of_set hK hq θ) hc hp

end sets

section families
variable {V : Type} [Fintype V] {θ : ℝ}

theorem range_isBounded (y : V → euclidean_plane) : IsBounded (Set.range y) :=
  (Set.finite_range y).isBounded

theorem support_function_ge_support_point (y : V → euclidean_plane) (v : V) (θ : ℝ) : support_function_theta θ (y v) ≤ support_function_set (Set.range y) θ :=
  support_function_le_support_function_of_set (range_isBounded y) (Set.mem_range_self v) θ

omit [Fintype V] in
theorem support_function_le_of_pointwise_bound [Nonempty V] {y : V → euclidean_plane} {c : ℝ} (h : ∀ v, support_function_theta θ (y v) ≤ c) :
    support_function_set (Set.range y) θ ≤ c :=
  support_function_of_set_least_upper_bound (Set.range_nonempty y) (Set.forall_mem_range.2 h)

theorem support_of_range_continuous (y : V → euclidean_plane) : Continuous (support_function_set (Set.range y)) :=
  support_function_of_set_continuous (range_isBounded y)

omit [Fintype V] in
theorem support_function_range_formula (y : V → euclidean_plane) (θ : ℝ) :
    support_function_set (Set.range y) θ = ⨆ v, (y v 0 * cos θ + y v 1 * sin θ) := by
  rw [support_function_set, ← Set.range_comp]; rfl

theorem support_function_range_translate [Nonempty V] (y : V → euclidean_plane) (c : euclidean_plane) (θ : ℝ) :
    support_function_set (Set.range fun v => y v + c) θ = support_function_set (Set.range y) θ + support_function_theta θ c := by
  refine le_antisymm (support_function_le_of_pointwise_bound fun v => ?_) (le_sub_iff_add_le.1 (support_function_le_of_pointwise_bound fun v => ?_))
  · rw [add_support_function_geometry]; linarith [support_function_ge_support_point y v θ]
  · have h := support_function_ge_support_point (fun v => y v + c) v θ
    simp only [add_support_function_geometry] at h; linarith

theorem support_function_option_elim [Nonempty V] (y : V → euclidean_plane) (b : euclidean_plane) (θ : ℝ) :
    support_function_set (Set.range fun o : Option V => o.elim b y) θ
      = max (support_function_theta θ b) (support_function_set (Set.range y) θ) := by
  refine le_antisymm (support_function_le_of_pointwise_bound fun o => ?_) (max_le ?_ ?_)
  · cases o with
    | none => exact le_max_left _ _
    | some v => exact (support_function_ge_support_point y v θ).trans (le_max_right _ _)
  · exact support_function_ge_support_point (fun o : Option V => o.elim b y) none θ
  · exact support_function_le_of_pointwise_bound fun v => support_function_ge_support_point (fun o : Option V => o.elim b y) (some v) θ

theorem support_function_pair (p q : euclidean_plane) (θ : ℝ) :
    support_function_set (Set.range ![p, q]) θ = max (support_function_theta θ p) (support_function_theta θ q) := by
  refine le_antisymm (support_function_le_of_pointwise_bound fun i => ?_)
    (max_le (support_function_ge_support_point ![p, q] 0 θ) (support_function_ge_support_point ![p, q] 1 θ))
  fin_cases i <;> simp

theorem support_function_triple (p q r : euclidean_plane) (θ : ℝ) :
    support_function_set (Set.range ![p, q, r]) θ = max (support_function_theta θ p) (max (support_function_theta θ q) (support_function_theta θ r)) := by
  refine le_antisymm (support_function_le_of_pointwise_bound fun i => ?_)
    (max_le (support_function_ge_support_point ![p, q, r] 0 θ)
      (max_le (support_function_ge_support_point ![p, q, r] 1 θ) (support_function_ge_support_point ![p, q, r] 2 θ)))
  fin_cases i <;> simp

end families

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.support_function_geometry
