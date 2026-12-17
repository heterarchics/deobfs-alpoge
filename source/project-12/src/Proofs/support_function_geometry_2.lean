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

theorem zero_support_function_geometry (θ : ℝ) : support_function_theta θ 0 = 0 := by simp [support_function_theta]

theorem basis_pair_support_function_geometry (θ a b : ℝ) : support_function_theta θ !₂[a, b] = a * cos θ + b * sin θ := by simp [support_function_theta]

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

theorem support_function_lipschitz_in_point_support_function_geometry_2 (θ : ℝ) (p q : euclidean_plane) : support_function_theta θ p ≤ support_function_theta θ q + dist p q := by
  have h := (le_abs_self _).trans (support_function_bounded_by_norm θ (p - q))
  rw [sub_support_function_geometry, ← dist_eq_norm] at h
  linarith

theorem support_function_continuous_in_theta (p : euclidean_plane) : Continuous fun θ => support_function_theta θ p := by
  unfold support_function_theta; fun_prop

theorem support_function_continuous_in_point (θ : ℝ) : Continuous (support_function_theta θ) := by
  unfold support_function_theta; fun_prop

theorem support_function_lipschitz_in_angle_support_function_geometry_2 (θ θ' : ℝ) (p : euclidean_plane) : support_function_theta θ p ≤ support_function_theta θ' p + 2 * ‖p‖ * dist θ θ' := by
  have key : ∀ (i : Fin 2) (x : ℝ), |x| ≤ |θ - θ'| → p i * x ≤ ‖p‖ * |θ - θ'| := fun i x hx =>
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      mul_le_mul (PiLp.norm_apply_le p i) hx (abs_nonneg _) (norm_nonneg _)
  have h0 := key 0 _ (abs_cos_sub_cos_le θ θ')
  have h1 := key 1 _ (abs_sin_sub_sin_le θ θ')
  rw [Real.dist_eq, support_function_theta, support_function_theta]
  linarith

section sets
variable {K K' : Set euclidean_plane} {θ : ℝ}

theorem support_function_bdd_above_on_bounded_set (hK : IsBounded K) (θ : ℝ) : BddAbove (support_function_theta θ '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine ⟨R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans ((support_function_bounded_by_norm θ p).trans (hR p hp))

theorem support_function_le_support_function_upper (hK : IsBounded K) {p : euclidean_plane} (hp : p ∈ K) (θ : ℝ) : support_function_theta θ p ≤ support_function_set K θ :=
  le_csSup (support_function_bdd_above_on_bounded_set hK θ) ⟨p, hp, rfl⟩

theorem support_function_upper_least (kernel_nonzero_3 : K.Nonempty) {c : ℝ} (h : ∀ p ∈ K, support_function_theta θ p ≤ c) : support_function_set K θ ≤ c :=
  csSup_le (kernel_nonzero_3.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

theorem support_function_empty_set : support_function_set ∅ = fun _ => 0 := by
  funext θ; simp [support_function_set]

theorem support_function_monotone_in_set (h : K ⊆ K') (kernel_nonzero_3 : K.Nonempty) (hK' : IsBounded K') (θ : ℝ) : support_function_set K θ ≤ support_function_set K' θ :=
  support_function_upper_least kernel_nonzero_3 fun _ hp => support_function_le_support_function_upper hK' (h hp) θ

theorem support_function_singleton (p : euclidean_plane) (θ : ℝ) : support_function_set {p} θ = support_function_theta θ p := by simp [support_function_set]

theorem support_function_periodic (K : Set euclidean_plane) : Function.Periodic (support_function_set K) (2 * π) := fun θ => by
  have : support_function_theta (θ + 2 * π) = support_function_theta θ := by
    funext p; simp only [support_function_theta, cos_add_two_pi, sin_add_two_pi]
  rw [support_function_set, support_function_set, this]

theorem bounded_set_map_continuous (hK : IsBounded K) : Continuous (support_function_set K) := by
  rcases K.eq_empty_or_nonempty with rfl | kernel_nonzero_3
  · rw [support_function_empty_set]; exact continuous_const
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' (2 * R) fun θ θ' => support_function_upper_least kernel_nonzero_3 fun p hp => ?_).continuous
  have h1 := support_function_lipschitz_in_angle_support_function_geometry_2 θ θ' p
  have h2 := support_function_le_support_function_upper hK hp θ'
  have h3 := mul_le_mul_of_nonneg_right (hR p hp) (dist_nonneg (x := θ) (y := θ'))
  linarith

open Pointwise in
theorem support_function_additive (hK : IsBounded K) (hK' : IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) (θ : ℝ) :
    support_function_set (K + K') θ = support_function_set K θ + support_function_set K' θ := by
  have himage : support_function_theta θ '' (K + K') = support_function_theta θ '' K + support_function_theta θ '' K' :=
    Set.image_image2_distrib (add_support_function_geometry θ)
  rw [support_function_set, himage, csSup_add (h.image _) (support_function_bdd_above_on_bounded_set hK θ) (h'.image _) (support_function_bdd_above_on_bounded_set hK' θ)]
  rfl

open Pointwise in
theorem support_function_homogeneous (K : Set euclidean_plane) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : support_function_set (t • K) θ = t * support_function_set K θ := by
  have himage : support_function_theta θ '' (t • K) = t • support_function_theta θ '' K := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr fun p _ => smul_support_function_geometry θ t p
  rw [support_function_set, himage, Real.sSup_smul_of_nonneg ht]
  rfl

theorem support_of_convex_hull_eq_support (hK : IsBounded K) : support_function_set (convexHull ℝ K) = support_function_set K := by
  rcases K.eq_empty_or_nonempty with rfl | kernel_nonzero_3
  · rw [convexHull_empty]
  funext θ
  refine le_antisymm (support_function_upper_least kernel_nonzero_3.convexHull fun p hp => ?_)
    (support_function_monotone_in_set (subset_convexHull ℝ K) kernel_nonzero_3 (isBounded_convexHull.2 hK) θ)
  have h_linear_map_2 : IsLinearMap ℝ (support_function_theta θ) := ⟨add_support_function_geometry θ, smul_support_function_geometry θ⟩
  exact convexHull_min (fun q hq => support_function_le_support_function_upper hK hq θ) (convex_halfSpace_le h_linear_map_2 (support_function_set K θ)) hp

end sets

section families
variable {V : Type} [Fintype V] {θ : ℝ}

theorem range_is_bounded (y : V → euclidean_plane) : IsBounded (Set.range y) := (Set.finite_range y).isBounded

theorem support_le_sup_of_range (y : V → euclidean_plane) (v : V) (θ : ℝ) : support_function_theta θ (y v) ≤ support_function_set (Set.range y) θ :=
  support_function_le_support_function_upper (range_is_bounded y) ⟨v, rfl⟩ θ

omit [Fintype V] in
theorem support_of_range_le_uniform_bound [Nonempty V] {y : V → euclidean_plane} {c : ℝ} (h : ∀ v, support_function_theta θ (y v) ≤ c) :
    support_function_set (Set.range y) θ ≤ c :=
  support_function_upper_least (Set.range_nonempty y) (by rintro _ ⟨v, rfl⟩; exact h v)

theorem support_of_range_continuous (y : V → euclidean_plane) : Continuous (support_function_set (Set.range y)) :=
  bounded_set_map_continuous (range_is_bounded y)

omit [Fintype V] in
theorem support_of_range_formula (y : V → euclidean_plane) (θ : ℝ) :
    support_function_set (Set.range y) θ = ⨆ v, (y v 0 * cos θ + y v 1 * sin θ) := by
  rw [support_function_set, ← Set.range_comp]
  rfl

theorem support_of_range_translation [Nonempty V] (y : V → euclidean_plane) (c : euclidean_plane) (θ : ℝ) :
    support_function_set (Set.range fun v => y v + c) θ = support_function_set (Set.range y) θ + support_function_theta θ c := by
  refine le_antisymm (support_of_range_le_uniform_bound fun v => ?_) (le_sub_iff_add_le.1 (support_of_range_le_uniform_bound fun v => ?_))
  · rw [add_support_function_geometry]
    exact add_le_add_left (support_le_sup_of_range y v θ) _
  · rw [le_sub_iff_add_le, ← add_support_function_geometry]
    exact support_le_sup_of_range (fun v => y v + c) v θ

theorem support_of_option_range [Nonempty V] (y : V → euclidean_plane) (b : euclidean_plane) (θ : ℝ) :
    support_function_set (Set.range fun o : Option V => o.elim b y) θ = max (support_function_theta θ b) (support_function_set (Set.range y) θ) := by
  refine le_antisymm (support_of_range_le_uniform_bound ?_) (max_le ?_ (support_of_range_le_uniform_bound fun v => ?_))
  · rintro (_ | v)
    · exact le_max_left _ _
    · exact (support_le_sup_of_range y v θ).trans (le_max_right _ _)
  · exact support_le_sup_of_range (fun o : Option V => o.elim b y) none θ
  · exact support_le_sup_of_range (fun o : Option V => o.elim b y) (some v) θ

theorem support_of_pair (p q : euclidean_plane) (θ : ℝ) : support_function_set (Set.range ![p, q]) θ = max (support_function_theta θ p) (support_function_theta θ q) := by
  refine le_antisymm (support_of_range_le_uniform_bound fun i => ?_)
    (max_le (support_le_sup_of_range ![p, q] 0 θ) (support_le_sup_of_range ![p, q] 1 θ))
  fin_cases i <;> simp

theorem support_of_triple (p q r : euclidean_plane) (θ : ℝ) :
    support_function_set (Set.range ![p, q, r]) θ = max (support_function_theta θ p) (max (support_function_theta θ q) (support_function_theta θ r)) := by
  refine le_antisymm (support_of_range_le_uniform_bound fun i => ?_) (max_le (support_le_sup_of_range ![p, q, r] 0 θ)
    (max_le (support_le_sup_of_range ![p, q, r] 1 θ) (support_le_sup_of_range ![p, q, r] 2 θ)))
  fin_cases i <;> simp

end families

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.support_function_geometry
