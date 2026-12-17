module

public import Proofs.tree_lifted_point_properties
public import Proofs.retraction_busemann_gap

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓)

def zero_locus_set : Set B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X := {m | B.pair_equiv_fin_mul.lub_value m = 0}

def zero_locus_with_condition_set : Set B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X := {n | B.pair_equiv_fin_mul.lub_value n = 0 ∧ is_unit_sub B.T n.pt.1}

variable {B}

namespace zero_locus_retraction_properties

theorem zero_locus_transport {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (h : is_unit_sub B.T n.pt.1) (hn : B.pair_equiv_fin_mul.lub_value n = 0)
    {m : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hm : B.pair_equiv_fin_mul.lub_value m = 0) :
    (B.make_from_power n.pt.1 h).pair_equiv_fin_mul.lub_value ((application h).symm m) = 0 := by
  have h1 := ring_like_structure_on_relation.measure_L_subtracts_power h ((application h).symm m).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value ((application h).symm m).pt.1 = B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value m.pt.1 :=
    congrArg B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (localization_map_symm_fst h m)
  have h3 : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value m.pt.1 = 0 := hm
  have h4 : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value n.pt.1 = 0 := hn
  show (B.T.make_from_power n.pt.1 h).toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value ((application h).symm m).pt.1 = 0
  linarith

theorem retraction_of_origin {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (h : is_unit_sub B.T n.pt.1) : application h filtration_data_field_galois_approximation.o = n :=
  filtration_data_field_galois_approximation.ext (Subtype.ext (localization_map_base_fst h))

theorem projection_fixpoint_zero_locus_retraction_properties {z : M.F} (hz : is_zero_element z) : z.is_rat_of = z := by
  unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
  rw [show z.step_mean = 0 from hz, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]

theorem geodesic_interpolation_zero_locus_retraction_properties {X : Type*} [MetricSpace X] [katet_metric_space X] {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : dist p x = t * dist x y) (hy : dist p y = (1 - t) * dist x y) :
    katet_metric_space.convex_comb_preserved x y t = p := by
  have hc := katet_metric_space.convex_combination_distance_bound_convex_geometry_busemann_2 x y p ht
  rw [hx, hy] at hc
  have e : (1 - t) * (t * dist x y) ^ 2 + t * ((1 - t) * dist x y) ^ 2 - t * (1 - t) * dist x y ^ 2 = 0 := by
    ring
  rw [e] at hc
  have h0 : dist p (katet_metric_space.convex_comb_preserved x y t) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hc (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

theorem retraction_distance_preservation {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (h : is_unit_sub B.T n.pt.1) (x : (B.T.make_from_power n.pt.1 h).toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    dist (application h x) n = dist x filtration_data_field_galois_approximation.o := by
  have l := (application h).dist_eq x filtration_data_field_galois_approximation.o
  rwa [retraction_of_origin h] at l

end zero_locus_retraction_properties

theorem shift_zero_or_bottom {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : n ∈ zero_locus_with_condition_set B) : upper_set B n 0 = n := by
  rw [tower_action_unfold hn.2, theory_with_continuous_lub.zero_equals_origin]
  exact zero_locus_retraction_properties.retraction_of_origin hn.2

theorem retraction_lipschitz {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : n ∈ zero_locus_with_condition_set B) {z z' : M.F} (hz : is_zero_element z)
    (hz' : is_zero_element z') : dist (upper_set B n z) (upper_set B n z') ≤ dist z z' := by
  rw [tower_action_unfold hn.2, tower_action_unfold hn.2]
  refine ((application hn.2).dist_eq _ _).le.trans ?_
  have l := ((B.make_from_power n.pt.1 hn.2).pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound z z').1
  rw [zero_locus_retraction_properties.projection_fixpoint_zero_locus_retraction_properties hz, zero_locus_retraction_properties.projection_fixpoint_zero_locus_retraction_properties hz'] at l
  exact l

theorem retraction_distance_to_base {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : n ∈ zero_locus_with_condition_set B) {z : M.F} (hz : is_zero_element z) :
    dist (upper_set B n z) n = norm_from_origin z := by
  rw [tower_action_unfold hn.2]
  exact (zero_locus_retraction_properties.retraction_distance_preservation hn.2 _).trans
    (((B.make_from_power n.pt.1 hn.2).pair_equiv_fin_mul.dist_projection_to_origin_eq_norm z).trans (by rw [zero_locus_retraction_properties.projection_fixpoint_zero_locus_retraction_properties hz]))

theorem busemann_subadditivity {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : n ∈ zero_locus_with_condition_set B) {y z : M.F} (hy : is_zero_element y)
    (hz : is_zero_element z) : B.pair_equiv_fin_mul.b y n + inner_product_form y z ≤ B.pair_equiv_fin_mul.b y (upper_set B n z) := by
  have hm : B.pair_equiv_fin_mul.lub_value (upper_set B n z) = 0 := (tower_action_preserves_weight hn.2 z).trans hn.1
  have e1 := fiber_b_difference_formula hn.2 hn.1 y hm
  have eval_rename_sum_inr_eq_aeval_map : (application hn.2).symm (upper_set B n z) = (B.make_from_power n.pt.1 hn.2).pair_equiv_fin_mul.base_point z := by
    rw [tower_action_unfold hn.2]
    exact (application hn.2).symm_apply_apply _
  rw [eval_rename_sum_inr_eq_aeval_map] at e1
  have e2 := ((B.make_from_power n.pt.1 hn.2).pair_equiv_fin_mul.inner_product_and_distance_inequality y z).1
  rw [zero_locus_retraction_properties.projection_fixpoint_zero_locus_retraction_properties hy, zero_locus_retraction_properties.projection_fixpoint_zero_locus_retraction_properties hz] at e2
  linarith

theorem retraction_squared_distance_bound {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : n ∈ zero_locus_with_condition_set B) {m : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hm : m ∈ zero_locus_set B) {y : M.F} (hy : is_zero_element y) :
    dist m (upper_set B n y) ^ 2 ≤ dist m n ^ 2 + norm_from_origin y ^ 2 - 2 * (B.pair_equiv_fin_mul.b y m - B.pair_equiv_fin_mul.b y n) := by
  have hm0 : B.pair_equiv_fin_mul.lub_value m = 0 := hm
  have hm' := zero_locus_retraction_properties.zero_locus_transport hn.2 hn.1 hm0
  have e1 := fiber_b_difference_formula hn.2 hn.1 y hm0
  have e2 := ((B.make_from_power n.pt.1 hn.2).pair_equiv_fin_mul.inner_product_and_distance_inequality y y).2 _ hm'
  rw [zero_locus_retraction_properties.projection_fixpoint_zero_locus_retraction_properties hy, e1] at e2
  have d1 : dist m (upper_set B n y) = dist ((application hn.2).symm m) ((B.make_from_power n.pt.1 hn.2).pair_equiv_fin_mul.base_point y) := by
    rw [tower_action_unfold hn.2]
    calc dist m (application hn.2 ((B.make_from_power n.pt.1 hn.2).pair_equiv_fin_mul.base_point y))
        = dist (application hn.2 ((application hn.2).symm m)) (application hn.2 ((B.make_from_power n.pt.1 hn.2).pair_equiv_fin_mul.base_point y)) := by
          rw [(application hn.2).apply_symm_apply]
      _ = _ := (application hn.2).dist_eq _ _
  have d2 : dist m n = dist ((application hn.2).symm m) filtration_data_field_galois_approximation.o := by
    have l := zero_locus_retraction_properties.retraction_distance_preservation hn.2 ((application hn.2).symm m)
    rwa [(application hn.2).apply_symm_apply] at l
  rw [d1, d2]
  exact e2

theorem busemann_bilinear_lipschitz {m m' : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hm : m ∈ zero_locus_set B) (hm' : m' ∈ zero_locus_set B)
    {y y' : M.F} (hy : is_zero_element y) (hy' : is_zero_element y') :
    |(B.pair_equiv_fin_mul.b y m - B.pair_equiv_fin_mul.b y' m) - (B.pair_equiv_fin_mul.b y m' - B.pair_equiv_fin_mul.b y' m')| ≤ dist y y' * dist m m' := by
  have l := (B.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound y y').2.2.2.2 m m' hm hm'
  rwa [zero_locus_retraction_properties.projection_fixpoint_zero_locus_retraction_properties hy, zero_locus_retraction_properties.projection_fixpoint_zero_locus_retraction_properties hy'] at l

theorem busemann_at_zero {m : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hm : m ∈ zero_locus_set B) : B.pair_equiv_fin_mul.b 0 m = 0 := by
  have l := B.pair_equiv_fin_mul.b_scales_linearly 0 0 0 m
  rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, normed_smul_metric_space.zero_smul', NNReal.coe_zero, zero_mul] at l
  exact l

theorem busemann_positive_homogeneity {m : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hm : m ∈ zero_locus_set B) (ξ : ℝ≥0) {y : M.F}
    (hy : is_zero_element y) : B.pair_equiv_fin_mul.b (ξ • y) m = ξ * B.pair_equiv_fin_mul.b y m := by
  have l := B.pair_equiv_fin_mul.b_scales_linearly ξ 0 y m
  rwa [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at l

theorem busemann_concavity_along_ray {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : n ∈ zero_locus_with_condition_set B) {y z : M.F} (hy : is_zero_element y)
    (hz : is_zero_element z) :
    ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => B.pair_equiv_fin_mul.b y (upper_set B n (s.toNNReal • z)) := by
  have ball_bounded_prop : katet_metric_space.lipschitz_path (fun ξ : ℝ≥0 => upper_set B n (ξ • z)) (norm_from_origin z.is_rat_of) := by
    intro s t
    show dist (upper_set B n (s • z)) (upper_set B n (t • z)) = _
    rw [tower_action_unfold hn.2, tower_action_unfold hn.2]
    exact ((application hn.2).dist_eq _ _).trans (((B.make_from_power n.pt.1 hn.2).pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound z z).2.2.1 s t)
  refine ⟨convex_Ici 0, fun s hs s' hs' a b ha hb hab => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := hs
  have h_derivation : (0 : ℝ) ≤ s' := hs'
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hu : (0 : ℝ) ≤ (1 - b) * s + b * s' := by positivity
  have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have existence_special_eigenvector : upper_set B n (((1 - b) • s + b • s').toNNReal • z) =
      katet_metric_space.convex_comb_preserved (upper_set B n (s.toNNReal • z)) (upper_set B n (s'.toNNReal • z)) b := by
    symm
    apply zero_locus_retraction_properties.geodesic_interpolation_zero_locus_retraction_properties hb1
    · have r1 := ball_bounded_prop (((1 - b) • s + b • s').toNNReal) s.toNNReal
      have r2 := ball_bounded_prop s.toNNReal s'.toNNReal
      simp only [smul_eq_mul] at r1 ⊢
      rw [r1, r2, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ h_derivation,
        show (1 - b) * s + b * s' - s = b * (s' - s) by ring, abs_mul, abs_of_nonneg hb,
        abs_sub_comm s' s]
      ring
    · have r1 := ball_bounded_prop (((1 - b) • s + b • s').toNNReal) s'.toNNReal
      have r2 := ball_bounded_prop s.toNNReal s'.toNNReal
      simp only [smul_eq_mul] at r1 ⊢
      rw [r1, r2, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ h_derivation,
        show (1 - b) * s + b * s' - s' = (1 - b) * (s - s') by ring, abs_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - b)]
      ring
  show (1 - b) • B.pair_equiv_fin_mul.b y (upper_set B n (s.toNNReal • z)) + b • B.pair_equiv_fin_mul.b y (upper_set B n (s'.toNNReal • z)) ≤
    B.pair_equiv_fin_mul.b y (upper_set B n (((1 - b) • s + b • s').toNNReal • z))
  rw [existence_special_eigenvector, smul_eq_mul, smul_eq_mul]
  exact B.pair_equiv_fin_mul.b_satisfies_property y _ _ b hb1

variable (B)

def field_bridge_data.busemann_structure_instance : retraction_structure (M.Sub Unit) B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X where
  Z := zero_locus_set B
  term_index_type := zero_locus_with_condition_set B
  R := upper_set B
  b := B.pair_equiv_fin_mul.b
  cartan_matrix_subset := fun _ hn => hn.1
  mem_z := fun n hn z _ => by
    show B.pair_equiv_fin_mul.lub_value (upper_set B n z) = 0
    rw [tower_action_preserves_weight hn.2]
    exact hn.1
  cartan_closure := fun n hn z _ a ha => ⟨by
    show B.pair_equiv_fin_mul.lub_value (upper_set B n z) = 0
    rw [tower_action_preserves_weight hn.2]
    exact hn.1, tower_action_preserves_predicate hn.2 ha⟩
  R_zero_iff := fun _ hn => shift_zero_or_bottom hn
  retraction_lipschitz_2 := fun _ hn _ _ hz hz' => retraction_lipschitz hn hz hz'
  retraction_lipschitz_3 := fun _ hn _ hn' z _ => dist_le_of_vanishing hn.2 hn'.2 hn.1 hn'.1 z
  dist_eq_norm_2 := fun _ hn _ hz => retraction_distance_to_base hn hz
  inner_product_bound_3 := fun _ hn _ _ hy hz => busemann_subadditivity hn hy hz
  cmp := fun _ hn _ hm _ hy => retraction_squared_distance_bound hn hm hy
  b_lipschitz := fun _ hm _ hm' _ _ hy hy' => busemann_bilinear_lipschitz hm hm' hy hy'
  prime_pl_coeff_zero := fun _ hm => busemann_at_zero hm
  b_scales_linearly := fun _ hm ξ _ hy => busemann_positive_homogeneity hm ξ hy
  slope_bound_cond := fun _ hn _ _ hy hz => busemann_concavity_along_ray hn hy hz

end spectral_character_approximation.matroid_extension
