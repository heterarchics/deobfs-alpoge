module

public import Proofs.flat_convexity_interpolation
public import Proofs.flat_norm_approximation

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace Flat
variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem g_is_convex : ConvexOn ℝ Set.univ fun y : V → euclidean_plane => F.g y := by
  convert (F.flat_convex_on_val (of_finset_x (A := Bool) (univ : Finset V))).smul
    (inv_nonneg.2 (Real.log_nonneg one_le_two)) using 2 with y
  simp [valuation_class_entropy_decomposition_determinant_3.g, div_eq_inv_mul]

private theorem g_translation_invariant (y : V → euclidean_plane) (c : euclidean_plane) : F.g (fun v => y v + c) = F.g y :=
  congrArg (· / Real.log 2) (F.flat_val_translation_invariant (mk_problem_instance (of_finset_x (A := Bool) (univ : Finset V)) y) c)

private theorem g_subadditive_on_cover {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    [Nonempty Z] {y : V → euclidean_plane} {y' : V' → euclidean_plane} {w : W → euclidean_plane} {z : Z → euclidean_plane}
    (hw : Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz : Set.range z ⊆ Set.range y ∩ Set.range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u := Sum.elim y y'
  let S := univ.filter fun a => u a ∈ Set.range y
  let T := univ.filter fun a => u a ∈ Set.range y'
  obtain ⟨i⟩ := ‹Nonempty Z›
  obtain ⟨⟨v, boolean_component_weight⟩, hv'⟩ := hz (Set.mem_range_self i)
  refine le_trans (add_le_add (F.entropy_range_monotone ?_) (F.entropy_range_monotone ?_))
    ((F.g_submodular_inequality u S T ⟨Sum.inl v, ?_⟩).trans (add_le_add (F.entropy_range_monotone ?_) (F.entropy_range_monotone ?_)))
  · rintro _ ⟨j, rfl⟩
    rcases hw (Set.mem_range_self j) with ⟨v, boolean_component_weight⟩ | ⟨v, boolean_component_weight⟩
    · exact ⟨⟨Sum.inl v, by simp [S, T, u]⟩, boolean_component_weight⟩
    · exact ⟨⟨Sum.inr v, by simp [S, T, u]⟩, boolean_component_weight⟩
  · rintro _ ⟨j, rfl⟩
    obtain ⟨⟨v, boolean_component_weight⟩, hv'⟩ := hz (Set.mem_range_self j)
    refine ⟨⟨Sum.inl v, ?_⟩, boolean_component_weight⟩
    simp only [S, T, u, mem_inter, mem_filter, mem_univ, true_and, Sum.elim_inl]
    exact ⟨Set.mem_range_self v, boolean_component_weight ▸ hv'⟩
  · simp only [S, T, u, mem_inter, mem_filter, mem_univ, true_and, Sum.elim_inl]
    exact ⟨Set.mem_range_self v, boolean_component_weight ▸ hv'⟩
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact (mem_filter.1 ha).2
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact (mem_filter.1 ha).2

theorem g_monotone_convex_hull {y : V → euclidean_plane} {y' : V' → euclidean_plane} (h : Set.range y ⊆ convexHull ℝ (Set.range y')) :
    F.g y ≤ F.g y' := by
  refine (convexHull_min (s := Set.univ.pi fun _ : V => Set.range y') (fun x hx => ?_)
    ((F.g_is_convex).convex_le (F.g y')) (mem_convexHull_pi fun v _ => h (Set.mem_range_self v))).2
  exact ⟨trivial, F.entropy_range_monotone (Set.range_subset_iff.2 fun v => hx v trivial)⟩

theorem g_polygon_bound (n : ℕ) (v : ℕ → euclidean_plane) :
    2 * F.g (fun i : Fin (n + 1) => v i) ≤
      ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin (0 + 1) => v i) ≤ F.d (v 0) (v 0) :=
      F.entropy_range_monotone (by rintro _ ⟨i, rfl⟩; exact ⟨0, by fin_cases i; rfl⟩)
    rw [F.distance_self_zero_cone_color_count] at h
    simp only [range_zero, sum_empty, dist_self, zero_add]
    linarith
  | succ n ih =>
    have h3 := F.g_triangle_inequality (v 0) (v n) (v (n + 1))
    have hz : F.g ![v 0, v n] = dist (v 0) (v n) := F.dist_eq_3 _ _
    rw [F.dist_eq_3, F.dist_eq_3, F.dist_eq_3] at h3
    have hs : F.g (fun i : Fin (n + 1 + 1) => v i) + F.g ![v 0, v n] ≤
        F.g (fun i : Fin (n + 1) => v i) + F.g ![v 0, v n, v (n + 1)] := by
      refine F.g_subadditive_on_cover ?_ ?_
      · rintro _ ⟨i, rfl⟩
        cases i using Fin.lastCases with
        | last => exact Or.inr ⟨2, by simp⟩
        | cast j => exact Or.inl ⟨j, by simp⟩
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨⟨0, by simp⟩, 0, by simp⟩
        · exact ⟨⟨Fin.last n, by simp⟩, 1, by simp⟩
    rw [sum_range_succ]
    linarith [dist_comm (v n) (v 0)]

private noncomputable def g_interpolation_def (y : V → euclidean_plane) (s : euclidean_plane) (n : ℕ) : ℝ :=
  F.g fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s

private theorem convexity_flat_convexity_interpolation [Nonempty V] (y : V → euclidean_plane) (s : euclidean_plane) (n : ℕ) :
    F.g_interpolation_def y s (n + 2) + F.g_interpolation_def y s n ≤ 2 * F.g_interpolation_def y s (n + 1) := by
  have h : F.g_interpolation_def y s (n + 2) + F.g (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s) ≤
      F.g_interpolation_def y s (n + 1) + F.g (fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s + s) := by
    refine F.g_subadditive_on_cover (y := fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s)
      (w := fun p : V × Fin (n + 2 + 1) => y p.1 + (p.2 : ℝ) • s) ?_ ?_
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      cases j using Fin.cases with
      | zero => exact Or.inl ⟨(v, 0), by simp⟩
      | succ k => exact Or.inr ⟨(v, k), by simp [add_smul, add_assoc]⟩
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      exact ⟨⟨(v, j.succ), by simp [add_smul, add_assoc]⟩, (v, j.castSucc), by simp⟩
  have e1 : F.g (fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s + s) = F.g_interpolation_def y s (n + 1) :=
    F.g_translation_invariant _ s
  have e2 : F.g (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s) = F.g_interpolation_def y s n :=
    F.g_translation_invariant _ s
  linarith

private theorem linear_bound_flat_convexity_interpolation [Nonempty V] (y : V → euclidean_plane) (s : euclidean_plane) (n : ℕ) :
    F.g_interpolation_def y s n ≤ F.g_interpolation_def y s 0 + n * (F.g_interpolation_def y s 1 - F.g_interpolation_def y s 0) := by
  suffices h : F.g_interpolation_def y s (n + 1) - F.g_interpolation_def y s n ≤ F.g_interpolation_def y s 1 - F.g_interpolation_def y s 0 ∧
      F.g_interpolation_def y s n ≤ F.g_interpolation_def y s 0 + n * (F.g_interpolation_def y s 1 - F.g_interpolation_def y s 0) from h.2
  induction n with
  | zero => simp
  | succ n ih =>
    have h := F.convexity_flat_convexity_interpolation y s n
    push_cast
    constructor <;> linarith [ih.1, ih.2]

private theorem norm_lower_bound_flat_convexity_interpolation [Nonempty V] (y : V → euclidean_plane) (s : euclidean_plane) (n : ℕ) :
    n * ‖s‖ ≤ F.g_interpolation_def y s n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := F.pairwise_distance_bounded_by_g (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s) (v, Fin.last n) (v, 0)
  rw [F.dist_eq_3] at h
  simp [dist_eq_norm, norm_smul] at h
  exact h

theorem g_plus_norm_bound [Nonempty V] (y : V → euclidean_plane) (s : euclidean_plane) :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
  have h0 : F.g y ≤ F.g_interpolation_def y s 0 := F.entropy_range_monotone (by rintro _ ⟨v, rfl⟩; exact ⟨(v, 0), by simp⟩)
  have h1 : F.g_interpolation_def y s 1 ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
    refine F.entropy_range_monotone ?_
    rintro _ ⟨⟨v, j⟩, rfl⟩
    fin_cases j
    · exact ⟨(v, false), by simp⟩
    · exact ⟨(v, true), by simp⟩
  have hs : ‖s‖ ≤ F.g_interpolation_def y s 1 - F.g_interpolation_def y s 0 := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (F.g_interpolation_def y s 0 / (‖s‖ - (F.g_interpolation_def y s 1 - F.g_interpolation_def y s 0)))
    rw [div_lt_iff₀ (by linarith)] at hn
    nlinarith [F.norm_lower_bound_flat_convexity_interpolation y s n, F.linear_bound_flat_convexity_interpolation y s n]
  linarith

theorem g_sum_norm_bound {n : ℕ} (c : euclidean_plane) (s : Fin n → euclidean_plane) :
    ∑ i, ‖s i‖ ≤ F.g fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => rw [univ_eq_empty, sum_empty]; exact F.g_is_nonneg _
  | succ n ih =>
    calc ∑ i, ‖s i‖ = ‖s 0‖ + ∑ i : Fin n, ‖s i.succ‖ := Fin.sum_univ_succ _
      _ ≤ F.g (fun b : Fin n → Bool => c + ∑ i, (if b i then s i.succ else 0)) + ‖s 0‖ := by
        linarith [ih fun i => s i.succ]
      _ ≤ _ := F.g_plus_norm_bound _ (s 0)
      _ ≤ _ := F.entropy_range_monotone (by
        rintro _ ⟨⟨b, t⟩, rfl⟩
        refine ⟨(Fin.cons t b : Fin (n + 1) → Bool), ?_⟩
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        abel)

theorem midpoint_g_bound_flat_convexity_interpolation_3 [Nonempty V] [Nonempty V'] (y : V → euclidean_plane) (y' : V' → euclidean_plane) :
    F.g (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) ≤ (F.g y + F.g y') / 2 := by
  have h := (F.g_is_convex (V := V × V')).2 (Set.mem_univ fun p => y p.1)
    (Set.mem_univ fun p => y' p.2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e : ((1 / 2 : ℝ) • (fun p : V × V' => y p.1) + (1 / 2 : ℝ) • fun p : V × V' => y' p.2) =
      fun p => midpoint ℝ (y p.1) (y' p.2) := by
    funext p
    simp [midpoint_eq_smul_add, smul_add]
  have h1 : F.g (fun p : V × V' => y p.1) ≤ F.g y :=
    F.entropy_range_monotone (Set.range_subset_iff.2 fun p => ⟨p.1, rfl⟩)
  have h2 : F.g (fun p : V × V' => y' p.2) ≤ F.g y' :=
    F.entropy_range_monotone (Set.range_subset_iff.2 fun p => ⟨p.2, rfl⟩)
  simp only [e, smul_eq_mul] at h
  linarith

theorem g_le_flat_convexity_interpolation [Nonempty V] (y : V → euclidean_plane) : F.g y ≤ eval_subst_valuation y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, v, hy, boolean_component_weight⟩ := flat_polygonal_approximation y hε
  have e : v '' Set.Iic n = Set.range fun i : Fin (n + 1) => v i := by
    ext p
    simp [Fin.exists_iff, Nat.lt_succ_iff]
  rw [e] at hy
  linarith [F.g_monotone_convex_hull hy, F.g_polygon_bound n v]

theorem flat_mean_sup_projection_equals_g [Nonempty V] (y : V → euclidean_plane) : F.g y = eval_subst_valuation y := by
  refine le_antisymm (F.g_le_flat_convexity_interpolation y) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, c, s, hs, hV⟩ := flat_subset_cover_bound y (half_pos hε)
  have h2 := F.g_monotone_convex_hull (Set.range_subset_iff.2 hs)
  have h4 := F.g_le_flat_convexity_interpolation fun v => -y v
  rw [flat_norm_neg_invariant] at h4
  linarith [F.g_sum_norm_bound c s, F.midpoint_g_bound_flat_convexity_interpolation_3 y fun v => -y v]

end Flat

end entropy_decomposition_determinant
