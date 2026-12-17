module

public import Proofs.flat_function_log_bounds
public import Proofs.ptolemaic_flat_embedding

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

namespace Liouville

theorem liouville_embedding_existence {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → euclidean_plane) (e : augmented_label → Λ) (π : euclidean_plane → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = four_point_embedding l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1 := by
  classical
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := (isCompact_closedBall (0 : euclidean_plane) 1).elim_nhds_subcover
    (fun x => Metric.ball x κ) fun x _ => Metric.ball_mem_nhds x hκ
  let S := t ∪ univ.image four_point_embedding
  let e : augmented_label → S := fun l => ⟨four_point_embedding l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  refine ⟨S, inferInstance, inferInstance, Subtype.val, e, fun p =>
    if h : ∃ c ∈ t, p ∈ Metric.ball c κ then ⟨h.choose, mem_union_left _ h.choose_spec.1⟩
    else e (0, true),
    Subtype.val_injective, fun _ => rfl, fun p hp => ?_⟩
  obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2 hp))
  have h : ∃ c ∈ t, p ∈ Metric.ball c κ := ⟨c, hc, hpc⟩
  simp only [h, ↓reduceDIte]
  exact ⟨(Metric.mem_ball.1 h.choose_spec.2).le, mem_closedBall_zero_iff.1 (height_one_spectrum_of_maximal _ h.choose_spec.1)⟩

theorem four_point_embedding_injective_liouville_approximation_embedding : Function.Injective four_point_embedding := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h' := congrArg (fun x : euclidean_plane => (x 0, x 1)) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> first | rfl | norm_num [four_point_embedding] at h'

theorem separation_of_base_points (b c : Bool) : dist (four_point_embedding (0, b)) (four_point_embedding (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [four_point_embedding, Real.dist_eq]

variable {Λ : Type} {pos : Λ → euclidean_plane} {e : augmented_label → Λ}

def non_diagonal_pair_condition (e : augmented_label → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem edge_relation_preserved_under_embedding (he : ∀ l, pos (e l) = four_point_embedding l) (b c : Bool) :
    non_diagonal_pair_condition e (e (0, b)) (e (1, c)) := by
  intro i b' h
  have inj : Function.Injective e := fun l l' h => four_point_embedding_injective_liouville_approximation_embedding (by rw [← he l, ← he l', h])
  exact zero_ne_one (α := Fin 2) ((congrArg Prod.fst (inj (Prod.mk.inj h).1)).trans
    (congrArg Prod.fst (inj (Prod.mk.inj h).2)).symm)

theorem sum_of_edge_distances_bounded (he : ∀ l, pos (e l) = four_point_embedding l) (f : valuation_class_entropy_decomposition_determinant_3 Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, non_diagonal_pair_condition e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ s ^ 2 * 128 := fun b c => by
    have := pow_le_pow_left₀ (f.d_is_nonneg _ _) (h _ _ (edge_relation_preserved_under_embedding he b c)) 2
    rwa [mul_pow, he, he, separation_of_base_points] at this
  have hq := f.product_upper_set (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.distance_symmetric_cone_color_count (e (1, true)) (e (0, false)), f.distance_symmetric_cone_color_count (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  nlinarith [hs, side true true, side false true, side false false, side true false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem valuation_bound_by_edge_sum_times_log (f : valuation_class_entropy_decomposition_determinant_3 Λ) (e : augmented_label → Λ) (Q : Type) [Fintype Q] [DecidableEq Q]
    [Nonempty Q] :
    f.val (mk_problem_instance (tensor_balance_indicator Q) e) ≤
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have kernel_nonzero_2 : tensor_balance_indicator Q ≠ 0 := fun h => by simpa [tensor_balance_indicator] using congrFun h fun _ => Classical.ofNonempty
  refine (f.mono _ (edge_indicator (fun (i : Fin 2) b => (i, !b)) fun _ => Q) e
    (approximation_data_structure_inner_product_convergence.sub' (fun _ q _ => q) fun z => by simp [tensor_balance_indicator, edge_indicator]) kernel_nonzero_2).trans_eq ?_
  rw [f.edge_indicator, sum_mul]
  rfl

theorem liouville_trichotomy (F : Flat) {ι : Type} (l : ι → valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1)
    {δ κ : ℝ} (hκ : 0 < κ) (scaling_factor_prop : ∀ i, 4 * (κ * (l i).log_cardinality) ≤ δ) :
    ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → euclidean_plane) (e : augmented_label → Λ) (π : euclidean_plane → Λ),
      (∀ l, pos (e l) = four_point_embedding l) →
      (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.log_cardinality ≤ N →
        (∀ G : Flat, G.universal_approximation_implies_ordering → G.diophantine_approximation_main_4 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : valuation_class_entropy_decomposition_determinant_3 Λ, f.universal_approximation_implies_ordering → (∀ p q, non_diagonal_pair_condition e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (mk_problem_instance (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤
            f.val (mk_problem_instance (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (mk_problem_instance x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, hr⟩ := flat_approximation_uniform_gamma κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN boolean_component_weight f hf hd => ?_⟩
  by_contra! hc
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨G, hG, h_extra_prop, h_group⟩ := hr Λ pos e he growth_class_entropy_decomposition_determinant_3.growth_class_universal_entropy_decomposition_determinant_3 f hf hd h1.le
  have back : ∀ z : valuation_data_entropy_decomposition_determinant_3 euclidean_plane, (∀ u, ‖z.y u‖ ≤ 1) → ∀ M, z.bounded_support_condition M →
      G.val z ≤ f.val (mk_problem_instance z.T (π ∘ z.y)) + 2 * κ * M := fun z hz M hM => by
    have h4 : G.val z ≤ G.val (mk_problem_instance z.T (pos ∘ π ∘ z.y)) + κ * M :=
      G.perturbation_valuation_bound_entropy_valuation_growth (x := mk_problem_instance z.T (pos ∘ π ∘ z.y)) hM z.y hκ.le fun u => by
        rw [G.dist_eq_3, dist_comm]; exact (hπ _ (hz u)).1
    have h5 : G.val (mk_problem_instance z.T (pos ∘ π ∘ z.y)) ≤ f.val (mk_problem_instance z.T (π ∘ z.y)) + κ * M :=
      h_group (mk_problem_instance z.T (π ∘ z.y)) M hM fun u => (hπ _ (hz u)).2
    linarith
  have hvx := boolean_component_weight G hG h_extra_prop fun i => by
    have reduction_coordinate_height_dichotomy : F.val (mk_problem_instance (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).log_cardinality :=
      F.perturbation_valuation_bound_entropy_valuation_growth (x := l i) (l i).has_bound _ hκ.le fun u => by
        rw [F.dist_eq_3]; exact (hπ _ (hl i u)).1
    linarith [back (l i) (hl i) _ (l i).has_bound, h2 i, scaling_factor_prop i]
  obtain ⟨A, hA, hA'⟩ := x.has_bound
  linarith [back x hx N ⟨A, hA, hA'.trans hN⟩]

end Liouville

end entropy_decomposition_determinant
