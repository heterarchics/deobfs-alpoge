module

public import Proofs.entropy_complexity_bounds
public import Proofs.four_point_embedding

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

namespace Liouville

theorem liouville_existence_of_approximate_embedding {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → euclidean_plane) (e : augmented_label → Λ) (π : euclidean_plane → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = four_point_embedding l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1 := by
  classical
  obtain ⟨t, height_one_spectrum_of_maximal, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : euclidean_plane) 1) hκ
  set S : Finset euclidean_plane := ht.toFinset ∪ univ.image four_point_embedding
  let e : augmented_label → S := fun l => ⟨four_point_embedding l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  have box_extension_bound : ∀ p : euclidean_plane, ∃ q : S, ‖p‖ ≤ 1 → dist p q ≤ κ ∧ ‖(q : euclidean_plane)‖ ≤ 1 := fun p => by
    by_cases hp : ‖p‖ ≤ 1
    · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hp))
      exact ⟨⟨q, mem_union_left _ (ht.mem_toFinset.2 hq)⟩,
        fun _ => ⟨(Metric.mem_ball.1 hpq).le, mem_closedBall_zero_iff.1 (height_one_spectrum_of_maximal hq)⟩⟩
    · exact ⟨e (0, true), fun h => absurd h hp⟩
  choose π hπ using box_extension_bound
  exact ⟨S, inferInstance, inferInstance, Subtype.val, e, π, Subtype.val_injective, fun _ => rfl, hπ⟩

theorem encoding_map_injective_liouville_approximation_embedding : Function.Injective four_point_embedding := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (fun p : euclidean_plane => p 0) h
  have h1 := congrArg (fun p : euclidean_plane => p 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [four_point_embedding]

theorem encoding_distance_squared_eq_128 (b c : Bool) : dist (four_point_embedding (0, b)) (four_point_embedding (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq]
  cases b <;> cases c <;> simp [four_point_embedding, Real.dist_eq] <;> norm_num

variable {Λ : Type} {pos : Λ → euclidean_plane} {e : augmented_label → Λ}

def non_diagonal_pair_condition (e : augmented_label → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem encoded_pairs_satisfy_non_diagonal (he : ∀ l, pos (e l) = four_point_embedding l) (b c : Bool) : non_diagonal_pair_condition e (e (0, b)) (e (1, c)) := by
  have hinj : ∀ l l', e l = e l' → l = l' := fun l l' h => encoding_map_injective_liouville_approximation_embedding (by rw [← he, ← he, h])
  intro i b' h
  have h0 := congrArg Prod.fst (hinj _ _ (congrArg Prod.fst h))
  have h1 := congrArg Prod.fst (hinj _ _ (congrArg Prod.snd h))
  exact zero_ne_one (h0.trans h1.symm)

theorem sum_of_distances_bounded_by_32s (he : ∀ l, pos (e l) = four_point_embedding l) (f : valuation_class_entropy_decomposition_determinant_2 Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, non_diagonal_pair_condition e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ 128 * s ^ 2 := fun b c => by
    have h1 := pow_le_pow_left₀ (f.frame_degree_nonneg ..) (h _ _ (encoded_pairs_satisfy_non_diagonal he b c)) 2
    rwa [mul_pow, he, he, encoding_distance_squared_eq_128, mul_comm] at h1
  have hq := f.quadratic_poly_def (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.d_symm (e (1, true)) (e (0, false)), f.d_symm (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [side true true, side true false, side false true, side false false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem valuation_bounded_by_log_card_times_sum (f : valuation_class_entropy_decomposition_determinant_2 Λ) (e : augmented_label → Λ) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    f.val (mk_valuation_data_entropy_decomposition_determinant (tensor_balance_indicator Q) e) ≤ (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have h : approximation_data_structure_inner_product_convergence (tensor_balance_indicator Q) (edge_indicator (fun (i : Fin 2) b => ((i, !b) : augmented_label)) fun _ => Q) :=
    approximation_data_structure_inner_product_convergence.sub' (fun _ x _ => x) fun _ => by simp [tensor_balance_indicator, edge_indicator]
  refine (f.residue_map_abbrev h e).trans_eq ?_
  rw [f.edge_indicator, sum_mul]
  rfl

theorem liouville_main_trichotomy (F : Flat) {ι : Type} (l : ι → valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {δ κ : ℝ}
    (hκ : 0 < κ) (scaling_factor_prop : ∀ i, 4 * (κ * (l i).log_card_sum) ≤ δ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → euclidean_plane) (e : augmented_label → Λ)
      (π : euclidean_plane → Λ), (∀ l, pos (e l) = four_point_embedding l) → (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.log_card_sum ≤ N →
        (∀ G : Flat, G.universal_approximation_implies_ordering → G.diophantine_approximation_main_4 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : valuation_class_entropy_decomposition_determinant_2 Λ, f.universal_approximation_implies_ordering → (∀ p q, non_diagonal_pair_condition e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (mk_valuation_data_entropy_decomposition_determinant (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤ f.val (mk_valuation_data_entropy_decomposition_determinant (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (mk_valuation_data_entropy_decomposition_determinant x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, h_frobenius_prop⟩ := frobenius_like_operator κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN frame_derivative_formula f hf hd => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  obtain ⟨G, hG, hG', hle⟩ := h_frobenius_prop Λ pos e he _ f hf hd h1.le
  have below : ∀ (z : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (M : ℝ), (∀ u, ‖z.y u‖ ≤ 1) → z.log_card_sum ≤ M →
      G.val z ≤ f.val (mk_valuation_data_entropy_decomposition_determinant z.T (π ∘ z.y)) + 2 * κ * M := fun z M hz hM => by
    have hn := z.has_bound.mono hM
    have a := hle (mk_valuation_data_entropy_decomposition_determinant z.T (π ∘ z.y)) M hn fun u => (hπ _ (hz u)).2
    have b := G.val_update_bound_by_distance (x := mk_valuation_data_entropy_decomposition_determinant z.T (pos ∘ π ∘ z.y)) hn z.y hκ.le fun u => by
      rw [G.dist_eq_2, dist_comm]; exact (hπ _ (hz u)).1
    have c : G.val z ≤ f.val (mk_valuation_data_entropy_decomposition_determinant z.T (π ∘ z.y)) + κ * M + κ * M := b.trans (add_le_add_left a _)
    linarith
  have has_deriv_g : ∀ i, G.val (l i) ≤ F.val (l i) + δ := fun i => by
    have a : F.val (mk_valuation_data_entropy_decomposition_determinant (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).log_card_sum :=
      F.val_update_bound_by_distance (l i).has_bound (pos ∘ π ∘ (l i).y) hκ.le fun u => by
        rw [F.dist_eq_2]; exact (hπ _ (hl i u)).1
    linarith [below (l i) _ (hl i) le_rfl, h2 i, scaling_factor_prop i]
  linarith [frame_derivative_formula G hG hG' has_deriv_g, below x N hx hN]

end Liouville

end entropy_decomposition_determinant
