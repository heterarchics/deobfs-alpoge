module

public import Proofs.geodesic_convexity_differentiability
public import Proofs.filter_extension_approximation
import Proofs.geodesic_convexity_curvature
import Proofs.geodesic_convexity_bounds_2

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

theorem has_four_point_property.half_module {O : growth_class_entropy_decomposition_determinant_2} (h : has_four_point_property O) : exists_flat_satisfying O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.metric_extension_with_property hF
  refine integral_data.not_geodesic_implies_nonpositive_curvature (fun hno => hlt.not_ge ?_) hG
  simpa only [valuation_class_entropy_decomposition_determinant_2.map_d_valuation, G.d_symm (i 2) (i 3)] using hno.geodesic_four_point_inequality (i 0) (i 1) (i 2) (i 3)

noncomputable def four_point_embedding (l : Fin 2 × Bool) : euclidean_plane :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem four_point_embedding_first_index (b : Bool) : four_point_embedding (0, b) = !₂[if b then 8 else -8, -3] := by
  ext i; fin_cases i <;> simp [four_point_embedding]

private theorem four_point_embedding_second_index (b : Bool) : four_point_embedding (1, b) = !₂[0, -3 + if b then 8 else -8] := by
  ext i; fin_cases i <;> simp [four_point_embedding]

private theorem encoding_map_injective_liouville_approximation_embedding : Function.Injective four_point_embedding := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    first | rfl | (exfalso; revert h0 h1; norm_num [four_point_embedding])

private theorem four_point_embedding_norm_gt_one (l : Fin 2 × Bool) : 1 < ‖four_point_embedding l‖ := by
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (four_point_embedding l) 1)
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> norm_num [four_point_embedding]

private theorem cross_pair_distance_squared_entropy_decomposition_determinant_2 (b c : Bool) : dist (four_point_embedding (1, b)) (four_point_embedding (0, c)) ^ 2 = 128 := by
  rw [four_point_embedding_first_index, four_point_embedding_second_index, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [Real.dist_eq]

private theorem shifted_embedding_identity (i : Fin 3) : four_point_embedding (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
    (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → euclidean_plane) i := by
  ext j; fin_cases i <;> fin_cases j <;> norm_num [four_point_embedding]

private theorem four_point_embedding_norm_le_11 (l : Fin 2 × Bool) : ‖four_point_embedding l‖ ≤ 11 := by
  refine (norm_add_le ..).trans ?_
  have h := integral_data.euclidean_dist_le_l1 0 (-3) 0 0
  rw [show (!₂[0, 0] : euclidean_plane) = 0 by ext i; fin_cases i <;> simp, dist_zero_right] at h
  rw [PiLp.norm_single]
  split_ifs <;> norm_num at h ⊢ <;> linarith

private theorem flat_approximation_bound_entropy_decomposition_determinant_2 {Λ Q : Type} (pos : Λ → euclidean_plane) (e : Fin 2 × Bool → Λ) (he : ∀ l, pos (e l) = four_point_embedding l)
    (G : convex_space Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (h_delta_bound_5 : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.valuation_data_structure_bounded_ackermann_dependence_framework O → F'.valuation_data_structure_bounded_ackermann_dependence_framework O) ∧ F'.diophantine_approximation_main_3 ∧ ∀ (x : valuation_data_entropy_decomposition_determinant_3 Λ) (N : ℝ), x.support_bounded N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : Function.Injective e := fun l l' h => encoding_map_injective_liouville_approximation_embedding (by rw [← he, ← he, h])
  have depth_bound_hypothesis : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← cross_pair_distance_squared_entropy_decomposition_determinant_2 b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.d_nonneg_cone_color_count ..) (hd _ _ fun i b' h => ?_) 2
    have h1 := congrArg Prod.fst (hinj (congrArg Prod.fst h))
    have h0 := congrArg Prod.fst (hinj (congrArg Prod.snd h))
    exact one_ne_zero (α := Fin 2) (h1.trans h0.symm)
  rw [Fin.sum_univ_two, G.d_symm] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, homogeneous_poly_deriv_at_zero, box_extension_bound⟩ := integral_data.existence_of_approximate_configuration G _ _ _ _ hδ hδ1 (depth_bound_hypothesis true false) (depth_bound_hypothesis true true)
    (depth_bound_hypothesis false false) (depth_bound_hypothesis false true) hs
  obtain ⟨F', spectrum_map_composition_2, zmod_two_2, ext_2⟩ := G.log_half_plane _ _ _ r θ hr hθ hab hq homogeneous_poly_deriv_at_zero _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', zmod_two_2, spectrum_map_composition_2, fun x N hN hx => ?_⟩
  choose l hl l_ne_one ring_equiv_mul_div_identity using fun v => integral_data.unit_ball_convex_decomposition _ (hx v)
  have h1 := ext_2 { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨hl v, l_ne_one v⟩) fun v => by
    refine (integral_data.convexity_inequality (R := 12) (hl v) (l_ne_one v) box_extension_bound (fun _ => G.d_nonneg_cone_color_count ..) (fun i => ?_) fun i => ?_).trans
      (by linarith)
    · rw [ring_equiv_mul_div_identity, ← shifted_embedding_identity, dist_add_right, ← he]
      refine le_of_eq_of_le ?_ (hd _ _ fun j b h => ?_)
      · fin_cases i <;> rfl
      · exact (four_point_embedding_norm_gt_one (j, b)).not_ge (by rw [← he, ← (Prod.mk.inj h).1]; exact hx v)
    · rw [ring_equiv_mul_div_identity, ← shifted_embedding_identity, dist_add_right]
      exact (dist_le_norm_add_norm ..).trans ((add_le_add (hx v) (four_point_embedding_norm_le_11 _)).trans (by norm_num))
  rw [add_mul, ← add_assoc]
  refine le_trans (F'.val_update_bound_by_distance (x := { x with y := _ }) hN (pos ∘ x.y) (by linarith) fun v => ?_)
    (add_le_add h1 le_rfl)
  rw [F'.dist_eq_2, ← dist_add_right _ _ !₂[0, 3], sub_add_cancel, Function.comp_apply, ← ring_equiv_mul_div_identity]
  exact integral_data.convex_combination_lipschitz_geodesic_convexity_bounds_2 (hl v) (l_ne_one v) box_extension_bound

theorem frobenius_like_linear_map (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → euclidean_plane) (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = four_point_embedding l) → ∀ (O : growth_class_entropy_decomposition_determinant_2) (G : valuation_class_entropy_decomposition_determinant_2 Λ), G.valuation_data_structure_bounded_ackermann_dependence_framework O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.valuation_data_structure_bounded_ackermann_dependence_framework O ∧ F'.diophantine_approximation_main_3 ∧ ∀ (x : valuation_data_entropy_decomposition_determinant_3 Λ) (N : ℝ), x.support_bounded N → (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, hδ, hδ1, hδ2, delta_cubed_bound⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨min (1 / 2) (min (κ / 34) ((κ / 2) ^ 2 / 816)), by positivity, min_le_left .., le_min_iff.1 (min_le_right ..)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.metric_extension_with_property hG
  simp only [valuation_class_entropy_decomposition_determinant_2.map_d_valuation] at hd hs
  obtain ⟨F', h1, h2, h3⟩ := flat_approximation_bound_entropy_decomposition_determinant_2 pos e he G' ι hδ hδ1 (half_pos hκ).le (by linarith) hd hs
  refine ⟨F', h1 O hG', h2, fun x N hN hx => (h3 x N hN hx).trans (add_le_add le_rfl ?_)⟩
  obtain ⟨A, -, hA⟩ := hN
  exact mul_le_mul_of_nonneg_right (by linarith) ((sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA)

end entropy_decomposition_determinant
