module

public import Proofs.geodesic_convexity_bounds_3
public import Proofs.metric_filter_extension
import Proofs.geodesic_convexity_bounds
import Proofs.geodesic_convexity_bounds_4

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

theorem is_ptolemaic_quadruple.span_abbrev {O : growth_class_entropy_decomposition_determinant_3} (h : is_ptolemaic_quadruple O) : exists_flat_satisfying O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.exists_embedding_with_property_entropy_valuation_growth hF
  by_cases hn : integral_data.geodesic_convexity_condition G
  · simp only [valuation_class_entropy_decomposition_determinant_3.pullback_distance_simp] at hlt
    exact absurd (hn.convexity_four_point_inequality (i 0) (i 1) (i 2) (i 3)) (not_le.2 hlt)
  · exact integral_data.non_convex_implies_nonempty_boundary hn hG

noncomputable def four_point_embedding (l : Fin 2 × Bool) : euclidean_plane :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem four_point_embedding_injective_liouville_approximation_embedding : Function.Injective four_point_embedding := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [four_point_embedding]

private theorem embedding_norm_bounded (l : Fin 2 × Bool) : 1 < ‖four_point_embedding l‖ ∧ ‖four_point_embedding l‖ ≤ 11 := by
  revert l
  simp only [Prod.forall, Fin.forall_fin_two, Bool.forall_bool]
  norm_num [four_point_embedding, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.lt_sqrt, Real.sqrt_le_left]

private theorem cross_pair_distance_squared_entropy_decomposition_determinant_3 (b c : Bool) :
    dist (four_point_embedding (1, b)) (four_point_embedding (0, c)) ^ 2 = 128 := by
  cases b <;> cases c <;>
    norm_num [four_point_embedding, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sq_sqrt]

private theorem embedding_explicit_coordinates (i : Fin 3) :
    four_point_embedding (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
      (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → euclidean_plane) i := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [four_point_embedding]

private theorem flat_approximation_bound_entropy_decomposition_determinant_3 {Λ Q : Type} (pos : Λ → euclidean_plane) (e : Fin 2 × Bool → Λ)
    (he : ∀ l, pos (e l) = four_point_embedding l) (G : convex_space Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (h_delta_bound_4 : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) →
      G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.valuation_ordering_property O → F'.valuation_ordering_property O) ∧ F'.diophantine_approximation_main_4 ∧ ∀ (x : valuation_data_entropy_decomposition_determinant_3 Λ) (N : ℝ), x.bounded_support_condition N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : e.Injective := fun l l' h =>
    four_point_embedding_injective_liouville_approximation_embedding (by simpa only [he] using congrArg pos h)
  have hsq : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← cross_pair_distance_squared_entropy_decomposition_determinant_3 b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.d_is_nonneg _ _) (hd _ _ fun i d h => ?_) 2
    cases hinj (Prod.mk.inj h).1
    cases hinj (Prod.mk.inj h).2
  rw [Fin.sum_univ_two, G.distance_symmetric_cone_color_count (ι (e (0, true)))] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, homogeneous_poly_deriv_at_zero, h_approx_bound_11⟩ := integral_data.existence_approximate_configuration G _ _ _ _ hδ hδ1
    (hsq true false) (hsq true true) (hsq false false) (hsq false true) hs
  obtain ⟨F', h_f_prime, h_measurable_fn, hF'⟩ :=
    G.flat_approximation_bound_germ_geodesic_isometry _ _ _ r θ hr hθ hab hq homogeneous_poly_deriv_at_zero _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', h_measurable_fn, h_f_prime, fun x N hN hx => ?_⟩
  choose l h_last_bound_3 l_ne_one ring_equiv_mul_div_identity using fun v => integral_data.unit_ball_convex_cover (pos (x.y v)) (hx v)
  have kernel_nonzero_2 : ∀ v i c, x.y v ≠ e (i, c) := fun v i c h => by
    have := hx v
    rw [h, he] at this
    linarith [(embedding_norm_bounded (i, c)).1]
  refine (F'.perturbation_valuation_bound_entropy_valuation_growth (x := { x with y := _ }) (r := 17 * δ) hN (pos ∘ x.y) (by linarith)
    fun v => ?_).trans
    ((add_le_add (hF' { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨h_last_bound_3 v, l_ne_one v⟩) fun v => ?_)
      le_rfl).trans_eq (by ring))
  · simp only [F'.dist_eq_3, Function.comp_apply, eq_sub_of_add_eq (ring_equiv_mul_div_identity v).symm, dist_sub_right]
    exact integral_data.convex_combination_lipschitz_geodesic_convexity_bounds_3 (h_last_bound_3 v) (l_ne_one v) h_approx_bound_11
  · refine (integral_data.approximation_H0_inequality (h_last_bound_3 v) (l_ne_one v) h_approx_bound_11 (R := 1 + 11) (fun i => G.d_is_nonneg _ _)
      (fun i => ?_) (fun i => ?_)).trans (by linarith)
    all_goals rw [ring_equiv_mul_div_identity v, ← embedding_explicit_coordinates i, dist_add_right]
    · rw [← he]
      fin_cases i <;> exact hd _ _ fun j c h => kernel_nonzero_2 v j c (Prod.mk.inj h).1
    · exact (dist_le_norm_add_norm _ _).trans (add_le_add (hx v) (embedding_norm_bounded _).2)

theorem flat_approximation_uniform_gamma (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → euclidean_plane)
    (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = four_point_embedding l) → ∀ (O : growth_class_entropy_decomposition_determinant_3) (G : valuation_class_entropy_decomposition_determinant_3 Λ), G.valuation_ordering_property O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.valuation_ordering_property O ∧ F'.diophantine_approximation_main_4 ∧ ∀ (x : valuation_data_entropy_decomposition_determinant_3 Λ) (N : ℝ), x.bounded_support_condition N →
        (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, h_delta_nonneg_3, hδ1, height_discriminant, h_delta_bound_4⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨_, by positivity, min_le_left _ (min (κ / 34) ((κ / 2) ^ 2 / 816)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.exists_embedding_with_property_entropy_valuation_growth hG
  obtain ⟨F', h_measurable_fn, h_f_prime, hF'⟩ := flat_approximation_bound_entropy_decomposition_determinant_3 pos e he G' ι h_delta_nonneg_3 hδ1 (by positivity : 0 ≤ κ / 2)
    (by linarith) (by simpa only [valuation_class_entropy_decomposition_determinant_3.pullback_distance_simp] using hd) (by simpa only [valuation_class_entropy_decomposition_determinant_3.pullback_distance_simp] using hs)
  refine ⟨F', h_measurable_fn O hG', h_f_prime, fun x N hN hx => (hF' x N hN hx).trans ?_⟩
  obtain ⟨A, -, hA⟩ := hN
  have valuation_bound_submodule_2 : 0 ≤ N := (sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA
  change _ ≤ G'.val { x with y := ι ∘ x.y } + κ * N
  nlinarith [mul_le_mul_of_nonneg_right height_discriminant valuation_bound_submodule_2]

end entropy_decomposition_determinant
