module

public import Proofs.flat_approximation_entropy
import Proofs.liouville_separated_pairs

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

def flat_set_with_approximation_and_transfer : Set Flat := {G | G.universal_approximation_implies_ordering ∧ G.diophantine_approximation_main_4}

theorem existence_of_approximation_structure (F : Flat) (hF : F ∈ flat_set_with_approximation_and_transfer) (L : List (valuation_data_entropy_decomposition_determinant_3 euclidean_plane)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → euclidean_plane) (e : augmented_label → Λ) (π : euclidean_plane → Λ)
      (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = four_point_embedding l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧
      0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
        x.log_cardinality ≤ N →
        (∀ G ∈ flat_set_with_approximation_and_transfer, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧
          Integral b ∧
          sign_type_approximation_property growth_class_entropy_decomposition_determinant_3.growth_class_universal_entropy_decomposition_determinant_3 (push e (tensor_balance_indicator (Fin w))) (of_product (power_2 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧
          (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (mk_problem_instance b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : valuation_data_entropy_decomposition_determinant_3 euclidean_plane := ⟨Unit, fun _ => Unit, fun _ => 1, fun _ => 0⟩
  have hl : ∀ l ∈ one :: L, ∀ v, ‖l.y v‖ ≤ 1 := by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun _ => by simp [one], hL⟩
  haveI : Subsingleton ((one :: L).get 0).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, pos, e, π, ϱ, B, h1, h2, h3, h4, h5⟩ :=
    Liouville.flat_lower_bound_construction F hF.1 hF.2 (one :: L).get (fun i => hl _ (List.get_mem _ _))
      (i₀ := 0) (fun h => one_ne_zero (congrFun h fun _ => ())) hδ hκ
  refine ⟨Λ, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, pos, e, π, ϱ, B, h1, h2, h3, h4, fun x N v hx hx0 hy hN h_alpha_coord_eq boolean_component_weight =>
    h5 x N v hx hx0 hy hN h_alpha_coord_eq fun G hG hG' has_deriv_g => boolean_component_weight G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hl'
  exact has_deriv_g i.succ

theorem linear_bound_from_approximation (F : Flat) (hF : F ∈ flat_set_with_approximation_and_transfer) (L : List (valuation_data_entropy_decomposition_determinant_3 euclidean_plane)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ C : ℝ, ∀ (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.log_cardinality ≤ N →
      (∀ G ∈ flat_set_with_approximation_and_transfer, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.flat_approximation_property x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, h_kernel_cond, hB, h⟩ :=
    existence_of_approximation_structure F hF L δ (κ / 3) hL hδ (by positivity)
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  refine ⟨10 * B + 1, fun x N v s H hx hx0 hy hN h_alpha_coord_eq boolean_component_weight ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hT, hY, h_bounded_height_3n, hwB, complex_sign_to_zmod2⟩ := h x N v hx hx0 hy hN h_alpha_coord_eq boolean_component_weight
  obtain ⟨z, -⟩ := Function.ne_iff.1 hx0
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hε : 0 < min (κ / 3) 1 := by positivity
  have h_one_le_rho : (1 : ℝ) ≤ ϱ := by exact_mod_cast h_kernel_cond
  have hX : ∑ _ : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow, Nat.cast_prod,
      Real.log_pow, Real.log_prod fun u _ => this u, sum_const, card_univ, nsmul_eq_mul]
    have exists_not_le_2 : ∑ u, Real.log (Fintype.card (x.X u)) ≤ N := h_alpha_coord_eq
    nlinarith [mul_le_mul_of_nonneg_left exists_not_le_2
        (mul_nonneg (Nat.cast_nonneg ϱ) (Nat.cast_nonneg (Fintype.card Λ))),
      mul_le_mul_of_nonneg_right hB (zero_le_one.trans hN)]
  have key := F.subst hF.1 pos e he hb hT hX hY h_bounded_height_3n (by simpa using hwB) ?_
    (((ha.move h_alpha_coord_eq (pos ∘ (π ∘ x.y)) (by positivity) fun u => (F.dist_eq_3 _ _).trans_le
      (hπ _ (hy u))).push _).power_2 (hx.push _) h_kernel_cond hε)
  · rw [Fintype.card_fin] at key
    have h1 : κ / 3 ≤ κ / 3 * (ϱ * N) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h_one_le_rho hN)
    have h2 : (ϱ : ℝ) * (v - κ * N) ≤ ϱ * s := by linarith [min_le_left (κ / 3) 1]
    exact le_of_mul_le_mul_left h2 (by positivity)
  · nlinarith [min_le_right (κ / 3) 1, mul_le_mul_of_nonneg_left h_one_le_rho
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 10 * B + 1)
      (zero_le_one.trans hN))]

theorem exists_flat_satisfying.nonempty_under_h (h : exists_flat_for_default_object) : Nonempty minimal_flat_with_liouville_property := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G, hG, -, measurable_g⟩ := F₀.flat_refinement_exists
  have hK : IsClosed flat_set_with_approximation_and_transfer := (flat_origin_set_is_closed_entropy_decomposition_determinant_3 growth_class_entropy_decomposition_determinant_3.growth_class_universal_entropy_decomposition_determinant_3).inter flat_set_is_closed_entropy_decomposition_determinant_3
  obtain ⟨F, hF, exists_orthogonal_nilpotent_element⟩ := closed_set_has_unique_minimal_element hK ⟨G, measurable_g _ hF₀, hG⟩
  refine ⟨⟨flat_set_with_approximation_and_transfer, hK, fun G hG => hG.2, F, hF, exists_orthogonal_nilpotent_element, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := linear_bound_from_approximation F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx hx0 hy hN h_alpha_coord_eq hS boolean_component_weight ha => ?_⟩
  obtain ⟨A, hAN, hA, one_point_weighted_sum_probabilistic_independence_bounds⟩ := valuation_data_entropy_decomposition_determinant_3.bounded_support_condition.pigeonhole_coefficient_bound (T := x.T) (y := x.y) h_alpha_coord_eq
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hx0
  have := hC (mk_problem_instance (fun z : ∀ v, A v => x.T fun v => z v) x.y) N v _ _ (fun z => hx _)
    (Function.ne_iff.2 ⟨fun v => ⟨z v, hA z hz v⟩, hz⟩) hy hN (by simpa [valuation_data_entropy_decomposition_determinant_3.log_cardinality] using hAN)
    (fun G hG hl => (boolean_component_weight G hG hl).trans_eq (G.tovaluation_class_entropy_decomposition_determinant_3.congr one_point_weighted_sum_probabilistic_independence_bounds x.y))
    ((ha.flat_approximate_to_exact hx hS (half_pos hκ)).injective_reindex A)
  nlinarith

end entropy_decomposition_determinant
