module

public import Proofs.flat_approximation_2
import Proofs.liouville_approximation

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

def flat_set_with_approximation_and_transfer : Set Flat := {G | G.universal_approximation_implies_ordering ∧ G.diophantine_approximation_main_4}

theorem existence_of_combined_valuation (F : Flat) (hF : F ∈ flat_set_with_approximation_and_transfer) (L : List (valuation_data_entropy_decomposition_determinant_3 euclidean_plane)) (δ κ : ℝ) (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → euclidean_plane) (e : augmented_label → Λ) (π : euclidean_plane → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = four_point_embedding l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.log_card_sum ≤ N →
        (∀ G ∈ flat_set_with_approximation_and_transfer, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          subexponential_approximation growth_class_entropy_decomposition_determinant_2.growth_class_universal_entropy_decomposition_determinant_2 (push e (tensor_balance_indicator (Fin w))) (add_params (power_2 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (mk_valuation_data_entropy_decomposition_determinant b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : valuation_data_entropy_decomposition_determinant_3 euclidean_plane := mk_valuation_data_entropy_decomposition_determinant (fun _ : Unit → Unit => (1 : ℚ)) fun _ => 0
  have house_one_le_one_house_function_and_theta_polynomials : one.T ≠ 0 := fun h => one_ne_zero (congrFun h fun _ => ())
  have hmem : ∀ i, (one :: L).get i = one ∨ (one :: L).get i ∈ L := fun i => List.mem_cons.1 (List.get_mem _ i)
  have hball : ∀ l, l = one ∨ l ∈ L → ∀ v, ‖l.y v‖ ≤ 1 := by
    rintro l (rfl | hl)
    exacts [fun _ => by simp [one], hL l hl]
  have : Subsingleton ((one :: L).get ⟨0, L.length.succ_pos⟩).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, h_kernel_cond, hB, h⟩ := Liouville.liouville_approximation_main F hF.1 hF.2 (one :: L).get
    (fun i => hball _ (hmem i)) (i₀ := ⟨0, L.length.succ_pos⟩) house_one_le_one_house_function_and_theta_polynomials hδ hκ
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, B, he, hπ, h_kernel_cond, hB, fun x N v hx h0 hy hN hn frame_derivative_formula =>
    h x N v hx h0 hy hN hn fun G hG hG' hl => frame_derivative_formula G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_cons_of_mem one hl')
  exact hl i

theorem flat_lower_bound_existence (F : Flat) (hF : F ∈ flat_set_with_approximation_and_transfer) (L : List (valuation_data_entropy_decomposition_determinant_3 euclidean_plane)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) : ∃ C : ℝ, ∀ (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.log_card_sum ≤ N →
      (∀ G ∈ flat_set_with_approximation_and_transfer, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.flat_approximation_property x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, h_kernel_cond, hB, H1⟩ := existence_of_combined_valuation F hF L δ (κ / 3) hL hδ (by positivity)
  refine ⟨10 * B + 1, fun x N v s H hx h0 hy hN hn frame_derivative_formula ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hle, hY, hb', hw', complex_sign_to_zmod2⟩ := H1 x N v hx h0 hy hN hn frame_derivative_formula
  have le_2 : (1 : ℝ) ≤ ϱ := by exact_mod_cast h_kernel_cond
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have a1 := ha.move (N := N) (r := κ / 3) hn (pos ∘ π ∘ x.y) (by positivity) fun u => by
    rw [F.dist_eq_2]; exact hπ _ (hy u)
  have hε : 0 < min (κ / 3) 1 := by positivity
  have a2 := (valuation_class_entropy_decomposition_determinant_2.flat_approximation_property.push (π ∘ x.y) (y := pos) a1).power_2 (hx.push _) h_kernel_cond hε
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hX : ∑ _p : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have kernel_nonzero : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      obtain ⟨z, -⟩ := Function.ne_iff.1 h0
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    have h1 : Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) = ϱ * x.log_card_sum := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
      push_cast
      rw [Real.log_pow, Real.log_prod fun u _ => kernel_nonzero u, valuation_data_entropy_decomposition_determinant_3.log_card_sum]
    rw [sum_const, card_univ, nsmul_eq_mul, h1, ← mul_assoc, mul_comm _ (ϱ : ℝ)]
    exact mul_le_mul hB hn x.has_bound.nonneg_order_subring hB0
  have hc : 10 * (B * N) ≤ ϱ * ((10 * B + 1) * N) - min (κ / 3) 1 := by
    have h1 : 0 ≤ (10 * B + 1) * N := by positivity
    nlinarith [min_le_right (κ / 3) 1]
  have := F.subst hF.1 pos e he hb hle hX hY hb' (by simpa using hw') hc a2
  rw [Fintype.card_fin] at this
  have h2 : min (κ / 3) 1 ≤ ϱ * (κ / 3 * N) := by
    have h3 : κ / 3 * 1 ≤ κ / 3 * N := by gcongr
    nlinarith [min_le_left (κ / 3) 1]
  refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le le_2)
  linarith

theorem exists_flat_satisfying.nonempty_of_hypothesis (h : exists_flat_for_default_object) : Nonempty minimal_flat_with_liouville_property := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G₀, h1, -, h2⟩ := F₀.construct_germ
  have hK : IsClosed flat_set_with_approximation_and_transfer := (flat_origin_set_is_closed_entropy_decomposition_determinant_2 _).inter flat_set_is_closed_entropy_decomposition_determinant_2
  obtain ⟨F, hF, exists_orthogonal_nilpotent_element⟩ := flat_unique_minimal_element hK ⟨G₀, h2 _ hF₀, h1⟩
  refine ⟨⟨flat_set_with_approximation_and_transfer, hK, fun _ hG => hG.2, F, hF, exists_orthogonal_nilpotent_element, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := flat_lower_bound_existence F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx h0 hy hN hn hS frame_derivative_formula ha => ?_⟩
  obtain ⟨A, hA, -, hE⟩ := valuation_data_entropy_decomposition_determinant_3.support_bounded.frame_scaling_bound (T := x.T) (y := x.y) hn
  have := hC (mk_valuation_data_entropy_decomposition_determinant (fun z : ∀ u, A u => x.T fun u => z u) x.y) N v _ _ (fun z => hx _) (hE.1.residue_map_abbrev.map_ne_zero_2 h0) hy hN
    (by simpa [valuation_data_entropy_decomposition_determinant_3.log_card_sum] using hA) (fun G hG hl => (frame_derivative_formula G hG hl).trans_eq (G.congr hE x.y))
    ((ha.flat_approx_to_flatness hx hS (half_pos hκ)).restrict_embedding_to_smaller_subalgebra A)
  nlinarith

end entropy_decomposition_determinant
