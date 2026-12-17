module
public import Proofs.diophantine_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
open NumberField Height Real bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_conjectures valuation_height_bounds_4.heights_valuations_kahler

private theorem log_abs_infinite_place_le_log_height {L : Type} [Field L] [NumberField L] (w : InfinitePlace L) (y : L) :
    |log (w y)| ≤ logHeight₁ y := by
  have key : ∀ u : L, log (w u) ≤ logHeight₁ u := by
    intro u
    rw [NumberField.logHeight₁_eq]
    have h₁ : log (w u) ≤ (w.mult : ℝ) * log⁺ (w u) := by
      have h₀ : log (w u) ≤ log⁺ (w u) := le_max_right _ _
      have hm : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
      nlinarith [posLog_nonneg (x := w u)]
    have h₂ : (w.mult : ℝ) * log⁺ (w u) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * log⁺ (v u) :=
      Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * log⁺ (v u))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
    have h₃ : 0 ≤ ∑ᶠ v : FinitePlace L, log⁺ (v u) := finsum_nonneg fun _ => posLog_nonneg
    linarith
  rw [abs_le]
  refine ⟨?_, key y⟩
  have := key y⁻¹
  rw [map_inv₀, log_inv, logHeight₁_inv] at this
  linarith

private theorem extended_nested_G_bound {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) :
    (n + 2) * (n + 2) * (2 * (n + 1)) * 10 ^ 4 * 9 ^ (n + G (4 * (n + 1) * (n + 4) ^ 3) + 1) *
      (G (4 * (n + 1) * (n + 4) ^ 3) + 1) ≤ G^[12] n := by
  have c : ∀ m ≤ 10 ^ 9, m ≤ G^[3] n := fun m hm => hm.trans (h.billion_le_triple_iterate n)
  have n₃ : n ≤ G^[3] n := h.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 3 n
  have n₁ : n + 1 ≤ G^[4] n := h.c_plus_8_le_C n₃ (c 1 (by norm_num))
  have n₂ : n + 2 ≤ G^[4] n := h.c_plus_8_le_C n₃ (c 2 (by norm_num))
  have n₄ : n + 4 ≤ G^[4] n := h.c_plus_8_le_C n₃ (c 4 (by norm_num))
  have p₃ : (n + 4) ^ 3 ≤ G^[5] n := h.two_pow_q_le_C n₄ (h.up (c 3 (by norm_num)) (by norm_num))
  have m₄ : 4 * (n + 1) ≤ G^[5] n := h.entropy_subadditive (h.up (c 4 (by norm_num)) (by norm_num)) n₁
  have hg : 4 * (n + 1) * (n + 4) ^ 3 ≤ G^[6] n := h.entropy_subadditive m₄ p₃
  have h_thousand_le : G (4 * (n + 1) * (n + 4) ^ 3) ≤ G^[7] n := h.iterate_bound_apply_g hg
  have hC : n + G (4 * (n + 1) * (n + 4) ^ 3) + 1 ≤ G^[9] n :=
    h.c_plus_8_le_C (h.c_plus_8_le_C (h.up n₃ (by norm_num)) h_thousand_le) (h.up (c 1 (by norm_num)) (by norm_num))
  have h₉ : 9 ^ (n + G (4 * (n + 1) * (n + 4) ^ 3) + 1) ≤ G^[10] n :=
    h.two_pow_q_le_C (h.up (c 9 (by norm_num)) (by norm_num)) hC
  have hM : G (4 * (n + 1) * (n + 4) ^ 3) + 1 ≤ G^[8] n := h.c_plus_8_le_C h_thousand_le (h.up (c 1 (by norm_num)) (by norm_num))
  have a₁ : (n + 2) * (n + 2) ≤ G^[5] n := h.entropy_subadditive n₂ n₂
  have a₂ : (n + 2) * (n + 2) * (2 * (n + 1)) ≤ G^[6] n :=
    h.entropy_subadditive a₁ (h.entropy_subadditive (h.up (c 2 (by norm_num)) (by norm_num)) n₁)
  have a₃ : (n + 2) * (n + 2) * (2 * (n + 1)) * 10 ^ 4 ≤ G^[7] n :=
    h.entropy_subadditive a₂ (h.up (c (10 ^ 4) (by norm_num)) (by norm_num))
  have a₄ := h.entropy_subadditive (h.up a₃ (by norm_num : 7 ≤ 10)) h₉
  exact h.entropy_subadditive (h.up a₄ le_rfl) (h.up hM (by norm_num : 8 ≤ 11))


theorem lift_preserves_property_diophantine_counting_height_bounds_5 (cells : pair_with_step_bound) (G G' : ℕ → ℕ) (hG : Lift G G') (h_disc_height : discriminant_and_height_bound G)
    (cell : cell_counting_bound G) : line_counting_bound G' := by
  intro k n J L _ _ ρ z X hk hL left_kernel_of_one_minus_eps hρ h_prod_le_j hzJ hX
  classical
  have hK := (extended_nested_G_bound hG.1 n).trans ((hG.1.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num : 12 ≤ 99) le_rfl).trans (hG.2 n))
  set g : ℕ := 4 * (n + 1) * (n + 4) ^ 3 with hg
  set C : ℕ := n + G g + 1 with hC
  set θ : ℝ := exp (-(C + J / (4 * (n + 1)))) with hθ
  set R : ℝ := (n + 2) * J with hR
  set E : ℝ := exp (J / (2 * (n + 1))) with hE
  have theta_pos_x : 0 < θ := exp_pos _
  have h_theta_le : θ ≤ 1 := exp_le_one_iff.mpr (by
    have : 0 ≤ J / (4 * (n + 1)) := by positivity
    have : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    linarith)
  have h_log_eq_3 : log θ = -(C + J / (4 * (n + 1))) := log_exp _
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace L))
  choose of_target box_extension_bound using fun x : L => Finite.exists_min fun a => w (x - cons_zero_extend ρ a)
  have bounded_integral_power_and_root : ∀ a, logHeight₁ (cons_zero_extend ρ a) ≤ J := by
    intro a
    cases a using Fin.cases with
    | zero => simp only [cons_zero_extend, Fin.cons_zero, logHeight₁_zero]; linarith
    | succ j => simpa only [cons_zero_extend, Fin.cons_succ] using h_prod_le_j j
  have last_component_2 : ∀ a, (({x ∈ X | of_target x = a}.card : ℕ) : ℝ) ≤ 10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ) := by
    intro a
    refine cells L _ (fun x => w.embedding (x - cons_zero_extend ρ a)) R θ (G g + 1) ?_ theta_pos_x h_theta_le ?_ ?_
    · have : (1 : ℝ) ≤ n + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact one_le_mul_of_one_le_of_one_le this left_kernel_of_one_minus_eps
    · intro x hx
      obtain ⟨x_eq_phi_zero, -⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxr, hxJ, -⟩ := hX x x_eq_phi_zero
      have kernel_nonzero : x - cons_zero_extend ρ a ≠ 0 := Finset.prod_ne_zero_iff.mp hxr a (Finset.mem_univ a)
      refine ⟨(map_ne_zero _).mpr kernel_nonzero, ?_⟩
      rw [InfinitePlace.norm_embedding_eq]
      have h₁ := log_abs_infinite_place_le_log_height w (x - cons_zero_extend ρ a)
      have h₂ := logHeight₁_sub_le x (cons_zero_extend ρ a)
      have h₃ : (totalWeight L : ℝ) ≤ n := by rw [totalWeight_eq_finrank]; exact_mod_cast hL.1
      have h₄ : log 2 ≤ J := by linarith [log_two_lt_d9]
      have h₅ : (totalWeight L : ℝ) * log 2 ≤ n * J :=
        mul_le_mul h₃ h₄ (log_nonneg (by norm_num)) (Nat.cast_nonneg _)
      linarith [bounded_integral_power_and_root a]
    · intro T' hT' nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
      by_contra hlt'
      have hlt := not_le.mp hlt'
      obtain ⟨x₀, hx₀⟩ : T'.Nonempty := Finset.card_pos.mp (by omega)
      have x_zero_in_set : x₀ ∈ X := (Finset.mem_filter.mp (hT' hx₀)).1
      obtain ⟨x0_lt_r, h_x_prop, -⟩ := hX x₀ x_zero_in_set
      have hcard : G g < (T'.erase x₀).card := by rw [Finset.card_erase_of_mem hx₀]; omega
      obtain ⟨x, hx, hxc⟩ := cell k n g J θ L ρ z w x₀ (T'.erase x₀) hk hL (by
        rw [hg]; nlinarith [Nat.zero_le n]) left_kernel_of_one_minus_eps theta_pos_x h_theta_le hρ h_prod_le_j hzJ h_x_prop x0_lt_r (by
          intro x hx
          obtain ⟨hxx₀, h_prod_ne_zero⟩ := Finset.mem_erase.mp hx
          obtain ⟨x_eq_phi_zero, hxa⟩ := Finset.mem_filter.mp (hT' h_prod_ne_zero)
          obtain ⟨hxr, hxJ, -⟩ := hX x x_eq_phi_zero
          refine ⟨hxr, hxx₀, hxJ, fun b => ?_⟩
          have h₁ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat x h_prod_ne_zero x₀ hx₀
          rw [← map_sub, show x - cons_zero_extend ρ a - (x₀ - cons_zero_extend ρ a) = x - x₀ by ring,
            InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq] at h₁
          have h₂ := box_extension_bound x b
          rw [hxa] at h₂
          exact h₁.trans (mul_le_mul_of_nonneg_left h₂ theta_pos_x.le)) hcard
      have x_eq_phi_zero : x ∈ X := (Finset.mem_filter.mp (hT' (Finset.mem_of_mem_erase hx))).1
      have hxS := (hX x x_eq_phi_zero).2.2 x₀ x_zero_in_set
      have gj_nonneg : ((n + 4) ^ 3 * J / g : ℝ) = J / (4 * (n + 1)) := by
        rw [hg]; push_cast; field_simp
      rw [h_log_eq_3, gj_nonneg, hC] at hxc
      push_cast at hxc
      linarith
  have hB : 0 ≤ 10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ) := by
    have : 0 ≤ R := by rw [hR]; positivity
    positivity
  have hsum : (X.card : ℝ) ≤ (n + 2) * (10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := of_target) (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Nat.cast_sum]
    refine (Finset.sum_le_sum fun a _ => last_component_2 a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by push_cast at hB; exact hB)
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    linarith
  have implies_euclidean_plane : E * E = exp (J / (n + 1)) := by
    rw [hE, ← exp_add]
    congr 1
    field_simp
    ring
  have scaled_lambda_bound_2 : J ≤ 2 * (n + 1) * E := by
    have h₁ := add_one_le_exp (J / (2 * (n + 1)))
    rw [← hE] at h₁
    have h₂ : J / (2 * (n + 1)) ≤ E := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at h₂
  have h₉ : exp (2 * C) ≤ 9 ^ C := by
    rw [show (2 : ℝ) * C = C * 2 by ring, exp_nat_mul]
    have : exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith [exp_one_lt_d9, exp_pos 1]
    exact pow_le_pow_left₀ (exp_pos 2).le this C
  have theta_exp_identity : θ ^ 2 * (exp (2 * C) * E) = 1 := by
    rw [hθ, hE, sq, ← exp_add, ← exp_add, ← exp_add, exp_eq_one_iff]
    field_simp
    ring
  have log_height_division_bound : 10 ^ 4 * R / θ ^ 2 = 10 ^ 4 * R * (exp (2 * C) * E) := by
    rw [div_eq_iff (by positivity)]
    linear_combination (-(10 ^ 4 * R)) * theta_exp_identity
  have h_e_eq_zero : 0 ≤ E := (exp_pos _).le
  calc (X.card : ℝ) ≤ (n + 2) * (10 ^ 4 * R / θ ^ 2 * ((G g + 1 : ℕ) : ℝ)) := hsum
    _ = (n + 2) * (10 ^ 4 * ((n + 2) * J) * (exp (2 * C) * E) * ((G g + 1 : ℕ) : ℝ)) := by rw [log_height_division_bound, hR]
    _ ≤ (n + 2) * (10 ^ 4 * ((n + 2) * (2 * (n + 1) * E)) * (9 ^ C * E) * ((G g + 1 : ℕ) : ℝ)) := by gcongr
    _ = (((n + 2) * (n + 2) * (2 * (n + 1)) * 10 ^ 4 * 9 ^ C * (G g + 1) : ℕ) : ℝ) * (E * E) := by
      push_cast
      ring
    _ ≤ G' n * exp (J / (n + 1)) := by
      rw [implies_euclidean_plane]
      gcongr

end valuation_height_bounds_4.diophantine_counting_height_bounds
