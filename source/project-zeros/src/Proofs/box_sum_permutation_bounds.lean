module

public import Proofs.exponential_sum_bounds_2
public import Proofs.exponential_factorization_index

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction.cost_structure
variable {H : weighted_labeling_data} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

private def swap_inl_inr_inr_sum {α β γ : Type} : α ⊕ β ⊕ γ → β ⊕ α ⊕ γ
  | .inl a => .inr (.inl a) | .inr (.inl b) => .inl b | .inr (.inr c) => .inr (.inr c)

omit [Fintype K] in
theorem box_sum_commutativity (A B C : cost_structure H K) : (A ⊞ B ⊞ C).approximation_data_structure_inner_product_convergence (B ⊞ A ⊞ C) := by
  refine approximation_data_structure_inner_product_convergence.dominates_of_map swap_inl_inr_inr_sum swap_inl_inr_inr_sum ?_ ?_ <;> rintro (_ | _ | _) <;> (try rintro (_ | _ | _)) <;>
    first | rfl | exact le_rfl

theorem Le.iterate {A B C : cost_structure H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c)
    (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (nsmul_2 (Fin n) A ⊞ C) (nsmul_2 (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ((approximation_data_structure_inner_product_convergence.dominates_of_map (A := nsmul_2 (Fin 0) A) (B := nsmul_2 (Fin 0) B) (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0) fun a => a.1.elim0).approx_add_shift C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hm : 0 ≤ c ^ n * c := mul_nonneg hn hc
    have e := finSuccEquiv n
    have L := ((ih.le_add_left_2 A hn hG).le_right_embedding (box_sum_commutativity _ _ _) hn hG).trans
      (h₁.le_add_left_2 (nsmul_2 (Fin n) B) hc hG) hn
    rw [pow_succ]
    refine ((injective_embedding_preserves_order A e e.injective).approx_add_shift C).le_left_embedding
      (((option_construction_le_sum A).approx_add_shift C).le_left_embedding ((dominates_add_assoc_forward _ _ _).le_left_embedding ?_ hG) hG) hG
    exact (((L.le_right_embedding (box_sum_commutativity _ _ _) hm hG).le_right_embedding (dominates_add_assoc_backward _ _ _) hm hG).le_right_embedding
      ((sum_le_option_construction (J := Fin n) B).approx_add_shift C) hm hG).le_right_embedding
      ((injective_embedding_preserves_order B e.symm e.symm.injective).approx_add_shift C) hm hG

variable [Nonempty K] {Y : cost_structure H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem le_G1 (k₀ : K) (hY : (int_valuation H K).approximation_data_structure_inner_product_convergence Y)
    (hg : Y.ex F h h h ≤ (Y.comp_2 J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (exp_pi_r_log2_over_g R G ^ 2) (int_valuation H K ⊞ (Y.comp_2 J).extend_by_finite_type K)
      ((Y.comp_2 J ⊞ (def_height_bounds_and_constructions_3 H k₀ g).extend_by_finite_type K) ⊞ (Y.comp_2 J).extend_by_finite_type K) := by
  have hP : (Y.flat_instance_construction h h).T ≠ 0 := fun h0 => by
    obtain ⟨P, Q, hT, -⟩ := hY
    have h1 : ∀ a b, Y.T a b k₀ H.blank = 0 := fun a b =>
      congrFun h0 (augmented_label.mk_state a b k₀ H.blank)
    simpa [int_valuation, h1] using hT k₀ () k₀ H.blank
  have boolean_component_weight : Y.ex F h h h ≤ (Y.comp_2 J ⊞ def_height_bounds_and_constructions_3 H k₀ g).ex F h h h := by
    have := ex_superadditive_direct_sum F (s := h) (Y.comp_2 J) (def_height_bounds_and_constructions_3 H k₀ g) hh le_rfl
    rw [exponential_of_single_element F k₀ g hh] at this
    linarith
  have hp : (0 : ℝ) ≤ 1 * exp_pi_r_log2_over_g R G ^ 2 := by positivity
  rw [← one_mul (exp_pi_r_log2_over_g R G ^ 2)]
  exact (hY.approx_add_shift _).le_left_embedding ((((((up_one_order_equiv Y J hG).trans
    ((error_bound_with_derivative_comparison F hP boolean_component_weight hG hh hR hd).approx_add_shift (Y.comp_2 J) (sq_nonneg _)
    hG) zero_le_one).le_right_embedding ((projection_of_sum_leq_sum_of_projections _ _).approx_add_shift _) hp hG).le_right_embedding (dominates_add_comm _ _) hp
    hG).le_right_embedding (box_sum_commutativity _ _ _) hp hG).le_right_embedding (dominates_add_comm _ _) hp hG) hG

theorem germ_dilation (hY : (int_valuation H K).approximation_data_structure_inner_product_convergence Y)
    (hg : Y.ex F h h h ≤ (Y.comp_2 J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (exp_pi_r_log2_over_g R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.comp_2 J).ex F h s G +
          Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.comp_2 J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have h_min_spec : 0 < G := by linarith [mul_nonneg Real.pi_pos.le hR]
  have hV := (H.sup_norm_eval_upper_bound hh.le hs hR hd).trans hG
  set D := (Y.comp_2 J).extend_by_finite_type K
  have L := (le_G1 (s := s) k₀ hY hg h_min_spec hh hR hd).iterate (sq_nonneg _) h_min_spec (n + 1) D
  have c0 := exponential_factorization_over_index_set F (int_valuation H K) (J := Fin (n + 1)) (s := s) h_min_spec hh.le
  set cp := nsmul_2 (Fin (n + 1)) (Y.comp_2 J ⊞ (def_height_bounds_and_constructions_3 H k₀ g).extend_by_finite_type K)
  have c1 := exponential_factorization_over_index_set F (Y.comp_2 J ⊞ (def_height_bounds_and_constructions_3 H k₀ g).extend_by_finite_type K) (J := Fin (n + 1)) (s := s) h_min_spec hh.le
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at c0 c1
  have nonzero_weight_existence_main_implication_chains_2 := exponential_bound_with_projection F (K := K) (def_height_bounds_and_constructions_3 H k₀ g) h_min_spec hs
  rw [exponential_of_single_element F k₀ g h_min_spec] at nonzero_weight_existence_main_implication_chains_2
  have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left
    ((ex_subadditive_direct_sum F (Y.comp_2 J) _ h_min_spec hV).trans (add_le_add le_rfl nonzero_weight_existence_main_implication_chains_2))
    (Real.exp_pos (h * Real.log (n + 1) / G)).le
  calc _ ≤ (nsmul_2 (Fin (n + 1)) (int_valuation H K)).ex F h s G := by
          rw [c0]
          exact mul_le_mul_of_nonneg_left (exponential_lower_bound_flat_instance_combinatorics F h_min_spec (hh.le.trans hs)) (by positivity)
    _ ≤ ((nsmul_2 (Fin (n + 1)) (int_valuation H K) ⊞ D) ⊞ D).ex F h s G :=
          ((dominates_add_le _ D).dominates_ex_le F h_min_spec).trans ((dominates_add_le _ D).dominates_ex_le F h_min_spec)
    _ ≤ _ := L
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
          linarith [ex_subadditive_direct_sum F (cp ⊞ D) D h_min_spec hV, ex_subadditive_direct_sum F cp D h_min_spec hV,
            exponential_bound_with_projection F (K := K) (Y.comp_2 J) h_min_spec hs]) (pow_nonneg (sq_nonneg _) _)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction.cost_structure
