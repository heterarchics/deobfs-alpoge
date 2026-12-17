import Proofs.schmidt_frame_properties
import Proofs.frame_weight_bounds
import Proofs.number_field_height_log

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem opaque_uniform_height_bound : prop_a13_main_conjecture_and_valuation_frame := by
  intro hp first_coord_increases proj_omega_action en value_group_s valuation_subalgebra_aeval scaled_lift_vector_extended_scheme_cofinal_bounds le g L
  obtain ⟨A, hA, valuation_subalgebra_aeval⟩ := valuation_subalgebra_aeval L
  refine ⟨g * A, by positivity, fun K _ _ _ X s b V hb hL ⟨f, Z, h1, h2, h3⟩ => ?_⟩
  have hf : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X 1 f := ⟨h1, h2⟩
  obtain ⟨M, Q, hQ⟩ := en dual_algebraic_closure_Q K X s b hb L
  obtain ⟨Z', V', -, hV⟩ := (le K X s g L b hb hL).2 f hf
  obtain ⟨p1, -, p2⟩ := proj_omega_action dual_algebraic_closure_Q K X s b hb L 1 M Q g f one_pos hL hQ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 hf)
  obtain ⟨r1, r2⟩ := first_coord_increases dual_algebraic_closure_Q (Fin M) g (exponential_weight_set Q f)
  obtain ⟨σ, hσ⟩ := r1.mp (p1 h1)
  obtain ⟨E, _, _, _, T, hE, morphism_evaluation_at_points⟩ := number_field_finite_subset_range hp
    (insert ((exponential_weight_set Q f).submatrix id σ).det (Finset.univ.image b ∪ (Z ∪ Z')))
  obtain ⟨-, s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩ := value_group_s E T
  have hr (j : Fin g) : finite_support_adelic_weight T (fun v => -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l))) ∧
      T.sum_phi (fun v => -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l))) ≤ finrank ℚ E * (A * (ht b + 1)) := by
    obtain ⟨-, h4, i, i', l, h5, reduction_coordinate_height_dichotomy⟩ : Q (σ j) ∈ clamped_quantized_step X b L := hQ ▸ ⟨_, rfl⟩
    exact valuation_subalgebra_aeval E T s b i i' l _ (by unfold approximation_conditions_one_point_action_gl_transform at hL; omega) h5 (fun i => morphism_evaluation_at_points _ (by simp)) reduction_coordinate_height_dichotomy h4
  obtain ⟨a1, a2⟩ := main_theorem_chain_3_main_implication_chains _ (morphism_evaluation_at_points _ (Finset.mem_insert_self _ _))
  obtain ⟨exponential_size_bound, product_le_exponential⟩ := s2 _ (-1) a1
  obtain ⟨c1, c2⟩ := main_theorem_chain_2_main_implication_chains (Fin g) _ fun j => (hr j).1
  obtain ⟨d1, d2, -⟩ := s1 _ _ exponential_size_bound c1
  have key (v : AbsoluteValue dual_algebraic_closure_Q ℝ) : -Real.log (sup_weighted_function_def v X b L 1 f) ≤ -1 * Real.log (v ((exponential_weight_set Q f).submatrix id σ).det) +
      ∑ j, -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l)) := by
    have pos (j) : 0 < wt v b (fun j => (Q j).val X.x) 1 j := by
      obtain ⟨c, h, h'⟩ := (p2 v).1 j
      exact h' ▸ v.pos h
    have := Real.log_le_log (mul_pos (v.pos hσ) (Finset.prod_pos fun j _ => pos (σ j)))
      ((r2 v _ fun j => (pos j).le).2.1 σ)
    rw [Real.log_mul (v.pos hσ).ne' (Finset.prod_pos fun j _ => pos (σ j)).ne',
      Real.log_prod fun j _ => (pos (σ j)).ne', ← scaled_lift_vector_extended_scheme_cofinal_bounds dual_algebraic_closure_Q K X s b hb L 1 M Q g f one_pos hL hQ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 hf) v] at this
    simp only [wt, pow_one] at this
    rw [Finset.sum_neg_distrib]
    linarith
  have := (h3 E T fun a ha => morphism_evaluation_at_points a (by simp [ha])).trans ((s1 _ _ (hV E T fun a ha => morphism_evaluation_at_points a (by simp [ha])).1 d1).2.2 0
    (fun v => by simpa using key _) fun v => key _)
  rw [d2, product_le_exponential, a2, c2] at this
  have h7 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => (hr j).2
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  exact le_of_mul_le_mul_left (by linarith) hE

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
