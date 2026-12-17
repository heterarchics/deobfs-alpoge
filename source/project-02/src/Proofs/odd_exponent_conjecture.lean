import Proofs.schmidt_frame_properties
import Proofs.good_element_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val NumberField
open scoped Classical NNReal

theorem existence_odd_exponents (hN : main_inductive_property_scheme_height_bounds) (g : ℕ) :
    ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℕ, main_property_statement g n₀ n₁ A := by
  obtain ⟨n₀, n₁, h0, h1, h2, A, hA⟩ := hN g
  refine ⟨n₀, n₁, h0, h1, h2, ⌈A⌉₊, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r ν u ξ G q δ θ hδ hθ hξ hc ε hε
  obtain ⟨S, M, P, h3, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r ν u ξ G q δ θ hδ hθ hξ hc ε hε
  refine ⟨S, M, P, h3, h4.trans ?_⟩
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

theorem main_conjecture_statement_holds_main_approximation_theorem : main_conjecture_five_hypotheses_prop := by
  intro hN hL hS hF g n hg
  obtain ⟨n₀, n₁, h0, h1, h2, A', hA'⟩ := existence_odd_exponents hN g
  obtain ⟨N, A₀, hA₀, hSt⟩ := hS g n n₀ n₁ hg h0 h1
  have evaluate_at_onepoint := fun (m s n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (ε : ℝ) (hm : 2 ≤ m) (hε : 0 < ε) =>
    hF g n n₀ n₁ A' N ((N + 1) ^ 2) m s n' A₀ ε p hA₀ hA' hm hε
  refine ⟨n₀, n₁, N, A₀, h0, h1, h2,
    fun m s n' p ε => if h : 2 ≤ m ∧ 0 < ε then Classical.choose (evaluate_at_onepoint m s n' p ε h.1 h.2) else 0, ?_⟩
  intro F K _ _ _ _ _ _ C h_le_add
  obtain ⟨L, X, s, b, e, hX, local_smoothness_2⟩ := hSt F K C h_le_add
  have h_move_eq_2 : approximation_conditions_one_point_action_gl_transform X s 1 ((N + 1) ^ 2) := (existence_bound_main_conjecture_and_valuation_frame hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_move_eq_2).1 h_le_add hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_move_eq_2).2 f hf
  refine ⟨X, s, b, e, V, local_smoothness_2, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T morphism_evaluation_at_points => (hV.2 E T morphism_evaluation_at_points).2.ge⟩, ?_⟩
  intro m hm r n' p u hu ε hε
  have key := Classical.choose_spec (evaluate_at_onepoint m s n' p ε hm hε) F K C L X b e r u f Z V hX le_rfl hV local_smoothness_2.height hu
  beta_reduce
  rw [dif_pos ⟨hm, hε⟩]
  exact key

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
