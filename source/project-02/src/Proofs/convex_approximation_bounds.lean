module

public import Proofs.squared_distance_convexity
import Proofs.tensor_coupling_relation
import Proofs.weighted_entropy_bound

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem approximation_data_structure_inner_product_convergence.subspace_approximation_bound [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_2 V, F.val (mk_valuation_data_entropy_decomposition_determinant S id) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      approximation_data_structure_inner_product_convergence (power_2 n S) (add_params (constant_on_finset_indicator (A := Fin J) univ) (power_2 n T)) :=
  main_implication_framework.eventually_exists_small_J_bound h0 h hη

namespace valuation_class_entropy_decomposition_determinant_2
variable {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P)

theorem convex_combination_bound_entropy_valuation_growth {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ Z), G.reindex_T Sum.inl = F ∧
      ∀ x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.reindex_T (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  exacts [main_implication_framework.exists_gaussian_extension F σ hw1, main_implication_framework.extension_dominates_weighted_entropy_simple F σ hw hw1]

theorem property_closed_under_division (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧ F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (mk_valuation_data_entropy_decomposition_determinant T m) ≤ (1 - r) * F.val (mk_valuation_data_entropy_decomposition_determinant T y) + r * F.val (mk_valuation_data_entropy_decomposition_determinant T y') := by
  obtain ⟨G, hG, hle⟩ := F.convex_combination_bound_entropy_valuation_growth (Z := V) (fun b : Bool => cond b r (1 - r))
    (fun b => by cases b <;> simp [hr.1, hr.2]) (by simp) fun b => cond b y' y
  have germ_weighted_count : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← hG, map_d_valuation]
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := div_le_div_of_nonneg_right (hle (mk_valuation_data_entropy_decomposition_determinant (constant_on_finset_indicator (A := Bool) univ) ![a, b])) (Real.log_nonneg one_le_two)
    rw [Fintype.sum_bool, add_div, mul_div_assoc, mul_div_assoc] at this
    rw [← F.map_d_valuation, ← F.map_d_valuation]
    exact this
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h₁ : G.d (.inl (y v)) (.inr v) ≤ r * F.d (y v) (y' v) := by simpa [F.d_self_eq_zero] using hd (.inl (y v)) (.inr v)
    have h₂ : G.d (.inr v) (.inl (y' v)) ≤ (1 - r) * F.d (y v) (y' v) := by
      simpa [F.d_self_eq_zero] using hd (.inr v) (.inl (y' v))
    have triangular_map := G.d_triangle_ineq (.inl (y v)) (.inr v) (.inl (y' v))
    rw [germ_weighted_count] at triangular_map
    have cn := G.count_ones (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr (by rw [germ_weighted_count]; linarith)
      (by rw [germ_weighted_count]; linarith) (.inl (m v))
    rw [germ_weighted_count, germ_weighted_count, germ_weighted_count, (h v).1, F.d_symm (y' v), (h v).2] at cn
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have homogeneous_component_preserved_under_move := G.multi_move_bound T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  have complex_sign_to_zmod2 := hle (mk_valuation_data_entropy_decomposition_determinant T Sum.inr)
  rw [Fintype.sum_bool] at complex_sign_to_zmod2
  simp only [Function.comp, hz, mul_zero, sum_const_zero, add_zero] at homogeneous_component_preserved_under_move
  calc F.val (mk_valuation_data_entropy_decomposition_determinant T m) = G.val (mk_valuation_data_entropy_decomposition_determinant T (Sum.inl ∘ m)) := by rw [← hG]; rfl
    _ ≤ G.val (mk_valuation_data_entropy_decomposition_determinant T Sum.inr) := homogeneous_component_preserved_under_move
    _ ≤ r * F.val (mk_valuation_data_entropy_decomposition_determinant T y') + (1 - r) * F.val (mk_valuation_data_entropy_decomposition_determinant T y) := complex_sign_to_zmod2
    _ = _ := add_comm ..

end valuation_class_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
