import Proofs.derivation_height_bundle
import Proofs.height_degree_monotonicity

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup
open bounded_height_framework.V.adelic_transcendence_setup.weighted_family bounded_height_framework.V.height_bound_framework_2
open Fintype (card)

namespace approximation_bounds_2

theorem rational_approximation_upper_bound {Φ τ : Type} {E : Finset Nat.Primes} {Λ Λ' : ℝ} {f : Φ → ℚ} {m : Φ → τ → ℚ}
    (h : small_element_factorization E Λ f m) (hΛ : Λ ≤ Λ') : small_element_factorization E Λ' f m :=
  ⟨fun φ a => (h.1 φ a).trans (Real.exp_le_exp.2 hΛ), h.2⟩

theorem rational_approximation_reindex {Φ τ τ' : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → τ → ℚ}
    (h : small_element_factorization E Λ f m) (σ : τ' → τ) : small_element_factorization E Λ f fun φ => m φ ∘ σ := by
  refine ⟨fun φ a => h.1 φ (σ a), fun q => ?_⟩
  obtain ⟨ρ, h0, h1, h2⟩ := h.2 q
  exact ⟨ρ ∘ σ, fun hq => by rw [h0 hq]; rfl, fun a => h1 (σ a), fun φ a => h2 φ (σ a)⟩

theorem height_one_nonneg (E : Finset Nat.Primes) : 0 ≤ top_val E :=
  Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)

theorem rational_inequality_bound_approximation_bounds_2 {g s : ℕ} {J : ℝ} (hs : s ≤ g) (left_kernel_of_one_minus_eps : 2 * ((g : ℝ) + 1) * (g + 1) ≤ J) :
    J / (((4 * g + 2 : ℕ) : ℝ) + 1) + s ≤ J / (g + 1) := by
  have hs' : (s : ℝ) ≤ g := by exact_mod_cast hs
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : (0 : ℝ) < ((4 * g + 2 : ℕ) : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < g + 1 := by positivity
  rw [div_add' _ _ _ h1.ne', div_le_div_iff₀ h1 h2]
  push_cast
  have h3 : (s : ℝ) * (4 * g + 3) * (g + 1) ≤ g * (4 * g + 3) * (g + 1) := by
    have : (0 : ℝ) ≤ (4 * g + 3) * (g + 1) := by positivity
    nlinarith
  have h4 : (g : ℝ) * (4 * g + 3) * (g + 1) ≤ 2 * (g + 1) * (g + 1) * (3 * g + 2) := by
    have e : 2 * ((g : ℝ) + 1) * (g + 1) * (3 * g + 2) - g * (4 * g + 3) * (g + 1) =
        (g + 1) * (2 * g ^ 2 + 7 * g + 4) := by ring
    have : (0 : ℝ) ≤ (g + 1) * (2 * g ^ 2 + 7 * g + 4) := by positivity
    linarith
  have h5 : 2 * ((g : ℝ) + 1) * (g + 1) * (3 * g + 2) ≤ J * (3 * g + 2) :=
    mul_le_mul_of_nonneg_right left_kernel_of_one_minus_eps (by positivity)
  nlinarith

theorem power_bound_U_sixty {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : 4 * g + 2 ≤ G^[1] g := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := hG.2 g
  simp only [Function.iterate_one]
  nlinarith

theorem lifted_data_quadratic_bound {G G' : ℕ → ℕ} (hL : Lift G G') {X : reduction_problem_data} {g : ℕ} {J : ℝ} (hd : X.commutator_square_condition G' g J) :
    2 * ((g : ℝ) + 1) * (g + 1) ≤ J := by
  have hG := hL.1
  obtain ⟨g', hg', height_and_eval_zero, -⟩ := hd.2.2
  have hk := power_bound_U_sixty hG g
  have h1 : 2 * (g + 1) * (g + 1) ≤ G^[1 + 1] g := hG.entropy_subadditive (by omega) (by omega)
  have h2 : G^[1 + 1] g ≤ G' g' := (hG.lift_iterate_monotone (by norm_num : 1 + 1 ≤ 99) hg').trans (hL.2 g')
  have h3 : (((2 * (g + 1) * (g + 1) : ℕ)) : ℝ) ≤ J := le_trans (by exact_mod_cast h1.trans h2) height_and_eval_zero.1
  push_cast at h3
  linarith

theorem block_matrix_vector_product_approximation_bounds_2 {m s : ℕ} (t : Fin m → ℚ) (c : Fin m → Fin s → ℚ) (e : Matrix (Fin s) (Fin s) ℚ)
    (r : Fin (m + s) → ℚ) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks (diagonal t) (Matrix.of c * e) 0 e) *ᵥ r =
      Sum.elim (fun k => t k * r (Fin.castAdd s k) + ∑ a, c k a * (e *ᵥ fun b => r (Fin.natAdd m b)) a)
        (e *ᵥ fun b => r (Fin.natAdd m b)) ∘ finSumFinEquiv.symm := by
  rw [reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, fromBlocks_mulVec]
  congr 1
  have hl : r ∘ finSumFinEquiv ∘ Sum.inl = fun k => r (Fin.castAdd s k) := by
    funext k; simp
  have hr : r ∘ finSumFinEquiv ∘ Sum.inr = fun b => r (Fin.natAdd m b) := by
    funext b; simp
  rw [Function.comp_assoc, Function.comp_assoc, hl, hr]
  congr 1
  · funext k
    simp [← mulVec_mulVec, mulVec, dotProduct, diagonal_apply, ite_mul]
  · simp

theorem block_matrix_det_nonzero {m s : ℕ} {t : Fin m → ℚ} (ht : ∀ k, t k ≠ 0) (c : Fin m → Fin s → ℚ)
    {e : Matrix (Fin s) (Fin s) ℚ} (he : e.det ≠ 0) :
    (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (diagonal t) (Matrix.of c * e) 0 e)).det ≠ 0 := by
  rw [det_reindex_self, det_fromBlocks_zero₂₁, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => ht k) he

theorem dual_pairing_identity {s : ℕ} {e : Matrix (Fin s) (Fin s) ℚ} (he : e.det ≠ 0) (c : Fin s → ℚ) (r : Fin s → ℚ) :
    ∑ a, (c ᵥ* e⁻¹) a * (e *ᵥ r) a = ∑ a, c a * r a := by
  have hu : IsUnit e.det := isUnit_iff_ne_zero.2 he
  change dotProduct (c ᵥ* e⁻¹) (e *ᵥ r) = dotProduct c r
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul e hu, Matrix.vecMul_one]

end approximation_bounds_2

open approximation_bounds_2 in
theorem lift_preserves_property_b_height_conjecture_bundle_2 : lift_preserves_property_b_height_conjecture_bundle_3 := by
  intro mono level approx G G' hL values lifts free X A E Φ g J hd hf kernel_nonzero
  have hG := hL.1
  have hg₁ : g ≤ 4 * g + 2 := by omega
  have hk := power_bound_U_sixty hG g
  have hlift : ∀ n ≤ 99, ∀ b, G^[n] b ≤ G' b := fun n hn b => (hG.lift_iterate_monotone hn le_rfl).trans (hL.2 b)
  have hr : X.valuation_compatibility_state_machine_expansion (4 * g + 2) (G (4 * g + 2)) J :=
    bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.reduction_problem_data.iterate_bound_transfer X mono values hG hg₁ hk
      (fun b _ => hlift _ (by norm_num) b) hd
  have hd₁ : X.commutator_square_condition G (4 * g + 2) J := mono G G' X g _ 1 J hG hg₁ hk (fun b _ => hlift _ (by norm_num) b) hd
  obtain ⟨Φ', diagonalize_cover_result, hsub⟩ := level X g Φ hd.1 hf
  have hmem : ∀ f ∈ Φ, f ∈ Φ' := fun f h_hex_exists => hsub f h_hex_exists (kernel_nonzero f h_hex_exists)
  choose t ht hc using lifts X A Φ' _ J hr diagonalize_cover_result
  obtain ⟨e, he, hp⟩ := free X E Φ _ J hd₁ (bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.monotone_finite_field_bound hf hg₁) kernel_nonzero
  have h_norm_nonzero := height_one_nonneg E
  have happ : ∀ (k : Fin X.m) (w : Option Nat.Primes), ∃ c : Fin X.s → ℚ, ∀ φ : Φ,
      weighted_norm_adelic_transcendence_setup w (t k * X.row A.shift_deriv φ (Fin.castAdd X.s k) + ∑ a, c a * (e *ᵥ X.row X.D φ) a) ≤
        bound (top_val E + J / (((4 * g + 2 : ℕ) : ℝ) + 1)) w := by
    intro k w
    obtain ⟨c', hc'⟩ := hc k w
    refine ⟨c' ᵥ* e⁻¹, fun φ => ?_⟩
    rw [dual_pairing_identity he]
    exact (hc' φ (hmem φ φ.2)).trans
      (bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.reduction_problem_data.bound_monotone_in_Lambda (le_add_of_nonneg_left h_norm_nonzero) w)
  obtain ⟨c, hcp⟩ := approx Φ (Fin X.m) (Fin X.s) E _ (fun f : Φ => X.z.val f)
    (fun f => e *ᵥ X.row X.D f) (fun f k => t k * X.row A.shift_deriv f (Fin.castAdd X.s k)) hp happ
  have frame_derivative_formula : ∀ f : Φ, (fun b => X.row A.shift_deriv f (Fin.natAdd X.m b)) = X.row X.D f := by
    intro f; funext b; simp [reduction_problem_data.row, A.vertical]
  refine ⟨_, block_matrix_det_nonzero ht c he, ?_⟩
  have key : (fun f : Φ => reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (diagonal t) (Matrix.of c * e) 0 e) *ᵥ X.row A.shift_deriv f) =
      fun f : Φ => (Sum.elim (fun k => t k * X.row A.shift_deriv f (Fin.castAdd X.s k) +
        ∑ a, c k a * (e *ᵥ X.row X.D f) a) (e *ᵥ X.row X.D f)) ∘ finSumFinEquiv.symm := by
    funext f
    rw [block_matrix_vector_product_approximation_bounds_2, frame_derivative_formula]
  have hs : X.s ≤ g := by have := hd.1.card_le; omega
  rw [key]
  refine rational_approximation_upper_bound (rational_approximation_reindex hcp finSumFinEquiv.symm) ?_
  have := rational_inequality_bound_approximation_bounds_2 hs (lifted_data_quadratic_bound hL hd)
  simp only [Fintype.card_fin]
  linarith

end bounded_height_framework.height_conjecture_bundle
