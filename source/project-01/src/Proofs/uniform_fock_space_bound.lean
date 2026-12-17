import Proofs.nondegenerate_polynomial

namespace derivation_frame_existence.spectral_sl2_analytic
open MvPolynomial
open scoped InnerProductSpace

theorem galois_descent_iterated_bounds.fin {ι T : Type} (s : Finset ι) (f : ι → T → ℝ) (V : T → ℝ) (hV : ∀ u, 0 ≤ V u)
    (h : ∀ a ∈ s, ∃ C, ∀ u, f a u ≤ C * V u) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ s, ∀ u, f a u ≤ C * V u := by
  choose! c hc using h
  refine ⟨∑ a ∈ s, |c a|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun a m u => (hc a m u).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun a => |c a|) (fun _ _ => abs_nonneg _) m)) (hV u)

theorem galois_descent_iterated_bounds.G_sum {n : ℕ} {E : Type} [SeminormedAddCommGroup E] (f : Fin n → E) (b : ℝ) (h : ∀ i, ‖f i‖ ≤ b) :
    ‖∑ i, f i‖ ≤ n * b := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  simp

theorem main_implication_spectral_sl2_analytic_3 : entropy_admissibility → coefficient_height_control → separating_polynomial_property_bounded_degree_variety_conjectures := by
  intro hL hS n S _ _ M d F d2 hB
  have L : M.operator_relations := hL n S M
  obtain ⟨-, ⟨s, hs, he⟩, -⟩ := hS n d
  have hV : ∀ u, 0 ≤ inv_fun_decode (M.D F) (M.D' F) u := fun u => by unfold inv_fun_decode; positivity
  have hB1 := hB.1
  generalize inv_fun_decode (M.D F) (M.D' F) = V at hV hB1 ⊢
  obtain ⟨C, C0, hC⟩ := galois_descent_iterated_bounds.fin (s ×ˢ (Finset.univ : Finset (Fin n)))
    (fun q u => ‖M.m (pderiv q.2 (monomial q.1 (1 : ℂ))) u‖) V hV
    fun q m => hB1 _ (hs _ (Finset.mem_product.1 m).1).pderiv.totalDegree_le
  obtain ⟨K, K0, hK⟩ := galois_descent_iterated_bounds.fin (Finset.univ : Finset (Fin n)) (fun i u => ‖M.m (X i) u‖) V hV
    fun i _ => hB1 _ ((isHomogeneous_X ℂ i).totalDegree_le.trans (by omega))
  have key : ∀ ζ : hermitian_complex_structure n, ζ.IsHomogeneous d → ∀ i u, ‖M.m (pderiv i ζ) u‖ ≤ C * size ζ * V u := by
    intro ζ hζ i u
    obtain ⟨e1, e2⟩ := he ζ hζ
    have phi_preserves_sum_condition : M.m (pderiv i ζ) u = ∑ α ∈ s, ζ.coeff α • M.m (pderiv i (monomial α (1 : ℂ))) u := by
      conv_lhs => rw [e1]
      simp only [map_sum, Derivation.map_smul, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [phi_preserves_sum_condition, e2, Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α m => ?_)
    rw [norm_smul, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC (α, i) (Finset.mem_product.2 ⟨m, Finset.mem_univ _⟩) u) (norm_nonneg _)
  refine ⟨n * C + n * C * K + 1, by positivity, fun ζ hζ u v => ?_⟩
  have s0 : 0 ≤ size ζ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have u0 := hV u
  have v0 := hV v
  have a0 : n * (C * size ζ * V u) ≤ (n * C + n * C * K + 1) * size ζ * V u := by
    have : 0 ≤ (n * C * K + 1) * size ζ * V u := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [cone_data_transcendence_cone_existence.A, LinearMap.sum_apply]
    exact (galois_descent_iterated_bounds.G_sum _ _ fun i => (L.enorm _ _).1.trans (key ζ hζ i u)).trans a0
  · rw [cone_data_transcendence_cone_existence.A', LinearMap.sum_apply]
    exact (galois_descent_iterated_bounds.G_sum _ _ fun i => (L.enorm _ _).2.trans ((L.max_normalized_valuation_ratio _ _).trans_le (key ζ hζ i u))).trans a0
  · have e : (d : ℂ) * ⟪v, M.m ζ u⟫_ℂ = ∑ i, ⟪M.m' (X i) v, M.m (pderiv i ζ) u⟫_ℂ := by
      have e1 : M.m (∑ i, X i * pderiv i ζ) u = (d : ℂ) • M.m ζ u := by
        rw [hζ.sum_X_mul_pderiv, map_nsmul, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
      rw [← inner_smul_right, ← e1, map_sum, LinearMap.sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(M.ring_hom_preserves_adjoin_membership (X i)).symm, map_mul, Module.End.mul_apply]
    have b : ‖(d : ℂ) * ⟪v, M.m ζ u⟫_ℂ‖ ≤ n * (K * V v * (C * size ζ * V u)) := by
      rw [e]
      refine galois_descent_iterated_bounds.G_sum _ _ fun i => (norm_inner_le_norm _ _).trans ?_
      rw [L.max_normalized_valuation_ratio]
      exact mul_le_mul (hK i (Finset.mem_univ _) v) (key ζ hζ i u) (norm_nonneg _) (by positivity)
    rw [norm_mul, Complex.norm_natCast] at b
    have d1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have c := le_mul_of_one_le_left (norm_nonneg ⟪v, M.m ζ u⟫_ℂ) d1
    have : 0 ≤ (n * C + 1) * size ζ * V v * V u := by positivity
    linarith
end derivation_frame_existence.spectral_sl2_analytic
