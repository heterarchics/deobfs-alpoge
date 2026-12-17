import Proofs.real_complex_matrix_rank

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.spectral_analytic_decomposition
open Matrix Polynomial matroid_structure_entropy_decomposition_determinant_4 matrix_determinant_diophantine_approximation.A
open W (integrality_conditions_main over_morphism_component_properties height_growth_structure Pair)
theorem opaque_composition_claim : main_lie_classification_prop := fun _ m => ⟨0, fun D ρ ψ a z y t e X q _ R trace_sequence => by
  obtain ⟨p, a0, proj_omega_action⟩ := R.pair
  have hy := R.cut.2.1
  let φ := (cast_to_complex.restrictScalars ℚ).comp (rat_matrix_to_real_matrix (m := m))
  obtain ⟨s, P, sc, ⟨l₁, h₁⟩, s1, hs⟩ := nodal_derivative_expansion (α := cast_to_complex (over_morphism_component_properties a)) p.cm.2.2.2.1 (minpoly.monic (Algebra.IsIntegral.isIntegral a))
    ((aeval_algHom_apply φ a _).trans (by rw [minpoly.aeval, map_zero]))
  have α0 : cast_to_complex (over_morphism_component_properties a) ≠ 0 := fun h => a0 (matrix_rat_to_real_injective_commuting_element_lifts (complex_lift_injective (h.trans (map_zero φ).symm)))
  have hs' : ∀ l ∈ s, good_pair_structure_good_pair_approximation (cast_to_complex (over_morphism_component_properties a)) l (P l) ∧ starRingEnd ℂ l ∈ s ∧ l.im ≠ 0 := fun l h => ⟨(hs l h).1, (hs l h).2.1, fun i0 => α0 (by
    have c0 : l.re ≠ 0 := fun height_zero_real => α0 ((hs l h).2.2.1 (Complex.ext height_zero_real i0))
    have : P l = 0 := Matrix.ext fun i j => Complex.ext
      (congrFun (no_eigenvalue_for_nonzero_scalar p proj_omega_action c0 (v := fun i => (P l i j).re) (funext fun i => by
        simpa [cast_to_complex, Matrix.mul_apply, mulVec, dotProduct, i0] using congrArg Complex.re (congrFun₂ (hs l h).1.1 i j))) i)
      (congrFun (no_eigenvalue_for_nonzero_scalar p proj_omega_action c0 (v := fun i => (P l i j).im) (funext fun i => by
        simpa [cast_to_complex, Matrix.mul_apply, mulVec, dotProduct, i0] using congrArg Complex.im (congrFun₂ (hs l h).1.1 i j))) i)
    rw [← mul_one (cast_to_complex _), ← s1, Finset.sum_eq_zero fun l' h' => ?_, mul_zero]
    obtain ⟨σ, rfl⟩ := (hs l h).2.2.2 l' h'
    rw [← ((hs l h).1.map σ (rational_matrix_fixed_by_ring_endomorphism σ a)).eq (hs _ h').1, this, Matrix.map_zero _ (map_zero σ)])⟩
  by_cases d : ∀ l ∈ s, (cast_to_complex (shifted_vector_descent_approximation_framework ρ z y) * (P l * cast_to_complex (over_morphism_component_properties (e 0)))).trace = (cast_to_complex (shifted_vector_descent_approximation_framework ρ z y) * (P l * cast_to_complex (over_morphism_component_properties (e 1)))).trace
  · obtain ⟨u, hu, -⟩ := mk s1 hs' (ε := fun _ => Complex.I) fun _ _ => Complex.I_mul_I
    refine ⟨fun _ => u, fun _ => hu, fun h e' x H _ => .inl ⟨rfl, fun b k => ?_⟩⟩
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ a).le k
    have c : ∀ i, ((over_morphism_component_properties (aeval a Q) * over_morphism_component_properties (e' i) * shifted_vector_descent_approximation_framework ρ z x).trace : ℂ) =
        ∑ l ∈ s, (Q.map (algebraMap ℚ ℂ)).eval l * (cast_to_complex (shifted_vector_descent_approximation_framework ρ z y) * (P l * cast_to_complex (over_morphism_component_properties (e i)))).trace := fun i => by
      obtain ⟨-, rfl, A, l, w⟩ := H i
      have n : Commute A (over_morphism_component_properties (aeval a Q)) := by
        rw [rational_to_real_embedding_preserves, ← aeval_algHom_apply]
        exact Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℚ _) l.2.1
      have : over_morphism_component_properties (aeval a Q) * over_morphism_component_properties (e' i) * shifted_vector_descent_approximation_framework ρ z (h i *ᵥ y) = A * (over_morphism_component_properties (aeval a Q) * over_morphism_component_properties (e i) * shifted_vector_descent_approximation_framework ρ z y) * A⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, n.eq, mul_assoc _ A, ← w, ← mul_assoc, mul_assoc _ A, lift_intertwines_action p l, ← mul_assoc, mul_assoc _ A,
          (lift_inv_x p l).2.1, mul_one]
      rw [this, trace_mul_cycle, (lift_inv_x p l).1, one_mul, trace_mul_comm]
      rw [show ∀ M : sq_matrix m ℝ, (M.trace : ℂ) = (cast_to_complex M).trace from AddMonoidHom.map_trace (algebraMap ℝ ℂ), map_mul, map_mul, show cast_to_complex (over_morphism_component_properties (aeval a Q)) = _ from (aeval_algHom_apply φ a Q).symm, ← aeval_map_algebraMap ℂ,
        ← mul_one (aeval _ _), ← s1, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, trace_sum]
      exact Finset.sum_congr rfl fun l k => by
        rw [show φ a = cast_to_complex (over_morphism_component_properties a) from rfl, ev (hs l k).1.1, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
    change (rat_matrix_to_real_matrix (aeval a Q * _) * _).trace = 0
    rw [map_mul, map_sub, mul_sub, sub_mul, trace_sub, sub_eq_zero]
    exact Complex.ofReal_injective ((c 0).trans ((Finset.sum_congr rfl fun l k => by rw [d l k]).trans (c 1).symm))
  push Not at d
  obtain ⟨l₀, h₀, d⟩ := d
  choose! ε e1 e2 using fun i l => mem_open_map_mul p hy R.cut.2.2.2 trace_sequence s1 (fun l h => ⟨(hs l h).1, (hs l h).2.2.2⟩) (l := l) h₀
    (Fin.forall_fin_two.2 ⟨d, d.symm⟩) i
  choose u hu boolean_component_weight using fun i => mk s1 hs' (e1 i)
  refine ⟨fun i => u (i + 1), fun i => hu _, fun h e' x H k => .inr ?_⟩
  choose g hx A l w using H
  have W : ∀ i, ∀ l ∈ s, 0 < l.im → ∃ w, w ≠ 0 ∧ cast_to_complex (over_morphism_component_properties a) *ᵥ w = l • w ∧ cast_to_complex (over_morphism_component_properties (e' i)) *ᵥ w = w ∧ cast_to_complex (over_morphism_component_properties (e' (i + 1))) *ᵥ w = 0 ∧
      cast_to_complex (shifted_vector_descent_approximation_framework ρ z x - u i) *ᵥ w = 0 := fun i c cs ci => by
    have n := (implies_central_idempotent_decomposition (g (i + 1))).1.1
    obtain ⟨B, b, b'⟩ := lift_matrix_invariance p hy (subgroup_closed_under_mul (subgroup_closed_under_inv (g (i + 1))) (g i)) (by
      rw [← mulVec_mulVec, hx, ← hx (i + 1), mulVec_mulVec, nonsing_inv_mul _ n, one_mulVec])
    obtain ⟨v, v0, v1, v2, v3, bound_g_by_beta_J⟩ := e2 i c cs _ b' (Commute.map b.2.1 cast_to_complex)
    have l' := lift_mul_reflection_lift_homomorphism (l (i + 1)) b
    rw [mul_nonsing_inv_cancel_left _ _ n] at l'
    have mv : ∀ X Y, X * (A (i + 1) * B) = A (i + 1) * B * Y → cast_to_complex X *ᵥ cast_to_complex (A (i + 1) * B) *ᵥ v = cast_to_complex (A (i + 1) * B) *ᵥ cast_to_complex Y *ᵥ v :=
      fun X Y h => by rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, h, map_mul]
    obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, -⟩ := lift_inv_x p (l i)
    have inv_apply_2 : ∀ X Y, A i * X = Y * A i → A (i + 1) * B * X = Y * (A (i + 1) * B) →
        (A i)⁻¹ * (A (i + 1) * B) * X = X * ((A i)⁻¹ * (A (i + 1) * B)) := fun X Y f f' => (pair_well_formed p (l i)).mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, inv_gamma_mul_eq_one, one_mul, ← mul_assoc (A i), f, mul_assoc Y, ← mul_assoc (A i), inv_gamma_mul_eq_one, one_mul, f'])
    have ce := commute_with_adjoin_element (idempotent_commutes_with_a p i) (double_centralizer_in_adjoin_singleton R.eventually_bounded_equiv (inv_apply_2 _ _ (l i).2.1 l'.2.1) fun x => inv_apply_2 _ _ ((l i).2.2 x) (l'.2.2 x))
    have a1 : cast_to_complex (over_morphism_component_properties a) *ᵥ cast_to_complex (A (i + 1) * B) *ᵥ v = c • cast_to_complex (A (i + 1) * B) *ᵥ v := by rw [mv _ _ l'.2.1.symm, v1, mulVec_smul]
    refine ⟨_, fun z => v0 (mulVec_injective_iff_isUnit.2 ((pair_well_formed p l').map cast_to_complex) (z.trans (mulVec_zero _).symm)), a1, ?_, ?_, ?_⟩
    · rw [mv _ (over_morphism_component_properties (e i)), v2]
      rw [← one_mul (A (i + 1) * B), ← inv_gamma_mul_eq_one, mul_assoc (A i), ← mul_assoc, w, mul_assoc, ce, mul_assoc (A i)]
    · rw [mulVec_mulVec, ← map_mul, ← mul_assoc, w, map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, bound_g_by_beta_J, mulVec_zero]
    · rw [map_sub, sub_mulVec, boolean_component_weight i c cs ci _ a1, mv _ _ (hx i ▸ (lift_intertwines_action p l' y).symm), v3, mulVec_smul, sub_self]
  have C := fun i => finsupp_of_tuple (s := s) fun c cs => (hs' c cs).2.2.lt_or_gt.elim (fun ci => by
    obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := W i _ (hs' c cs).2.1 (by simpa using ci)
    exact ⟨star w, star_ne_zero.2 w_is_grade_zero, by rw [complex_matrix_map_commutes_with_star, w_of_EE_identity]; simp, by rw [complex_matrix_map_commutes_with_star, w_of_WEx_identity], by rw [complex_matrix_map_commutes_with_star, W_cubed_zero, star_zero],
      by rw [complex_matrix_map_commutes_with_star, W_Ex_zero_if_EE_eigen, star_zero]⟩) (W i c cs)
  simp only [← map_mul, rational_to_real_embedding_preserves, sc] at C
  simp only [← rational_to_real_embedding_preserves, (rank_preserved_under_complexification _).1] at C
  have r1 : ∀ i, (e' i).rank = (e i).rank := fun i => by rw [← (rank_preserved_under_complexification _).2, rank_in_subset (pair_well_formed p (l i)) (w i), (rank_preserved_under_complexification _).2]
  have r2 : (e' 0 * e' 1).rank = (e' 1 * e' 0).rank := by
    rw [← (rank_preserved_under_complexification _).2, ← (rank_preserved_under_complexification (e' 1 * _)).2, ← rank_transpose, rational_to_real_embedding_preserves, rational_to_real_embedding_preserves, map_mul, map_mul]
    exact rank_in_subset (psi_is_unit p) (by rw [transpose_mul, mul_assoc, ← rational_to_real_embedding_preserves, ← rational_to_real_embedding_preserves, val_adjugate p (l 0) (w 0), ← mul_assoc, val_adjugate p (l 1) (w 1), mul_assoc])
  refine ⟨lt_of_lt_of_le (Nat.lt_add_of_pos_right (sc ▸ Finset.card_pos.2 ⟨_, h₁⟩)) (C 0).1, fun i v v1 v2 => ?_⟩
  have k' : (e' 1).rank ≤ (e' 0 * e' 1).rank + (minpoly ℚ a).natDegree := by rwa [r1, ← p.cross.1, ← r1, r2]
  have := (C i).2 (by fin_cases i; exacts [k, k']) (fun i => v i) (by rw [real_matrix_map_commutes_with_coe, v1]) (by rw [real_matrix_map_commutes_with_coe, v2]; rfl)
  rw [real_matrix_map_commutes_with_coe, sub_mulVec] at this
  show _ = u (i + 1 + 1) *ᵥ v
  rw [show i + 1 + 1 = i by fin_cases i <;> rfl]
  exact sub_eq_zero.1 (funext fun j => Complex.ofReal_injective (congrFun this j))⟩
end almost_complex_lattice_automorphic.descent_approximation_framework.spectral_analytic_decomposition
