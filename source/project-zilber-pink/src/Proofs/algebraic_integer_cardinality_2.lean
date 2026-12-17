import Proofs.algebraic_integer_cardinality
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.nat_le_mul_class
open Matrix NumberField basis_good_condition
open L (parabolic_automorphism_structure)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
theorem algebraic_integer_cardinality_bound_via_sc [fast_growing_bounds_algebraic.T.Sc] (algebraic_integer_cardinality_bound_main : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.torsion_point_count_bound) (mod_p_ring_hom : main_theorem_statement_weight_decomposition_proximity) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.bounded_quadratic_form_condition_main_reduction_assembly := by
  intro c c₁
  obtain ⟨K, algebraic_integer_cardinality_bound_main⟩ := algebraic_integer_cardinality_bound_main (c * c₁)
  refine ⟨0, fun C C' _ => ⟨(c₁ + 3 * K) * c₁, fun D D' i q s τ q₁ κ N h => ?_⟩⟩
  have := finite_dimensional_join s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := relation_preserved_under_b κ.b s.determinant_nat_abs.1.fa.2.2.1
  have z := int_weight_to_lie s mod_p_ring_hom
  have g : ∀ d ∈ Q κ.D₁, parabolic_automorphism_structure κ.D₁.L (map_ofReal_formula d.1) ∧ κ.b.J * κ.b.J' * map_ofReal_formula d.1 = map_ofReal_formula d.1 * (κ.b.J * κ.b.J') := fun d m =>
    (pure_shimura_bounds_composite_structure.group_G_membership.1 (pure_shimura_bounds_composite_structure.G_map_ring_hom (Rat.castHom ℂ) m.1)).imp id fun h => h _ p.d
  have u : ∀ d d' : algebraic_group_decomposition κ.D₁.n, map_ofReal_formula (d * d').1 = map_ofReal_formula d.1 * map_ofReal_formula d'.1 := fun d d' => bounded_mat_mul (Rat.castHom ℂ) d.1 d'.1
  have o : ∀ d : algebraic_group_decomposition κ.D₁.n, map_ofReal_formula d.1 * map_ofReal_formula d⁻¹.1 = 1 := fun d => by rw [← u, mul_inv_cancel]; exact one_matrix_degree_bound (Rat.castHom ℂ)
  refine (finsupp_of_tuple (fun A (φ : Fin s.R'.m → Fin s.R'.m) => ∀ k, ∃ c : ℂ, A *ᵥ s.R'.z k = c • κ.b.J *ᵥ s.R'.z (φ k))
    (fun A k => A *ᵥ s.R'.z k) (algebraic_integer_cardinality_bound_main _ (N * N) ((IntermediateField.finrank_sup_le _ _).trans
      (Nat.mul_le_mul s.scaling_factor_existence.2.2 κ.num.2.2.1)) (mul_pos h h)) ?_ ?_ ?_).trans (Nat.cast_le.2 ?_)
  · rintro _ ⟨d, m, -, a, rfl⟩
    have : ∀ k, ∃ j, ∃ c : ℂ, (map_ofReal_formula d⁻¹.1 * κ.b.J * i.e) *ᵥ s.R'.z k = c • κ.b.J *ᵥ s.R'.z j := fun k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      obtain w | w := z.2 k <;> rw [w]
      exacts [lattice_vector_bound s.R' p (g _ (inv_mem m)).1 (mul_eq_one_comm.1 (o d)) (g _ (inv_mem m)).2 a k w, ⟨k, 0, by simp⟩]
    exact Classical.skolem.1 this
  · rintro _ ⟨d, m, ⟨-, -, _, B, -, hB⟩, -, rfl⟩ _ ⟨d', m', ⟨-, -, A, _, hA, -⟩, -, rfl⟩ φ a a' k
    obtain ⟨x, a⟩ := a k
    obtain ⟨x', a'⟩ := a' k
    simp only [← mulVec_mulVec] at a a' ⊢
    by_cases w_is_grade_zero : κ.b.J *ᵥ i.e *ᵥ s.R'.z k = 0
    · exact ⟨1, ⟨one_mem _, (isIntegral_natCast _).mul isIntegral_one, fun σ => by rw [map_one, norm_one]⟩, by
        rw [w_is_grade_zero, mulVec_zero, mulVec_zero, smul_zero]⟩
    have w := (z.2 k).resolve_right fun w => w_is_grade_zero (by rw [w, mulVec_zero])
    rw [w] at a a' w_is_grade_zero ⊢
    have n0 : ∀ (d : algebraic_group_decomposition κ.D₁.n) (x : ℂ), map_ofReal_formula d⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k = x • κ.b.J *ᵥ s.R'.z (φ k) → x ≠ 0 := fun d x a x0 =>
      w_is_grade_zero (by rw [← one_mulVec (κ.b.J *ᵥ _), ← o d, ← mulVec_mulVec, a, x0, zero_smul, mulVec_zero])
    have e : map_ofReal_formula d⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k = (x / x') • map_ofReal_formula d'⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k := by
      rw [a, a', smul_smul, div_mul_cancel₀ _ (n0 _ _ a')]
    have r := s.scaling_factor_existence.2.1.pr k
    obtain ⟨l, hl⟩ := pi_k_spanning s.R' (s.R'.star_pair_index k) (matrix_conjugate ∘ s.R'.z k)
    rw [← show (s.R'.π k).map matrix_conjugate = _ from r.2.2.2.2.1, ← map_mulVec_commute_spectral_height_and_semilinear_maps, (s.R'.existence_of_commuting_projection k).2.1] at hl
    refine ⟨_, span_covers_top (approx_star s) (H := A * B) ((pure_shimura_bounds_composite_structure.factorial_power_bound_inductive_growth_and_conjugacy_bounds (Int.castRingHom ℚ) A B).trans (show frobenius_lift_framework.map_int_to_rat A * frobenius_lift_framework.map_int_to_rat B = _ by
      rw [hA, hB, smul_mul_smul_comm, Units.val_mul, coe_units_inv, Nat.cast_mul])) (g _ (mul_mem m' (inv_mem m))).1 w_is_grade_zero
      (action_preserves_membership (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 a b)) fun j =>
        (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F) (r.2.2.2.1 j)) (μ := l * -2)
      (mul_ne_zero (fun p_adic_prime_nonzero => (s.R'.existence_of_commuting_projection k).1 (pure_shimura_bounds_composite_structure.comp_injective_on_functions matrix_conjugate (by rw [← hl, p_adic_prime_nonzero, zero_smul, pure_shimura_bounds_composite_structure.f_comp_zero]))) (by norm_num))
      (div_ne_zero (n0 _ _ a) (n0 _ _ a')) ?_ ?_, e⟩
    · rw [map_mulVec_commute_spectral_height_and_semilinear_maps, map_sigma_eq_id_under_condition matrix_conjugate κ.b.rat.1 fun z m => (s.fl.1.2 z m matrix_conjugate).2, ← hl, ← J_preserves_adjoint_product p, ← J_preserves_adjoint_product p, mulVec_smul, mulVec_smul, twist_unit,
        smul_smul, mulVec_smul]
    · rw [u, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, o, one_mulVec]
  · rintro _ ⟨d, m, -, -, rfl⟩ _ ⟨d', m', -, -, rfl⟩ e
    have : ∀ d ∈ Q κ.D₁, ∀ a b, (map_ofReal_formula d⁻¹.1 * κ.b.J) *ᵥ ad D.L ℂ a *ᵥ b =
        ad κ.D₁.L ℂ ((map_ofReal_formula d⁻¹.1 * κ.b.J) *ᵥ a) *ᵥ (map_ofReal_formula d⁻¹.1 * κ.b.J) *ᵥ b := fun d m a b => by
      simp only [← mulVec_mulVec, J_preserves_adjoint_product p, (g _ (inv_mem m)).1.commutator_x]
    exact bilinear_form_equality_via_generators s.R' s.determinant_nat_abs.2.2.1.1 z (this d m) (this d' m') (congrFun e)
  · rw [Fintype.card_fun, Fintype.card_fin]
    exact rational_num_bound ((card s.R').trans (κ.b.quarter_min.2.2.1.2.1.ge.trans ((rank_le_height _).trans (Nat.le_of_add_right_le κ.num.2.1)))) h
end almost_complex_lattice_automorphic.weight_decomposition_proximity.nat_le_mul_class
