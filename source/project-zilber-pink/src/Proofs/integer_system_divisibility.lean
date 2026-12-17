import Proofs.diophantine_lift_statement
import Proofs.commutator_bounded_order
import Proofs.matrix_trace_adjoint_identities
import Proofs.finiteness_condition_transfer
import Proofs.det_finrank_bounds
import Proofs.center_membership
import Proofs.diophantine_approximation_bound_2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace automorphic_transfer_framework.matrix_trace_and_lie_bracket_identities
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.group_action_analytic_chart_data almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (bound_mono_real mul_closed_in entrywise_bound_sub_group_action_estimates entrywise_bound_transpose_group_action_estimates exists_nat_ceil_dominates_power zero_from_trace_condition reindex_family_via_equiv_structure_transfer_via_reindexing)
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
variable {n : ℕ}
theorem rank_constrained_polynomial_system {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (κ : Type) [Fintype κ] (q : Fintype.card κ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 2 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ (S : Set (κ → ℤ)) (X : ℝ), 2 ≤ X → (∀ s ∈ S, ∀ k, |(s k : ℝ)| ≤ X) →
    (∀ x : κ → ℚ, (∀ s ∈ S, (fun k => (s k : ℚ)) ⬝ᵥ x = 0) → x = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ c ∧ ∀ (l : ℤ) (w : κ → ℤ), (∀ s ∈ S, l ∣ s ⬝ᵥ w) → ∀ k, l ∣ m * w k := by
  classical
  have hc := fast_growing_bounds_algebraic.H.poly_eval_comp (K := (Fintype.card κ).factorial) le_rfl (Fintype.card κ)
  refine ⟨(Fintype.card κ).factorial + Fintype.card κ, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound,
    fun S X hX b h => ?_⟩
  obtain ⟨f, f1, -, l_fixes_vector_c⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)
  have t : Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S) = ⊤ := by_contra fun q => by
    obtain ⟨φ, phi_is_nonzero, eval_alg_hom⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    have e : ∀ y, y ⬝ᵥ (fun i => φ fun j => if i = j then 1 else 0) = φ y := fun y => (φ.pi_apply_eq_sum_univ y).symm
    exact phi_is_nonzero (LinearMap.ext fun y => by
      rw [← e, h _ fun s m => (e _).trans (eval_alg_hom (Submodule.subset_span ⟨s, m, rfl⟩)), dotProduct_zero]; rfl)
  let e := Fintype.equivFinOfCardEq (show Fintype.card κ = Module.finrank ℚ (Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)) by
    rw [t, finrank_top, Module.finrank_fintype_fun_eq_card])
  choose s m q using f1
  let A : Matrix κ κ ℤ := of fun i => s (e i)
  have d : A.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := A.map (Int.cast : ℤ → ℚ))).1 (by
    convert l_fixes_vector_c.comp e e.injective using 1
    exact funext fun i => q (e i)))).ne_zero ((Int.cast_det A).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 d, ?_, fun l w k i => ?_⟩
  · have := det_le (A := A.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs) fun i j => b _ (m (e i)) j
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    exact (this.trans_eq (nsmul_eq_mul _ _)).trans (hc X hX)
  · have : A.det * w i = (A.adjugate *ᵥ (A *ᵥ w)) i := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
    exact (show l ∣ A.det * w i from this ▸ Finset.dvd_sum fun j _ => (k _ (m (e j))).mul_left _).trans
      (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
theorem ramification_property_of_sequence {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (W K : sq_matrix n ℤ) (q : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (hC : ∀ p : Fin n × Fin n, max ‖W p.1 p.2‖ ‖K p.1 p.2‖ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation,
    ∀ (τ : Type) (x : τ → sq_matrix n ℤ) (B : ℝ), 2 ≤ B → (∀ i, shift_le_out B (x i)) →
    (∀ u : sq_matrix n ℚ, (∀ i, Commute (map_int_to_rat (x i)) u) → (∀ z, (∀ i, Commute (map_int_to_rat (x i)) z) → (u * (map_int_to_rat W * zᵀ * map_int_to_rat K)).trace = 0) → u = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ (l : ℕ) (w : sq_matrix n ℤ), (∀ z, (∀ i, Commute (map_int_to_rat (x i)) (map_int_to_rat z)) → (w * (W * zᵀ * K)).trace = 0) →
      (∀ i, p_adic_valuation_bound_spectral_decomposition_core l (x i * w - w * x i)) → ∀ a b, (l : ℤ) ∣ m * w a b := by
  have q0 : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  replace q := (Fintype.card_fin n).trans_le q
  obtain ⟨c, q_bracket_bound, hc⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.shifted_value (i := 3) (rank_constrained_polynomial_system (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound f_preserves_bound (j := 1)) (Fin n × Fin n) (by
    rw [Fintype.card_prod]
    exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound))
  obtain ⟨c₁, pm_identity, H⟩ := fast_growing_bounds_algebraic.H.Q_holds_for_large_primes (bilinear_form_shift_operator.Z.submodule_diophantine_bound_matrix_diophantine_approximation (Fin n) normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound q)
  obtain ⟨a, ev_negation_identity, ha⟩ : ∃ a ≤ fast_growing_bounds_algebraic.A 2 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ B : ℝ, 2 ≤ B → 2 * Fintype.card (Fin n) * B ^ 1 ≤ B ^ a := ⟨2 * Fintype.card (Fin n) + 1, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound,
    fast_growing_bounds_algebraic.H.poly_eval_comp (by push_cast; exact le_rfl) _⟩
  obtain ⟨k, four_arg_typed_product, hk⟩ : ∃ k ≤ fast_growing_bounds_algebraic.A 5 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ B : ℝ, 2 ≤ B → Fintype.card (Fin n) * Fintype.card (Fin n) * normalized_valuation_ratio_diophantine_approximation_and_valuation * normalized_valuation_ratio_diophantine_approximation_and_valuation * B ^ ((a + 2) * c₁) ≤ B ^ k :=
    ⟨Fintype.card (Fin n) * Fintype.card (Fin n) * normalized_valuation_ratio_diophantine_approximation_and_valuation * normalized_valuation_ratio_diophantine_approximation_and_valuation + (a + 2) * c₁, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound,
    fast_growing_bounds_algebraic.H.poly_eval_comp (by push_cast; exact le_rfl) _⟩
  refine ⟨(k + a + 1) * c, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound,
    fun τ x B hB hx nd => ?_⟩
  have bound_iterated := one_le_two.trans hB
  let S : Set (sq_matrix n ℤ) := {s | ∃ i a b, s = single a b 1 * x i - x i * single a b 1}
  have s1 : ∀ s ∈ S, shift_le_out (B ^ a) s := by
    rintro _ ⟨i, a, b, rfl⟩
    have : shift_le_out 1 (single a b (1 : ℤ)) := fun i j => by rw [single_apply]; split_ifs <;> simp
    exact bound_mono_real (entrywise_bound_sub_group_action_estimates (mul_closed_in this (hx i)) (mul_closed_in (hx i) this)) (le_trans (le_of_eq (by ring)) (ha B hB))
  have s2 : ∀ u : sq_matrix n ℚ, (∀ s ∈ S, (u * map_int_to_rat s).trace = 0) ↔ ∀ i, Commute (map_int_to_rat (x i)) u := fun u => by
    have e : ∀ i a b, (u * map_int_to_rat (single a b 1 * x i - x i * single a b 1)).trace = (map_int_to_rat (x i) * u - u * map_int_to_rat (x i)) b a := fun i a b => by
      rw [← trace_commutator_entry, map_int_to_rat, Matrix.map_sub _ Int.cast_sub, ← map_int_to_rat, ← map_int_to_rat, mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, show map_int_to_rat (single a b 1) = single a b 1 from
        Matrix.ext fun i j => by simp [single_apply]]
    exact ⟨fun h i => sub_eq_zero.1 (Matrix.ext fun b a => (e i a b).symm.trans (h _ ⟨i, a, b, rfl⟩)), by
      rintro h _ ⟨i, a, b, rfl⟩
      rw [e, (h i).eq, sub_self, Matrix.zero_apply]⟩
  have submatrix_2 := (H (Submodule.span ℚ (map_int_to_rat '' S)) (B ^ a) (by positivity) (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
    ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, s1 z hz⟩))).1
  obtain ⟨m, m0, m1, double_poly_map⟩ := hc ((fun s k => s k.2 k.1) '' (S ∪ {s | ∃ z, (∀ i, Commute (map_int_to_rat (x i)) (map_int_to_rat z)) ∧ shift_le_out ((B ^ a + 2) ^ c₁) z ∧
      s = W * zᵀ * K})) (B ^ (k + a + 1)) (hB.trans (le_self_pow₀ bound_iterated (by omega))) (by
    rintro _ ⟨s, h | ⟨z, -, h, rfl⟩, rfl⟩ p
    · exact (s1 s h _ _).trans (pow_le_pow_right₀ bound_iterated (by omega))
    · exact (mul_closed_in (mul_closed_in (fun i j => (le_max_left _ _).trans (hC (i, j))) (entrywise_bound_transpose_group_action_estimates (bound_mono_real h (bilinear_form_shift_operator.Z.up hB (by positivity) le_rfl _))))
        (fun i j => (le_max_right _ _).trans (hC (i, j))) _ _).trans ((le_trans (le_of_eq (by ring)) (hk B hB)).trans
          (pow_le_pow_right₀ bound_iterated (by omega)))) fun u h => by
    have h : ∀ s ∈ _, (of (Function.curry u) * map_int_to_rat s).trace = 0 := fun s m => (trace_of_product_as_dot_product _ _).trans (h _ ⟨s, m, rfl⟩)
    refine funext fun p => congrFun₂ (nd _ ((s2 _).1 fun s m => h s (.inl m)) fun z hz => ?_) p.1 p.2
    have e : ∀ z : sq_matrix n ℚ, (of (Function.curry u) * (map_int_to_rat W * zᵀ * map_int_to_rat K)).trace = ((map_int_to_rat K * of (Function.curry u) * map_int_to_rat W)ᵀ * z).trace :=
      fun z => by rw [← trace_transpose (_ * z), transpose_mul, transpose_transpose, trace_mul_comm zᵀ, ← mul_assoc, trace_mul_cycle, mul_assoc,
        mul_assoc, mul_assoc]
    refine (e z).trans (bilinear_form_shift_operator.Z.trace_zero_on_span ?_ (submatrix_2 fun y hy => bilinear_form_shift_operator.Z.trace_zero_on_span (Set.forall_mem_image.2 ((s2 z).2 hz)) hy))
    rintro _ ⟨v, z, rfl, b⟩
    refine (e _).symm.trans (Eq.trans ?_ (h _ (.inr ⟨z, (s2 _).1 fun s m => v _ (Submodule.subset_span ⟨s, m, rfl⟩), b, rfl⟩)))
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2]; rfl
  refine ⟨m, m0, m1.trans_eq (pow_mul _ _ _).symm, fun l w o d a b => double_poly_map l (fun k => w k.1 k.2) ?_ (a, b)⟩
  rintro _ ⟨s, ⟨i, a, b, rfl⟩ | ⟨z, h, -, rfl⟩, rfl⟩ <;> rw [← trace_of_product_as_dot_product]
  · exact trace_commutator_entry w (x i) a b ▸ d i b a
  · exact o z h ▸ dvd_zero _
theorem existence_of_rank_bound (le_H_plus_one_times_pi : F.gram_matrix_determinant) {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ} (z : fast_growing_bounds_algebraic.H.h_structure D R) : ∃ c ≤ fast_growing_bounds_algebraic.A 15 R, diophantine_approximation_bounds_7.R.bounded_prime_divisibility_applied_to_D D c := by
  obtain ⟨c, q, hc⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.shifted_value (i := 15) (ramification_property_of_sequence (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound z.tower_one_lower_bound (j := 6)) (transpose_relation D.L ℤ).adjugate (transpose_relation D.L ℤ) (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer z.sz.1) fun p =>
    max_le (le_trans (show |(((transpose_relation D.L ℤ).adjugate p.1 p.2 : ℤ) : ℝ)| ≤ |(((transpose_relation D.L ℤ).det * (transpose_relation D.L ℤ).adjugate p.1 p.2 : ℤ) : ℝ)| by
      rw [Int.cast_mul, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (by
        exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (M_nonsingular (R := ℝ) D.mem))))) ((fast_growing_bounds_algebraic.H.G.twist_unit z).w _ _))
      ((fast_growing_bounds_algebraic.H.G.twist_unit z).2.1 _ _))
  refine ⟨c, q, fun U y N v n x B o _ hB hx st => ?_⟩
  have h := stab_implies_diagonal_condition o.1 st
  obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ real_span_lie (twisted_section x) ⊓ D.pp y ≤ real_span_lie V ∧ ∀ U', D.Sub U' → real_span_lie (twisted_section x) ⊓ D.pp y ≤ real_span_lie U' → V ≤ U' :=
    ⟨sInf {U' | D.Sub U' ∧ real_span_lie (twisted_section x) ⊓ D.pp y ≤ real_span_lie U'}, sub_sInf fun _ => And.left, fun x a => mem_real_span_sInf.2 fun _ b => b.2 a,
      fun U' a b => sInf_le ⟨a, b⟩⟩
  have h4 := h3 _ h.2.1 inf_le_left
  have t : D.stewart_theorem_identity V y := ⟨⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩
  have h5 : ∀ a ∈ real_span_lie V, a ∈ ratio_of_values_A1 x := fun a m => mem_image_iff_mem_range.1 (real_span_mono.2 h4 m)
  refine ⟨V, t, fun a m => ⟨h5 a, fun k => h2 ⟨mem_image_iff_mem_range.2 k, m⟩⟩, or_iff_not_imp_left.2 fun nz => ?_⟩
  obtain ⟨N', d⟩ := (le_H_plus_one_times_pi D V y t.1).1
  obtain ⟨p, hp⟩ := existence_of_v_under_D d
  have δ0 : ((transpose_relation D.L ℤ).det : ℝ) ≠ 0 := (Int.cast_det _).trans_ne (M_nonsingular (R := ℝ) D.mem)
  have h_finset_exists : ∀ u z : sq_matrix D.n ℝ, (u * (int_to_real_matrix (transpose_relation D.L ℤ).adjugate * zᵀ * int_to_real_matrix (transpose_relation D.L ℤ))).trace =
      (transpose_relation D.L ℤ).det * reindex_family_via_equiv_structure_transfer_via_reindexing (transpose_relation D.L ℝ)⁻¹ (transpose_relation D.L ℝ) u z := fun u z => by
    rw [← mul_nonsing_inv_cancel_right _ (int_to_real_matrix (transpose_relation D.L ℤ).adjugate) metric_det_is_unit, show int_to_real_matrix _ * transpose_relation D.L ℝ = _ from (cast_mul_2 _ (transpose_relation D.L ℤ)).symm,
      adjugate_mul, show int_to_real_matrix (_ • 1) = _ • int_to_real_matrix 1 from map_zsmul (Int.castRingHom ℝ).mapMatrix _ _, cast_one_2, matrix_quadratic_form_bounds.number_theoretic_transfer.G.block_matrix_ring_equiv_apply]
    simp only [smul_mul_assoc, mul_smul_comm, trace_smul, one_mul, mul_assoc]
    exact zsmul_eq_mul _ _
  have inverse_twelve_k_sq : map_to_real_x (double_ad_action_sum D (map_int_to_rat p * (transpose_relation D.L ℚ)⁻¹) (map_int_to_rat v)) = double_ad_action_sum D (int_to_real_matrix p * (transpose_relation D.L ℝ)⁻¹) (int_to_real_matrix v) := by
    rw [inv_eq_left_inv (show map_to_real_x (transpose_relation D.L ℚ)⁻¹ * transpose_relation D.L ℝ = 1 by
      rw [show transpose_relation D.L ℝ = map_to_real_x (transpose_relation D.L ℚ) from (algebra_map_int_to_real (transpose_relation D.L ℤ)).symm, ← rat_det_mul, real_inner_product_compatibility, coe_matrix_one]), ← algebra_map_int_to_real, ← algebra_map_int_to_real, ← rat_det_mul]
    exact ad_sum_commutes_with_ring_map (Rat.castHom ℝ) _ _
  obtain ⟨m, m0, m1, double_poly_map⟩ := hc _ x B hB hx fun u a b => by_contra fun z => by
    have k := left_mult_involution (bounded_lattice_approximation.mem_limit_set_implies_in_domain o.1).1
    have f := four_point_cayley_matrix (δ := 1) ((nonsing_inv_mul _ metric_det_is_unit).trans (one_smul _ _).symm) o.1 (map_to_real_x u) (map_to_real_x u)
    have q := conjugation_preserves_commutation k (fun i => stabilizer_preserves_closure_membership o.1 st (cast_mem_image ⟨i, rfl⟩)) (commute_lift_to_algebra_map a)
    refine mul_ne_zero δ0 (f.trans_ne (mul_pos one_pos (zero_from_trace_condition (bounded_lattice_approximation.posDef_bounded_lattice_approximation o.1).inv (bounded_lattice_approximation.posDef_bounded_lattice_approximation o.1) fun e =>
      z (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j)))).ne') ((h_finset_exists _ _).symm.trans
        ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => Eq.trans ?_ (b _ (membership_implies_existence_of_Q q ψ))))
    rw [← transpose_map, ← map_matrix_mul_rational_left, ← map_matrix_mul_rational_right, ← map_matrix_mul_rational_left, algebra_map_int_to_real, algebra_map_int_to_real]
    exact map_sum ψ _ _
  generalize hC : double_ad_action_sum D (map_int_to_rat p * (transpose_relation D.L ℚ)⁻¹) (map_int_to_rat v) = C at inverse_twelve_k_sq
  obtain ⟨r, w, e⟩ := def_family_of_subgroups.algebraic_fixed_point fun k : _ × _ => C k.1 k.2
  generalize hs : ∑ b : _ × _, C b.1 b.2 * r b = s at e
  have s0 : s ≠ 0 := fun z => nz (to_nat_primrec hp t.1 (inverse_twelve_k_sq.symm.trans (Matrix.ext fun i j => Rat.cast_eq_zero.2 (by rw [e (i, j), z, zero_mul]))))
  have embed_torsion : map_int_to_rat (of (Function.curry w)) = s⁻¹ • C := Matrix.ext fun i j => (eq_inv_mul_iff_mul_eq₀ s0).2 (e (i, j)).symm
  have pr : ∑ b, w b * r b = 1 := Int.cast_injective (α := ℚ) (mul_left_cancel₀ s0 (by
    rw [Int.cast_one, mul_one, Int.cast_sum, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun b _ => by rw [e b, Int.cast_mul, mul_assoc]).trans hs))
  refine ⟨_, m, ⟨V, N', p, s⁻¹, t, hp, embed_torsion.trans (congrArg _ hC.symm)⟩, m0, m1, fun l _ k => Int.natCast_dvd_natCast.1 ?_⟩
  rw [← mul_one (m : ℤ), ← pr, Finset.mul_sum]
  refine Finset.dvd_sum fun b _ => ((double_poly_map l _ (fun z q => Int.cast_injective (α := ℝ) ?_) (fun i => commuting_elements_commutator_vanishes (k i)) b.1 b.2).mul_right _).trans
    (mul_assoc _ _ _).dvd
  rw [← trace_int_cast_commutes, show matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds _ = _ from cast_mul_2 _ _, cast_mul_2, cast_mul_2, show int_to_real_matrix zᵀ = (int_to_real_matrix z)ᵀ from rfl, h_finset_exists, ← algebra_map_int_to_real (of _), embed_torsion,
    show map_to_real_x (s⁻¹ • C) = ((s⁻¹ : ℚ) : ℝ) • map_to_real_x C from Matrix.ext fun i j => Rat.cast_mul _ _, map_smul, LinearMap.smul_apply, inverse_twelve_k_sq,
    multidim_character_sum hp fun a m => h5 a m _ (algebra_map_int_to_real z ▸ commute_lift_to_algebra_map q), smul_zero, mul_zero, Int.cast_zero]
end automorphic_transfer_framework.matrix_trace_and_lie_bracket_identities
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.valuation_ring_existence
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
open almost_complex_lattice_automorphic.bounded_lattice_approximation (embedding_mul_vec integral_form_monotone)
open almost_complex_lattice_automorphic.transfer_structure_congruence (commutator_set)
open almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result (mem_annihilator_iff_mul_vec adjoint_commutes_with_coe)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (bound_mono_real norm_bound_identity)
open automorphic_transfer_framework (lie_bracket_decomposition)
def h_apply_property_5 (D : data_bundle_almost_complex_lattice_automorphic) := fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework fun h : bounded_order_property => h D
def property_triple_hypothesis (D : data_bundle_almost_complex_lattice_automorphic) := fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework fun h : F.theta_abelian_variety_heights ∧ subvariety_rank_equivalence ∧ automorphic_transfer_framework.bounded_prime_divisibility => bounded_order_element_existence h.1 h.2.1 h.2.2 D
def property_triple_hypothesis_alt (D : data_bundle_almost_complex_lattice_automorphic) := fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework fun h : F.galois_gl_finite_fiber ∧ F.field_descent_valuation ∧ lie_ideal_nerette_bound => uniform_bound_from_subgroups h.1 h.2.1 h.2.2 D
variable {D : data_bundle_almost_complex_lattice_automorphic} {c c₁ c₂ : ℕ}
theorem compose_triple_property_from_two_bounds (lv : F.theta_abelian_variety_heights) (scaled_sum_in_span : fast_growing_bounds_algebraic.H.h_apply_property_3 D c₁) (cg : diophantine_approximation_bounds_7.R.bounded_prime_divisibility_applied_to_D D c₂) : property_triple_hypothesis D ((c₁ * (c₁ + 1) + 1) * c₂) := by
  refine fun G H _ _ ρ 𝒯 F s hs σ σ' A y B U N v x hB hy sh upper_bound_x hn hp st inv_apply_2 quarter_min ne => ?_
  obtain ⟨b, n, w, -, hw, -, sp⟩ := scaled_sum_in_span H σ σ' A y B hB hy sh upper_bound_x
  obtain ⟨sub, e⟩ := ext_galois_basis hw sp
  obtain ⟨V, t, k, o⟩ := cg U _ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp
    (hB.trans (power_ge_self hB _)) (fun i => bound_mono_real (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) (by unfold Stab; rwa [e])
  rw [← pow_mul] at o
  exact o.imp (construct_H_from_e lv F hs inv_apply_2 st t (fun a p => (k a p).trans (forall_congr' fun z => imp_congr_left
    ⟨fun h u m => mt_implies (Set.forall_mem_range.2 h) u (e.ge m), fun h i => h _ (cast_mem_image (sub ⟨i, rfl⟩))⟩)) quarter_min ne)
    fun ⟨w, m, h0, h1, h2, h3⟩ => ⟨w, m, h0, h1, h2, fun l q hl => h3 l q fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem bounded_commutator_property (lv : F.theta_abelian_variety_heights) (eq : group_action_bounds) (un : nilpotent_matrix_statement) (rr : property_triple_hypothesis D c) : h_apply_property_5 D c := by
  obtain ⟨e, eq⟩ := eq D
  refine fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp sh implies_E => ⟨fun upper_bound_x ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩
  · have st := commute_fst_snd_on_stability (ρ := ρ) gen
    have block_extract_lower_right : Stab (diophantine_approx_class b b) (stabilizer_of_pair_set ρ A) := cast_image_submodule_extension _ _ (pair_stabilizer_induction
      (by rw [cast_one_2, bracket_expand, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => group_property_b_holds lv F (st j) hb hy ih a)
    obtain ⟨w, m, m0, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := (rr G _ ρ 𝒯 F s hs _ _ (pair_representation_set ρ A) 1 B U N v (s true - s false) hB (bound_mono_real norm_bound_identity (by linarith))
      (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, upper_bound_x a h]) (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp
      (fun y hy => bracket_sub_bilinear _ _ b b y ▸ add_mem (F.key false false _ (st false) s hs _ hb y hy) (block_extract_lower_right y hy)) (st false)
      (fun z h => sub_eq_zero.2 (h _ (by
        have := F.key false true _ (st true) s hs _ hb _ (cast_mem_image y_in_stabilizer_set)
        rwa [cast_one_2, bracket_expand, mul_one, one_mul, ← ad_subtractive_simultaneous_diagonalization_lie, sub_sub_sub_cancel_right] at this)))
      fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by rwa [mulVec_sub, ad_self_zero, sub_zero] at k)).symm).resolve_left implies_E
    exact ⟨w, m, m0, m1, double_poly_map, fun l q hl => ad_J_is_idempotent_cubed l q (commute_mod_lift hl)⟩
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : structure_involution_properties (ρ false) (ρ false) (double_coset_image (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => stab_closed_under_conjugation_by_group (top γ)
    have matrix_conjugate : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have at_5 : Stab (diophantine_approx_class (s false) (s false)) (double_coset_image (ρ false) (ρ false) A (ρ false T).1.1) := cast_image_submodule_extension _ _ fun z hz => by
      obtain ⟨Z, integer_matrix_one, total_scale⟩ := F.split
      rw [← bracket_sub_bilinear _ _ Z Z]
      refine add_mem (total_scale _ st s hs _ (cast_mem_image hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := adjoint_conjugation_formula lv (ρ false (γ * T * γ⁻¹)) Z
      rw [integer_matrix_one] at this
      simp only [matrix_conjugate]
      rw [bracket_expand, congrArg (· * int_to_real_matrix _) this, mul_assoc, proj_first_component, mul_one, sub_self]
      exact zero_mem _
    refine ((rr G G ρ 𝒯 F s hs _ _ A _ B U N v (s false - multiplicative_action_instance (ρ false T).1 (s false)) hB hT sh sh hn hp at_5 st
      (fun z h => sub_eq_zero.2 ?_) fun k => h1 ?_).resolve_left implies_E).imp fun w ⟨m, m0, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ =>
        ⟨m, m0, m1, double_poly_map, fun l q hl => ad_J_is_idempotent_cubed l q ?_⟩
    · have m' : Commute (int_to_real_matrix (ρ false T)⁻¹.1.1) z := inv_mem (show ρ false T ∈ exists_skew_eigenspace z from h _ (cast_mem_image y_in_stabilizer_set))
      have := (h _ (at_5 _ (cast_mem_image y_in_stabilizer_set))).mul_left m'
      rw [bracket_expand, sub_mul, mul_assoc (ad D.L ℝ _), inverse_right_mul_eq_one, mul_one, ← adjoint_conjugation_formula lv, ← ad_subtractive_simultaneous_diagonalization_lie] at this
      exact this
    · rw [mulVec_sub, ad_self_zero, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (bounded_lattice_approximation.action_preserves_parabolic (gamma_in_level3_implies_L_property lv _) hn.1)).1 k
      have nat_poly_bound_growth_bound_predicates : ∀ k : ℕ, s false = multiplicative_action_instance ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (bounded_lattice_approximation.gl_rep_one _).symm
        | succ k ih => rw [pow_succ, bounded_lattice_approximation.action_composition_group_action_height_bounds_2, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (nat_poly_bound_growth_bound_predicates k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [matrix_conjugate] using hl γ
theorem compose_alt_property_from_bound (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (witt_ideal : fast_growing_bounds_algebraic.H.G.predicate_via_H_on_resultant_eval_hom D c) : property_triple_hypothesis_alt D (2 * c) := by
  refine fun 𝒯 B hB s hs τ hτ U N v U' N' ha p ⟨V, W, matrix_left_inverse, ne, matrix_right_inverse, pair_four_eq_neg_2, top_divides_y0, z⟩ ha' hd hN hn => ?_
  have analytic : ∀ {U y}, D.compatible_tau_lie U y → D.good_sequence_properties (commutator_set D U U) y := fun o => ⟨o.1, span_is_subalgebra, mem_span_iff_ad_stable.2 o.2.2⟩
  have pf := ((field_descent_valuation_3 D V _).2 matrix_left_inverse).2.1
  have m1 : V ≤ D.minimal_sub_object (s false) := matrix_left_inverse.2 _ (projection_satisfies_relation hn.1).2.1 ((inf_le_inf_right _ fun a m =>
    mem_span_iff_ad_stable.2 ((bilinear_form_vanishes_iff_adjoint_stability p (strong_implies_weak_condition ha.1) _).1 (z a m))).trans (ad_surjective ha.1 ha.2))
  have o' := strong_implies_weak_condition ha'.1
  have m0 := (((galois_gl_finite_fiber_3 D U' _ o').2.1 _ (strong_implies_weak_condition (analytic o')) fun _ m => ⟨m.1, integral_form_monotone (fun a q => mem_annihilator_iff_mul_vec.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (ad_surjective ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (analytic hn).2.2 (analytic o').2.2⟩
  have double_poly_map : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have ad_J_is_idempotent_cubed : D.minimal_sub_object (τ false) ≤ commutator_set D W W := sInf_le (analytic (top_divides_y0 τ hτ)).2
  obtain ⟨M, n1, shift_two⟩ := witt_ideal U' V _ N' hn matrix_left_inverse.1 double_poly_map (fun z q => ad_image_in_subspace pf le_rfl fun a h => subspace_reverse_containment matrix_left_inverse (top_divides_y0 s hs) matrix_right_inverse pair_four_eq_neg_2
    (ad_image_in_subspace pf matrix_right_inverse (fun a h => ad_J_is_idempotent_cubed (ha'.2 z q a (double_poly_map h))) a h)) pf hd
  refine ⟨V, M, ne, matrix_left_inverse, m1, shift_two, (Nat.cast_le.2 n1).trans ?_⟩
  push_cast
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end almost_complex_lattice_automorphic.group_action_analytic_chart_data.valuation_ring_existence
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.valuation_ring_existence
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H Filter Topology Metric almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out relation_path_of_length well_separated_set weight_ker_subgroup matrix_compatibility_under_map weight_exception_sum_bound size_bound_class int_to_complex_polynomial zero_t sub_module_closure_inductive fraction_ring_embedding cocycle_like_condition p_adic_valuation_bound_spectral_decomposition_core prime_avoidance_product_bound)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (monotone_in_c_predicate exp_lower_bound_group_action_estimates)
open automorphic_transfer_framework (lie_bracket_decomposition)
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
def property_nine_hypotheses (D : data_bundle_almost_complex_lattice_automorphic) (c₀ : ℕ) := fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework fun h : F.galois_gl_finite_fiber ∧ F.field_descent_valuation ∧ lie_ideal_nerette_bound ∧ group_action_bounds ∧ main_statement ∧ gl_n_over_l ∧ subvariety_rank_equivalence ∧ bounded_order_property ∧ growth_bound_def =>
  one_2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2 D c₀
variable {D : data_bundle_almost_complex_lattice_automorphic} {c₀ c₁ c₂ c₃ c₄ h_witness_32 c1 c2 : ℕ}
theorem weight_modification_step (height_bind_le : main_statement) (equiv_preserves_unit_coordinate : fast_growing_bounds_algebraic.H.h_apply_property_2 D c₁) (bounded_order_property_holds : h_apply_property_5 D c₂) (fin : finiteness_condition_two_params D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂ c₃)
    (en : property_triple_hypothesis_alt D c₄) (combined_gauge_map : fast_growing_bounds_algebraic.H.h_apply_property_8 D c₀ h_witness_32) : property_nine_hypotheses D c₀ (c₃ + (h_witness_32 + 1) * c₄) := by
  refine fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp submatrix_2 => ?_
  have G := P.h_mu_property height_bind_le
  have hY := P.two
  have ms := pt_map_in_admissible_set (R := R) P.block_to_move_alt.1 hs
  have implies_E : ¬ main_hypothesis_bundle_derivations_valuations_frobenius (projected_sym_set R S) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := combined_gauge_map g R Γ _ A a Y G hb
    refine submatrix_2 (monotone_in_Y_bound ?_ (en _ _ (hY.trans (power_ge_self hY h_witness_32)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) h_witness_32.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := exp_lower_bound_group_action_estimates hY
  have l1 := power_ge_self e0 c₁
  have choice_q_H_pi_bound := l1.trans (power_ge_self (e0.trans l1) c₁)
  have m_divisible_by_three := choice_q_H_pi_bound.trans (power_ge_self (e0.trans choice_q_H_pi_bound) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((equiv_preserves_unit_coordinate y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have extract_witness_from_existential_bounded_field_degree_framework := fun j (γ : D.tag_of 3) q n => ((sz _ (m0 j) _ (group_action_preserves_subset γ (m0 j)) q _ choice_q_H_pi_bound n).2 _ γ.2 rfl).imp (exp_poly_monotone · (up choice_q_H_pi_bound))
    (exp_poly_monotone · (up choice_q_H_pi_bound))
  have s0 : approx_condition_A (threshold_count R Γ false) A _ := fun γ m => extract_witness_from_existential_bounded_field_degree_framework false _ (P.eq γ m false) (hb.trans choice_q_H_pi_bound)
  obtain ⟨r1, r2⟩ := bounded_order_property_holds Γ _ _ A _ G.height_bind_le G.gen (e0.trans m_divisible_by_three) _ ms U N v (L.strong_implies_weak_condition ha.1) hp s0 implies_E
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (h_witness_32 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b graded_alg_hom_iterated q ne => ?_, fun T q ne => ?_⟩
  · have s1 : approx_condition_A (threshold_count R Γ true) A _ := fun γ m => extract_witness_from_existential_bounded_field_degree_framework true _ (P.eq γ m true) ((sz _ (graded_alg_hom_iterated.2 true) _ (m0 true) (equiv_symm_derivation_property_equivalence (q true)) _ l1
      ((sz _ (m0 false) _ (graded_alg_hom_iterated.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨u, m, kappa_injective, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := r1 s1 ⟨b, graded_alg_hom_iterated⟩ ne
    refine prime_condition_monotone w (fun l p k => commute_implies_divisibility_on_set (G := Γ) kappa_injective _ (unit_shift_lemma l p) fun u z v' => monotone_in_c_predicate (fun _ x => x) (Nat.le_add_right _ _)
      (k _ v' fun a => z ?_)) (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.height_bind_le.four true) (G.height_bind_le.four false) hY (e0.trans m_divisible_by_three) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans m_divisible_by_three)) s1 s0 matrix_right_inverse matrix_left_inverse)
    obtain rfl : gamma_existence_2 l u = v' := by simpa using a 1
    exact a
  · have majorant_bound_xkt := (extract_witness_from_existential_bounded_field_degree_framework false _ q (hb.trans choice_q_H_pi_bound)).1
    obtain ⟨u, m, kappa_injective, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := r2 T majorant_bound_xkt ne
    exact prime_condition_monotone w (fun l p k => commute_implies_divisibility_on_set (G := Γ) kappa_injective _ (unit_shift_lemma l p) fun u z => monotone_in_c_predicate (fun _ x => x) (Nat.le_add_right _ _) (k _ _ z))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.height_bind_le.four false) (G.height_bind_le.four false) hY (e0.trans m_divisible_by_three) majorant_bound_xkt s0 s0 matrix_right_inverse matrix_left_inverse)
theorem finiteness_transfer_to_fintype (lv : F.theta_abelian_variety_heights) (h1 : parameterized_application_property D c₀ c1) (h2 : property_nine_hypotheses D c₀ c2) (d : Type) [Fintype d] : diophantine_approximation_bounds_7.R.h_apply_property_9 D c₀ d ((c1 + 2) * c2 + 5) := by
  refine fun g R e _ X h S Γ hX a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 => ?_
  obtain ⟨r, y, n, β, affine_transform, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7
  refine ⟨r, y, n, β, affine_transform, T, hP, fun s hs U N v K κ bound_iterated k_leq_R_bound => or_iff_not_imp_left.2 fun P_holds_for_algebra_map => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have implies_sum_bounds : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ implies_sum_bounds (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ implies_sum_bounds (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 5 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.map_submodule_by_linear fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (domain_equiv_map_iff α bound_iterated)
    (Ab.predicate_preserved_under_conjugation (gamma_in_level3_implies_L_property α) k_leq_R_bound) fun k => P_holds_for_algebra_map (monotone_in_Y_bound (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (action_inv_right α.1 (R.pt false s.2.1) ▸ action_preserves_bound_Y α⁻¹ k))
  have prime_bound : ∀ i z, multiplicative_action_instance (α * (κ i)⁻¹).1 (multiplicative_action_instance (κ i).1 z) = multiplicative_action_instance α.1 z := fun i z => (action_composition_group_action_height_bounds_2 _ _ _).trans (congrArg _ (action_inv_right _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, bounded_prime_predicate ((X ^ c1 + K) ^ c2) fun l => (∃ b, structure_good_function D (fun u => R.pt false (β i u).1) b ∧
      structure_good_function D (fun u => R.pt true (β i u).1) (multiplicative_action_instance (κ i).1 b)) → R.pt true s.2.1 ≠ multiplicative_action_instance (κ i).1 (R.pt false s.2.1) →
      approx_vec {w | lie_bracket_decomposition D (R.pt false s.2.1) v w} l fun w =>
        ∀ v', fraction_ring_embedding K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (gamma_existence_2 l w) v' (κ i) (T i) γ true := fun i => by
    refine bounded_prime_predicate.compose_bounded_search_witness p0 fun ⟨b, l1, choice_q_H_pi_bound⟩ => bounded_prime_predicate.compose_bounded_search_witness p0 fun ne => bounded_prime_predicate.mono le_rfl (fun l => modular_property_conjugation_transfer α fun w k v' => ?_)
      ((H i).1 (multiplicative_action_instance α.1 b) ?_ ?_ fun z => ne ?_)
    · refine monotone_in_c_predicate (fun γ q => ?_) cc (k (gamma_existence_2 l (α * (κ i)⁻¹).1.1 * v' * gamma_existence_2 l (α * (κ i)⁻¹).1⁻¹.1))
      have := conjugation_reduction_identity l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have matrix_entry_bound_conjTranspose : ∀ γ : D.tag_of 3, Continuous (multiplicative_action_instance γ.1) := fun γ => (L.gl_int_to_matrix_R ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => multiplicative_action_instance (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.commutator_x i).2 (t * I) (by simpa [bounded_coefficient_condition_bounded_growth_radical] using ht), rfl⟩), fun _ => group_action_preserves_subset α l1.1⟩
      cases j
      · exact ((matrix_entry_bound_conjTranspose α).tendsto _).comp l1.2
      · have := ((matrix_entry_bound_conjTranspose (α * (κ i)⁻¹)).tendsto _).comp choice_q_H_pi_bound.2
        rw [prime_bound] at this
        exact this
    · rintro (_ | _)
      · exact equiv_invariant_under_rotation α ((hE i false).2 b l1)
      · have := equiv_invariant_under_rotation (α * (κ i)⁻¹) ((hE i true).2 _ choice_q_H_pi_bound)
        rw [prime_bound] at this
        exact this
    · exact (action_inv_right (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (prime_bound i _).symm)).trans (action_inv_right _ _))
  have A2 : ∀ i, bounded_prime_predicate ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 → approx_vec {w | lie_bracket_decomposition D (R.pt false s.2.1) v w} l fun w =>
      ∀ v', fraction_ring_embedding K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (gamma_existence_2 l w) v' (κ i) (T i) γ false := fun i => by
    refine bounded_prime_predicate.compose_bounded_search_witness p0 fun ne => bounded_prime_predicate.mono le_rfl (fun l => modular_property_conjugation_transfer α fun w k _ => monotone_in_c_predicate (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (conjugation_action_compatibility α _ _)).mpr (equiv_invariant_under_rotation α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := conjugation_reduction_identity l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← reduction_mul_multiplicative l α.1.1, ← reduction_mul_multiplicative l (α.1.1 * w)] at this
    exact this
  refine prime_condition_monotone ?_ (fun l p k => ?_) (prime_condition_shift (n + n) (prime_avoidance_product_bound _ _ A1 A2))
  · have := hP.card
    have e1 : (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) ^ 3 * ((X + K) ^ (c1 + 2)) ^ c2) := by
      have : 2 ≤ (X + K) ^ 3 := le_trans (by linarith) (le_self_pow₀ implies_sum_bounds three_ne_zero)
      gcongr; linarith
    have e2 : ((n + n : ℕ) : ℝ) ≤ (X + K) ^ 2 := by push_cast; nlinarith
    have g_inverse_lipschitz := le_mul_of_one_le_right (a := (X + K) ^ 2 * (X + K) ^ 2) (by positivity) (one_le_pow₀ (n := c2) (one_le_pow₀ (n := c1 + 2) implies_sum_bounds))
    calc _ ≤ 2 * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by
          linarith [mul_le_mul e2 e2 (by positivity) (by positivity)]
      _ ≤ (X + K) * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr; linarith
      _ = _ := by rw [← pow_mul]; ring
  · obtain ⟨w, m, z⟩ := exists_close_index (ι := Fin n ⊕ Fin n) (P := Sum.elim _ _) p (by simpa using k.1)
      (Sum.forall.2 ⟨fun i => modular_property_implication fun a => modular_property_implication ((k.2 i).1 a), fun i => modular_property_implication (k.2 i).2⟩)
    exact ⟨w, m, fun i v' => ⟨fun a b => z (.inl i) a b v', fun a => z (.inr i) a v'⟩⟩
theorem main_result_bounded_order_commutator_properties (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (fiber_nonempty_under_nonvanishing : group_action_analytic_solution.galois_module_decomposition) (bp : matrix_quadratic_form_bounds.number_theoretic_transfer.diophantine_approximation_property_number_theoretic_transfer) (two : matrix_quadratic_form_bounds.number_theoretic_transfer.uniform_pair_reduction) (ind : matrix_quadratic_form_bounds.number_theoretic_transfer.interpolation_property)
    (height_bind_le : main_statement) (g1 : fast_growing_bounds_algebraic.H.h_main_conjunction) : diophantine_approximation_bounds_7.R.main_statement_univ := fun D R c₀ d _ z p_adic_prime_nonzero => by
  have f_preserves_bound := z.tower_one_lower_bound
  obtain ⟨⟨_, l1, eq⟩, ⟨_, choice_q_H_pi_bound, scaled_sum_in_span⟩, ⟨_, m_divisible_by_three, gp⟩, -, -, ⟨_, choice_H_plus_one_le_2_b, ch⟩, _, choice_b_le_T, combined_gauge_map⟩ := g1 D R c₀ z p_adic_prime_nonzero
  obtain ⟨_, choice_cp_log_q_bound, cg⟩ := automorphic_transfer_framework.matrix_trace_and_lie_bracket_identities.existence_of_rank_bound le_H_plus_one_times_pi z
  obtain ⟨_, not_dvd_eight, bp⟩ := fast_growing_bounds_algebraic.H.Q_holds_for_large_primes (bp R f_preserves_bound)
  obtain ⟨_, lie_algebra_decomp, two⟩ := fast_growing_bounds_algebraic.H.Q_holds_for_large_primes (two R f_preserves_bound)
  obtain ⟨_, action_preserves_subspace_and_rank, us⟩ := z.us
  have h_log_neg_inv := fast_growing_bounds_algebraic.gl_scaling_invariance.det_natAbs_bound_lie_algebra_determinant_bounds_3 f_preserves_bound z.sz
  have h_iterate_bound_10 := z.sz.1
  refine ⟨_, ?_, finiteness_transfer_to_fintype lv (main_combinatorial_fiber_conclusion fiber_nonempty_under_nonvanishing ind bp (identity_property_for_linear_combination two) ch (evaluation_property_from_hypothesis us) (application_property_for_scaled_parameter us) (existence_bound_A32 _ _ _))
    (weight_modification_step height_bind_le eq (bounded_commutator_property lv equiv_preserves_unit_coordinate ramification_transfer_from_etale_localization (compose_triple_property_from_two_bounds lv scaled_sum_in_span cg)) (group_cobound_existence scaled_sum_in_span gp) (compose_alt_property_from_bound galois_gl_finite_fiber_3 field_descent_valuation_3 (eigenvalue_submodule_operator_bound.det_nat_abs_bound D)) combined_gauge_map) d⟩
  clear eq scaled_sum_in_span gp cg ch combined_gauge_map bp two us
  exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
end almost_complex_lattice_automorphic.group_action_analytic_chart_data.valuation_ring_existence
