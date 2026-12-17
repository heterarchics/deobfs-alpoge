import Proofs.homogeneous_poly_height_bound_2
import Proofs.height_bound_nullstellensatz
import Proofs.integral_dependence_valuation
set_option autoImplicit false

open MvPolynomial Matrix theta_abelian_variety_heights.P.integral_dependence_height_bounds in
open reduction_valuation_roth (witt_ideal weighted_sum_sieve_parameters_and_approximation number_field_data) in
open transcendence_bounded_freeness (primrec_fst_of_tuple) in
theorem theta_abelian_variety_heights.P.diophantine_approximation_height_bound_3 (pair_of_fin2 : effective_nullstellensatz_2.nonzero_determinant_existence) (he : theta_abelian_variety_heights.height_logheight_formula) (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (ql : theta_abelian_variety_heights.frobenius_degree_bound) (mod : theta_abelian_variety_heights.exists_reduction_family) (main_result_54 : theta_abelian_variety_heights.approximation_height_bound_theta_abelian_variety_heights) : theta_abelian_variety_heights.height_reduction_via_matrix := by
  intro ι T D _ _ _ k R β x ξ τ m g k₁ _ F κ ω char_zero_reduction_2 char_zero_reduction_valuation hF dg eval_composed_with_w_nonzero lo
  classical
  obtain ⟨L, G, E, -⟩ := mod ι T D k R β x ξ τ m
  obtain ⟨near_quadratic_approximation_theorem, up⟩ := main_result_54 ι T D k R β x ξ τ m L G E
  obtain ⟨l1, -, sum_type_cardinality_bound⟩ := m.le
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card ι = M + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have n1 : 1 ≤ M := by omega
  have real_combined_power_bound : M + 4 ≤ κ := by omega
  have degree_triple : β ≤ κ := by omega
  have square_cubic_bound : 2 ≤ κ := by omega
  obtain ⟨ε⟩ : Nonempty (ι ≃ Fin (M + 1)) := ⟨Fintype.equivFinOfCardEq hM⟩
  obtain ⟨A, hA⟩ : ∃ A : (ι → Q) ≃ₗ[Q] Fin (M + 1) → Q, ∀ v, A v = g v ∘ ε.symm := ⟨g.trans (LinearEquiv.funCongrLeft Q Q ε.symm), fun _ => rfl⟩
  have hh : ∀ z : Fin (M + 1) → Q, weighted_sum_sieve_parameters_and_approximation z = ht z := fun z =>
    (reduction_valuation_roth.norm_compatible_with_embedding (number_field_data.gen z) fun i => ⟨z i, number_field_data.mem_3 z i⟩).trans (he _ _ (algebraMap (number_field_data.gen z).F Q) fun i => ⟨z i, number_field_data.mem_3 z i⟩).symm
  obtain ⟨F', f1, f2, pair_three_eq_not⟩ := lifted_data ε (y := fun a => g (x a)) char_zero_reduction_valuation hF
  simp only [← hA] at f2
  replace f2 : ∀ a, ∃ c' ≠ (0 : Q), ∀ c : Q, primrec_fst_of_tuple F' (c • A (x a)) = (c ^ 4 * c') • A (x (2 • a)) := f2
  have residual_vector : ∀ a, A (x a) ≠ 0 := fun a => A.map_ne_zero_iff.2 (E.box_set.ne a)
  obtain ⟨p1, p2, main_composite_result_height_bounds⟩ := map_aeval_2 A m.map_aeval_2
  obtain ⟨I, hI, v⟩ : ∃ I : Ideal (transcendence_bounded_freeness.tangent_space_structure M Q), reduction_valuation_roth.Hom I ∧ ∀ P, P ∈ I ↔ divisibility_at_point (A ∘ x) P :=
    ⟨transcendence_bounded_freeness.GoodValuationFamily.vanishing_lifting (Set.range (A ∘ x)), transcendence_bounded_freeness.GoodValuationFamily.vanishing_ideal_homogeneous_components _, fun P => transcendence_bounded_freeness.GoodValuationFamily.mem_vanishing_ideal_iff_polynomial_tools.trans Set.forall_mem_range⟩
  have one_le_I1 : ∀ a (c : Q), I ≤ witt_ideal Q (c • A (x a)) := fun a c P b => (v P).1 b a c
  have one_le_two_pow_nat : ∀ z, (∀ P ∈ I, P.totalDegree ≤ κ → eval z P = 0) → ∃ a, ∃ c : Q, z = c • A (x a) := fun z h =>
    step_indicator_diff_orthogonal_pair_lattice_steps A m.cut 0 z fun P a b => h P ((v P).2 a) (b.totalDegree_le.trans degree_triple)
  have one_le_Co_choice_cardinality_bounds_2 : ∀ z, I ≤ witt_ideal Q z → ∃ a, ∃ c : Q, z = c • A (x a) := fun z h => one_le_two_pow_nat z fun P a _ => h a
  have li : ∀ P ∈ I, P.IsHomogeneous 1 → P = 0 := fun P a => p2 P ((v P).1 a)
  have pr : I.IsPrime := ⟨fun t => X_ne_zero 0 (li _ (t.ge trivial) (isHomogeneous_X _ _)), fun a => by simp only [v] at a ⊢; exact p1 _ _ a⟩
  obtain ⟨d, d0, half_rank⟩ := prime_ideal_transcendence_degree_integral_dependence_height_bounds hI n1 li fun P a => (v P).2 fun z c => a _ (one_le_I1 z c)
  have nd : ∀ z : parametrization_bound_main_framework.affine_space_over_algebraic_closure_polynomial_degree_height_tower M, I ≤ witt_ideal Q z → primrec_fst_of_tuple F' z = 0 → z = 0 := fun z h u => by
    obtain ⟨a, c, rfl⟩ := one_le_Co_choice_cardinality_bounds_2 z h
    obtain ⟨c', c0, e⟩ := f2 a
    rw [e, smul_eq_zero, mul_eq_zero] at u
    rw [(pow_eq_zero_iff four_ne_zero).1 ((u.resolve_right (residual_vector _)).resolve_right c0), zero_smul]
  obtain ⟨S, rfl, rfl⟩ : ∃ S : effective_nullstellensatz_2.diagonal_structure M d 4, S.I = I ∧ S.F = F' := ⟨⟨by decide, d0, I, pr, hI, half_rank, F', f1, fun P a => (v _).2 fun z c => by
    obtain ⟨c', -, e⟩ := f2 z
    exact (aeval_bind₁ (c • A (x z)) F' P).trans ((congrArg (aeval · P) (e c)).trans (one_le_I1 _ _ a)), nd⟩, rfl, rfl⟩
  have max_valuation : S.matrix_weighted_bound_property := ⟨li, fun L _ _ x φ V hx t _ b _ a m => by
    obtain ⟨n, c, c1, c2⟩ := theta_abelian_variety_heights.P.integral_dependence_height_bounds.integral_dependence_via_valuation (b a m)
    obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 (t.ge (IntermediateField.mem_top (x := a)))
    by_cases elliptic_curve_axioms : aeval x Q = 0
    · rw [elliptic_curve_axioms, div_zero]; exact zero_mem _
    obtain ⟨T, t1, t2⟩ := main_composite_result_height_bounds P Q n c (fun u => elliptic_curve_axioms (hx.ge ((v Q).2 u))) c1 ((v _).1 (hx.le (by
      rw [witt_ideal, RingHom.mem_ker, ← zero_mul (aeval x Q ^ n), ← c2, add_mul, Finset.sum_mul, ← mul_pow, div_mul_cancel₀ _ elliptic_curve_axioms]
      simp only [map_add, map_pow, map_sum, map_mul]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← pow_mul_pow_sub (aeval x Q) i.2.le, mul_assoc (aeval x (c i)) ((_ / _) ^ _), ← mul_assoc ((_ / _) ^ i.1), ← mul_pow,
        div_mul_cancel₀ _ elliptic_curve_axioms, ← mul_assoc])))
    rw [(div_eq_iff elliptic_curve_axioms).2 (show _ = aeval x T * _ by simpa [sub_eq_zero] using RingHom.mem_ker.1 (hx.ge ((v _).2 t2)))]
    exact transcendence_bounded_freeness.embedding_data_multivariate_system_framework.aeval_homogeneous_in_span t1 x⟩
  let π : effective_nullstellensatz_2.height_bound_class := ⟨⟨k₁, inferInstance⟩, ω, integral_dependence_height_bounds.one_2 k₁ dg⟩
  have H := @pair_of_fin2 π M d 4 κ S square_cubic_bound
  generalize ack 7 κ = B at H eval_composed_with_w_nonzero lo ⊢
  have s : ∀ a {c : Q}, c ≠ 0 → ∀ l : ℕ, effective_nullstellensatz_2.quasi_norm_structure (primrec_fst_of_tuple S.F) 4 l (c • A (x a)) ↔ l * quadratic_limit_function (ht ∘ x) a ≤ ω := fun a c c0 l => by
    rw [← fin_prod_equiv_pair A hk ql near_quadratic_approximation_theorem up f2 a c0 l ω]
    exact exists_congr fun C => forall_congr' fun n => (congrArg (fun t => (l : ℝ) * t ≤ ω * (4 : ℕ) ^ n + C) (hh _)).to_iff
  have pt : ∀ a (l : ℕ), CompatibleResidueMapClass k₁ (g (x a)) → l * quadratic_limit_function (ht ∘ x) a ≤ ω → ∃ c ≠ (0 : Q), c • A (x a) ∈ S.P l := fun a l ⟨y, hy, c, c0, e⟩ h =>
    ⟨c⁻¹, inv_ne_zero c0, smul_ne_zero (inv_ne_zero c0) (residual_vector a), one_le_I1 _ _, fun j => ⟨⟨_, hy (ε.symm j)⟩, by
      rw [hA, e]
      exact inv_mul_cancel_left₀ c0 _⟩, (s a (inv_ne_zero c0) l).2 h⟩
  obtain ⟨u, u0, hu⟩ := H ⟨real_combined_power_bound, fun z h => by obtain ⟨a, c, rfl⟩ := one_le_two_pow_nat z h; exact one_le_I1 a c, fun z a => ⟨1, by
      rw [one_smul]
      exact ⟨mt (nd z a.2.1) a.1, transcendence_bounded_freeness.asymptotic_height_bound.commutation_of_transform_and_push S.maps a.2.1, fun j => ⟨⟨_, pair_three_eq_not z (fun i => (a.2.2.1 i).elim fun q e => e ▸ q.2) j⟩, rfl⟩, effective_nullstellensatz_2.quasi_norm_structure.zero_2⟩⟩,
    fun P ⟨a, e, b, c⟩ => by
      by_contra! n
      have sc : ∀ (t : Q) z, eval (t • z) P = t ^ e * eval z P := fun t z => transcendence_bounded_freeness.GoodValuationFamily.ev_smul_tree_pullback_submodule_2 c t z
      refine a ((v P).2 fun z t => (sc t _).trans (mul_eq_zero_of_right _ (den A E.box_set.ne eval_composed_with_w_nonzero b c (fun w o => ?_) z)))
      obtain ⟨t, t0, h⟩ := pt w B o.1 o.2
      exact (mul_eq_zero.1 ((sc t _).symm.trans (n _ h))).resolve_left (pow_ne_zero _ t0), dg⟩ max_valuation fun z a => by
    obtain ⟨b, c, rfl⟩ := one_le_Co_choice_cardinality_bounds_2 z a.2.1
    have c0 := left_ne_zero_of_smul a.1
    rw [one_mulVec, reduction_valuation_roth.height_smul_invariant_reduction_valuation_roth _ c0, hh, hA, integral_dependence_height_bounds.replace_form hk]
    exact lo b (by simpa only [Nat.cast_one, one_mul] using (s b c0 1).1 a.2.2.2)
  obtain ⟨g', hg⟩ := lift_2 A hk ε u0
  refine ⟨g', fun a o h => ?_⟩
  obtain ⟨c, c0, w⟩ := pt a 1 o (by rwa [Nat.cast_one, one_mul])
  rw [hg _ c c0, ← hh]
  exact hu _ w
