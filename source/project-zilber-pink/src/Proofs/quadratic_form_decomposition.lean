import Proofs.ring_hom_ad_derivation_lift
import Proofs.algebraic_transfer_localization
import Proofs.lie_group_polynomial_separation
import Proofs.bounded_sum_factorial

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition almost_complex_lattice_automorphic.evaluation_subspace tower_exp_and_integral_bounds IsLocalRing
open pade_approximation_main.valuation_embedding_lifting (bilinear_intertwine_iff_adjoint inner_product_identity)
open frobenius_lift_framework (graded_structure)
variable {R b : ℕ}

theorem existence_of_quadratic_form {s : matrix_degree_bounded.CoefficientData} {l} {H : graded_structure s.N l} {μ} (d : s.L = H.L ∧ Std H ∧ ∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) (hR : growth_param_conditions R)
    (sz : Sc R H.L) (e : product_dimension_structure R 6 ≤ b) : ∃ 𝒬, C.good_data_structure_localization_algebraic_transfer b s H μ 𝒬 := by
  have σ := d.2.1
  have h := R_at_least_99 hR
  obtain ⟨c, c1, 𝒬, q, sep⟩ := symplectic_equivalence_of_matrices H σ hR sz
  obtain ⟨c', c2, tag_of⟩ := weight_decomposition_group_membership H σ hR sz
  obtain ⟨c'', abs_le_one_cases, -, theta_log_map⟩ := valuation_linear_dependence_frobenius _ l H σ R hR sz
  obtain ⟨S, s1, s2⟩ := lie_group_approximation_decomposition σ sz h
  have height_zero_real : R ≤ b := (R_le_iterated_F 6 R).trans e
  have minimum_exponential_sum_implies_zero_derivative : product_dimension_structure R 3 ≤ b := (subring_monotonicity (by omega) R).trans e
  have z : ∀ {x : ℤ}, compatible_homomorphism_data R 1 x → |x| ≤ b := fun a => by rw [Int.abs_eq_natAbs]; exact Nat.cast_le.2 ((a.trans_eq (pow_one R)).trans height_zero_real)
  refine ⟨𝒬, ⟨d, ⟨max c c', fun k _ _ ok g => ⟨sep k (isIntRing_antitone_in_bound (le_max_left _ _) ok) g, fun μ =>
    ⟨filtered_group_membership_decomposition ⊤ g, fun h => tag_of k (isIntRing_antitone_in_bound (le_max_right _ _) ok) μ g h.1 h.2⟩⟩⟩, ⟨S, s2⟩,
      ad_cubed_zero_implies_group_membership approximate_derivation_structure eventual_algebraicity_holds invariant_separation_by_polynomials_algebraic_group_decomposition_3 differential_order.weyl_group_bounded_transversal_main almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant.instance_valuation_matrix_and_height_bound H σ⟩, ⟨d.1 ▸ ⟨sz.1.trans height_zero_real, fun i j k => z (sz.c i j k)⟩,
    ((l_le_N σ).trans sz.1).trans height_zero_real, fun i a => z (sz.wt σ i a), fun a => z ?_, fun Q u => ⟨(q Q u).1.trans minimum_exponential_sum_implies_zero_derivative, fun m =>
      ((q Q u).2 m).trans (Nat.cast_le.2 minimum_exponential_sum_implies_zero_derivative)⟩⟩, ⟨S, fun δ u i j => denominator_monotone (s1 δ u i j) e, s2⟩, fun p n k _ _ _ hp lt n0 g a1 a2 a3 => ?_⟩
  · obtain ⟨i, f⟩ := σ.base.1 a
    have := d.2.2 i
    have := (s.w i).2
    rw [f, single_one_dotProduct] at *
    rw [compatible_homomorphism_data, pow_one]; omega
  have un : ∀ c ≤ structure_equiv_lift R 7, IsUnit (c.factorial : k) := fun c u => Ne.isUnit fun o => (hp.dvd_factorial.1 ((CharP.cast_eq_zero_iff k p _).1 o)).not_gt
    (((u.trans (tower_k_le_tower_two h)).trans ((subring_monotonicity (by omega) R).trans e)).trans_lt lt)
  have h2 : (2 : k) ≠ 0 := by simpa using (un 2 (le_trans (by omega) (iterate_extensive h))).ne_zero
  have w : ∀ u : sq_matrix s.N k, Commute u (diag_weight_shift s k) ↔ weight_compatible_matrix H μ u := fun u => (commutant_diag_condition h2 u).trans
    (forall₃_congr fun i j _ => by have := d.2.2 i; have := d.2.2 j; omega)
  replace sep := sep k (differential_order.factorial_unit_implies (un c c1))
  obtain ⟨g', g1, g2⟩ := differential_order.G_has_inverses (factorial_sufficient_conditions σ sz h le_rfl k (un _ (iterated_bound_succ h (by omega)))).1.tohypothesis_structure_nonzero_weights
    (tag_of k (differential_order.factorial_unit_implies (un c' (c2.trans (iterated_bound_succ h (by omega))))) μ g ((sep g).2 ⟨a1, a3⟩) ((w g).1 a2))
  haveI : ExpChar k p := .prime hp
  haveI : IsAdicComplete (maximalIdeal k) k := by rw [maximalIdeal_eq_bot]; infer_instance
  haveI : IsAlgClosed (ResidueField k) := .of_ringEquiv k _ (.ofBijective (residue k) ⟨(residue k).injective, Ideal.Quotient.mk_surjective⟩)
  obtain ⟨u, u1, double_submodule_via_product⟩ := theta_log_map (weight_ker_subgroup ⊤ μ) k (iterateFrobenius k p n) (p ^ n) 1 (hp.two_le.trans (Nat.le_self_pow n0.ne' p))
    (differential_order.factorial_unit_implies (un c'' (abs_le_one_cases.trans (iterated_bound_succ h (by omega))))) (fun a => by simp [iterateFrobenius_def]) ⟨isUnit_one, fun y => by simp⟩
    (fun i j o => by rw [not_not.1 (mt one_apply_ne o)]) g' g1
  obtain ⟨triple_product_of_t_minus_one_is_zero, u4⟩ := filtered_group_membership_decomposition ⊤ u u1
  rw [mul_one, one_mul] at double_submodule_via_product
  exact ⟨u, ((sep u).1 triple_product_of_t_minus_one_is_zero).1, (w u).2 u4, ((sep u).1 triple_product_of_t_minus_one_is_zero).2, (congrArg (· * g) double_submodule_via_product.symm).trans (by rw [mul_assoc, mul_eq_one_comm.1 g2, mul_one])⟩
theorem existence_of_structured_decomposition_factorial_bound_arithmetic_structure (o : frame_existence_statement_frame_derivation_lift) (D : data_bundle_almost_complex_lattice_automorphic) (hR : growth_param_conditions R) (c : D.n ≤ R) (e : A 1 R ≤ b) :
    ∃ (s : matrix_degree_bounded.CoefficientData) (l : ℕ) (H : graded_structure s.N l), ∃ ν 𝒬 E₀, C.good_data_structure_localization_algebraic_transfer b s H ν 𝒬 ∧ class_preserves_equivalence D s E₀ := by
  obtain ⟨s, l, H, ν, -, E, ⟨⟨d1, σ, d2⟩, -⟩, bound_iterated, ⟨f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero⟩, k_leq_R_bound⟩ := o D
  have h := R_at_least_99 hR
  obtain ⟨H', w, σ', sz, β, u, sh, hm⟩ := is_evaluation_lift_propagation σ ((f1 ▸ E.rank_le_width).trans c) h
  obtain ⟨β', i⟩ := u.exists_right_inv
  have u' := isUnit_det_of_left_inverse i
  have t : ∀ a j, β' a j ≠ 0 → s.w j = s.w a := fun a j z => Fin.ext (Int.natCast_inj.1 (by
    rw [d2, d2, not_not.1 (mt (differential_order.spanning_communicator_condition.action_preserves_membership (H := H) (w := .refl _) (fun i j r => sh i j (sub_ne_zero.2 r)) i a j) z)]; rfl))
  have k : ∀ a (M M' : Matrix (Fin s.N) (Fin D.n) ℂ), (∀ j, s.w j = s.w a → M j = M' j) → (β' * M) a = (β' * M') a := fun a M M' z =>
    funext fun x => by
      rw [mul_apply, mul_apply]
      exact Finset.sum_congr rfl fun j _ => (em (β' a j = 0)).elim (fun r => by rw [r, zero_mul, zero_mul]) fun r => by rw [z j (t a j r)]
  rw [← w] at d2
  have to_onnf_abbrev : ∀ a j k, H'.L.c a k j ≠ 0 → (s.w k : ℕ) + 1 = s.w a + s.w j := fun a j k z => by
    have := d2 k
    rw [H'.to_onnf_abbrev _ _ _ z, add_dotProduct] at this
    have := d2 a
    have := d2 j
    omega
  obtain ⟨𝒬, q⟩ := existence_of_quadratic_form (s := ⟨s.N, H'.L, s.w, to_onnf_abbrev, s.m, s.low⟩) ⟨rfl, σ', d2⟩ (hR.trans (iterate_extensive h)) sz (((strict_mono_iff.iterate 6 (tower_k_le_tower_two h)).trans ((iterate_add_factorial_bound_arithmetic_structure 6 2).le.trans (iterated_map_bound_bounded_k hR))).trans e)
  refine ⟨⟨s.N, H'.L, s.w, to_onnf_abbrev, s.m, s.low⟩, l, H', ν, 𝒬, β' * E, q, bound_iterated, ⟨(rank_mul_eq_right_of_isUnit_det _ _ u').trans f1, bilinear_intertwine_iff_adjoint.1 (((bilinear_intertwine_iff_adjoint.2 hm).action_preserves_membership i).mul (bilinear_intertwine_iff_adjoint.2 (d1 ▸ f2))),
    fun x => by rw [← l_fixes_vector_c, ← mulVec_mulVec, (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u')).eq_iff' (mulVec_zero _)],
    by rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ u', bracket_mul_vec_commute_phi], fun a => ⟨fun z => ?_, fun z => ?_⟩⟩, ?_⟩
  · exact (congrFun (Matrix.mul_assoc β' E _) a).trans ((k a (E * D.filter_add_step D.y₀) 0 fun j r => (bracket_c_a_zero j).1 (r.trans_ne z)).trans (congrFun (Matrix.mul_zero β') a))
  · exact (congrFun (Matrix.mul_assoc β' E _) a).trans (k a (E * D.pm D.y₀) E fun j r => (bracket_c_a_zero j).2 (r.trans z))
  · change β' * E * (-Complex.I • D.embed_right_real D.y₀) = diag_weight_shift s ℂ * (β' * E)
    rw [Matrix.mul_assoc, k_leq_R_bound, ← Matrix.mul_assoc, ← Matrix.mul_assoc, diag_weight_shift, inner_product_identity.2 fun a j z => by rw [t a j z]]

end fast_growing_bounds_algebraic.algebraic_group_decomposition
