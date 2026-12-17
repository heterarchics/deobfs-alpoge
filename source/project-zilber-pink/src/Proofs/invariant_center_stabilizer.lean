import Proofs.kronecker_stabilizer_uniformity
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (equivariant_projection)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (full_point G d e)} {Γ : Subgroup (multiplicative_submultiplicative G)}

theorem stabilizer_contains_difference_projections (block_sign_matrix : good_uniformization_hypotheses.exists_representations_on_product) (ht : kronecker_product_existence) (pair_four_eq_neg_2 : good_uniformization_hypotheses.residue_ring_homomorphism) (hc : good_set_conditions h S Γ) (cn : IsConnected S) (X : equivariant_projection S Γ g)
    (Λ : Set (indexed_function g ℤ)) (hΛ : ∀ γ : Γ, ∀ y ∈ Λ, kronecker_conjugation_matrix (X.π γ) * y * kronecker_conjugation_matrix (X.π γ)⁻¹ ∈ Λ) : ∀ p ∈ S, ∀ q ∈ S,
      Stab (diophantine_approx_class (upper_to_real_block (X.pr p.2.1) - upper_to_real_block (X.pr q.2.1)) (upper_to_real_block (X.pr p.2.1) - upper_to_real_block (X.pr q.2.1))) Λ := by
  intro p hp q hq
  obtain ⟨R, r1, r2⟩ := block_sign_matrix g
  obtain ⟨R', t1, t2⟩ := ht g _ R
  let s := Equiv.prodComm (topologically_generates g) (topologically_generates g)
  replace r1 : ∀ γ, R.ρ γ = kronecker_conjugation_matrix γ := fun γ => ext_iff_mulVec.2 fun x =>
    (r1 γ (of (Function.curry x))).trans (a1_2 (.refl _) _ _ _).symm
  replace r2 : ∀ a, R.to_matrix_map a = commutator_kronecker a := fun a => ext_iff_mulVec.2 fun x => (r2 a (of (Function.curry x))).trans (by
    have u := a1_2 (.refl _) a 1 (of (Function.curry x))
    have v := a1_2 (.refl _) 1 a (of (Function.curry x))
    rw [transpose_one, mul_one] at u
    rw [one_mul] at v
    exact ((sub_mulVec _ _ _).trans (congrArg₂ _ u v)).symm)
  let Φ : ((topologically_generates g × topologically_generates g) × topologically_generates g × topologically_generates g → ℝ) →ₗ[ℝ] indexed_function g ℝ := ⟨⟨fun t => of fun a b => t (a, s b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine fun y hy => span_membership_via_generators _ hy ?_
  rintro _ ⟨y, hy, rfl⟩
  have k := pair_four_eq_neg_2 G d e h S Γ hc cn g X _ R'
    (.span ℤ ((fun (y : indexed_function g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => span_membership_via_generators (mulVecLin (R'.ρ (X.π γ))) hb (by
      rintro _ ⟨y, hy, rfl⟩
      have hγ := hΛ γ y hy
      generalize X.π γ = δ at hγ ⊢
      refine Submodule.subset_span ⟨_, hγ, (a1_2 s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [kronecker_conjugation_matrix, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  generalize X.pr p.2.1 = v₁ at k ⊢
  generalize X.pr q.2.1 = v₂ at k ⊢
  replace k := span_membership_via_generators (p := span_of_integer_set Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ span_of_integer_set Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  generalize upper_to_real_block v₁ - upper_to_real_block v₂ = a at k ⊢
  have u := a1_2 s (commutator_kronecker a) 1 (int_to_real_matrix y)
  have v := a1_2 s 1 (-commutator_kronecker a) (int_to_real_matrix y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-commutator_kronecker a)ᵀ.submatrix s s = commutator_kronecker a by ext x z; simp [commutator_kronecker, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (commutator_kronecker a * int_to_real_matrix y) (int_to_real_matrix y * commutator_kronecker a)).symm.subst (motive := (· ∈ span_of_integer_set Λ)) k

theorem existence_invariant_center (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (mon : good_uniformization_hypotheses.analytic_selection_on_convex_set) (lie_subalg_existence : good_uniformization_hypotheses.lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3) (le_H_plus_one_times_pi : gram_matrix_determinant) (hc : good_set_conditions h S Γ) (cn : IsConnected S)
    (X : equivariant_projection S Γ g) : ∃ Z : matrix_over g ℝ, (∀ γ : Γ, conjugate_by_gamma_group_action_analytic_solution ℝ (X.π γ) Z = Z) ∧
      ∀ p ∈ S, good_uniformization_hypotheses.inner_derivation_property X.π.range (upper_to_real_block (X.pr p.2.1) - Z) := by
  have hH : ∀ p ∈ S, X.pr p.2.1 ∈ transcendence_flatness_framework g := fun p a => (X.analytic p a).2
  obtain ⟨𝔫, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := mon G d e h S Γ hc cn g X
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := le_H_plus_one_times_pi g 𝔫 (sym (X.pr p.2.1))
    ⟨hH p hp, n1, fun a ha => square_cubic_bound _ ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show cast_to_complex (sym (X.pr p.2.1)) = upper_to_real_block (X.pr p.2.1) from rfl] at a2
  replace shift_two : ∀ q ∈ S, ∀ q' ∈ S, upper_to_real_block (X.pr q.2.1) - upper_to_real_block (X.pr q'.2.1) ∈ real_span_lie 𝔫 := fun q a q' b => shift_two _ ⟨q, a, rfl⟩ _ ⟨q', b, rfl⟩
  have mv : ∀ γ : Γ, ∀ q ∈ S, upper_to_real_block (X.pr (fiber_action_on_point γ.1 q.2).1) = group_algebra_conjugation_by_element ℝ (X.π γ) (upper_to_real_block (X.pr q.2.1)) := fun γ q a =>
    (congrArg upper_to_real_block (X.r_equivariance_under_sl2z γ q a)).trans (((h_main_implication g).2.2 _).2 _ (hH q a))
  have st : ∀ γ : Γ, ∀ Y ∈ real_span_lie 𝔫, group_algebra_conjugation_by_element ℝ (X.π γ) Y ∈ real_span_lie 𝔫 := fun γ Y => conjugation_preserves_convex_hull_membership (X.π γ) fun x hx => by
    refine degree_triple (𝔫.comap (group_algebra_conjugation_by_element ℚ (X.π γ)).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := conjugation_preserves_convex_hull_membership (X.π γ)⁻¹ (U' := {x | group_algebra_conjugation_by_element ℚ (X.π γ) x ∈ 𝔫}) (fun x hx => by
      have := conjugation_by_inverse_is_inverse ℚ (X.π γ)⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (shift_two _ (hc.u_range_countable γ.1 γ.2 q b) _ (hc.u_range_countable γ.1 γ.2 q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, conjugation_by_inverse_is_inverse] at this
    exact this
  refine ⟨upper_to_real_block (X.pr p.2.1) - A, fun γ => sub_eq_zero.1 (nd (group_algebra_conjugation_by_element ℝ (X.π γ) (upper_to_real_block (X.pr p.2.1) - A) - (upper_to_real_block (X.pr p.2.1) - A)) ?_ fun W w => ?_),
    fun q hq => multiset_product_of_family (fun a ha => ((lie_subalg_existence g _).2 a (triple_product_cubic_bound a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (shift_two _ (hc.u_range_countable γ.1 γ.2 p hp) p hp) (sub_mem (st γ A a1) a1)
  · rw [sub_mul, trace_sub, trace_conj_mul_comm, (a2 W w).2, ← map_inv, (a2 _ (st γ⁻¹ W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (shift_two q hq p hp) a1

theorem representation_property_of_rho (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (fourier_transform_sum_b_identity : pairing_axiom) (block_sign_matrix : good_uniformization_hypotheses.exists_representations_on_product) (ht : kronecker_product_existence) (pair_four_eq_neg_2 : good_uniformization_hypotheses.residue_ring_homomorphism) (mon : good_uniformization_hypotheses.analytic_selection_on_convex_set)
    (lie_subalg_existence : good_uniformization_hypotheses.lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3) (le_H_plus_one_times_pi : gram_matrix_determinant) (hc : good_set_conditions h S Γ) (cn : IsConnected S) (X : equivariant_projection S Γ (g + g)) (ρ : Bool → Γ →* multiplicative_submultiplicative g)
    (reindex_family_via_equiv_structure_transfer_via_reindexing : (∀ p ∈ S, ∃ v, X.pr p.2.1 = symmetric_block_matrix v) ∧ ∀ γ : Γ, (X.π γ).1 = block_matrix_from_bool fun j => (ρ j γ).1)
    (bracket_mul_vec_commute_phi : ∀ γ : Γ, approx_mod_integer 4 (X.π γ).1 1) : compatible_family_truncated_gauge_approximation ρ ((fun p j => sym (extract_bool_block j (X.pr p.2.1))) '' S) := by
  have hH : ∀ p ∈ S, X.pr p.2.1 ∈ transcendence_flatness_framework (g + g) := fun p a => (X.analytic p a).2
  obtain ⟨bound_iterated, -, k_leq_R_bound, b⟩ := fourier_transform_sum_b_identity g
  choose π hπ using bound_iterated
  have nat_log_eval : ∀ j, Function.Injective (matrix_update_algebra_hom j : topologically_generates g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (bool_inj_injective.1 e).2, fun _ _ e => (bool_inj_injective.1 e).2⟩
  have predicate_from_base_condition : ∀ p ∈ S, (X.pr p.2.1) = symmetric_block_matrix fun j => extract_bool_block j (X.pr p.2.1) := fun p a => by
    obtain ⟨v, x⟩ := reindex_family_via_equiv_structure_transfer_via_reindexing.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => k_leq_R_bound j (hH p a)
  have j_invariant_shifted_product : ∀ p ∈ S, ∀ j, matrix_block_diagonal_support (matrix_update_algebra_hom j) (upper_to_real_block (X.pr p.2.1)) (cast_to_complex (sym (extract_bool_block j (X.pr p.2.1)))) := fun p a j =>
    ((congrArg upper_to_real_block (predicate_from_base_condition p a)).trans (B p a).2.1).symm ▸ bool_indexed_block_diag (fun j => upper_to_real_block (extract_bool_block j (X.pr p.2.1))) j
  have block_diag_support : ∀ (γ : Γ) j, matrix_block_diagonal_support (matrix_update_algebra_hom j) (X.π γ).1 (ρ j γ).1 := fun γ j => (reindex_family_via_equiv_structure_transfer_via_reindexing.2 γ).symm ▸ bool_indexed_block_diag _ j
  have bi : ∀ (γ : Γ) j, matrix_block_diagonal_support (matrix_update_algebra_hom j) ((X.π γ)⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => by
    rw [← map_inv, ← map_inv]; exact block_diag_support γ⁻¹ j
  have h_block_diag_support : ∀ (γ : Γ) j, matrix_block_diagonal_support (matrix_update_algebra_hom j) (coord_is_special ℝ (X.π γ)) (coord_is_special ℝ (ρ j γ)) := fun γ j => by
    rw [coord_is_special, reindex_family_via_equiv_structure_transfer_via_reindexing.2 γ, from_blocks_map Int.cast Int.cast_zero]; exact bool_indexed_block_diag _ j
  have A_j_is_valid_bound : ∀ (γ : Γ) j Z, (conjugate_by_gamma_group_action_analytic_solution ℝ (X.π γ) Z).submatrix (matrix_update_algebra_hom j) (matrix_update_algebra_hom j) = conjugate_by_gamma_group_action_analytic_solution ℝ (ρ j γ) (Z.submatrix (matrix_update_algebra_hom j) (matrix_update_algebra_hom j)) := fun γ j Z => by
    rw [conjugate_by_gamma_group_action_analytic_solution, conjugate_by_gamma_group_action_analytic_solution, ← map_inv, ← map_inv, ← (h_block_diag_support γ j).b_matrix_equality_from_gamma (nat_log_eval j), ← (h_block_diag_support γ⁻¹ j).r (nat_log_eval j)]
  have bound_iterated : ∀ j, matrix_block_diagonal_support (matrix_update_algebra_hom j) (1 : matrix_over (g + g) ℝ) 1 := fun j => (from_blocks_alg_hom g ℝ).map_one ▸ bool_indexed_block_diag 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuousOn_pi.2 fun j => ?_), fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact k_leq_R_bound j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.u_range_countable γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (sym_commutes_with_group_action delta_eq_difference _ (k_leq_R_bound j (hH p a))).symm⟩
    exact (congrArg (extract_bool_block j) ((X.r_equivariance_under_sl2z γ p a).trans ((congrArg _ (predicate_from_base_condition p a)).trans ((B p a).2.2.1 _ _ (reindex_family_via_equiv_structure_transfer_via_reindexing.2 γ))))).trans ((b _).1 j)
  · simp only [← hπ]
    exact ((antisym_to_sym_linear g).continuous_of_finiteDimensional.comp (π j).continuous).comp_continuousOn fun p a =>
      (ContinuousAt.comp (f := fun p : full_point G d e => p.2.1) (X.analytic p a).1.continuousAt (by fun_prop)).continuousWithinAt
  · simpa [← (block_diag_support γ j).1, Matrix.one_apply, (nat_log_eval j).eq_iff] using bracket_mul_vec_commute_phi γ (matrix_update_algebra_hom j p) (matrix_update_algebra_hom j q)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have inv_gamma_mul_eq_one := fun j => (nat_log_eval j).prodMap (nat_log_eval j)
    have mul_e2_eq_self := fun j => ((((j_invariant_shifted_product p hp j).sub_2 (j_invariant_shifted_product q hq j)).proj_second_component (bound_iterated j)).sub_2 ((bound_iterated j).proj_second_component ((j_invariant_shifted_product p hp j).sub_2 (j_invariant_shifted_product q hq j)).T))
    let Ψ : indexed_function (g + g) ℝ →ₗ[ℝ] indexed_function g ℝ :=
      ⟨⟨fun t => t.submatrix (Prod.map (matrix_update_algebra_hom j) (matrix_update_algebra_hom j)) (Prod.map (matrix_update_algebra_hom i) (matrix_update_algebra_hom i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine fun y hy => span_membership_via_generators _ hy ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : indexed_function (g + g) ℤ, y'.submatrix (Prod.map (matrix_update_algebra_hom j) (matrix_update_algebra_hom j)) (Prod.map (matrix_update_algebra_hom i) (matrix_update_algebra_hom i)) = y :=
      ⟨of fun a b => Function.extend (Prod.map (Prod.map (matrix_update_algebra_hom j) (matrix_update_algebra_hom j)) (Prod.map (matrix_update_algebra_hom i) (matrix_update_algebra_hom i))) (fun x => y x.1 x.2) (fun _ => 0) (a, b),
        Matrix.ext fun a b => ((inv_gamma_mul_eq_one j).prodMap (inv_gamma_mul_eq_one i)).extend_apply (fun x => y x.1 x.2) (fun _ => 0) (a, b)⟩
    have k := (Submodule.span_le (p := (span_of_integer_set Λ).comap Ψ)).2 (by rintro _ ⟨y, a, rfl⟩; exact Submodule.subset_span ⟨_, a, rfl⟩)
      (stabilizer_contains_difference_projections block_sign_matrix ht pair_four_eq_neg_2 hc cn X {y | y.submatrix (Prod.map (matrix_update_algebra_hom j) (matrix_update_algebra_hom j)) (Prod.map (matrix_update_algebra_hom i) (matrix_update_algebra_hom i)) ∈ Λ} (fun γ y c => by
        have := hΛ γ _ c
        rw [← map_inv, kronecker_conjugation_matrix, kronecker_conjugation_matrix, ← ((block_diag_support _ j).proj_second_component (bi _ j).T).b_matrix_equality_from_gamma (inv_gamma_mul_eq_one j), ← ((block_diag_support _ i).proj_second_component (bi _ i).T).r (inv_gamma_mul_eq_one i)] at this
        rw [← map_inv]
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((mul_e2_eq_self j).b_matrix_equality_from_gamma (inv_gamma_mul_eq_one j) _ _) ((mul_e2_eq_self i).r (inv_gamma_mul_eq_one i) _ _)).subst (motive := (· ∈ span_of_integer_set Λ)) k
  · obtain ⟨Z, integer_matrix_one, total_scale⟩ := existence_invariant_center h_main_implication mon lie_subalg_existence le_H_plus_one_times_pi hc cn X
    refine ⟨Z.submatrix (matrix_update_algebra_hom j) (matrix_update_algebra_hom j), fun γ => by rw [← A_j_is_valid_bound, integer_matrix_one γ], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := total_scale p hp
    let Ψ : matrix_over (g + g) ℝ →ₗ[ℝ] matrix_over g ℝ := ⟨⟨fun t => t.submatrix (matrix_update_algebra_hom j) (matrix_update_algebra_hom j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := bool_indexed_block_diag (fun _ => x) j
    have k : Ψ _ ∈ U := (v (block_matrix_from_bool fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _ (by
      obtain ⟨δ, rfl⟩ := u γ a
      exact ((A_j_is_valid_bound δ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (j_invariant_shifted_product p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (nat_log_eval j) _ _) (t.b_matrix_equality_from_gamma (nat_log_eval j) _ _)).subst (motive := (· ∈ U)) k

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
