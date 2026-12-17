import Proofs.matrix_entrywise_approx

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.P
open Matrix Finset Complex Filter Topology almost_complex_lattice_automorphic.L
open galois_descent_framework (matrix_inverse_data)
open group_action_analytic_solution.polynomial_data_structure (X_subset_of_L)
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {n : ℕ} (c : derivation_basis_structure μ n) {y : vec_2 D.n ℝ} {ι : Type}

theorem exists_eigenvector_with_ad_properties (D : data_bundle_almost_complex_lattice_automorphic) : ∃ e : sq_matrix D.n ℂ, ∀ x, (power_bound_property D x ↔ e *ᵥ x = 0) ∧ e * ad D.L ℂ x = ad D.L ℂ (e *ᵥ x) ∧
    ad D.L ℂ x * e = ad D.L ℂ (e *ᵥ x) := by
  obtain ⟨e, i_e_anticommutation⟩ := galois_descent_framework.adjoint_action_invariant_subspace.ex D
  refine ⟨_, fun x => ⟨⟨fun h => galois_descent_framework.adjoint_action_invariant_subspace.witt_ideal i_e_anticommutation matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (neg_ne_zero.2 I_ne_zero) galois_descent_framework.adjoint_action_invariant_subspace.invariant_subspace_closed_under_ad
    (fun w m => m.self_of_nhdsWithin matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V) x (eventually_mem_nhdsWithin.mono fun z m => by
      simp [show ad D.L ℂ (unit_conjugate z) *ᵥ x = 0 from h z m]), fun h y hy => ?_⟩, (galois_descent_framework.adjoint_action_invariant_subspace.central_idempotent_axioms_conclusion D e i_e_anticommutation).2.1 x⟩⟩
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← galois_descent_framework.adjoint_action_invariant_subspace.e_fixes_tangent_vector i_e_anticommutation hy, ← ((galois_descent_framework.adjoint_action_invariant_subspace.central_idempotent_axioms_conclusion D e i_e_anticommutation).2.1 _).2, ← mulVec_mulVec, h, mulVec_zero]
theorem uniqueness_via_valuation [Fintype ι] (a : ι → μ.M) {u u' : μ.M} (h : ∀ y, c.structure_morphism y → (∀ i, a i ∈ μ.O y) → ∃ z, set_indicator_representation μ y u z ∧ set_indicator_representation μ y u' z) :
    u = u' := by
  obtain ⟨y, m, p⟩ := finite_index_covering_point (Sum.elim a (Sum.elim c.t fun q : Fin n × Fin K.N => c.δ q.1 (μ.v q.2)))
  exact eval_separates_points m (((eventually_in_nhds_set (c := c) ⟨m, fun b => ⟨p (.inr (.inl b)), fun z o => c.sp b z ▸ sum_mem fun q _ =>
    mul_mem (p (.inr (.inr (b, q)))) (eval_maps_into_neighborhood m o _)⟩⟩).and (open_set_eventually_nearby m fun i => p (.inl i))).mono fun x q => h x q.1 q.2)
variable {c} in
theorem row_dot_product_vanishes_evaluation_lift_propagation_3 (cons_vector_def : frame_orthogonality_property) (r : c.structure_morphism y) {x : vec_2 D.n ℂ} (h : power_bound_property D x) (w : List (Fin n)) (b : Fin n) :
    (μ.val y ∘ c.row w b) ⬝ᵥ x = 0 := (row_dot_product_vanishes_evaluation_lift_propagation_2 r w b _).2.symm.trans
  ((congrArg _ ((row_dot_product_foldr c _ _ _).symm.trans ((cons_vector_def D K μ n c).1 _ h _ _))).trans (set_indicator_representation.integrable_zero_2 r.1).2)
theorem matrix_entrywise_approximation.ad (hy : y ∈ D.X) {ζ : vec_2 D.n μ.M} {z} (h : ∀ i, set_indicator_representation μ y (ζ i) (z i)) : matrix_entrywise_approximation μ y (ad D.L μ.M ζ) (ad D.L ℂ z) :=
  matrix_entrywise_approximation.ad_equivariance hy (fun _ _ _ => set_indicator_representation.int hy _) h
theorem pm_adjoint_action_vanishes (hy : y ∈ D.X) {p : vec_2 D.n ℂ} (e : D.embed_right_real y *ᵥ p = I • p) (z : vec_2 D.n ℂ) :
    D.pm y *ᵥ (ad D.L ℂ (-I • unit_conjugate y + p) *ᵥ z + z) = 0 := by
  have a : D.pm y *ᵥ ad D.L ℂ p *ᵥ z = 0 := eq_zero_of_mulVec_eq_zero (M_nonsingular D.mem)
    (funext fun j => (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (by
      change group_action_analytic_solution.bordered_matrix_and_killing_form.fixed_subfield_def D _ _ = 0
      rw [group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_pm_conjugate, group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_ad_antisymmetry, mulVec_mulVec, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.ad_orthogonality hy e, zero_mulVec]
      simp)))
  rw [ad_additive_adjoint_structure_constants, add_mulVec, add_right_comm, mulVec_add, a, add_zero, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, group_action_analytic_solution.polynomial_data_structure.pm_commutes_with_group_action]
  simp only [data_bundle_almost_complex_lattice_automorphic.embed_right_real, mulVec_add, mulVec_smul, group_action_analytic_solution.polynomial_data_structure.uniform_ball (X_subset_of_L hy)]
  match_scalars <;> ring_nf <;> simp

theorem hermitian_det_algebraic_integer (property_N : N.structural_axioms) (cons_vector_def : frame_orthogonality_property) {ζ : vec_2 D.n μ.M} (h0 : ∀ b, c.row [] b ⬝ᵥ ζ = 0)
    (h1 : ∀ i b, c.row [i] b ⬝ᵥ ζ = if i = b then -1 else 0) :
    (∀ u e, c.row u e ᵥ* ad D.L μ.M ζ ^ 3 = c.row u e ᵥ* ad D.L μ.M ζ) ∧ (∀ e, c.row [] e ᵥ* ad D.L μ.M ζ = -c.row [] e) ∧
      ∀ v, (∀ u e, u.length ≤ 1 → c.row u e ⬝ᵥ v = 0) → ∀ u e, c.row u e ⬝ᵥ ad D.L μ.M ζ *ᵥ v = c.row u e ⬝ᵥ v := by
  obtain ⟨ε, hε⟩ := exists_eigenvector_with_ad_properties D
  have first_coord_increases := fun y (r : c.structure_morphism y) u e k => (⟨row_entries_in_ideal r u e k, rfl⟩ : set_indicator_representation μ y _ ((μ.val y ∘ c.row u e) k))
  have pt : ∀ y, c.structure_morphism y → (∀ i, ζ i ∈ μ.O y) → matrix_entrywise_approximation μ y (ad D.L μ.M ζ) (ad D.L ℂ (μ.val y ∘ ζ)) ∧ ∃ p, D.embed_right_real y *ᵥ p = I • p ∧
      ad D.L ℂ (-I • unit_conjugate y + p) ^ 3 = ad D.L ℂ (-I • unit_conjugate y + p) ∧ ε * ad D.L ℂ (μ.val y ∘ ζ) = ε * ad D.L ℂ (-I • unit_conjugate y + p) :=
    fun y r o => by
      have d := fun u e => (set_indicator_representation.dot_product r.1 (first_coord_increases y r u e) fun i => ⟨o i, rfl⟩).2.symm
      obtain ⟨p, p1, -, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := existence_special_eigenvector property_N cons_vector_def r (fun b => (d _ b).trans (h0 b ▸ (set_indicator_representation.integrable_zero_2 r.1).2)) fun i b => (d _ b).trans (by
        rw [h1]; split_ifs; exacts [((set_indicator_representation.one_2 r.1).neg_2 r.1).2, (set_indicator_representation.integrable_zero_2 r.1).2])
      refine ⟨matrix_entrywise_approximation.ad r.1 fun i => ⟨o i, rfl⟩, p, p1, ((isUnit_iff_isUnit_det _).2 two_pow_le_ack_three.1).mul_right_cancel ?_, ?_⟩
      · rw [← pow_four_le_two_pow, ← (SemiconjBy.pow_right (two_pow_le_ack_three.2 _) 3).eq, ← two_pow_le_ack_three.2, ad_smul_linear_bilinear_symplectic_bounds, _root_.smul_pow, ad_left_cubed_is_neg_self (X_subset_of_L r.1), smul_neg, ← neg_smul]
        congr 2
        rw [pow_three, group_action_analytic_solution.polynomial_data_structure.neg_I_squared]; ring
      · rw [(hε _).1, mulVec_sub, sub_eq_zero] at ad_H_is_diagonalizable
        rw [(hε _).2.1, (hε _).2.1]; exact congrArg _ ad_H_is_diagonalizable
  have kl : ∀ y, c.structure_morphism y → ∀ u e x x', ε *ᵥ x = ε *ᵥ x' → (μ.val y ∘ c.row u e) ⬝ᵥ x = (μ.val y ∘ c.row u e) ⬝ᵥ x' :=
    fun y r u e x x' h => sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans (row_dot_product_vanishes_evaluation_lift_propagation_3 cons_vector_def r ((hε _).1.2 (by
      rw [mulVec_sub, h, sub_self])) u e))
  have cm := fun x => (hε x).2.1.trans (hε x).2.2.symm
  refine ⟨fun u e => funext fun j => uniqueness_via_valuation c ζ fun y r o => ?_, fun e => funext fun j => uniqueness_via_valuation c ζ fun y r o => ?_,
    fun v h u e => uniqueness_via_valuation c (Sum.elim ζ v) fun y r o => ?_⟩
  · obtain ⟨a, p, -, p2, two_pow_le_ack_three⟩ := pt y r o
    refine ⟨_, pow_three (ad D.L μ.M ζ) ▸ set_indicator_representation.dot_product r.1 (first_coord_increases y r u e) fun k => a.mul r.1 (a.mul r.1 a) k j,
      (congrArg (set_indicator_representation μ y _) (kl y r u e _ _ (funext fun k => congrFun (congrFun (?_ : ε * _ = ε * _) k) j))).mp
        (set_indicator_representation.dot_product r.1 (first_coord_increases y r u e) fun k => a k j)⟩
    rw [← mul_assoc, two_pow_le_ack_three, cm, mul_assoc, ← mul_assoc ε, two_pow_le_ack_three, cm, mul_assoc, two_pow_le_ack_three, cm, ← mul_assoc, ← mul_assoc, ← pow_three', p2]
  · obtain ⟨a, p, p1, -, two_pow_le_ack_three⟩ := pt y r o
    refine ⟨_, set_indicator_representation.dot_product r.1 (first_coord_increases y r [] e) fun k => a k j, (congrArg (set_indicator_representation μ y _) ?_).mp (set_indicator_representation.neg_2 r.1 (first_coord_increases y r [] e j))⟩
    have := (((cons_vector_def D K μ n c).2 y r).1 _).1.2 (pm_adjoint_action_vanishes r.1 p1 (Pi.single j 1)) [] e le_rfl
    rw [dotProduct_add, dotProduct_single_one, mulVec_single_one] at this
    exact (eq_neg_of_add_eq_zero_left this).symm.trans (kl y r [] e _ _ (funext fun k => congrFun (congrFun two_pow_le_ack_three.symm k) j))
  · obtain ⟨a, p, p1, -, two_pow_le_ack_three⟩ := pt y r fun i => o (.inl i)
    have matrix_compatibility_under_map := fun i => (⟨o (.inr i), rfl⟩ : set_indicator_representation μ y (v i) ((μ.val y ∘ v) i))
    refine ⟨_, set_indicator_representation.dot_product r.1 (first_coord_increases y r u e) fun k => set_indicator_representation.dot_product r.1 (a k) matrix_compatibility_under_map, (congrArg (set_indicator_representation μ y _) (kl y r u e _ _ ?_)).mp
      (set_indicator_representation.dot_product r.1 (first_coord_increases y r u e) matrix_compatibility_under_map)⟩
    have := (hε _).1.1 ((((cons_vector_def D K μ n c).2 y r).1 (μ.val y ∘ v)).2.1.1 fun u e l =>
      (set_indicator_representation.dot_product r.1 (first_coord_increases y r u e) matrix_compatibility_under_map).2.symm.trans (h u e l ▸ (set_indicator_representation.integrable_zero_2 r.1).2))
    rw [mulVec_sub, sub_eq_zero] at this
    change _ = ε *ᵥ ad D.L ℂ _ *ᵥ _
    rw [mulVec_mulVec, two_pow_le_ack_three, cm, ← mulVec_mulVec, this, mulVec_mulVec _ (ad _ _ _) ε, ← cm, ← mulVec_mulVec, ad_additive_adjoint_structure_constants, add_mulVec,
      mulVec_mulVec _ (ad _ _ p), matrix_entrywise_analytic_complex_structure_analytic_matrices.P.ad_orthogonality r.1 p1, zero_mulVec, add_zero, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec,
      show ad D.L ℂ (unit_conjugate y) *ᵥ _ = _ from group_action_analytic_solution.polynomial_data_structure.J_eigenvalue (X_subset_of_L r.1) _, smul_smul]
    simp

end almost_complex_lattice_automorphic.evaluation_subspace.P
