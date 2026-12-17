import Proofs.galois_descent_twist_analytic
import Proofs.trace_posdef_geodesic
import Proofs.bounded_lattice_approximation
import Proofs.scalar_mul_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.finite_solution_reduction
open Matrix Filter Topology almost_complex_lattice_automorphic.L
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem sq_implies (s1 : matrix_quadratic_form_bounds.zero_block_matrix) (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) (P P' : gl_int D.n) {c : ℝ} (c0 : 0 < c) :
    {γ | preserves_structure D.L D.y₀ γ ∧ ∃ y, D.approximable_by_witness P c y ∧ D.approximable_by_witness P' c (multiplicative_action_instance γ y)}.Finite := by
  obtain ⟨C, hC⟩ := iterated_ack_right_bound (Fin D.n ⊕ Fin D.n) c c0
  obtain ⟨c', -, pd⟩ := s1 (Fin D.n ⊕ Fin D.n) c c0
  refine ((bounded_lattice_approximation.subadditivity_of_evaluation (C * (D.n + D.n + 1 : ℕ))).preimage (f := fun γ : gl_int D.n => (P'⁻¹ * γ * P).1)
    (Units.val_injective.comp ((mul_left_injective P).comp (mul_right_injective P'⁻¹))).injOn).subset ?_
  rintro γ ⟨a, y, ⟨-, χ, w⟩, -, χ', w'⟩ i j
  have e : (gl_int_to_matrix_R ℝ (P'⁻¹ * γ * P))ᵀ * ((gl_int_to_matrix_R ℝ P')ᵀ * D.real_quadratic_operator (multiplicative_action_instance γ y) * gl_int_to_matrix_R ℝ P') * gl_int_to_matrix_R ℝ (P'⁻¹ * γ * P) =
      (gl_int_to_matrix_R ℝ P)ᵀ * D.real_quadratic_operator y * gl_int_to_matrix_R ℝ P := by
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, ← gl_int_to_matrix_R_mul, mul_assoc P'⁻¹, mul_inv_cancel_left, gl_int_to_matrix_R_mul, transpose_mul,
      show D.real_quadratic_operator (multiplicative_action_instance γ y) = -(transpose_relation D.L ℝ * left_mult_conjugation D.L (gl_int_to_matrix_R ℝ γ *ᵥ y)) from rfl, parabolic_automorphism_structure.left_mult_conjugation (ad_int_equivariance a) (gl_int_to_matrix_R_inv γ).1,
      show D.real_quadratic_operator y = -(transpose_relation D.L ℝ * left_mult_conjugation D.L y) from rfl]
    linear_combination (norm := noncomm_ring) -((gl_int_to_matrix_R ℝ P)ᵀ * M_invariant_under_int_symplectic (R := ℝ) a * left_mult_conjugation D.L y * gl_int_to_matrix_R ℝ P) -
      (gl_int_to_matrix_R ℝ P)ᵀ * (gl_int_to_matrix_R ℝ γ)ᵀ * transpose_relation D.L ℝ * gl_int_to_matrix_R ℝ γ * left_mult_conjugation D.L y * (gl_int_to_matrix_R_inv (R := ℝ) γ).2 * gl_int_to_matrix_R ℝ P
  have W := ((cancellation_mod_three _ _ c _ _ c0 w).2 _ _ w').2
  have u := (pd _ _ W).1.det_pos.ne'.isUnit
  change |((P'⁻¹ * γ * P).1 i j : ℝ)| ≤ _
  generalize P'⁻¹ * γ * P = δ at e ⊢
  generalize (gl_int_to_matrix_R ℝ P)ᵀ * D.real_quadratic_operator y * gl_int_to_matrix_R ℝ P = Q at e W u
  generalize (gl_int_to_matrix_R ℝ P')ᵀ * D.real_quadratic_operator (multiplicative_action_instance γ y) * gl_int_to_matrix_R ℝ P' = Q' at e W u
  have i_two_ge_one := (gl_int_to_matrix_R_inv (R := ℝ) δ).1
  have z : matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds (fromBlocks 0 δ⁻¹.1 δ.1 0) = fromBlocks 0 (gl_int_to_matrix_R ℝ δ⁻¹) (gl_int_to_matrix_R ℝ δ) 0 := by
    rw [matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds, fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
  have k : (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds (fromBlocks 0 δ⁻¹.1 δ.1 0))ᵀ * fromBlocks Q 0 0 Q' = fromBlocks Q 0 0 Q' * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds (fromBlocks 0 δ⁻¹.1 δ.1 0) := by
    rw [z, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
      show (gl_int_to_matrix_R ℝ δ)ᵀ * Q' = Q * gl_int_to_matrix_R ℝ δ⁻¹ by rw [← e, mul_assoc, i_two_ge_one, mul_one], show (gl_int_to_matrix_R ℝ δ⁻¹)ᵀ * Q = Q' * gl_int_to_matrix_R ℝ δ by
        rw [← e, ← mul_assoc, ← mul_assoc, ← transpose_mul, i_two_ge_one, transpose_one, one_mul]]
    simp
  refine hC _ _ _ {fromBlocks 0 δ⁻¹.1 δ.1 0} W (by positivity) ?_ _ rfl ?_ (.inr i) (.inl j)
  · rintro _ rfl
    rw [k, mul_assoc (fromBlocks Q 0 0 Q'), z, fromBlocks_multiply 0, i_two_ge_one, (gl_int_to_matrix_R_inv δ).2]
    simp only [mul_zero, zero_mul, add_zero, zero_add, fromBlocks_one, mul_one, mul_nonsing_inv _ u, trace_one]
    simp
  · rw [mul_assoc, k, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.subset_span ⟨_, rfl, rfl⟩

theorem eventually_weaker_bound {P : gl_int D.n} {c : ℝ} (c0 : 0 < c) {y : vec_2 D.n ℝ} (h : D.approximable_by_witness P c y) : ∀ᶠ x in 𝓝 y, x ∈ D.X → D.approximable_by_witness P (c / 2) x := by
  obtain ⟨-, χ, -, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := h
  have cm : Continuous fun x => (gl_int_to_matrix_R ℝ P)ᵀ * D.real_quadratic_operator x * gl_int_to_matrix_R ℝ P := (continuous_const.mul (continuous_const.mul
    (continuous_const.add ((continuous_ad_D_L_R.pow 2).const_smul (2 : ℝ)))).neg).mul continuous_const
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (((cm.matrix_elem i j).abs.const_mul (c / 2)).tendsto y).eventually_le_const
    (u := χ i) (by linarith [w_of_EE_identity i, w_of_WEx_identity i j]), (isCompact_sphere (0 : vec_2 D.n ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := y) (P := fun x m => c / 2 * ∑ i, χ i * m i ^ 2 < m ⬝ᵥ ((gl_int_to_matrix_R ℝ P)ᵀ * D.real_quadratic_operator x * gl_int_to_matrix_R ℝ P) *ᵥ m) fun m s =>
      (isOpen_lt (by fun_prop) (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd))).mem_nhds
        (lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self c0) ((Function.ne_iff.1 (Metric.ne_of_mem_sphere s one_ne_zero)).elim
          fun i z => Finset.sum_pos' (fun i _ => mul_nonneg (w_of_EE_identity i).le (sq_nonneg _))
            ⟨i, Finset.mem_univ i, mul_pos (w_of_EE_identity i) (sq_pos_of_ne_zero z)⟩)) (W_cubed_zero m))] with x a b m
  refine ⟨m, χ, isHermitian_conjTranspose_mul_mul _ (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L m)).1, w_of_EE_identity, a, fun v => ?_⟩
  by_cases d : v = 0
  · simp [d]
  have := b _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
  have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (le_trans (le_of_eq ?_) this.le) k) k
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id]; ring

theorem reduction_to (s1 : matrix_quadratic_form_bounds.zero_block_matrix) (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) (red : self_referential_property) : graded_finite_generation := fun D M m0 => by
  obtain ⟨c, PP, c0, r⟩ := red D
  have l1 : ∀ γ, γ ∈ D.tag_of 1 ↔ preserves_structure D.L D.y₀ γ := fun γ => ((field_property_instance D 1).1 γ).trans (and_iff_left fun _ _ => one_dvd _)
  have proper_subgroup_existence := PP.finite_toSet.biUnion fun P _ => PP.finite_toSet.biUnion fun P' _ => sq_implies s1 cancellation_mod_three iterated_ack_right_bound P P' (half_pos c0)
  have : Group.FG (D.tag_of 1) := (Group.fg_iff_subgroup_fg _).2 ((Subgroup.fg_iff _).2 ⟨_, le_antisymm ((Subgroup.closure_le _).2
      (Set.iUnion₂_subset fun _ _ => Set.iUnion₂_subset fun _ _ γ a => (l1 γ).2 a.1)) fun γ a => by_contra fun z => by
    generalize hH : Subgroup.closure (G := gl_int D.n) _ = H at z
    let V := interior {x | x ∈ D.X → ∃ P ∈ PP, D.approximable_by_witness P (c / 2) x}
    have o : ∀ p : gl_int D.n → Prop, IsOpen (⋃ δ ∈ {δ | δ ∈ D.tag_of 1 ∧ p δ}, multiplicative_action_instance δ ⁻¹' V) := fun p => isOpen_biUnion fun δ _ =>
      isOpen_interior.preimage (continuous_const.matrix_mulVec continuous_id)
    have q : ∀ y ∈ D.X, ∃ δ ∈ D.tag_of 1, multiplicative_action_instance δ y ∈ V := fun y hy => (r y hy).imp fun δ ⟨b, P, p, k⟩ =>
      ⟨(l1 δ).2 (((field_property_instance D 3).1 δ).1 b).1, mem_interior_iff_mem_nhds.2 ((eventually_weaker_bound c0 k).mono fun x u v => ⟨P, p, u v⟩)⟩
    obtain ⟨β, b, k⟩ := q _ (mem_connectedComponentIn D.mem)
    have x := bounded_lattice_approximation.action_preserves_parabolic ((l1 β).1 b) (mem_connectedComponentIn D.mem)
    obtain ⟨y, hy, u, v⟩ := (isPreconnected_connectedComponentIn : IsPreconnected D.X) _ _ (o (· ∈ H)) (o (· ∉ H))
      (fun y hy => (q y hy).elim fun δ k => (em (δ ∈ H)).imp (fun e => Set.mem_biUnion ⟨k.1, e⟩ k.2)
        fun e => Set.mem_biUnion ⟨k.1, e⟩ k.2)
      ⟨_, x, Set.mem_biUnion (x := 1) ⟨one_mem _, one_mem _⟩ (by rwa [Set.mem_preimage, bounded_lattice_approximation.gl_rep_one])⟩
      ⟨_, bounded_lattice_approximation.action_preserves_parabolic ((l1 _).1 (inv_mem a)) x, Set.mem_biUnion (x := γ) ⟨a, z⟩ (by
        rwa [Set.mem_preimage, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, mul_inv_cancel, bounded_lattice_approximation.gl_rep_one])⟩
    obtain ⟨δ, ⟨d1, d2⟩, d3⟩ := Set.mem_iUnion₂.1 u
    obtain ⟨ε, ⟨e1, e2⟩, g_inverse_lipschitz⟩ := Set.mem_iUnion₂.1 v
    obtain ⟨P, p, p'⟩ := interior_subset d3 (bounded_lattice_approximation.action_preserves_parabolic ((l1 δ).1 d1) hy)
    obtain ⟨P', s, s'⟩ := interior_subset g_inverse_lipschitz (bounded_lattice_approximation.action_preserves_parabolic ((l1 ε).1 e1) hy)
    refine e2 ((H.mul_mem_cancel_right (inv_mem d2)).1 (hH.le (Subgroup.subset_closure (Set.mem_biUnion p (Set.mem_biUnion s
      ⟨(l1 _).1 (mul_mem e1 (inv_mem d1)), _, p', ?_⟩)))))
    rwa [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel_right], proper_subgroup_existence⟩)
  have : NeZero M := ⟨m0.ne'⟩
  have : ((D.tag_of M).subgroupOf (D.tag_of 1)).FiniteIndex := Subgroup.finiteIndex_of_le
    (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod M))).comp (D.tag_of 1).subtype).ker) fun γ k =>
      ((field_property_instance D M).1 γ).2 ⟨(l1 γ).1 γ.2, fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by
        rw [show ((γ.1.1 i j : ℤ) : ZMod M) = (1 : sq_matrix D.n (ZMod M)) i j from congrArg (fun g : GL _ _ => g.1 i j) k]
        simp [one_apply])⟩
  exact (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective (f := (Subgroup.subgroupOfEquivOfLe
    fun γ k => (l1 γ).2 (((field_property_instance D M).1 γ).1 k).1).toMonoidHom) (MulEquiv.surjective _))

end almost_complex_lattice_automorphic.galois_descent_framework.finite_solution_reduction
