import Proofs.lie_adjugation_intertwining_3
import Proofs.fixed_set_eigenspace

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.comap_divisibility_bound
open Matrix almost_complex_lattice_automorphic.Z.OpSubgroupStructure etale_subring_valuation
open almost_complex_lattice_automorphic.transfer_structure_congruence (set_antitone_in_M action_inv_right)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (action_composition_group_action_height_bounds_2 gl_rep_one)
open almost_complex_lattice_automorphic.H (map_submodule_by_linear)
open W (integrality_conditions_main)
open matrix_quadratic_form_bounds.F (theta_specialization)
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {ι : compatible_embedding_structure D D₁} {s M : ℕ} {τ : Fin s → sq_matrix D₁.n ℚ} {x y : vec_2 D.n ℝ}
def polynomial_nat_bounded_by_power (ι : compatible_embedding_structure D D₁) (τ : Fin s → sq_matrix D₁.n ℚ) : nat_le_mul_class D.n := (fixed_point_subgroup τ).comap ι.mulVecLin
theorem membership_comap_iff : y ∈ real_span_lie (polynomial_nat_bounded_by_power ι τ) ↔ ∀ j, map_submodule_by_linear D₁ (τ j) (integrality_conditions_main ι y) = integrality_conditions_main ι y := by
  rw [← mem_fixed_set_iff, L.toR_mem_span_toR, L.toR_mem_span_toR]
  refine forall_congr' fun φ => ?_
  rw [show φ ∘ integrality_conditions_main ι y = ι *ᵥ (φ ∘ y) from funext fun i => by simp [integrality_conditions_main, mulVec, dotProduct, ← Rat.smul_def]]
  rfl
theorem p_lifts_to_ring (b : ∀ a, ι * ad D.L ℚ a = ad D₁.L ℚ (ι *ᵥ a) * ι) (i : ∀ j, D₁.matroid_isomorphism D₁ (τ j)) (m : x ∈ D.X) (m₁ : integrality_conditions_main ι x ∈ D₁.X)
    (h : ∀ j, map_submodule_by_linear D₁ (τ j) (integrality_conditions_main ι x) = integrality_conditions_main ι x) :
    D.good_sequence_properties (polynomial_nat_bounded_by_power ι τ) x ∧ D.shifted_set (polynomial_nat_bounded_by_power ι τ) x = {y ∈ D.X | ∀ j, map_submodule_by_linear D₁ (τ j) (integrality_conditions_main ι y) = integrality_conditions_main ι y} :=
  ⟨⟨m, fun v a v' a' => show ι *ᵥ ad D.L ℚ v *ᵥ v' ∈ fixed_point_subgroup τ by
    rw [mulVec_mulVec, b, ← mulVec_mulVec]; exact (fixed_point_in_special_set i m₁ h).2.1 _ a _ a', membership_comap_iff.2 h⟩,
    Set.ext fun _ => and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (membership_comap_iff.2 h)).trans membership_comap_iff⟩
theorem main_result_S (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (ch : group_action_analytic_solution.domain_topology_conditions) (mul_e2_eq_self : divisibility_base_property) (al : master_axioms) (unit_shift_lemma : matrix_quadratic_form_bounds.F.base_case_prop) (p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms) (S : zeta_measure_structure) : final_conclusion_lie_adjugation_intertwining S := by
  intro coefficient_true_branch ta re fin2_to_int_embedding D cr
  have s_iota_equals_s_e_iota : W.irreducibility_and_nonzero D := let ⟨_, _, _, _, _, _, _, _, d⟩ := cr; d.cut.exists_decomposition.1
  obtain ⟨n, c₁, ta⟩ := ta D s_iota_equals_s_e_iota
  obtain ⟨c₂, r, z, coefficient_true_branch⟩ := coefficient_true_branch D cr (n + D.n)
  obtain ⟨w₀, E₀, -⟩ := (coefficient_true_branch D 1 ((transpose_relation D.L ℤ).det.natAbs + 3) 3 s_iota_equals_s_e_iota (by omega) ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _), fun x => by simp, fun y m => Set.mem_of_eq_of_mem (one_one_id y) m, by
    push_cast; omega, fun v _ => Submodule.subset_span ⟨1, v, fun _ => by simp, by simp⟩⟩ three_pos dvd_rfl (by omega)).1
  generalize ((transpose_relation D.L ℤ).det.natAbs + 3 + 2) ^ c₂ = Δ at E₀
  refine ⟨Δ + (3 + c₁ * 2) * D.n ^ 2 + (2 * n * w₀ + (c₁ + 3) * c₂) * W.derivation_as_end D ^ 2, fun y U B M₀ a d max_bound_bounded_arithmetic_instances_3_2 m0 ad_J_is_idempotent_cubed => ?_⟩
  obtain ⟨D₁, ι, X, N, s, τ, s₁, n₁, quarter_min, sz, triangular_action_conditions, ht, hU, ex⟩ := ta y U B a d max_bound_bounded_arithmetic_instances_3_2
  obtain rfl : U = polynomial_nat_bounded_by_power ι τ := Submodule.ext fun v => (hU v).trans fixed_points_iff_every_element_fixes.symm
  obtain ⟨w, E, -⟩ := (coefficient_true_branch D₁ ι (X + 3) 3 s₁ (by omega) ⟨quarter_min.1.imp fun _ p => ⟨p.1, by omega, p.2.2⟩, quarter_min.2.1, quarter_min.2.2.1, quarter_min.2.2.2.1,
    quarter_min.2.2.2.2.1.trans (by push_cast; omega), quarter_min.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)).1
  obtain ⟨e, j, e0, en, ring_int_embedding, re⟩ := re D D₁ ι X X s_iota_equals_s_e_iota s₁ quarter_min
  obtain ⟨c, -⟩ := ch D₁
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N ^ 2 * M₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have block_matrix_type : 3 ∣ M := hM ▸ ad_J_is_idempotent_cubed.mul_left _
  obtain ⟨_, θ, 𝒯, b⟩ := mul_e2_eq_self D M M0 block_matrix_type
  obtain ⟨K, G⟩ := existence_of_k_zero_for_base b
  have A := al D M _ θ 𝒯 M0 block_matrix_type b
  have I := fun j => equiv_bounded_iff (ht j).2.2.1.isUnit (ht j).1.1 (ht j).1.2
  have l : ∀ j, ∀ γ ∈ D₁.tag_of M, ∃ β ∈ D₁.tag_of 3, τ j * int_vec_to_rat γ = int_vec_to_rat β * τ j := fun j γ g => by
    obtain ⟨P, P', p, p'⟩ := (ht j).2.2.2
    obtain ⟨S, s1, s2⟩ := galois_image_membership (I j) ⟨_, p.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩ ⟨_, p'.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
      ⟨_, hM⟩ (unit_in_set_implies_coprime g)
    obtain ⟨β, bound_iterated, k_leq_R_bound⟩ := lift_to_set_member (unit_mul_closed (unit_mul_closed (I j) (group_element_gives_hom g)) (inv_unit_closed (I j))) s1 s2
    exact ⟨β, bound_iterated, by rw [k_leq_R_bound, nonsing_inv_mul_cancel_right _ _ (det_unit_of (I j))]⟩
  obtain ⟨T, u, v⟩ := special_set_as_common_zeros I l cn c E block_matrix_type
  have im := quarter_min.2.2.2.1
  have up : ∀ β ∈ D.tag_of M, ∃ β₁ ∈ D₁.tag_of 3, (∀ x, integrality_conditions_main ι (multiplicative_action_instance β x) = multiplicative_action_instance β₁ (integrality_conditions_main ι x)) ∧ ∀ j, ∃ ε ∈ D₁.tag_of 3, ∀ x,
      map_submodule_by_linear D₁ (τ j) (multiplicative_action_instance β₁ x) = multiplicative_action_instance ε (map_submodule_by_linear D₁ (τ j) x) := fun β g => by
    obtain ⟨β₁, p, q⟩ := ex M M0 block_matrix_type β g
    refine ⟨β₁, set_antitone_in_M block_matrix_type p, fun x => ?_, fun j => (l j β₁ p).imp fun ε t => ⟨t.1, fun x => ?_⟩⟩
    · rw [← of_scalar_gamma, ← of_scalar_gamma]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) ((L.rat_det_mul _ _).symm.trans ((congrArg map_to_real_x q).trans (L.rat_det_mul _ _)))).trans
        (mulVec_mulVec _ _ _).symm)
    · rw [← of_scalar_gamma, ← of_scalar_gamma, ← transitivity_of, t.2, transitivity_of]
  have h := membership_comap_iff.1 a.2.2
  have ws := (p_lifts_to_ring quarter_min.2.2.1 I a.1 (im y a.1) h).2
  have matrix_int_cast : ∀ x, x ∈ {x ∈ D.X | ∀ f ∈ (fun f x => j x ^ (w + w) * f (integrality_conditions_main ι x)) '' T, f x = 0} ↔ x ∈ D.X ∧ integrality_conditions_main ι x ∈ definable_by_bounded_degree_polynomials τ := fun x =>
    and_congr_right fun m => by
      rw [← v, Set.forall_mem_image]
      exact ⟨fun p => ⟨im x m, fun f q => (mul_eq_zero.1 (p q)).resolve_left (pow_ne_zero _ (ring_int_embedding x m))⟩,
        fun p f q => mul_eq_zero_of_right _ (p.2 f q)⟩
  obtain ⟨t1, t2⟩ := A ⊤ D.y₀ ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩
  rw [show jet_universe_contains_special_set (D.tag_of M) (D.shifted_set ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact scaled_sum_in_lattice g n.1)
    fun y n => element_in_closure ⟨n, L.mem_real_span_top⟩] at t1 t2
  replace t2 : matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) D.X = W.derivation_as_end D := by rw [t2, data_bundle_almost_complex_lattice_automorphic.product_height, inf_eq_right.2 fun _ _ => L.mem_real_span_top]; rfl
  obtain ⟨-, -, -, w_is_grade_zero, wd⟩ := E.pos
  refine fun k => separates_monotone (fin2_to_int_embedding _ _ _ θ 𝒯 _ K G _ _ (e * (w + w)) w₀ (Δ * M ^ D.n ^ 2) _ t1 (fun k f a => by_contra fun n => ?_)
    (Set.image_subset_iff.2 fun f q => re _ (set_antitone_in_M block_matrix_type) _ (set_antitone_in_M block_matrix_type) (ex M M0 block_matrix_type) _ f (u q)) (by positivity) E₀.pos.2.2.2.1
    (fun y n => ?_) k) (subset_reverses_with_subgroup_order (set_antitone_in_M ⟨_, hM.trans (mul_comm _ _)⟩)) (fun x m => ⟨_, ⟨(A _ _ (L.strong_implies_weak_condition a)).2,
      ⟨(A _ _ (L.strong_implies_weak_condition a)).1, ?_⟩, fun W ⟨sigma_mem_W_iff, le⟩ ge => ?_⟩, element_in_closure m⟩) (Nat.mul_le_mul_right _ ?_)
  · refine (E₀.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
      (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
    rw [t2]; exact Nat.lt_succ_self _
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z D 3 y = 0 => (E₀.uniform_bound_product_norm y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
    exact ⟨_, subset_reverses_with_subgroup_order (set_antitone_in_M block_matrix_type) (E₀.theta_specialization a), a0⟩
  · rintro _ ⟨β, g, x, n, rfl⟩
    obtain ⟨β₁, p, q, t⟩ := up β g
    refine (matrix_int_cast _).2 ⟨scaled_sum_in_lattice g n.1, im _ (scaled_sum_in_lattice g n.1), fun j => ?_⟩
    obtain ⟨ε, t1, t2⟩ := t j
    exact ⟨ε * β₁⁻¹, mul_mem t1 (inv_mem p), by rw [q, t2, (ws.subset n).2, action_composition_group_action_height_bounds_2, action_inv_right]⟩
  · haveI : Countable (sq_matrix D₁.n ℤ) := inferInstanceAs (Countable (Fin D₁.n → Fin D₁.n → ℤ))
    haveI : Countable (gl_int D₁.n) := Units.val_injective.countable
    obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := finsupp_of_tuple unit_shift_lemma p2 b.model sigma_mem_W_iff ((Set.to_countable {γ : Fin s → gl_int D₁.n | (∀ j, γ j ∈ D₁.tag_of 3) ∧
        ∃ y ∈ D.X, ∀ j, map_submodule_by_linear D₁ (int_vec_to_rat (γ j) * τ j) (integrality_conditions_main ι y) = integrality_conditions_main ι y}).image fun γ => jet_universe_contains_special_set (D.tag_of M)
          {y ∈ D.X | ∀ j, map_submodule_by_linear D₁ (int_vec_to_rat (γ j) * τ j) (integrality_conditions_main ι y) = integrality_conditions_main ι y}) (by
      rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
      obtain ⟨p, q⟩ := p_lifts_to_ring quarter_min.2.2.1 (fun j => unit_mul_closed (group_element_gives_hom (g j)) (I j)) n (im y n) e
      beta_reduce
      rw [← q]
      exact (A _ _ (L.strong_implies_weak_condition p)).1.1) fun y n => by
      obtain ⟨p, -, q⟩ := (matrix_int_cast y).1 (le n)
      choose γ g e using q
      have : ∀ j, map_submodule_by_linear D₁ (int_vec_to_rat (γ j)⁻¹ * τ j) (integrality_conditions_main ι y) = integrality_conditions_main ι y := fun j => by rw [transitivity_of, e, of_scalar_gamma, action_inv_right]
      exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, p, this⟩, rfl⟩, element_in_closure ⟨p, this⟩⟩
    obtain ⟨β, u, x', n, e'⟩ := sub (ge (element_in_closure (element_in_universe_set a.1)))
    obtain ⟨β₁, p, q, t⟩ := up β u
    refine sub.trans ?_
    rintro _ ⟨β', u', y', n', rfl⟩
    refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, ws.superset ⟨scaled_sum_in_lattice u n'.1, fun j => ?_⟩, by rw [action_composition_group_action_height_bounds_2, action_inv_right]⟩
    obtain ⟨ε, t1, t2⟩ := t j
    have k : ∀ y, map_submodule_by_linear D₁ (int_vec_to_rat (γ j) * τ j) y = y → multiplicative_action_instance (β₁ * γ j) (map_submodule_by_linear D₁ (τ j) y) = multiplicative_action_instance β₁ y := fun y a => by
      rw [action_composition_group_action_height_bounds_2, ← of_scalar_gamma (γ j), ← transitivity_of, a]
    rw [q, t2, action_separates_elements t1 (mul_mem p (g j)) (matvec_mem_S (I j) (im _ n.1)) (by rw [← t2, k _ (n.2 j), ← q, ← e', h j]), k _ (n'.2 j)]
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = B + M₀ + 2 := ⟨_, rfl⟩
    have p : ∀ k, k + 1 ≤ Y ^ k := fun k => Nat.lt_pow_self (by omega)
    have q : X + N ≤ Y ^ c₁ := sz.trans (Nat.pow_le_pow_left (by omega) _)
    have h_zero_set_cover : 6 ≤ Y ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 3)
    have q' : w ≤ Y ^ ((c₁ + 3) * c₂) := by
      rw [pow_mul, pow_add]; exact le_trans (by omega) (wd.trans (Nat.pow_le_pow_left (by nlinarith) _))
    rw [t2, ← hY, pow_add, pow_add, pow_mul, pow_mul Y (_ + _), pow_add, pow_add, pow_mul Y c₁, hM, mul_right_comm 3]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by linarith [p Δ]) (Nat.pow_le_pow_left (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left (by omega) _)) _)) (Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul (p _) q')) _)
    · rw [pow_succ]; exact Nat.mul_le_mul (p 2) (by omega)
    · nlinarith [Nat.mul_le_mul_right ((w + w) * w₀) (en.trans n₁)]

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.comap_divisibility_bound
