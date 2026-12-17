import Proofs.commuting_element_lift
import Proofs.free_lattice_comm_instances
import Proofs.growth_bound_predicates_2
import Proofs.bounded_complexity_conjecture_2
import Proofs.commuting_element_decomposition
import Proofs.centralizer_involution
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.matroid_structure_entropy_decomposition_determinant_4
open Matrix Finset NormedSpace Filter Topology
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element irreducibility_and_nonzero height_growth_structure Pair denominators_bounded_by section_data theta_functoriality root_system_parameters)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound map_int_to_rat admissible_automorphism quaternion_structure contraction_condition_matrix_determinant_diophantine_approximation)
open matrix_determinant_diophantine_approximation.A
variable {D : data_bundle_almost_complex_lattice_automorphic} {m : ℕ} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ} {z A B : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ}
  {g h : sq_matrix D.n ℝ} {x y : vec_2 D.n ℝ}
open descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
theorem holds_commuting_element_lifts : conjecture_chain_to_refined := by
  intro _ _ fromBlocks_anti_commutator_with_J _ decomposition_implies_height_bound property_downward n m
  obtain ⟨c, hc⟩ := commuting_element_decomposition fromBlocks_anti_commutator_with_J decomposition_implies_height_bound n m
  refine ⟨8 * c + 8 * m + (m * m + 2), fun D ρ ψ a z y t e X q l R => ?_⟩
  obtain ⟨p, a0, embed_to_r_vector⟩ := R.pair
  obtain ⟨x, d, P, P', N, w, w', Δ, i, modular_e4, int, W⟩ := hc D ρ ψ a z y t e X q l R
  have int_seq_to_bounded_denom := fun b => power_in_span (x := b) (R := delta_to_real_matrix.range) (j := m * m + 1) int
  have lv : ∀ γ ∈ D.tag_of 3, ∃ G, Lift ρ ψ a (delta_to_real_matrix γ.1) G ∧ ∀ b ∈ Submodule.span ℤ (TransferData ρ a d) ^ (m * m + 1),
      ∃ b' ∈ Submodule.span ℤ (TransferData ρ a d) ^ (m * m + 1), G * b * G⁻¹ = b + 3 • b' := fun γ u => by
    obtain ⟨u1, double_submodule_via_product⟩ := ((L.field_property_instance D 3).1 γ).1 u
    choose C hC using double_submodule_via_product
    have e1 : γ.1 = 1 + 3 • of C := eq_add_of_sub_eq' (Matrix.ext fun i j => (hC i j).trans (by simp))
    obtain ⟨G, v⟩ := every_group_element_has_lift p _ (property_downward D (map_int_to_rat γ) 1 R.cut.1 ((L.field_property_instance D 3).2 γ u1) (by norm_num) (by
      convert (Matrix.isIntegral (of C)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom
      ext i j
      by_cases k : i = j <;> simp [map_int_to_rat, e1, k]))
    rw [show over_morphism_component_properties (map_int_to_rat γ) = delta_to_real_matrix γ.1 from mapping_identity _] at v
    have := span_power_scalar_relation (k := 1) (r := 3) (d := d) (j := m * m + 1) v (lift_inv_x p v).1 (.inl rfl) fun v => ⟨of C *ᵥ v, by
      rw [one_smul, map_distributes_over_matrix_vector_mul, e1, map_add, map_one, map_nsmul, add_mulVec, one_mulVec, smul_mulVec]⟩
    exact ⟨G, v, by simpa only [one_pow, one_smul] using this⟩
  refine ⟨every_group_element_has_lift p, fun x => relation_transfer_on_X p R.cut.2.1 embed_to_r_vector, fun B α j ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ => ?_, fun γ u => ?_⟩
  · obtain ⟨A, v⟩ := every_group_element_has_lift p _ double_submodule_via_product
    obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, -⟩ := lift_inv_x p v
    obtain ⟨k, kappa_injective, matrix_right_inverse, matrix_left_inverse⟩ := exists_rational_scalar_multiple_centralizer_extension triple_product_of_t_minus_one_is_zero
    obtain ⟨r, height_zero_real, r1, r2⟩ := bounded_scalar_multiple_iff.1 (R.den.2.2.2.2.2 j).2
    obtain ⟨-, -, -, e1, -, e2, g_inverse_lipschitz⟩ := p.inv j
    have idempotent_commutes_with_a : Commute (over_morphism_component_properties (e j)) (over_morphism_component_properties a) := Commute.map e2.symm rat_matrix_to_real_matrix
    have hm : Δ.natAbs • r • over_morphism_component_properties (e j) ∈ Submodule.span ℤ (TransferData ρ a d) ^ (m * m + 1) := by
      rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul, (W.eq _ (idempotent_commutes_with_a.smul_left r)).1]
      refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
      obtain ⟨Y, h⟩ := mul_mem r2 (int_seq_to_bounded_denom _ (W.mem i).2.1)
      rw [← h, trace_int_cast_commutes, Int.cast_smul_eq_zsmul]
      exact Submodule.smul_mem _ _ (W.mem i).1
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := span_power_scalar_relation (k := k) (r := 1) (d := d) v i_two_ge_one (.inr rfl) (fun v => let ⟨y, h⟩ := matrix_left_inverse v; ⟨y - v, by
      rw [scalar_map_commutes_with_vector_mul, ← Nat.cast_smul_eq_nsmul ℝ, ← Rat.cast_natCast, ← scalar_smul_map_commutes, ← h]
      exact funext fun i => by simp [int_to_rat_coe, cast_vec_int_to_rat]⟩) (Δ.natAbs • r • over_morphism_component_properties (e j)) (j := m * m + 1) hm
    have card_le_two_pow_T : (k ^ (m * m + 1) * (Δ.natAbs * r)) • (A * over_morphism_component_properties (e j) * A⁻¹) ∈ Submodule.span ℤ (TransferData ρ a d) ^ (m * m + 1) := by
      refine Set.mem_of_eq_of_mem (Eq.trans ?_ k_leq_R_bound) (add_mem hm (nsmul_mem bound_iterated 1))
      simp only [mul_smul, mul_smul_comm, smul_mul_assoc]
    have triangular_action_conditions : 0 < k ^ (m * m + 1) * (Δ.natAbs * r) := by have := Int.natAbs_pos.2 W.le.2.1; positivity
    have height_bound_implications : k ^ (m * m + 1) * (Δ.natAbs * r) ≤ (X + B + 2) ^ (8 * c + 8 * m + (m * m + 2)) := by
      have : Δ.natAbs ≤ (X + 2) ^ c := by
        have := W.le.2.2
        rw [← Int.cast_abs, ← Nat.cast_natAbs] at this
        exact_mod_cast this
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : k ≤ X + B + 2) _) (Nat.mul_le_mul (this.trans
        (Nat.pow_le_pow_left (by omega : _ ≤ X + B + 2) _)) (by omega : r ≤ X + B + 2))).trans ?_
      rw [← pow_succ, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    generalize k ^ (m * m + 1) * (Δ.natAbs * r) = N at card_le_two_pow_T triangular_action_conditions height_bound_implications
    obtain ⟨Y, hY⟩ := int_seq_to_bounded_denom _ card_le_two_pow_T
    have eventually_property_c_at_top : over_morphism_component_properties ((N : ℚ)⁻¹ • frobenius_lift_framework.map_int_to_rat Y) = A * over_morphism_component_properties (e j) * A⁻¹ := by
      rw [rational_to_real_embedding_preserves, map_smul, ← rational_to_real_embedding_preserves, mapping_identity, hY, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 triangular_action_conditions.ne')]
    have bounded_height_and_index_main_implication := (congrArg (· * A) eventually_property_c_at_top).trans ((mul_assoc _ _ _).trans ((congrArg _ i_two_ge_one).trans (mul_one _)))
    refine ⟨_, ⟨A, v, bounded_height_and_index_main_implication⟩, bounded_scalar_multiple_iff.2 ⟨N, triangular_action_conditions, height_bound_implications, eventually_property_c_at_top ▸ ⟨Y, hY⟩⟩, fun γ u h => ?_⟩
    obtain ⟨G, g1, g2⟩ := lv γ u
    obtain ⟨delta_x_expansion_sum, delta_eq_difference, -⟩ := lift_inv_x p g1
    refine ⟨G * A, (congrArg (Lift ρ ψ a · (G * A)) ((map_mul rat_matrix_to_real_matrix (map_int_to_rat γ) α).trans (congrArg (· * over_morphism_component_properties α) (mapping_identity γ.1)))).mpr
      (lift_mul_reflection_lift_homomorphism g1 v), ?_⟩
    let C := fun b => Commute b (over_morphism_component_properties a) ∧ ∀ x, t j *ᵥ x = x → Commute b (linear_map_from_basis ρ (int_to_rat_coe (α *ᵥ x)))
    have matrix_map_subtype : ∀ {G G' u v : sq_matrix m ℝ} (i : G' * G = 1), G * u = v * G → matrix_conjugate i u = v := fun i h =>
      (congrArg (· * _) h).trans ((mul_assoc _ _ _).trans ((congrArg _ (mul_eq_one_comm.1 i)).trans (mul_one _)))
    have c0 : ∀ x, matrix_conjugate i_two_ge_one (linear_map_from_basis ρ (int_to_rat_coe x)) = linear_map_from_basis ρ (int_to_rat_coe (α *ᵥ x)) := fun x => matrix_map_subtype i_two_ge_one (scalar_map_commutes_with_vector_mul α x ▸ v.2.2 _)
    have c1 : ∀ b, C b → Commute b (matrix_conjugate i_two_ge_one (over_morphism_component_properties (e j))) := fun b k => by
      obtain ⟨b, rfl⟩ : ∃ b', matrix_conjugate i_two_ge_one b' = b := ⟨A⁻¹ * (b * A), matrix_map_subtype i_two_ge_one (by rw [← mul_assoc, inv_gamma_mul_eq_one, one_mul])⟩
      have nat_log_eval : Function.Injective (matrix_conjugate i_two_ge_one) := fun x y h => (IsUnit.of_mul_eq_one _ inv_gamma_mul_eq_one).mul_left_cancel
        ((IsUnit.of_mul_eq_one _ i_two_ge_one).mul_right_cancel h)
      refine Commute.map (centralizing_element_in_submodule (W := LinearMap.eqLocus (.mulRight ℝ (over_morphism_component_properties (e j))) (.mulLeft ℝ (over_morphism_component_properties (e j)))) (S := (fun b => (b, b)) ''
        insert a ((fun x => ∑ k, x k • ρ k) '' {x | t j *ᵥ x = x})) (fun c h => Commute.map (R.exists_commute j c (h _ ⟨_, .inl rfl, rfl⟩)
          fun x u => h _ ⟨_, .inr ⟨x, u, rfl⟩, rfl⟩) rat_matrix_to_real_matrix) (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨Commute.of_map nat_log_eval ?_,
            Set.forall_mem_image.2 fun x u => Commute.of_map nat_log_eval ?_⟩))) _
      exacts [(congrArg _ (matrix_map_subtype i_two_ge_one v.2.1)).mpr k.1, (congrArg _ ((congrArg _ (representation_map_on_linear_combination x)).trans (c0 x))).mpr (k.2 x u)]
    have eta2_over_eta3_cubed : map_int_to_rat γ * map_int_to_rat γ⁻¹ = 1 := (map_mul (Int.castRingHom ℚ).mapMatrix _ _).symm.trans (by rw [γ.mul_inv, map_one])
    have a1 := mul_inv_cancel_2 u1
    have := torsion_subgroup_trivial int_seq_to_bounded_denom (matrix_conjugate delta_x_expansion_sum) g2 triangular_action_conditions card_le_two_pow_T ((map_mul (matrix_conjugate i_two_ge_one) _ _).symm.trans (congrArg _ ((map_mul rat_matrix_to_real_matrix _ _).symm.trans (congrArg _ e1))))
      fun k => c1 _ (by
        induction k with
        | zero => exact ⟨(congrArg _ (matrix_map_subtype i_two_ge_one v.2.1)).mp (idempotent_commutes_with_a.map (matrix_conjugate i_two_ge_one)), fun x u => (congrArg _ ((congrArg _ (representation_map_on_linear_combination x)).trans (c0 x))).mp
            ((Commute.map ((g_inverse_lipschitz x).1 u).symm rat_matrix_to_real_matrix).map (matrix_conjugate i_two_ge_one))⟩
        | succ k ih =>
          rw [pow_succ']
          refine ⟨(congrArg _ (matrix_map_subtype delta_x_expansion_sum g1.2.1)).mp (ih.1.map (matrix_conjugate delta_x_expansion_sum)), fun x u => (congrArg _ (matrix_map_subtype delta_x_expansion_sum ((g1.2.2 _).trans ?_))).mp
            ((ih.2 ((α⁻¹ * map_int_to_rat γ⁻¹ * α) *ᵥ x) ?_).map (matrix_conjugate delta_x_expansion_sum))⟩
          · rw [← mapping_identity, scalar_map_commutes_with_vector_mul, mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, mul_assoc _ α, a1, mul_one]
            exact congrArg (fun b => linear_map_from_basis ρ (int_to_rat_coe (b *ᵥ x)) * G) ((congrArg (· * α) eta2_over_eta3_cubed).trans (one_mul α))
          · have := congrArg (α⁻¹ * map_int_to_rat γ⁻¹ * · * map_int_to_rat γ⁻¹ * α) h
            simp only [mul_assoc, ← mul_assoc (map_int_to_rat γ⁻¹) (map_int_to_rat γ), ← mul_assoc (map_int_to_rat γ) (map_int_to_rat γ⁻¹), ← mul_assoc α⁻¹ α, eta2_over_eta3_cubed, mul_eq_one_comm.1 eta2_over_eta3_cubed,
              mul_eq_one_comm.1 a1, one_mul, mul_one] at this
            simp only [mulVec_mulVec, mul_assoc, this]
            simp only [← mulVec_mulVec, u])
    rw [mul_assoc G, ← bounded_height_and_index_main_implication, eventually_property_c_at_top, ← mul_assoc _ G]
    exact (congrArg (· * G * A) this.symm).trans (congrArg (· * A) ((mul_assoc _ _ _).trans ((congrArg _ delta_x_expansion_sum).trans (mul_one _))) |>.trans
      (mul_assoc _ _ _))
  obtain ⟨G, g1, g2⟩ := lv γ u
  obtain ⟨delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := lift_inv_x p g1
  have span_of_pair : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have cm : ∀ {b c : sq_matrix m ℚ}, Commute (over_morphism_component_properties b) (over_morphism_component_properties c) → b * c = c * b := Commute.of_map matrix_rat_to_real_injective_commuting_element_lifts
  obtain ⟨κ, ⟨A, hA⟩, kappa_injective, matrix_right_inverse, matrix_left_inverse⟩ := nonexpansive span_of_pair (Nat.pos_of_ne_zero fun z => a0 (Matrix.ext fun i => (Fin.cast z i).elim0)) W i delta_eq_difference g1.2.1 h_main_implication
    (fun b u => ⟨(Subring.mem_centralizer_iff.1 (power_in_span (R := Subring.centralizer {over_morphism_component_properties a}) (by
      rintro _ ((rfl | rfl) | ⟨v, rfl⟩) _ rfl
      exacts [Commute.one_right _, rfl, (commute_representation_with_a p _).symm.smul_right _]) u) _ rfl).symm, int_seq_to_bounded_denom b u,
        let ⟨b', u', h⟩ := g2 b u; h ▸ add_mem (int_seq_to_bounded_denom b u) (nsmul_mem (int_seq_to_bounded_denom b' u') 3)⟩) (by
      rintro _ ⟨Z, rfl⟩ h n
      rw [← mapping_identity] at h n ⊢
      exact (pair_action_identity p.cm.2.2.2.1 (R.eventually_bounded_equiv _ (cm (h _ (.refl _)).symm) fun k => cm (h _ (representation_map_on_basis_vector (ρ := ρ) k ▸ commute_representation_with_a p _)).symm)
        fun z => n (z ▸ map_zero rat_matrix_to_real_matrix)).map rat_matrix_to_real_matrix) fun u v h => by
      have st : ∀ s, a * s = s * a → ∀ x ∈ (Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip (cast_vec_int_to_rat v)),
          s *ᵥ x ∈ (Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip (cast_vec_int_to_rat v)) := by
        rintro s k _ ⟨b, m, rfl⟩
        exact ⟨s * b, (Subalgebra.centralizer ℚ {a}).mul_mem (fun _ z => z ▸ k) m, (mulVec_mulVec (cast_vec_int_to_rat v) s b).symm⟩
      refine (no_proper_invariant_submodule_commuting_element_lifts p embed_to_r_vector R.eventually_bounded_equiv _ (st a rfl) fun k => st _ (p.lie k k).2.2).symm.imp (fun z => ?_) fun z => funext fun i => ?_
      · obtain ⟨b, m, e⟩ := z.ge (Submodule.mem_top (x := cast_vec_int_to_rat u))
        have := h (over_morphism_component_properties b) (Commute.map (m a rfl).symm rat_matrix_to_real_matrix)
        rw [show (fun i => (v i : ℝ)) = int_to_rat_coe (cast_vec_int_to_rat v) from funext fun _ => (Rat.cast_intCast _).symm, scalar_map_commutes_with_vector_mul, show b *ᵥ cast_vec_int_to_rat v = cast_vec_int_to_rat u from e,
          show int_to_rat_coe (cast_vec_int_to_rat u) = fun i => (u i : ℝ) from funext fun _ => Rat.cast_intCast _, dotProduct_self_eq_zero] at this
        exact funext fun i => Int.cast_eq_zero.1 (congrFun this i)
      · exact Int.cast_eq_zero.1 (congrFun (z.le ⟨1, (Subalgebra.centralizer ℚ {a}).one_mem, one_mulVec _⟩ : cast_vec_int_to_rat v = 0) i)
  have a1 : frobenius_lift_framework.map_int_to_rat A * a = a * frobenius_lift_framework.map_int_to_rat A := cm (by rw [mapping_identity, hA]; exact Commute.mul_left g1.2.1 (matrix_right_inverse _ (.refl _)).symm)
  have a2 : ∀ x, over_morphism_component_properties (frobenius_lift_framework.map_int_to_rat A) * linear_map_from_basis ρ x = linear_map_from_basis ρ (delta_to_real_matrix γ.1 *ᵥ x) * over_morphism_component_properties (frobenius_lift_framework.map_int_to_rat A) := fun x => by
    rw [mapping_identity, hA, mul_assoc, ← (matrix_right_inverse _ (commute_representation_with_a p x)).eq, ← mul_assoc, g1.2.2, mul_assoc]
  refine ⟨A, fun z => ?_, Rat.cast_le (K := ℝ).1 ?_, a1, a2⟩
  · obtain ⟨v, v0, v1⟩ := (exists_mulVec_eq_zero_iff (M := frobenius_lift_framework.map_int_to_rat A)).2 ((Int.cast_det A).symm.trans (Int.cast_eq_zero.2 z))
    have st : ∀ s s', frobenius_lift_framework.map_int_to_rat A * s = s' * frobenius_lift_framework.map_int_to_rat A → ∀ x ∈ LinearMap.ker (frobenius_lift_framework.map_int_to_rat A).mulVecLin, s *ᵥ x ∈ LinearMap.ker (frobenius_lift_framework.map_int_to_rat A).mulVecLin :=
      fun s s' k x (m : _ *ᵥ x = 0) => (mulVec_mulVec x _ s).trans (by rw [k, ← mulVec_mulVec, m, mulVec_zero])
    refine (no_proper_invariant_submodule_commuting_element_lifts p embed_to_r_vector R.eventually_bounded_equiv _ (st a a a1) fun k => st _ (∑ l, (map_int_to_rat γ *ᵥ Pi.single k 1) l • ρ l) (matrix_rat_to_real_injective_commuting_element_lifts ?_)).elim (fun z => v0 (z.le v1))
      fun z => kappa_injective ((IsUnit.of_mul_eq_one _ delta_eq_difference).mul_right_eq_zero.1 ?_)
    · rw [map_mul, map_mul, ← rational_to_real_embedding_preserves, ← rational_to_real_embedding_preserves, ← rational_to_real_embedding_preserves, representation_map_on_linear_combination, ← representation_map_on_basis_vector, a2, ← scalar_map_commutes_with_vector_mul, show over_morphism_component_properties (map_int_to_rat γ) = delta_to_real_matrix γ.1 from mapping_identity _,
        show int_to_rat_coe (Pi.single k 1) = Pi.single k 1 from funext fun i => by by_cases h : i = k <;> simp [int_to_rat_coe, h]]
    · rw [← hA, ← mapping_identity, toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 z), rational_to_real_embedding_preserves, map_zero]
  have iterate_three_eq_compose : over_morphism_component_properties ψ * over_morphism_component_properties ψ⁻¹ = 1 := (map_mul rat_matrix_to_real_matrix _ _).symm.trans (by rw [mul_nonsing_inv _ p.cm.2.1.isUnit, map_one])
  have iterate_four_eq_compose := L.exp_delta_mul_exp_neg_delta ((Real.pi / 2) • shifted_vector_descent_approximation_framework ρ z x)
  have := (trace_exponential_bound (y := exp (-((Real.pi / 2) • shifted_vector_descent_approximation_framework ρ z x)) * (over_morphism_component_properties ψ⁻¹ * (κᵀ * over_morphism_component_properties ψ)) * rotated_exponential ρ z x) i (by
    simp only [← modular_e4, ← mul_assoc, mul_assoc (over_morphism_component_properties ψ) _ (exp _), iterate_four_eq_compose, iterate_three_eq_compose, mul_one, one_mul]) span_of_pair matrix_left_inverse).trans
      (computable_pred_nat_le_computable_function_closure_5 span_of_pair (by omega : _ ≤ 8 * c + 8 * m + (m * m + 2)))
  rw [mul_assoc, (matrix_right_inverse _ (commute_with_rotated_exponential p (.refl _) (commute_representation_with_a p x).symm).symm).eq, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, iterate_four_eq_compose, one_mul,
    ← g1.1] at this
  rw [show ∀ b : sq_matrix m ℚ, (b.trace : ℝ) = (rat_matrix_to_real_matrix b).trace from fun b => by simp [rat_matrix_to_real_matrix, trace], map_mul, map_mul, map_mul, matrix_rat_to_real_transpose_commutes, ← rational_to_real_embedding_preserves (frobenius_lift_framework.map_int_to_rat A),
    mapping_identity, hA]
  simpa only [transpose_mul, mul_assoc, rational_to_real_embedding_preserves, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat] using this
end almost_complex_lattice_automorphic.descent_approximation_framework.matroid_structure_entropy_decomposition_determinant_4
