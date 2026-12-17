import Proofs.rational_span_characterization
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.solution_constraints
open Matrix almost_complex_lattice_automorphic.L
variable {n : ℕ}

theorem level3_element_fixes_z {Q : sq_matrix n ℝ} (hQ : Q.PosDef) (A : sq_matrix n ℤ) {β : sq_matrix n ℝ} (e : β = 1 + (3 : ℝ) • A.map (Int.cast : ℤ → ℝ))
    (W : Submodule ℝ (vec_2 n ℝ)) (hW : ∀ v ∈ W, β *ᵥ v ∈ W) (iso : ∀ u ∈ W, ∀ v ∈ W, (β *ᵥ u) ⬝ᵥ Q *ᵥ β *ᵥ v = u ⬝ᵥ Q *ᵥ v)
    (z : vec_2 n ℤ) (hz : (fun i => (z i : ℝ)) ∈ W) : β *ᵥ (fun i => (z i : ℝ)) = fun i => (z i : ℝ) := by
  obtain ⟨B, hB⟩ : ∃ B, B = A.map (Int.cast : ℤ → ℝ) := ⟨_, rfl⟩
  rw [← hB] at e
  have e1 : ∀ v, β *ᵥ v = v + (3 : ℝ) • B *ᵥ v := fun v => by rw [e, add_mulVec, one_mulVec, smul_mulVec]
  have m1 : ∀ v ∈ W, B *ᵥ v ∈ W := fun v h => (W.smul_mem_iff three_ne_zero).1 ((W.add_mem_iff_right h).1 (e1 v ▸ hW v h))
  have mk : ∀ k, ∀ v ∈ W, B ^ k *ᵥ v ∈ W := fun k v h => by
    induction k with
    | zero => rwa [pow_zero, one_mulVec]
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact m1 _ ih
  have pos : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ v := fun v => hQ.posSemidef.dotProduct_mulVec_nonneg v
  have bounded_equivalence_monotone : ∀ v, v ⬝ᵥ Q *ᵥ v = 0 → v = 0 := fun v h => by_contra fun ne => (hQ.dotProduct_mulVec_pos ne).ne' h
  have unit_factor_two : ∀ v ∈ W, (B *ᵥ v) ⬝ᵥ Q *ᵥ B *ᵥ v ≤ 2⁻¹ * (v ⬝ᵥ Q *ᵥ v) := fun v h => by
    have a := iso v h v h
    have b := pos ((2 : ℝ) • v + (3 : ℝ) • B *ᵥ v)
    have c := pos v
    rw [e1] at a
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at a b
    linarith
  have nil : ∀ v ∈ W, B *ᵥ B *ᵥ v = 0 → B *ᵥ v = 0 := fun v h k => bounded_equivalence_monotone _ (by
    have a := iso v h _ (m1 v h)
    rw [e1, e1, k, smul_zero, add_zero, add_dotProduct, smul_dotProduct, smul_eq_mul] at a
    linarith)
  have nil' : ∀ k, ∀ v ∈ W, B ^ k *ᵥ v = 0 → B *ᵥ v = 0 := fun k => by
    induction k with
    | zero => intro v _ h; rw [pow_zero, one_mulVec] at h; rw [h, mulVec_zero]
    | succ k ih => intro v h a; rw [pow_succ, ← mulVec_mulVec] at a; exact nil v h (ih _ (m1 v h) a)
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ v : vec_2 n ℝ, 1 ≤ ‖v‖ → c ≤ v ⬝ᵥ Q *ᵥ v := by
    obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : vec_2 n ℝ) 1).exists_forall_le' (f := fun v => v ⬝ᵥ Q *ᵥ v)
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn (a := 0)
      fun v boolean_component_weight => hQ.dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨v, boolean_component_weight⟩)
    refine ⟨c, c0, fun v boolean_component_weight => ?_⟩
    have p := one_pos.trans_le boolean_component_weight
    have := hc (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    have i_two_ge_one := inv_le_one_of_one_le₀ boolean_component_weight
    have i0 := (inv_pos.2 p).le
    exact this.trans ((mul_le_of_le_one_left (mul_nonneg i0 (pos v)) i_two_ge_one).trans (mul_le_of_le_one_left (pos v) i_two_ge_one))
  generalize hw : (fun i => (z i : ℝ)) = w at hz
  have to_transfer_data : ∀ k, (B ^ k *ᵥ w) ⬝ᵥ Q *ᵥ B ^ k *ᵥ w ≤ 2⁻¹ ^ k * (w ⬝ᵥ Q *ᵥ w + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact (unit_factor_two _ (mk k w hz)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have p1 : 0 < w ⬝ᵥ Q *ᵥ w + 1 := add_pos_of_nonneg_of_pos (pos w) one_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos c0 p1) (show (2⁻¹ : ℝ) < 1 by norm_num)
  have lt := not_le.1 fun h => ((to_transfer_data k).trans_lt ((lt_div_iff₀ p1).1 hk)).not_ge (hc _ h)
  have int_weight_to_lie : ∀ i, (B ^ k *ᵥ w) i = ((A ^ k *ᵥ z) i : ℤ) := fun i => by
    rw [hB, ← hw, show A.map (Int.cast : ℤ → ℝ) ^ k = (A ^ k).map (Int.castRingHom ℝ) from
      (map_pow (Int.castRingHom ℝ).mapMatrix A k).symm]
    exact ((Int.castRingHom ℝ).map_mulVec (A ^ k) z i).symm
  rw [e1, nil' k w hz (funext fun i => ?_), smul_zero, add_zero]
  have := (norm_le_pi_norm _ i).trans_lt lt
  rw [int_weight_to_lie, Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at this
  rw [int_weight_to_lie, this, Int.cast_zero, Pi.zero_apply]

theorem eigenvalue_invariance_from_filter_properties (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) : F.main_rank_bound := by
  intro D U y β hβ t e
  obtain ⟨a, cg⟩ := ((lv D 3).1 β).1 hβ
  obtain ⟨n1, w_of_EE_identity, -, -, t1⟩ := action_preserves_subspace_and_rank D D _ U y ((lv D 3).2 β a) t.1
  rw [bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding, e] at w_of_EE_identity
  have S_maps_basis_into_U : U.map (int_vec_to_rat β).mulVecLin = U :=
    le_antisymm (((field_descent_valuation_3 D _ _).2 (t1 t)).2.2 U y t.1 w_of_EE_identity.ge) (((field_descent_valuation_3 D U y).2 t).2.2 _ _ n1 w_of_EE_identity.le)
  refine ⟨S_maps_basis_into_U, fun z hz => ?_⟩
  have hm : parabolic_automorphism_structure D.L (gl_int_to_matrix_R ℝ β) := ad_int_equivariance a
  have gi := gl_int_to_matrix_R_inv (R := ℝ) β
  have action_via_norm : ∀ v, multiplicative_action_instance β v = gl_int_to_matrix_R ℝ β *ᵥ v := fun _ => rfl
  have hW : ∀ v ∈ real_span_lie (D.exists_commute U), gl_int_to_matrix_R ℝ β *ᵥ v ∈ real_span_lie (D.exists_commute U) := fun v boolean_component_weight => mem_span_iff_ad_zero.2 fun x hx => by
    rw [← S_maps_basis_into_U, span_map_eq_map_span] at hx
    obtain ⟨x', h', rfl⟩ := hx
    rw [mulVecLin_apply, bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding, action_via_norm, ← hm.commutator_x, mem_span_iff_ad_zero.1 boolean_component_weight x' h', mulVec_zero]
  have implies_E := (le_H_plus_one_times_pi D U y t.1).2.2.2.1
  have d : gl_int_to_matrix_R ℝ β *ᵥ y - y ∈ real_span_lie U := (e.le ⟨y, bounded_lattice_approximation.y_in t.1.1, rfl⟩).2
  have idempotent_commutes_with_a : ∀ v ∈ real_span_lie (D.exists_commute U), ad D.L ℝ (gl_int_to_matrix_R ℝ β *ᵥ y) *ᵥ v = ad D.L ℝ y *ᵥ v := fun v boolean_component_weight => by
    rw [← sub_eq_zero, ← sub_mulVec, ← ad_subtractive_simultaneous_diagonalization_lie, mem_span_iff_ad_zero.1 boolean_component_weight _ d]
  have etale_and_subring : ∀ v ∈ real_span_lie (D.exists_commute U), left_mult_conjugation D.L y *ᵥ gl_int_to_matrix_R ℝ β *ᵥ v = gl_int_to_matrix_R ℝ β *ᵥ left_mult_conjugation D.L y *ᵥ v := fun v boolean_component_weight => by
    simp only [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul]
    rw [hm.commutator_x, hm.commutator_x, idempotent_commutes_with_a _ (hW v boolean_component_weight), idempotent_commutes_with_a _ (bounded_lattice_approximation.ad_mulVec_mem_extension implies_E (hW v boolean_component_weight))]
  choose A hA using cg
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) z
  choose x hx using hb
  have ex : (fun i => (x i : ℝ)) = ((b : ℤ) : ℝ) • int_to_rat_coe z := funext fun i => by
    have : ((x i : ℤ) : ℚ) = ((b : ℤ) : ℚ) * z i := (hx i).trans (zsmul_eq_mul _ _)
    show ((x i : ℤ) : ℝ) = ((b : ℤ) : ℝ) * (z i : ℝ)
    exact_mod_cast this
  have k := level3_element_fixes_z (bounded_lattice_approximation.posDef_bounded_lattice_approximation t.1.1) (Matrix.of A) (β := gl_int_to_matrix_R ℝ β) (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℝ) (sub_eq_iff_eq_add'.1 (hA i j))
      simpa [Matrix.one_apply, apply_ite (Int.cast : ℤ → ℝ)] using this) _ hW (fun u _ v boolean_component_weight => by
      rw [bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, bounded_lattice_approximation.bilinear_form_antisymmetry_bounded_lattice_approximation, etale_and_subring v boolean_component_weight, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, M_invariant_under_int_symplectic a])
    x (ex ▸ Submodule.smul_mem _ _ (coe_mem_real_span hz))
  rw [ex, mulVec_smul, smul_right_inj (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)), ← action_via_norm, ← bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding, coe_matrix_vecMul_commute] at k
  exact funext fun i => Rat.cast_injective (α := ℝ) (congrFun k i)

end almost_complex_lattice_automorphic.solution_constraints
