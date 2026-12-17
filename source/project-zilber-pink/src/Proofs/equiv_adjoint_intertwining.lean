import Proofs.dual_submodule_transfer
import Proofs.equivariant_homomorphism
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {α : algebraic_structure_data_centralizer_adjoin_approximation D'.n D.n ℚ} {U : nat_le_mul_class D.n}

theorem ad_equiv_real (h : intertwines_ad D D' α) (x : vec_2 D.n ℝ) : map_to_real_x α * ad D.L ℝ x = ad D'.L ℝ (map_to_real_x α *ᵥ x) * map_to_real_x α := by
  induction (mem_real_span_top : x ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    rw [coe_matrix_vecMul_commute, ad_real_commutes_with_coe, ad_real_commutes_with_coe, ← rat_det_mul, h, rat_det_mul]
  | zero => simp [ad_zero_simultaneous_diagonalization_lie]
  | add x z _ _ a b => rw [mulVec_add, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => rw [mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul, a]
theorem ad_equiv_rational (h : intertwines_ad D D' α) (x x' : vec_2 D.n ℚ) : α *ᵥ ad D.L ℚ x *ᵥ x' = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem ad_equiv_mixed_scalar (h : intertwines_ad D D' α) (y : vec_2 D.n ℝ) (x : vec_2 D.n ℚ) :
    ad D'.L ℝ (map_to_real_x α *ᵥ y) *ᵥ int_to_rat_coe (α *ᵥ x) = map_to_real_x α *ᵥ ad D.L ℝ y *ᵥ int_to_rat_coe x := by
  rw [← coe_matrix_vecMul_commute, mulVec_mulVec, ← ad_equiv_real h, mulVec_mulVec]
theorem equiv_preserves_membership_equivalence_block_matrix_properties (h : intertwines_ad D D' α) {y : vec_2 D.n ℝ} {x : vec_2 D.n ℚ} (a : spectral_sl2_analytic D y x) : spectral_sl2_analytic D' (map_to_real_x α *ᵥ y) (α *ᵥ x) := by
  rw [spectral_sl2_analytic, ad_equiv_mixed_scalar h, show _ *ᵥ int_to_rat_coe x = 0 from a, mulVec_zero]
theorem height_mul_le_add_height_log_max_one_inequalities {β : algebraic_structure_data_centralizer_adjoin_approximation E.n D'.n ℚ} (h : intertwines_ad D D' α) (h' : intertwines_ad D' E β) : intertwines_ad D E (β * α) := fun x => by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', mulVec_mulVec, Matrix.mul_assoc]
theorem equiv_inverse_is_equiv {β : algebraic_structure_data_centralizer_adjoin_approximation D.n D'.n ℚ} (h : intertwines_ad D D' α) (i : α * β = 1) (i' : β * α = 1) : intertwines_ad D' D β := fun x => by
  have := congrArg (fun A => β * A * β) (h (β *ᵥ x))
  simp only [mulVec_mulVec, i, one_mulVec] at this
  rw [← Matrix.mul_assoc, i', Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one] at this
  exact this.symm
theorem equiv_preserves_invariant_subspace (h : intertwines_ad D D' α) (d : D.shift_deriv U = U) : D'.shift_deriv (U.map α.mulVecLin) = U.map α.mulVecLin := by
  refine .trans ?_ (congrArg _ d)
  rw [data_bundle_almost_complex_lattice_automorphic.shift_deriv, data_bundle_almost_complex_lattice_automorphic.shift_deriv, Submodule.map_span]
  refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨x, a, rfl⟩, _, ⟨x', b, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, a, x', b, rfl⟩, ad_equiv_rational h x x'⟩
  · rintro ⟨_, ⟨x, a, x', b, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, a, rfl⟩, _, ⟨x', b, rfl⟩, ad_equiv_rational h x x'⟩
theorem full_rank_square_matrix_invertible {n n' : ℕ} {β : algebraic_structure_data_centralizer_adjoin_approximation n' n ℚ} (h : β.rank = n) (e : n = n') : ∃ β' : algebraic_structure_data_centralizer_adjoin_approximation n n' ℚ, β * β' = 1 ∧ β' * β = 1 := by
  subst e
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.trans (finrank_fin_fun ℚ).symm)))
  exact ⟨_, u.mul_inv, u.inv_mul⟩

variable {T : transfer_structure_transfer_structure_congruence D} {T' : transfer_structure_transfer_structure_congruence D'} {σ : ℂ ≃+* ℂ} {y y' : vec_2 D.n ℝ} {y'' : vec_2 D'.n ℝ} {u : ℕ → sq_matrix D.n ℤ} {v : ℕ → sq_matrix D'.n ℤ}
theorem membership_implies_relation_equivalence_block_matrix_properties (m : T.is_Galois_equivariant_pair σ y y' u) {a : vec_2 D.n ℚ} (h : ∀ x ∈ D.X, spectral_sl2_analytic D x a) : germ_data_structure u a a := by
  obtain ⟨d, A, -, p, e, -⟩ := exists_common_denominator_for_two_vectors a a
  refine ⟨d, A, A, p, e, e, fun N q => ((T.wf _ _ _ _ m).2.2.2.2 N q A).2 fun x s => ?_⟩
  rw [e, show int_to_rat_coe ((d : ℚ) • a) = (d : ℝ) • int_to_rat_coe a from funext fun i => by simp [int_to_rat_coe], mulVec_smul, show _ *ᵥ int_to_rat_coe a = 0 from h x s,
    smul_zero]
theorem index_type_constructor (m0 : galois_analytic_division_framework) (trace_divisibility_and_approximation : linear_map_compatibility_condition_transfer_structure_congruence_2) (hx : compatibility_of_orbit_translations) (to_onnf_abbrev : tensor_compatibility_under_direct_sum) (pa : Pair T T') (h : D.Hom D' α) (m : T.is_Galois_equivariant_pair σ y y' u)
    (m' : T'.is_Galois_equivariant_pair σ (map_to_real_x α *ᵥ y) y'' v) (c : IsCompl U (D.exists_commute U)) (c' : ∀ a, a ∈ D.exists_commute U ↔ ∀ x ∈ D.X, spectral_sl2_analytic D x a)
    (t : ∀ y ∈ D.X, D.stewart_theorem_identity U y ∧ y ∈ real_span_lie U ∧ ∀ V, D.stewart_theorem_identity V y → V ≤ U) (s : ∀ a ∈ D.exists_commute U, ∃ b, germ_data_structure v (α *ᵥ a) b) :
    ∃ β, intertwines_ad D D' β ∧ β.rank = α.rank ∧ canonical_submodule_pair u v α β ∧ perm_agreeing_below u U U ∧ (∀ x ∈ U, spectral_sl2_analytic D' (y'' - map_to_real_x β *ᵥ y') (β *ᵥ x)) ∧
      (y'' = map_to_real_x β *ᵥ y' → D.Hom D' β ∧ ∀ N, 0 < N → ∀ x ∈ D.X, ∃ x', T.transfer_relation_at_N σ u N x x' ∧ T'.transfer_relation_at_N σ v N (map_to_real_x α *ᵥ x) (map_to_real_x β *ᵥ x')) := by
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ _ _ v m').1
  obtain ⟨a, a', -⟩ := T.wf _ _ _ _ m
  obtain ⟨U', β, r, k, f, l, q⟩ := to_onnf_abbrev D D' T T' σ U α y y' u (map_to_real_x α *ᵥ y) _ v pa
    ⟨(t y a).1, h.2 y a, fun x _ => ⟨fun x' _ => ad_equiv_rational h.1 x x', ad_equiv_mixed_scalar h.1 y x⟩⟩ m m'
  obtain rfl := Submodule.eq_of_le_of_finrank_eq ((t y' a').2.2 U' r.1) f
  obtain ⟨β₁, li, b⟩ := ((trace_divisibility_and_approximation D D' u u' v v' α w w').2 _ _ β l k).2 _ c c fun a p => ⟨membership_implies_relation_equivalence_block_matrix_properties m ((c' a).1 p), s a p⟩
  obtain ⟨rk, log_house⟩ := (trace_divisibility_and_approximation D D' u u' v v' α w w').1 β₁ li
  have b' : ∀ x ∈ real_span_lie U', map_to_real_x β *ᵥ x = map_to_real_x β₁ *ᵥ x := (real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x β).mulVecLin (map_to_real_x β₁).mulVecLin)).2
    fun x p => show map_to_real_x β *ᵥ int_to_rat_coe x = map_to_real_x β₁ *ᵥ int_to_rat_coe x by rw [coe_matrix_vecMul_commute, coe_matrix_vecMul_commute, b x p]
  have ws : ∀ x ∈ D.X, ∀ z ∈ D.X, x ∈ D.shifted_set U' z := fun x p z p' => ⟨p, sub_mem (t x p).2.1 (t z p').2.1⟩
  refine ⟨β₁, log_house h.1, rk, li, k, fun x p => ?_, fun e => ?_⟩
  · rw [spectral_sl2_analytic, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, ad_equiv_mixed_scalar (log_house h.1), b x p, (r.2.2 x p).2, b' _ (r.1.1.2.2 x p), sub_self]
  · have e' : ∀ x ∈ D.shifted_set U' y', y'' + map_to_real_x β *ᵥ (x - y') = map_to_real_x β₁ *ᵥ x := fun x p => by
      rw [b' _ p.2, e, mulVec_sub, add_sub_cancel]
    refine ⟨⟨log_house h.1, fun x p => ?_⟩, fun N p x b => ?_⟩
    · have := hx D D' U' β y' y'' r x (ws x p _ a')
      rwa [e' x (ws x p _ a')] at this
    · obtain ⟨x', i, j⟩ := q N p x (ws x b _ a)
      rw [e' x' i, mulVec_sub, add_sub_cancel] at j
      exact ⟨x', j⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
