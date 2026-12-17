import Proofs.denominator_clearing_lifting
import Proofs.power_bound_determinant

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure.matrix_eigenvalue_lattice
open Matrix almost_complex_lattice_automorphic.L fast_growing_bounds_algebraic.K
open almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result hiding involutive_structure

theorem row_at_label {n : ℕ} (T : Set (vec_2 n ℤ)) (h : ∀ b : vec_2 n ℚ, (∀ t ∈ T, b ⬝ᵥ cast_vec_int_to_rat t = 0) → b = 0) : ∃ A : sq_matrix n ℤ, (∀ i, A i ∈ T) ∧ A.det ≠ 0 := by
  obtain ⟨s, a, e, i⟩ := exists_linearIndependent ℚ (cast_vec_int_to_rat '' T)
  have t : ⊤ ≤ Submodule.span ℚ (Set.range (Subtype.val : s → _)) := top_le_iff.2 (by_contra fun n => by
    obtain ⟨f, f_i_nonzero, l⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    rw [Subtype.range_val, e] at l
    refine f_i_nonzero ((Pi.basisFun ℚ _).ext (congrFun (h _ fun t m => Eq.trans ?_ (l (Submodule.subset_span ⟨t, m, rfl⟩)))))
    rw [← congrArg f ((Pi.basisFun ℚ _).sum_repr (cast_vec_int_to_rat t)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, mul_comm]; rfl)
  let ε := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk i t)
  choose A m k using fun j => a (ε j).2
  have u : IsUnit ((Int.castRingHom ℚ).mapMatrix (of A)) := linearIndependent_rows_iff_isUnit.1
    ((funext k : (fun j => cast_vec_int_to_rat (A j)) = _) ▸ i.comp ε ε.injective : LinearIndependent ℚ fun j => cast_vec_int_to_rat (A j))
  exact ⟨of A, m, fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero (by rw [← RingHom.map_det, z, map_zero])⟩
theorem property_from_element : fast_growing_bounds_algebraic.G.evaluation_range_property := fun D D' E e _ R f_preserves_bound l G x s n => by
  obtain ⟨a, la, ha⟩ := exists_c_le_A_one_with_power_bound f_preserves_bound l
  obtain ⟨S, s1, s2⟩ := ha.predicate_monotone_in_radius_v2 G x s
  have dt : ∀ u v t, transfer_structure_congruence.probability_x e u v ⬝ᵥ cast_vec_int_to_rat t = u ⬝ᵥ cast_vec_int_to_rat (t ∘ e ∘ .inl) + v ⬝ᵥ cast_vec_int_to_rat (t ∘ e ∘ .inr) := fun u v t =>
    (comp_equiv_symm_dotProduct ..).trans (Fintype.sum_sum_type _)
  obtain ⟨A, a1, a2⟩ := row_at_label ((· ∘ e ∘ .inr) '' S) fun v h => n v ((s2 _).2 fun t m => by
    rw [dt, zero_dotProduct, zero_add]; exact h _ ⟨t, m, rfl⟩)
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 a2, ?_, fun u v m => ?_⟩
  · have d := det_le (A := A) (abv := AbsoluteValue.abs) (x := (((x + 2) ^ a : ℕ) : ℤ)) fun i j => by
      obtain ⟨t, m, r⟩ := a1 i
      rw [← r]
      exact s1 t m _
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at d
    have c := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at c
    have : sc_reaches_class (sc_from_ack 0 (A_one_is f_preserves_bound)) D'.n 0 := ⟨le_trans (by omega) (lt_ack_right 6 R).le⟩
    have : sc_reaches_class (sc_from_ack 0 (A_one_is f_preserves_bound)) a 0 := ⟨la⟩
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) ((count_in_set _ (D'.n.factorial + a * D'.n) 99).trans (K_component_le_A_nine f_preserves_bound)))
    rw [pow_add, pow_mul]
    exact le_trans (by exact_mod_cast d) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  choose r hr using fun i => show ∃ r : ℤ, v ⬝ᵥ cast_vec_int_to_rat (A i) = r by
    obtain ⟨t, p, r⟩ := a1 i
    rw [← r]
    exact ⟨-(u ⬝ᵥ t ∘ e ∘ .inl), (eq_neg_of_add_eq_zero_right ((dt ..).symm.trans ((s2 _).1 m t p))).trans (by simp [dotProduct, cast_vec_int_to_rat])⟩
  have q := congrArg (fun B => (Int.castRingHom ℚ).mapMatrix B *ᵥ v) (adjugate_mul A)
  simp only [map_mul, map_zsmul, map_one, ← mulVec_mulVec, smul_mulVec, one_mulVec] at q
  rw [show (Int.castRingHom ℚ).mapMatrix A *ᵥ v = cast_vec_int_to_rat r from funext fun i => (dotProduct_comm ..).trans (hr i)] at q
  refine ⟨A.det.sign • A.adjugate *ᵥ r, ?_⟩
  rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_smul_eq_zsmul, mul_smul, ← q]
  exact funext fun i => by simp [cast_vec_int_to_rat, mulVec, dotProduct]

end almost_complex_lattice_automorphic.derivation_basis_structure.matrix_eigenvalue_lattice
