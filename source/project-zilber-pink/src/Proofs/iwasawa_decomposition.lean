import Proofs.frobenius_stabilizing_elements
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R] {Λ : lie_algebra_basis_structure l} {A : Subring R} {Ψ ker_cod_restrict : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : sq_matrix n R}

theorem invertibility_preserved_under_submatrix {M : sq_matrix n A} (h : parabolic_automorphism_structure H.L (A.subtype.mapMatrix M)) : parabolic_automorphism_structure H.L M := fun y => Matrix.ext fun a b => Subtype.ext (by
  have := matrix_eq_entrywise (h fun i => (y i : R)) a b
  simpa [Matrix.mul_apply, almost_complex_lattice_automorphic.ad, Matrix.sum_apply, mulVec, dotProduct] using this)
theorem membership_in_group_over_subring (γ : hypothesis_structure_nonzero_weights H R) (γ' : hypothesis_structure_nonzero_weights H A) (h : g ∈ p_adic_field_data H Λ ⊤ ν) (e : ∀ a b, g a b ∈ A) : g ∈ p_adic_field_data H Λ A ν := by
  obtain ⟨M, rfl⟩ : ∃ M : sq_matrix n A, g = A.subtype.mapMatrix M := ⟨of fun a b => ⟨g a b, e a b⟩, rfl⟩
  obtain ⟨h1, h2⟩ := (graded_piece_characterization γ).1 h
  refine (U_map_subring_top A γ'.two _).le ⟨M, (graded_piece_characterization γ').2 ⟨invertibility_preserved_under_submatrix h1, fun a b f => Subtype.ext ?_⟩, rfl⟩
  have := h2 a b f
  rwa [← map_one A.subtype.mapMatrix, ← map_sub] at this
theorem diagonal_entries_are_one (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ p_adic_field_data H Λ ⊤ ν) (a) : g a a = 1 := by
  simpa [good_pair_structure_good_pair_approximation] using matrix_eq_entrywise (good_pair_conjugation_idempotent γ h (H.wt a)) a a
theorem matrix_mul_subring (h : ∀ a b, g a b ∈ A) (h' : ∀ a b, g' a b ∈ A) (a b) : (g * g') a b ∈ A := by
  rw [Matrix.mul_apply]; exact sum_mem fun s _ => mul_mem (h _ _) (h' _ _)
theorem graded_hopf_algebra_structure.factorization_membership (γ' : graded_hopf_algebra_structure H A) {u t : sq_matrix n R} (hu : u ∈ p_adic_field_data H Λ ⊤ ν) (ht : t ∈ T H ⊤) (e : ∀ a b, (u * t) a b ∈ A) :
    u ∈ p_adic_field_data H Λ A ν ∧ t ∈ T H A := by
  have γ := γ'.map A.subtype
  obtain ⟨v, -, rfl⟩ := mem_torus_iff_diagonal.1 ht
  have h1 : diagonal_torus_element_root_group_frobenius H v ∈ T H A := γ.tor (diagonal_is_weyl_group_element v) (diagonal_inv v) (diagonal_mem (Set.mem_singleton _) _) fun i => by
    simpa [diagonal_torus_element_root_group_frobenius, diagonal_entries_are_one γ.tohypothesis_structure_nonzero_weights hu] using e i i
  obtain ⟨t', t1, t2⟩ := T_has_inverses h1
  refine ⟨membership_in_group_over_subring γ.tohypothesis_structure_nonzero_weights γ'.tohypothesis_structure_nonzero_weights hu fun a b => ?_, h1⟩
  rw [← mul_one u, ← t2, ← mul_assoc]
  exact matrix_mul_subring e (G_entries_in_A γ'.two (torus_in_group_G (Λ := Λ) t1)) a b
theorem unit_has_inverse_in_subring {z : A} (h : IsUnit z) : ∃ r ∈ A, (z : R) * r = 1 :=
  let ⟨r, hr⟩ := h.exists_right_inv; ⟨r, r.2, by simpa using congrArg Subtype.val hr⟩
section
variable {K : Type} [Field K] {O : ValuationSubring K} (γ' : graded_hopf_algebra_structure H O.toSubring) {g : sq_matrix n K}
include γ'
theorem graded_hopf_algebra_structure.swap_parity_below_bound (hi : H.wt i ≠ 0) (matrix_right_inverse : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) (a : Kˣ) (ha : a.1 ∉ O) :
    ∃ m ρ b, weight_pair_condition H i j m ρ ∧ ∃ k ∈ G H Λ O.toSubring, x H i a.1 = x H j b * H.nat_poly_bound_growth_bound_predicates ρ a * k := by
  have γ := γ'.map O.toSubring.subtype
  have inverse_map_roundtrip : a⁻¹.1 ∈ O.toSubring := by rw [Units.val_inv_eq_inv_val]; exact (O.mem_or_inv_mem a.1).resolve_left ha
  have hj := wt_sum_zero_ne_zero e hi
  obtain ⟨m, ν, c, hm⟩ := γ'.matrix_block_embedding i j hi e
  obtain ⟨r, r1, r2⟩ := unit_has_inverse_in_subring hm
  rw [SubringClass.coe_intCast] at r2
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ : ∃ b ∈ O.toSubring, 2 * a.1 = 2 + m * a.1 * b := ⟨2 * (1 - a⁻¹.1) * r,
    mul_mem (mul_mem (ofNat_mem _ 2) (sub_mem (one_mem _) inverse_map_roundtrip)) r1, by
      linear_combination (-2 * a.1 * (1 - a⁻¹.1)) * r2 + 2 * a.mul_inv⟩
  have := c.one_2 γ.tohypothesis_structure_nonzero_weights (IsUnit.of_mul_eq_one r r2) a.1 b a k_leq_R_bound
  rw [a.mul_inv] at this
  refine ⟨m, ν, b * a⁻¹.1, c, _, mul_mem (root_elem_in_group_G hi matrix_right_inverse (one_mem _)) (root_elem_in_group_G hj (wt_sum_zero_mem_of_mem e matrix_right_inverse) (neg_mem bound_iterated)), ?_⟩
  rw [← mul_assoc, ← this, mul_assoc, x_mul_neg_x_eq_one γ.tohypothesis_structure_nonzero_weights hj, mul_one]
theorem graded_hopf_algebra_structure.Iwasawa_decomposition (hμ : PerfectoidData H Λ μ) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ p_adic_field_data H Λ ⊤ μ, ∃ t ∈ T H ⊤, ∃ k ∈ G H Λ O.toSubring, g = u * t * k := by
  have γ := γ'.map O.toSubring.subtype
  have := diophantine_union γ.tohypothesis_structure_nonzero_weights γ.constant_direction_field (Z := {z | ∃ t, ∃ k ∈ G H Λ O.toSubring, z = diagonal_torus_element_root_group_frobenius H t * k}) ?_ hμ
    ⟨1, 1, one_mem _, by rw [diagonal_one_root_group_frobenius, one_mul]⟩ (by rintro t _ ⟨s, k, b, rfl⟩; exact ⟨t * s, k, b, by rw [← mul_assoc, diagonal_mul_2]⟩) hg
  · obtain ⟨u, a, _, ⟨t, k, b, rfl⟩, e⟩ := this
    exact ⟨u, a, _, diagonal_in_full_torus t, k, b, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi matrix_right_inverse e a _ ⟨t, k, hk, rfl⟩
  rw [← mul_assoc, root_elem_times_diagonal]
  generalize (prod_pow_units t (H.wt i))⁻¹.1 * a = a
  by_cases ha : a ∈ O
  · exact ⟨0, _, ⟨t, _, mul_mem (root_elem_in_group_G hi matrix_right_inverse (show a ∈ O.toSubring from ha)) hk, rfl⟩, by rw [x_at_zero_is_one, one_mul, mul_assoc]⟩
  obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => ha (z ▸ zero_mem O)
  obtain ⟨m, ρ, b, -, k', matrix_left_inverse, f⟩ := γ'.swap_parity_below_bound hi matrix_right_inverse e a ha
  refine ⟨prod_pow_units t (H.wt j) * b, _, ⟨t * fun s => a ^ ρ s, _, mul_mem matrix_left_inverse hk, rfl⟩, ?_⟩
  rw [← diagonal_mul_2, mul_assoc (diagonal_torus_element_root_group_frobenius H t) (diagonal_torus_element_root_group_frobenius H _), ← mul_assoc (x H j _), ← diagonal_conjugates_root_elem, f, diagonal_of_coroot]
  simp only [mul_assoc]
theorem graded_hopf_algebra_structure.int (hg : g ∈ G H Λ ⊤) (h : ∀ a b, g a b ∈ O) : g ∈ G H Λ O.toSubring := by
  obtain ⟨u, a, t, b, k, d, rfl⟩ := γ'.Iwasawa_decomposition (all_ones_satisfies_weight_condition γ'.constant_direction_field) hg
  obtain ⟨k', matrix_right_inverse, matrix_left_inverse⟩ := G_has_inverses (γ'.map O.toSubring.subtype).tohypothesis_structure_nonzero_weights d
  obtain ⟨p, q⟩ := γ'.factorization_membership a b fun s r => by
    rw [← mul_one (u * t), ← matrix_left_inverse, ← mul_assoc]
    exact matrix_mul_subring h (G_entries_in_A γ'.two matrix_right_inverse) s r
  exact mul_mem (mul_mem (mem_G_of_mem_G_prime p) (torus_in_group_G q)) d
end

theorem valuation_ring_decomposition_base : valuation_ring_Iwasawa_decomposition := fun n l H σ => by
  obtain ⟨c, hc⟩ := graded_hopp_exists_for_large_factorial σ
  refine ⟨c + 1, by omega, fun Λ K _ O ok g hg => ?_⟩
  have γ' := hc _ (by omega) _ ok.lift_mul_invariance
  exact ⟨γ'.int hg, γ'.Iwasawa_decomposition (all_ones_satisfies_weight_condition σ) hg⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
