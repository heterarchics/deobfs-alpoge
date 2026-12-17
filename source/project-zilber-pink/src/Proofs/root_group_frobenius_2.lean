import Proofs.root_group_unit_factorization
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R] {Λ : lie_algebra_basis_structure l} {A : Subring R} {Ψ ker_cod_restrict : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : sq_matrix n R}

theorem weight_dot_product_induction (ν : Fin l → ℤ) {P : Fin n → Prop} (h : ∀ a, (∀ s, H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν → P s) → P a) (a) : P a := by
  by_contra f
  obtain ⟨b, p, q⟩ := Set.exists_min_image {a | ¬P a} (fun a => H.wt a ⬝ᵥ ν) (Set.toFinite _) ⟨a, f⟩
  exact p (h b fun s r => by_contra fun z => r.not_ge (q s z))
theorem low_in_set_truncated_gauge_approximation_3 (hY : g ∈ approx_condition_A H R (tower_10_pow_100 Λ ν 0)) (e : ∀ a b, g a b ∈ A) {a b} (h : ∀ s, H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν → g' s b ∈ A) :
    (g * g') a b ∈ A := by
  rw [Matrix.mul_apply]
  refine sum_mem fun s _ => ?_
  by_cases f : H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν
  · exact mul_mem (e _ _) (h s f)
  · rw [hY a s fun z => f (by have := z.2; rw [sub_dotProduct] at this; omega), zero_mul]; exact zero_mem _
theorem identity_matrix_entries_in_A (a b) : (1 : sq_matrix n R) a b ∈ A := by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem graded_component_membership_root_group_frobenius (γ : hypothesis_structure_nonzero_weights H R) (h : g ∈ p_adic_field_data H Λ ⊤ ν) {a b} (f : H.wt a - H.wt b ∉ tower_10_pow_100 Λ ν 0) : g a b ∈ A := by
  rw [sub_eq_zero.1 (show g a b - (1 : sq_matrix n R) a b = 0 from ((graded_piece_characterization γ).1 h).2 a b f)]; exact identity_matrix_entries_in_A a b
theorem ad_matrix_entries_in_A {y : vec_2 n R} (h : ∀ i, y i ∈ A) (a b) : ad H.L R y a b ∈ A := by
  rw [almost_complex_lattice_automorphic.ad, Matrix.sum_apply]
  exact sum_mem fun i _ => mul_mem (h i) (intCast_mem A _)
theorem map_ad_map {R' : Type} [CommRing R'] (φ : R →+* R') (y : vec_2 n R) : φ.mapMatrix (ad H.L R y) = ad H.L R' fun i => φ (y i) := by
  ext a b; simp [almost_complex_lattice_automorphic.ad, Matrix.sum_apply]
theorem conj_one_eq_one (k) : digit_weighted_with_piecewise_gamma H (Pi.single k (1 : R)) = diagonal fun a => (H.wt a k : R) := by simp [digit_weighted_with_piecewise_gamma]
theorem exists_z_giving_weight_diagonal (γ : hypothesis_structure_nonzero_weights H R) (k) : ∃ z : vec_2 n R, (∀ i, H.wt i ≠ 0 → z i = 0) ∧ ad H.L R z = diagonal fun a => (H.wt a k : R) := by
  obtain ⟨z, hz⟩ := γ.ad_surjective (ad_commutes_with_diag (Pi.single k 1))
  exact ⟨z, fun i e => γ.support_function_set (S := {0}) (y := z) (hz ▸ diag_in_weight_zero_space _) e, by rw [← hz, conj_one_eq_one]⟩
theorem exists_z_in_A_giving_weight_diagonal (γ' : hypothesis_structure_nonzero_weights H A) (k) :
    ∃ z : vec_2 n R, (∀ i, z i ∈ A) ∧ (∀ i, H.wt i ≠ 0 → z i = 0) ∧ ad H.L R z = diagonal fun a => (H.wt a k : R) := by
  obtain ⟨z, integer_matrix_one, hz⟩ := exists_z_giving_weight_diagonal γ' k
  refine ⟨fun i => A.subtype (z i), fun i => (z i).2, fun i e => congrArg Subtype.val (integer_matrix_one i e), ?_⟩
  rw [← map_ad_map, hz, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  simp only [map_intCast]
theorem graded_hopf_algebra_structure.graded_element_entries_in_A (γ' : graded_hopf_algebra_structure H A) (hu : g ∈ p_adic_field_data H Λ ⊤ ν) (h : ∀ a b, H.wt b = 0 → g a b ∈ A) (a b) : g a b ∈ A := by
  have γ := (γ'.map A.subtype).tohypothesis_structure_nonzero_weights
  obtain ⟨p, q⟩ := (graded_piece_characterization γ).1 hu
  refine weight_dot_product_induction (H := H) ν (P := fun a => g a b ∈ A) (fun a ih => ?_) a
  by_cases f : H.wt a - H.wt b = 0
  · exact graded_component_membership_root_group_frobenius γ hu fun z => filtration_element_nonzero_algebraic_group_decomposition z f
  obtain ⟨k, hk⟩ := Function.ne_iff.1 f
  obtain ⟨r, r1, r2⟩ := unit_has_inverse_in_subring (γ'.sep a b k hk)
  obtain ⟨z, integer_matrix_one, total_scale, hz⟩ := exists_z_in_A_giving_weight_diagonal γ'.tohypothesis_structure_nonzero_weights k
  have y0_in_domain_X : ∀ i, ((g - 1) *ᵥ z) i = ∑ s, (g - 1) i s * z s := fun _ => rfl
  have one_le_y_x : ∀ i, H.wt i ∉ tower_10_pow_100 Λ ν 0 → ((g - 1) *ᵥ z) i = 0 := fun i e => by
    rw [y0_in_domain_X]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases c : H.wt s = 0
    · rw [q i s (by rwa [c, sub_zero]), zero_mul]
    · rw [total_scale s c, mul_zero]
  have y2 : ∀ i, ((g - 1) *ᵥ z) i ∈ A := fun i => by
    rw [y0_in_domain_X]
    refine sum_mem fun s _ => ?_
    by_cases c : H.wt s = 0
    · rw [Matrix.sub_apply]; exact mul_mem (sub_mem (h i s c) (identity_matrix_entries_in_A i s)) (integer_matrix_one s)
    · rw [total_scale s c, mul_zero]; exact zero_mem _
  have y := low_in_set_truncated_gauge_approximation_3 (ad_vanishing_in_weight_support one_le_y_x) (ad_matrix_entries_in_A y2) ih
  rw [sub_mulVec, one_mulVec, ad_subtractive_simultaneous_diagonalization_lie, sub_mul, ← p, hz, Matrix.sub_apply, mul_diagonal, diagonal_mul] at y
  rw [SubringClass.coe_intCast, Int.cast_sub] at r2
  convert neg_mem (mul_mem r1 y) using 1
  linear_combination (-g a b) * r2
theorem T_H_A_commutative (h : g ∈ T H A) (h' : g' ∈ T H A) : g * g' = g' * g := by
  obtain ⟨u, -, rfl⟩ := mem_torus_iff_diagonal.1 h
  obtain ⟨v, -, rfl⟩ := mem_torus_iff_diagonal.1 h'
  rw [diagonal_mul_2, diagonal_mul_2, mul_comm]
theorem graded_hopf_algebra_structure.conjugation_preserves_graded_membership (γ' : graded_hopf_algebra_structure H A) {δ : Rˣ} (hd : δ.1 ∈ A) {e : Fin l → Rˣ} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ A, b * (diagonal_torus_element_root_group_frobenius H e i i - 1) = δ)
    (hg : g ∈ p_adic_field_data H Λ ⊤ ν) (hz : g' ∈ p_adic_field_data H Λ A ν) (f : diagonal_torus_element_root_group_frobenius H e * g = g' * g * diagonal_torus_element_root_group_frobenius H e) : H.nat_poly_bound_growth_bound_predicates ν δ * g * H.nat_poly_bound_growth_bound_predicates (-ν) δ ∈ p_adic_field_data H Λ A ν := by
  have γ := (γ'.map A.subtype).tohypothesis_structure_nonzero_weights
  obtain ⟨v, v1, v2⟩ := T_conjugates_U (mem_T ν δ) hg
  have pi := mul_inverse_eq_one (H := H) ν δ
  rw [v2, mul_assoc, pi, mul_one]
  have q := ((graded_piece_characterization γ).1 (subset_ring_inclusion hz)).2
  obtain ⟨Y, one_le_y_x, y2, h_zero_set_cover⟩ : ∃ Y ∈ approx_condition_A H R (tower_10_pow_100 Λ ν 0), (∀ a b, Y a b ∈ A) ∧ H.nat_poly_bound_growth_bound_predicates ν δ * g' = (1 + δ.1 • Y) * H.nat_poly_bound_growth_bound_predicates ν δ := by
    refine ⟨of fun a b => (δ ^ ((H.wt a - H.wt b) ⬝ᵥ ν - 1)).1 * (g' - 1) a b, fun a b c => by rw [of_apply, q a b c, mul_zero],
      fun a b => ?_, ?_⟩
    · rw [of_apply]
      by_cases c : H.wt a - H.wt b ∈ tower_10_pow_100 Λ ν 0
      · exact mul_mem (uniformizer_power_in_A hd (by have := c.2; omega)) (sub_mem (G_entries_in_A γ'.two (mem_G_of_mem_G_prime hz) a b) (identity_matrix_entries_in_A a b))
      · rw [q a b c, mul_zero]; exact zero_mem _
    · rw [add_mul, one_mul, ← sub_eq_iff_eq_add', ← mul_sub_one]
      ext a b
      rw [graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply, smul_eq_mul,
        show H.wt a ⬝ᵥ ν = 1 + ((H.wt a - H.wt b) ⬝ᵥ ν - 1) + H.wt b ⬝ᵥ ν by rw [sub_dotProduct]; ring, _root_.zpow_add, _root_.zpow_add,
        _root_.zpow_one, Units.val_mul, Units.val_mul]
      ring
  have c := T_H_A_commutative (mem_T (H := H) ν δ) (diagonal_in_full_torus e)
  have k : diagonal_torus_element_root_group_frobenius H e * v = (1 + δ.1 • Y) * v * diagonal_torus_element_root_group_frobenius H e := by
    rw [← mul_one (diagonal_torus_element_root_group_frobenius H e * v), ← pi, ← mul_assoc, mul_assoc _ v, ← v2, ← mul_assoc, ← c, mul_assoc _ _ g, f, ← mul_assoc, ← mul_assoc,
      h_zero_set_cover, mul_assoc _ _ g, v2, ← mul_assoc, mul_assoc _ _ (diagonal_torus_element_root_group_frobenius H e), c, ← mul_assoc, mul_assoc _ (H.nat_poly_bound_growth_bound_predicates ν δ), pi, mul_one]
  refine membership_in_group_over_subring γ γ'.tohypothesis_structure_nonzero_weights v1 (γ'.graded_element_entries_in_A v1 fun a b hb => weight_dot_product_induction (H := H) ν (P := fun a => v a b ∈ A) (fun a ih => ?_) a)
  by_cases s : H.wt a - H.wt b ∈ tower_10_pow_100 Λ ν 0
  · rw [hb, sub_zero] at s
    obtain ⟨r, r1, r2⟩ := h a (filtration_element_nonzero_algebraic_group_decomposition s) s.1
    have := matrix_eq_entrywise k a b
    rw [diagonal_torus_element_root_group_frobenius, diagonal_apply_eq] at r2
    rw [diagonal_torus_element_root_group_frobenius, diagonal_mul, mul_diagonal, hb, prod_pow_units_at_zero_equals_one, Units.val_one, mul_one, add_mul, one_mul, smul_mul_assoc, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] at this
    convert mul_mem r1 (low_in_set_truncated_gauge_approximation_3 one_le_y_x y2 ih) using 1
    exact δ.isUnit.mul_left_cancel (by linear_combination r * this - v a b * r2)
  · exact graded_component_membership_root_group_frobenius γ v1 s

theorem conjugation_integrality_holds : conjugation_integrality := fun n l H σ => by
  obtain ⟨c, hc⟩ := graded_hopp_exists_for_large_factorial σ
  obtain ⟨c1, h1⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ 1).natAbs
  refine ⟨c + c1 + 1, by omega, fun Λ K _ O ok d hd η hη h g hg k hk f => ?_⟩
  have γ' := hc _ (by omega) _ ok.lift_mul_invariance
  have γ := (γ'.map O.toSubring.subtype).tohypothesis_structure_nonzero_weights
  by_cases d0 : d = 0
  · exact ⟨1, one_mem _, fun i j => by simp [d0]⟩
  obtain ⟨δ, rfl⟩ := isUnit_iff_ne_zero.2 d0
  obtain ⟨u, a1, t, a2, matrix_right_inverse, a3, rfl⟩ := γ'.Iwasawa_decomposition (all_ones_satisfies_weight_condition σ) hg
  obtain ⟨t', bound_iterated, k_leq_R_bound⟩ := T_has_inverses a2
  obtain ⟨u1, card_le_two_pow_T, block_matrix_assembly⟩ := T_conjugates_U bound_iterated a1
  obtain ⟨v, le_two_pow_T, poly_struct_invariance⟩ := U_has_inverses γ card_le_two_pow_T
  obtain ⟨k', p_adic_quotient_comp, h_bound_le_threshold⟩ := G_has_inverses γ a3
  obtain ⟨double_submodule_via_product, c2, abs_le_one_cases⟩ := T_conjugates_U hη card_le_two_pow_T
  have e1 : t' * (u * t * matrix_right_inverse) = u1 * matrix_right_inverse := by rw [← mul_assoc, ← mul_assoc, block_matrix_assembly, mul_assoc u1, mul_eq_one_comm.1 k_leq_R_bound, mul_one]
  have e2 : v * double_submodule_via_product * η = matrix_right_inverse * k * k' := by
    rw [mul_assoc, ← abs_le_one_cases, ← mul_one u1, ← h_bound_le_threshold, ← mul_assoc u1, ← e1, ← mul_assoc η, ← mul_assoc η, T_H_A_commutative hη bound_iterated, mul_assoc t', f,
      ← mul_assoc t', e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 poly_struct_invariance, one_mul]
  obtain ⟨z, integer_matrix_one, total_scale⟩ := U_has_inverses γ (γ'.factorization_membership (mul_mem le_two_pow_T c2) hη (e2 ▸ G_entries_in_A γ'.two (mul_mem (mul_mem a3 hk) p_adic_quotient_comp))).1
  obtain ⟨e, -, rfl⟩ := mem_torus_iff_diagonal.1 hη
  have p1 := γ'.conjugation_preserves_graded_membership hd h le_two_pow_T integer_matrix_one (by
    rw [← mul_one (z * v * _), ← poly_struct_invariance, ← mul_assoc, mul_assoc _ _ u1, abs_le_one_cases, ← mul_assoc, mul_assoc z, mul_eq_one_comm.1 total_scale, one_mul])
  obtain ⟨v', p2, two_pow_le_ack_three⟩ := U_has_inverses γ p1
  have pi := mul_inverse_eq_one (H := H) 1 δ
  have g_inverse_lipschitz : H.nat_poly_bound_growth_bound_predicates 1 δ * t' * (u * t * matrix_right_inverse) = v' * H.nat_poly_bound_growth_bound_predicates 1 δ * matrix_right_inverse := by
    rw [mul_assoc, e1, ← mul_assoc, ← one_mul (H.nat_poly_bound_growth_bound_predicates 1 δ * u1), ← mul_eq_one_comm.1 two_pow_le_ack_three, mul_assoc v', mul_assoc _ (H.nat_poly_bound_growth_bound_predicates (-1) δ),
      ← mul_assoc (H.nat_poly_bound_growth_bound_predicates (-1) δ), mul_eq_one_comm.1 pi, one_mul, mul_assoc _ v, mul_eq_one_comm.1 poly_struct_invariance, mul_one]
  have q : ∀ {A B : sq_matrix n K} (ν), (∀ a, (H.wt a ⬝ᵥ ν).natAbs ≤ c1) → A ∈ G H Λ O.toSubring → B ∈ G H Λ O.toSubring → ∀ i j,
      δ.1 ^ (c + c1 + 1) * (A * H.nat_poly_bound_growth_bound_predicates ν δ * B) i j ∈ O := fun ν r a b i j => by
    have := matrix_mul_subring (matrix_mul_subring (G_entries_in_A γ'.two a) (g' := δ.1 ^ (c + c1 + 1) • H.nat_poly_bound_growth_bound_predicates ν δ) fun s t => by
      rw [Matrix.smul_apply, graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add]
        exact uniformizer_power_in_A hd (by have := r s; omega)
      · rw [mul_zero]; exact zero_mem _) (G_entries_in_A γ'.two b) i j
    rwa [mul_smul_comm, smul_mul_assoc] at this
  refine ⟨_, mul_mem (mem_T 1 δ) bound_iterated, fun i j => ?_⟩
  rw [g_inverse_lipschitz, inv_eq_right_inv (product_of_inverses (product_of_inverses (mul_eq_one_comm.1 two_pow_le_ack_three) pi) h_bound_le_threshold), ← mul_assoc k']
  exact ⟨q 1 h1 (mem_G_of_mem_G_prime p2) a3 i j, q (-1) (fun a => by rw [dotProduct_neg, Int.natAbs_neg]; exact h1 a) p_adic_quotient_comp (mem_G_of_mem_G_prime p1) i j⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
