import Proofs.lie_algebra_orthogonal_complement

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
open Matrix Complex Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.LT
open matrix_determinant_diophantine_approximation (map_ofReal_formula)

section
variable {l m n B B' : ℕ} {ψ ψ' : algebraic_structure_data_centralizer_adjoin_approximation m n ℂ}
def integrally_bounded (B : ℕ) (ψ : algebraic_structure_data_centralizer_adjoin_approximation m n ℂ) : Prop := ∃ N, 0 < N ∧ N ≤ B ∧ ∀ i j, IsIntegral ℤ (N * ψ i j)
theorem aeval_z_is_integral (z : ℤ) : IsIntegral ℤ (z : ℂ) := isIntegral_algebraMap
theorem integrally_bounded.le (h : integrally_bounded B ψ) (k : B ≤ B') : integrally_bounded B' ψ := h.imp fun _ u => ⟨u.1, u.2.1.trans k, u.2.2⟩
theorem integrally_bounded.transpose_2 (h : integrally_bounded B ψ) : integrally_bounded B ψᵀ := h.imp fun _ u => ⟨u.1, u.2.1, fun i j => u.2.2 j i⟩
theorem integrally_bounded.mul {χ : algebraic_structure_data_centralizer_adjoin_approximation n l ℂ} : integrally_bounded B ψ → integrally_bounded B' χ → integrally_bounded (B * B') (ψ * χ) := fun ⟨N, a, b, c⟩ ⟨N', a', b', c'⟩ =>
  ⟨N * N', Nat.mul_pos a a', Nat.mul_le_mul b b', fun i j => by
    rw [mul_apply, Finset.mul_sum]
    exact IsIntegral.sum _ fun k _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact (c i k).mul (c' k j)⟩
theorem int_matrix_integrally_bounded (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) : integrally_bounded 1 (A.map Int.cast) := ⟨1, one_pos, le_rfl, fun i j => by simpa using aeval_z_is_integral (A i j)⟩
theorem zero_matrix_integrally_bounded : integrally_bounded 1 (0 : algebraic_structure_data_centralizer_adjoin_approximation m n ℂ) := ⟨1, one_pos, le_rfl, fun i j => by simpa using isIntegral_zero⟩
theorem sum_2 {κ : Type} {s : Finset κ} {f : κ → algebraic_structure_data_centralizer_adjoin_approximation m n ℂ} (h : ∀ i ∈ s, integrally_bounded B (f i)) (b : 0 < B) (c : s.card ≤ l) :
    integrally_bounded (B ^ l) (∑ i ∈ s, f i) := by
  choose! N a1 a2 a3 using h
  refine ⟨∏ i ∈ s, N i, Finset.prod_pos a1, (Finset.prod_le_pow_card _ _ _ a2).trans (Nat.pow_le_pow_right b c), fun i j => ?_⟩
  rw [Matrix.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun k u => (Finset.dvd_prod_of_mem N u).elim fun c e => ?_
  rw [e, Nat.cast_mul, mul_right_comm]
  exact (a3 k u i j).mul (aeval_z_is_integral c)
theorem rational_matrix_integrally_bounded (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ) : ∃ B, integrally_bounded B (map_ofReal_formula A) := by
  obtain ⟨d, Z, -, p, e, -⟩ := exists_common_denominator_for_two_matrices A A
  exact ⟨d, d, p, le_rfl, fun i j => (show ((Z i j : ℤ) : ℂ) = d * (A i j : ℂ) by
    exact_mod_cast (show ((Z i j : ℤ) : ℚ) = d * A i j from congrFun₂ e i j)) ▸ aeval_z_is_integral _⟩
theorem integrally_bounded.bounded_div_instance (h : integrally_bounded B ψ') {a b : ℕ} (p : 0 < a) (e : (a : ℂ) • ψ = (b : ℂ) • ψ') : integrally_bounded (B * a) ψ := h.elim fun N u =>
  ⟨N * a, Nat.mul_pos u.1 p, Nat.mul_le_mul_right a u.2.1, fun i j => by
    rw [Nat.cast_mul, mul_assoc, show a * ψ i j = b * ψ' i j from congrFun₂ e i j, mul_left_comm]
    exact (aeval_z_is_integral b).mul (u.2.2 i j)⟩
end

variable {n n' : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac n'} {S : Submodule ℂ (vec_2 n ℂ)} {S' : Submodule ℂ (vec_2 n' ℂ)} {P : sq_matrix n ℂ}
  {e : sq_matrix n' ℂ} {A : algebraic_structure_data_centralizer_adjoin_approximation n' n ℂ}
theorem charpoly_roots_eigenvalues (M : sq_matrix n ℂ) (z : ℂ) : z ∈ M.charpoly.roots ↔ ∃ v ≠ 0, M *ᵥ v = z • v := by
  rw [Polynomial.mem_roots M.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, scalar_apply, diagonal_const_mulVec, sub_eq_zero, eq_comm]
theorem nat_exp_growth_bound (M : sq_matrix n ℂ) : M.charpoly.roots.card ≤ n :=
  (Polynomial.card_roots' _).trans_eq (M.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))
theorem sl2_weight_bound {x a b v : M.G L} (t : IsSl2Triple x a b) {k : ℤ} (d : v ≠ 0) (u : ⁅x, v⁆ = (k : ℂ) • v) : k < 2 * n := by
  classical
  refine lt_of_not_ge fun w => Nat.not_succ_le_self n ((Finset.card_range _).ge.trans ((Finset.card_le_card_of_injOn
    (fun i : ℕ => ((k - 2 * i : ℤ) : ℂ)) (fun i m => Multiset.mem_toFinset.2 ((charpoly_roots_eigenvalues (ad L ℂ x) _).2 ?_)) fun i _ j _ e => by
      have := Int.cast_injective e; omega).trans ((Multiset.toFinset_card_le _).trans (nat_exp_growth_bound _))))
  replace m : i < n + 1 := Finset.mem_range.1 m
  induction i with
  | zero => exact ⟨v, d, u.trans (congrArg (· • v) (by simp))⟩
  | succ i ih =>
    obtain ⟨y, y0_in_domain_X, one_le_y_x⟩ : ∃ y : M.G L, y ≠ 0 ∧ ⁅x, y⁆ = ((k - 2 * i : ℤ) : ℂ) • y := ih (by omega)
    refine ⟨(⁅b, y⁆ : M.G L), fun z => ?_, show ⁅x, ⁅b, y⁆⁆ = ((k - 2 * (i + 1 : ℕ) : ℤ) : ℂ) • ⁅b, y⁆ from ?_⟩
    · obtain ⟨c, h⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t.symm) (μ := -((k - 2 * i : ℤ) : ℂ))
        ⟨y0_in_domain_X, by rw [neg_lie, one_le_y_x, neg_smul], z⟩
      have : -(k - 2 * i) = (c : ℤ) := by exact_mod_cast h
      omega
    · rw [leibniz_lie, t.lie_lie_smul_f ℂ, one_le_y_x, neg_lie, smul_lie, lie_smul, ← neg_smul, ← add_smul]
      exact congrArg (· • _) (by push_cast; ring)
theorem three_way_shifted_sum {x a b : vec_2 n ℂ} (d : a ≠ 0) (h1 : commutator_x L a b = x) (h2 : commutator_x L x a = a + a) (h3 : commutator_x L x b = -(b + b)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (2 * n) ^ 2 ∧ fixed_subfield_def L x x = m := by
  have t : IsSl2Triple (L := M.G L) x a b := ⟨fun (z : x = 0) => d (by
    rwa [z, commutator_x, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, ← two_smul ℂ, eq_comm, smul_eq_zero_iff_right two_ne_zero] at h2), h1,
    h2.trans (two_nsmul a).symm, h3.trans (congrArg _ (two_nsmul b).symm)⟩
  have k : ∀ (z : ℂ) v, v ≠ 0 → ad L ℂ x *ᵥ v = z • v → ∃ j ≤ (2 * n) ^ 2, z ^ 2 = (j : ℕ) := fun z v v0 u => by
    obtain ⟨k, rfl⟩ := (M.le_one_of_le_enum (V := M.G L) t v0 u).1
    have := sl2_weight_bound t v0 u
    have := sl2_weight_bound t.symm (k := -k) v0 ((neg_lie _ _).trans ((congrArg _ u).trans (by
      rw [Int.cast_neg]; exact (neg_smul (k : ℂ) v).symm)))
    exact ⟨k.natAbs ^ 2, Nat.pow_le_pow_left (by omega) 2, by
      rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]⟩
  have k' : ∀ μ ∈ (ad L ℂ x * ad L ℂ x).charpoly.roots, ∃ j ≤ (2 * n) ^ 2, μ = (j : ℕ) := fun μ u => by
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq μ two_pos
    obtain ⟨v, v0, w⟩ := (charpoly_roots_eigenvalues _ _).1 u
    by_cases c : ad L ℂ x *ᵥ v + z • v = 0
    · exact neg_sq z ▸ k (-z) v v0 ((eq_neg_of_add_eq_zero_left c).trans (neg_smul z v).symm)
    · exact k z _ c (by rw [mulVec_add, mulVec_mulVec, w, mulVec_smul, smul_add, smul_smul, sq, add_comm])
  choose! j delta_x_expansion_sum delta_eq_difference using k'
  have u : (4 : ℂ) ∈ (ad L ℂ x * ad L ℂ x).charpoly.roots := (charpoly_roots_eigenvalues _ _).2 ⟨a, d, by
    rw [← mulVec_mulVec, show _ *ᵥ a = _ from h2, mulVec_add, show _ *ᵥ a = _ from h2]; module⟩
  refine ⟨_, (Nat.pos_of_ne_zero fun z => by simpa [z] using delta_eq_difference 4 u).trans_le (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem j u)),
    (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 delta_x_expansion_sum)).trans (Nat.mul_le_mul_right _ (by simpa using nat_exp_growth_bound _)), ?_⟩
  rw [fixed_subfield_def, ad_trace_bilinear_form, trace_eq_sum_roots_charpoly, Nat.cast_multiset_sum, Multiset.map_map]
  exact congrArg _ ((Multiset.map_id _).symm.trans (Multiset.map_congr rfl delta_eq_difference))
theorem idempotent_projection_properties.so3_basis (h : idempotent_projection_properties L S P) (s : bounded_sum_inductive L S) : ∃ x a b, P *ᵥ x = x ∧ P *ᵥ a = a ∧ a ≠ 0 ∧ commutator_x L a b = x ∧ commutator_x L x a = a + a ∧
    commutator_x L x b = -(b + b) := by
  obtain ⟨𝔤, _, _, _, _, j, p, delta_x_expansion_sum, delta_eq_difference, h_main_implication⟩ := h.p_adic_span_submodule s
  obtain ⟨_, c⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ 𝔤
  obtain ⟨r, ⟨b⟩⟩ := bounded_integer_basis_from_rational c
  obtain ⟨i⟩ : Nonempty (Fin r) := not_isEmpty_iff.1 fun _ => LieAlgebra.IsSimple.non_abelian ℂ (L := 𝔤) ⟨fun x y => by
    simpa [Set.range_eq_empty] using b.span_ef.ge (LieSubalgebra.mem_top ⁅x, y⁆)⟩
  have t := b.sl2 i
  exact ⟨j (b.h i), j (b.e i), j (b.f i), by rw [← delta_eq_difference, delta_x_expansion_sum], by rw [← delta_eq_difference, delta_x_expansion_sum], fun z => t.e_ne_zero (by rw [← delta_x_expansion_sum (b.e i), z, map_zero]),
    by rw [← h_main_implication, t.2], by rw [← h_main_implication, t.3, two_nsmul, map_add], by rw [← h_main_implication, t.4, two_nsmul, map_neg, map_add]⟩
theorem action_preserves_membership (s : bounded_sum_inductive L S) (s' : bounded_sum_inductive L' S') (h : idempotent_projection_properties L S P) (h' : idempotent_projection_properties L' S' e) (a1 : ∀ a b, A *ᵥ commutator_x L a b = commutator_x L' (A *ᵥ a) (A *ᵥ b))
    (a2 : ∀ a ∈ S, A *ᵥ a ∈ S') (a3 : ∀ b, ∃ a ∈ S, (e * A) *ᵥ a = e *ᵥ b) (d : e * A * P ≠ 0) {κ : sq_matrix n ℂ} {κ' : sq_matrix n' ℂ}
    (k : transpose_relation L ℂ * κ = 1) (k' : κ' * transpose_relation L' ℂ = 1) : (∀ a ∈ S, (e * A) *ᵥ a = (e * A) *ᵥ P *ᵥ a) ∧ ∃ g : algebraic_structure_data_centralizer_adjoin_approximation n n' ℂ, g * e = g ∧
      P * g = g ∧ g * (e * A * P) = P ∧ ∃ m m' : ℕ, 0 < m ∧ m ≤ n * (2 * n) ^ 2 ∧ (m : ℂ) • P = (m' : ℂ) • (g * κ' * (gᵀ * transpose_relation L ℂ)) := by
  have f1 : ∀ a ∈ S, ∀ b, (e * A) *ᵥ commutator_x L a b = commutator_x L' ((e * A) *ᵥ a) ((e * A) *ᵥ b) := fun a u b => by
    simp only [← mulVec_mulVec, a1, h'.hom s' (s'.sub _ (a2 a u))]
  have f2 : ∀ a, e *ᵥ (e * A) *ᵥ a = (e * A) *ᵥ a := fun a => by rw [← mulVec_mulVec, h'.exp_decay_factor]
  generalize e * A = f at a3 d f1 f2
  obtain ⟨v, v0⟩ : ∃ v, f *ᵥ P *ᵥ v ≠ 0 := not_forall.1 fun z => d (ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, z, zero_mulVec])
  have l_fixes_vector_c : ∀ b, P *ᵥ b = b → f *ᵥ b = 0 → b = 0 := fun b u w => by_contra fun z => v0 (h.min (LinearMap.ker f.mulVecLin)
    (fun a u b (w : f *ᵥ b = 0) _ => (f1 a u b).trans (by rw [w, commutator_x, mulVec_zero])) b w u z v)
  have bracket_mul_vec_commute_phi : ∀ w, ∃ b, f *ᵥ P *ᵥ b = e *ᵥ w := h'.min (LinearMap.range (f.mulVecLin.comp P.mulVecLin)) (fun a u _ ⟨b, w⟩ t =>
    (a3 a).elim fun c o => ⟨commutator_x L c b, show f *ᵥ P *ᵥ _ = _ by
      rw [h.special_perm_commutes_with_product s (s.sub c o.1), f1 c o.1, o.2, h'.multiplicative_action_instance s' (s'.sub a u) t, ← w]; rfl⟩) _ ⟨v, rfl⟩ (f2 _) v0
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ : ∃ g : algebraic_structure_data_centralizer_adjoin_approximation n n' ℂ, g * e = g ∧ P * g = g ∧ f * g = e := by
    choose r hr using fun i => bracket_mul_vec_commute_phi (Pi.single i 1)
    refine ⟨P * (of r)ᵀ * e, by rw [Matrix.mul_assoc, h'.id], by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.id], ?_⟩
    rw [← Matrix.mul_assoc, show f * (P * (of r)ᵀ) = e from ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one]; exact hr i, h'.id]
  have analytic_zeta_polynomial_dependence_result : g * (f * P) = P := ext_iff_mulVec.2 fun w => sub_eq_zero.1 (l_fixes_vector_c _ (by
    rw [mulVec_sub, h.exp_decay_factor, mulVec_mulVec, ← Matrix.mul_assoc, g2]) (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, eta2_over_eta3_cubed, ← mulVec_mulVec, ← mulVec_mulVec, f2, sub_self]))
  have t1 : ∀ a b, fixed_subfield_def L ((P * κ * (fᵀ * transpose_relation L' ℂ * f)) *ᵥ b) a = fixed_subfield_def L' (f *ᵥ b) (f *ᵥ P *ᵥ a) := fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.property_B_monotone_in_R, fixed_subfield_def, dot_product_symmetry, mulVec_mulVec _ (transpose_relation L ℂ), k, one_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dot_product_symmetry]
  obtain ⟨z, t2⟩ := h.commuting_operator_eigenvalue (P * κ * (fᵀ * transpose_relation L' ℂ * f)) fun b u => ⟨by
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, h.id], fun a w => s.ext fun c => by
      rw [t1, f1 a w, fixed_subfield_def, fixed_subfield_def, ad_skew_orthogonality, ad_skew_orthogonality, ← fixed_subfield_def, ← fixed_subfield_def, t1, ← commutator_x, ← commutator_x, h.special_perm_commutes_with_product s (s.sub a w), f1 a w]⟩
  have sum_bounded_by_next_growth : ∀ a b, fixed_subfield_def L' (f *ᵥ P *ᵥ b) (f *ᵥ P *ᵥ a) = z * fixed_subfield_def L (P *ᵥ b) a := fun a b => by
    rw [← t1, mulVec_mulVec, t2, smul_mulVec, fixed_subfield_def, smul_dotProduct, smul_eq_mul]
  have opaque_implication_3 : transpose_relation L' ℂ * (f * P) = z • (gᵀ * transpose_relation L ℂ) := Matrix.ext fun i j => by
    have := sum_bounded_by_next_growth (Pi.single j 1) (g *ᵥ Pi.single i 1)
    rw [mulVec_mulVec _ P, g2, mulVec_mulVec _ f, eta2_over_eta3_cubed, h'.property_B_monotone_in_R, f2, fixed_subfield_def, fixed_subfield_def, ← vecMul_transpose g, ← dotProduct_mulVec] at this
    simp only [mulVec_mulVec] at this
    simp only [single_dotProduct, one_mul, mulVec_single_one] at this
    exact this
  obtain ⟨x, a, b, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, n_is_positive_choice_cardinality_bounds, n_le_T_choice_cardinality_bounds_3⟩ := h.so3_basis s
  obtain ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := three_way_shifted_sum n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T n_is_positive_choice_cardinality_bounds n_le_T_choice_cardinality_bounds_3
  obtain ⟨m', -, -, galois_division_valuation⟩ := three_way_shifted_sum (L := L') (x := f *ᵥ x) (b := f *ᵥ b) (mt (l_fixes_vector_c a c0_prime_bound) n0_times_c0_cubed_bound) (by rw [← f1 a (c0_prime_bound ▸ h.le a), delta_le_v0_times_two_pow_T])
    (by rw [← f1 x (x1 ▸ h.le x), n_is_positive_choice_cardinality_bounds, mulVec_add]) (by rw [← f1 x (x1 ▸ h.le x), n_le_T_choice_cardinality_bounds_3, mulVec_neg, mulVec_add])
  refine ⟨fun a u => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (h'.bracket_orthogonal_fixed_implies_zero s' (f2 _) fun w t => (bracket_mul_vec_commute_phi w).elim fun c o => ?_)),
    g, g1, g2, analytic_zeta_polynomial_dependence_result, m, m', m1, double_poly_map, ?_⟩
  · rw [← t, ← o, ← f1 _ (h.le c), commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, ← commutator_x, h.multiplicative_action_instance s (s.sub a u) (h.exp_decay_factor c), sub_self, neg_zero, mulVec_zero]
  · have := sum_bounded_by_next_growth x x
    rw [x1, ad_J_is_idempotent_cubed, galois_division_valuation, mul_comm] at this
    rw [this, mul_smul, ← Matrix.mul_smul (g * κ'), ← opaque_implication_3, Matrix.mul_assoc g, ← Matrix.mul_assoc κ', k', Matrix.one_mul, analytic_zeta_polynomial_dependence_result]

variable {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {y : vec_2 D.n ℝ}
theorem mapMatrix_mul {a b c : ℕ} (A : algebraic_structure_data_centralizer_adjoin_approximation a b ℚ) (B : algebraic_structure_data_centralizer_adjoin_approximation b c ℚ) : map_ofReal_formula (A * B) = map_ofReal_formula A * map_ofReal_formula B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem det_coe_inv_mul_eq_one (D : data_bundle_almost_complex_lattice_automorphic) : transpose_relation D.L ℂ * map_ofReal_formula (transpose_relation D.L ℚ)⁻¹ = 1 := by
  rw [show transpose_relation D.L ℂ = map_ofReal_formula (transpose_relation D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← mapMatrix_mul,
    mul_nonsing_inv _ (M_nonsingular D.mem).isUnit]
  exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem vec_action_extension {m : ℕ} {A B : algebraic_structure_data_centralizer_adjoin_approximation m D.n ℂ} (h : ∀ a ∈ U, A *ᵥ rational_to_complex_matrix_embedding D.n a = B *ᵥ rational_to_complex_matrix_embedding D.n a) : ∀ a ∈ cons_bit U, A *ᵥ a = B *ᵥ a :=
  (span_le_iff (S := LinearMap.eqLocus A.mulVecLin B.mulVecLin)).2 h
theorem bounded_integer_bound (o : D.compatible_tau_lie U y) (s : bounded_sum_inductive D.L (cons_bit U)) {B : ℕ} (b : 0 < B) (h : ∀ P, idempotent_projection_properties D.L (cons_bit U) P → integrally_bounded B P) :
    ∃ N ≤ B ^ D.n, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N := by
  obtain ⟨T, t0, t1, t2⟩ := s.c_vertex_element
  obtain ⟨N, n1, shift_two, degree_triple⟩ := sum_2 (f := id) (fun P u => h P ((t1 P).1 u)) b t0
  refine ⟨N, shift_two, n1, fun a => ?_⟩
  obtain ⟨v, v1, v2⟩ := orthogonal_complement_projection U (fun _ => bounded_lattice_approximation.lie_module_property o) (cast_vec_int_to_rat a)
  have e1 : ∀ x ∈ cons_bit U, fixed_subfield_def D.L (rational_to_complex_matrix_embedding D.n (cast_vec_int_to_rat a - v)) x = 0 := fun x u => (toBilin'_apply' _ _ _).symm.trans
    ((span_le_iff (S := LinearMap.ker (toBilin' (transpose_relation D.L ℂ) _))).2 (fun c w => (toBilin'_apply' _ _ _).trans (by
      simpa [rational_to_complex_matrix_embedding, transpose_relation, mulVec, dotProduct] using congrArg (Rat.cast (K := ℂ)) (v2 c w))) u)
  have e2 : (∑ P ∈ T, id P) *ᵥ rational_to_complex_matrix_embedding D.n (cast_vec_int_to_rat a) = rational_to_complex_matrix_embedding D.n v := by
    rw [sum_mulVec, ← t2 _ (set_Q_membership v1)]
    exact Finset.sum_congr rfl fun P u => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (s.Q_to_B fun x => (((t1 P).1 u).property_B_monotone_in_R _ _).trans
      (map_sub (rational_to_complex_matrix_embedding D.n) _ _ ▸ e1 _ (((t1 P).1 u).le x))))
  have g_inverse_lipschitz : ∀ i, ∃ z : ℤ, (z : ℚ) = N * v i := fun i => IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_algHom_iff ((Algebra.ofId ℚ ℂ).restrictScalars ℤ) (algebraMap ℚ ℂ).injective).1
      (show IsIntegral ℤ (algebraMap ℚ ℂ (N * v i)) by
      rw [map_mul, map_natCast, show algebraMap ℚ ℂ (v i) = _ from (congrFun e2 i).symm, mulVec, dotProduct, Finset.mul_sum]
      exact IsIntegral.sum _ fun j _ => mul_assoc (N : ℂ) _ _ ▸ (degree_triple i j).mul ((congrArg _ (Rat.cast_intCast (α := ℂ) (a j))).mpr
        (aeval_z_is_integral (a j)))))
  choose z hz using g_inverse_lipschitz
  have eventually_property_c_at_top : cast_vec_int_to_rat z = (N : ℚ) • v := funext hz
  exact ⟨z, eventually_property_c_at_top ▸ U.smul_mem _ v1, fun x u => by rw [eventually_property_c_at_top, ← smul_sub, smul_dotProduct, v2 x u, smul_zero]⟩

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
