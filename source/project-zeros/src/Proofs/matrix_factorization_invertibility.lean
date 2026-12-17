module

public import Proofs.truncated_matrix_construction
public import Proofs.taylor_factor_bounds
public import Proofs.resultant_ring_map
public import Proofs.trunc_coeff_matrix
public import Proofs.companion_matrix_inverse
public import Proofs.pi_map_submodule_rank
public import Proofs.submodule_lattice_operations
public import Proofs.entropy_degree_bounds
public import Proofs.int_to_rat_matrix_map

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.matrix_factorization_invertibility

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

section epi_spec_lifting_property

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]

theorem matrix_factorization_from_kernel (K : Matrix m n ℚ) (T : Matrix p n ℚ)
    (h : ∀ x, K *ᵥ x = 0 → T *ᵥ x = 0) : ∃ H : Matrix p m ℚ, T = H * K := by
  have hle : LinearMap.ker (Matrix.toLin' K) ≤ LinearMap.ker (Matrix.toLin' T) := fun x hx => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
    exact h x hx
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
    ((LinearMap.ker (Matrix.toLin' K)).liftQ (Matrix.toLin' T) hle ∘ₗ
      (Matrix.toLin' K).quotKerEquivRange.symm.toLinearMap)
  refine ⟨LinearMap.toMatrix' ψ, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have hx := LinearMap.congr_fun hψ ⟨Matrix.toLin' K x, LinearMap.mem_range_self _ x⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at hx
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply, hx, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply]

end epi_spec_lifting_property

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem field_value_nonzero (v : Fin k) : F.eval_polynomial_at_node v ≠ 0 := by
  unfold labeled_edge_structure.eval_polynomial_at_node labeled_edge_structure.node_polynomial_product_step_function_and_node_energy
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hw).1 (F.inj h).symm

theorem left_inverse_exists_matrix_factorization_invertibility : ∃ L : Matrix (Fin (2 * F.pair_relation_def) × Fin k) (Fin (k * (2 * F.pair_relation_def))) ℚ,
    L * matrix_map_int_to_ring ℚ F.interpolation_matrix = 1 := by
  choose Q hQ using fun v => spectral_character_approximation.arithmetic_geometry_heights.rank_submodule_and_taylor_bounds.matrix_factorization_exists_rank_submodule_and_taylor_bounds F v
  refine ⟨Matrix.of fun lift_vec_to_O r => ((F.eval_polynomial_at_node lift_vec_to_O.2 : ℚ) ^ (2 * (2 * F.pair_relation_def)))⁻¹ * (Q lift_vec_to_O.2 lift_vec_to_O.1 r : ℚ), ?_⟩
  ext ⟨i, v⟩ ⟨j, w⟩
  have hd : ((F.eval_polynomial_at_node v : ℚ) ^ (2 * (2 * F.pair_relation_def))) ≠ 0 :=
    pow_ne_zero _ (Int.cast_ne_zero.mpr (field_value_nonzero F v))
  have h : ∑ r, (Q v i r : ℚ) * (F.interpolation_matrix r (j, w) : ℚ) =
      (F.eval_polynomial_at_node v : ℚ) ^ (2 * (2 * F.pair_relation_def)) * (if (j, w) = (i, v) then 1 else 0) := by
    have e1 : ∑ r, (Q v i r : ℚ) * (F.interpolation_matrix r (j, w) : ℚ) = (((Q v * F.interpolation_matrix) i (j, w) : ℤ) : ℚ) := by
      rw [Matrix.mul_apply]
      push_cast
      rfl
    rw [e1, hQ v]
    simp only [Matrix.smul_apply, ite_choice, smul_eq_mul]
    split_ifs <;> simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.of_apply]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, h, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  by_cases h_nilpotent : (j, w) = (i, v)
  · rw [if_pos h_nilpotent, if_pos h_nilpotent.symm]
  · rw [if_neg h_nilpotent, if_neg fun h' => h_nilpotent h'.symm]

def diagonal_power_matrix_matrix_factorization_invertibility (a : ℕ) : Matrix (Fin (2 * F.pair_relation_def) × Fin k) (Fin (2 * F.pair_relation_def) × Fin k) ℚ :=
  diagonal fun alg_hom_rename => (a : ℚ) ^ ((2 * F.pair_relation_def - alg_hom_rename.1 : ℕ) : ℤ)

theorem diag_power_right_inverse {a : ℕ} (ha : 1 ≤ a) : F.residual_half_max a * diagonal_power_matrix_matrix_factorization_invertibility F a = 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [labeled_edge_structure.residual_half_max, diagonal_power_matrix_matrix_factorization_invertibility, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext alg_hom_rename
  rw [← zpow_add₀ ha', neg_add_cancel, zpow_zero]

theorem diag_power_left_inverse {a : ℕ} (ha : 1 ≤ a) : diagonal_power_matrix_matrix_factorization_invertibility F a * F.residual_half_max a = 1 := by
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [labeled_edge_structure.residual_half_max, diagonal_power_matrix_matrix_factorization_invertibility, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext alg_hom_rename
  rw [← zpow_add₀ ha', add_neg_cancel, zpow_zero]

theorem diagonal_map_le_S (w : Fin (2 * F.pair_relation_def) × Fin k → ℚ) :
    (F.S.map (diagonal w) : A.M.Sub (Fin (2 * F.pair_relation_def) × Fin k)) ≤ F.S := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mp hy
  rw [labeled_edge_structure.S, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup] at hx ⊢
  intro v
  have hxv := hx v
  unfold reverse_window_sequence at hxv ⊢
  rw [matrix_step_filtration_foundations.pi_mem_iff_forall] at hxv ⊢
  intro j
  have e : (fun _ : Unit => base_tag_true A.M.W (diagonal w) x (j, v)) = w (j, v) • (fun _ : Unit => x (j, v)) := by
    funext _
    simp [mulVec_apply_x, diagonal_apply]
  exact e ▸ Submodule.smul_mem _ _ (hxv j)

theorem map_eq_S {a : ℕ} (ha : 1 ≤ a) : (F.S.map (F.residual_half_max a) : A.M.Sub (Fin (2 * F.pair_relation_def) × Fin k)) = F.S := by
  refine le_antisymm (diagonal_map_le_S F _) ?_
  calc F.S = (F.S.map (diagonal_power_matrix_matrix_factorization_invertibility F a)).map (F.residual_half_max a) := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, diag_power_right_inverse F ha, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
    _ ≤ F.S.map (F.residual_half_max a) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (diagonal_map_le_S F _)

theorem a_is_invertible {a : ℕ} (ha : 1 ≤ a) :
    ∃ bounded_ideal : Matrix (Fin (2 * F.pair_relation_def) × Fin k) (Fin (k * (2 * F.pair_relation_def))) ℚ,
      bounded_ideal * (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) = 1 ∧ (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) * bounded_ideal = 1 := by
  obtain ⟨L, hL⟩ := left_inverse_exists_matrix_factorization_invertibility F
  have h1 : (diagonal_power_matrix_matrix_factorization_invertibility F a * L) * (matrix_map_int_to_ring ℚ F.interpolation_matrix * F.residual_half_max a) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul, diag_power_left_inverse F ha]
  refine ⟨diagonal_power_matrix_matrix_factorization_invertibility F a * L, h1, ?_⟩
  exact (Matrix.mul_eq_one_comm_of_equiv
    ((finCongr (Nat.mul_comm k (2 * F.pair_relation_def))).trans finProdFinEquiv.symm).symm).mp h1

theorem S_is_valid : A.sub_module_closure_inductive F.S := by
  unfold labeled_edge_structure.S
  exact sub_preserves fun v => by unfold reverse_window_sequence; exact fintype_submodule_property fun i => (F.E.fin v).2 _

def linear_polynomial_def (a : ℕ) (c : Fin k) (m : ℕ) : ℤ[X] :=
  C (a : ℤ) * Polynomial.X - C ((a : ℤ) * F.node (F.fin_cyclic_shift c m) + 1)

theorem linear_polynomial_rewritten (a : ℕ) (c : Fin k) (m : ℕ) :
    linear_polynomial_def F a c m = C (a : ℤ) * Polynomial.X + C (-((a : ℤ) * F.node (F.fin_cyclic_shift c m) + 1)) := by
  rw [linear_polynomial_def, C_neg, sub_eq_add_neg]

theorem linear_factor_eq (a : ℕ) (c : Fin k) (m : ℕ) :
    F.linear_constraints a c m = C (a : ℚ) * Polynomial.X + C (-((a : ℚ) * F.node (F.fin_cyclic_shift c m) + 1)) := by
  rw [labeled_edge_structure.linear_constraints, C_neg, sub_eq_add_neg]

theorem int_to_rat_matrix_coefficient_preservation (a : ℕ) (c : Fin k) (n e e' : ℕ) :
    matrix_map_int_to_ring ℚ (poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, linear_polynomial_def F a c m) e e') =
      poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) e e' := by
  rw [show matrix_map_int_to_ring ℚ (poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, linear_polynomial_def F a c m) e e') =
      (poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, linear_polynomial_def F a c m) e e').map (Int.castRingHom ℚ) from rfl,
    poly_resultant_commutes_with_ring_map, Polynomial.map_prod]
  congr 1
  refine Finset.prod_congr rfl fun m _ => ?_
  simp [linear_polynomial_def, labeled_edge_structure.linear_constraints]

theorem matrix_product_composition_matrix_factorization_invertibility (p' p : ℤ[X]) {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    poly_coeff_matrix_matrix_step_filtration_foundations p' e' e'' * poly_coeff_matrix_matrix_step_filtration_foundations p e e' = poly_coeff_matrix_matrix_step_filtration_foundations (p' * p) e e'' := by
  apply integer_matrix_height_bounds.map_int_matrix_injective_integer_matrix_height_bounds_3
  rw [integer_matrix_height_bounds.map_mul_matrix_submodule_elimination_and_entropy]
  change (poly_coeff_matrix_matrix_step_filtration_foundations p' e' e'').map (Int.castRingHom ℚ) * (poly_coeff_matrix_matrix_step_filtration_foundations p e e').map (Int.castRingHom ℚ) =
    (poly_coeff_matrix_matrix_step_filtration_foundations (p' * p) e e'').map (Int.castRingHom ℚ)
  rw [poly_resultant_commutes_with_ring_map, poly_resultant_commutes_with_ring_map, poly_resultant_commutes_with_ring_map, Polynomial.map_mul]
  have := Polynomial.natDegree_map_le (f := Int.castRingHom ℚ) (p := p)
  exact cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product _ (by omega) e''

theorem left_inverse_exists_for_product {a : ℕ} (c : Fin k) (n : ℕ) :
    ∀ e e' : ℕ, e' = e + n → ∃ s : Matrix (Fin e) (Fin e') ℤ,
      s * poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, linear_polynomial_def F a c m) e e' = 1 := by
  induction n with
  | zero =>
    intro e e' he
    subst he
    refine ⟨1, ?_⟩
    rw [Matrix.one_mul, Finset.prod_range_zero]
    ext i j
    simp [poly_coeff_matrix_matrix_step_filtration_foundations, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff]
  | succ n ih =>
    intro e e' he
    obtain ⟨s, hs⟩ := ih (e + 1) e' (by omega)
    have hcop : IsCoprime (a : ℤ) (-((a : ℤ) * F.node (F.fin_cyclic_shift c n) + 1)) :=
      IsCoprime.neg_right ⟨-F.node (F.fin_cyclic_shift c n), 1, by ring⟩
    obtain ⟨s', hs'⟩ := coprime_companion_right_inverse hcop e
    refine ⟨s' * s, ?_⟩
    have total_coeff_degree : (linear_polynomial_def F a c n).natDegree + e ≤ e + 1 := by
      rw [linear_polynomial_rewritten]
      have := natDegree_linear_le (a := (a : ℤ)) (b := -((a : ℤ) * F.node (F.fin_cyclic_shift c n) + 1))
      omega
    rw [Finset.prod_range_succ, ← matrix_product_composition_matrix_factorization_invertibility _ _ total_coeff_degree e', ← Matrix.mul_assoc,
      Matrix.mul_assoc s', hs, Matrix.mul_one, linear_polynomial_rewritten, ← linear_poly_trunc_eq, hs']

theorem E_nonvanishing {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) {s : ℚ} (hs : s ≠ 0) :
    F.E.twisted_all_steps_in_complement (s * ((a : ℚ) * F.node w + 1), s * a) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp only [Prod.snd_zero] at h2
    exact mul_ne_zero hs (by exact_mod_cast (show a ≠ 0 by omega)) h2
  · have hg : F.E.g v = matrix_map_int_to_ring ℚ (foldr_update (F.node v)) := by rw [F.E.cast, F.degree_shifted_eq]
    have block_matrix_product_first_entry : matrix_map_int_to_ring ℚ (foldr_update (F.node v)) 0 0 = 1 := by simp [foldr_update, matrix_map_int_to_ring]
    have h_upper_unipotent_apply : matrix_map_int_to_ring ℚ (foldr_update (F.node v)) 0 1 = -(F.node v : ℚ) := by simp [foldr_update, matrix_map_int_to_ring]
    intro h
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, hg, block_matrix_product_first_entry, h_upper_unipotent_apply] at h
    apply (Int.cast_ne_zero (α := ℚ)).mpr (hu w v)
    apply mul_left_cancel₀ hs
    push_cast [labeled_edge_structure.u]
    linear_combination h

theorem invariance_under_product {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : ℕ) :
    ∀ e e' : ℕ, e' = e + n →
      (F.E.step_infimum_submodule e').preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) e e') = F.E.step_infimum_submodule e := by
  induction n with
  | zero =>
    intro e e' he
    subst he
    rw [Finset.prod_range_zero, cocycle_rotation_degree_bounds.trunc_one_diag_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]
  | succ n ih =>
    intro e e' he
    have total_coeff_degree : (F.linear_constraints a c n).natDegree + e ≤ e + 1 := by
      rw [linear_factor_eq]
      have := natDegree_linear_le (a := (a : ℚ)) (b := -((a : ℚ) * F.node (F.fin_cyclic_shift c n) + 1))
      omega
    rw [Finset.prod_range_succ, ← cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product _ total_coeff_degree e', ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
      ih (e + 1) e' (by omega), linear_factor_eq, ← linear_poly_trunc_eq]
    have h : F.E.twisted_all_steps_in_complement (-((a : ℚ) * F.node (F.fin_cyclic_shift c n) + 1), -(a : ℚ)) := by
      simpa [neg_one_mul] using E_nonvanishing F ha hu (F.fin_cyclic_shift c n) (s := -1) (by norm_num)
    exact F.E.distance_increment_step_pair h e

variable (d : entropy_structure A)

theorem tor_scaling_formula {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S)
    (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    tor d S (q • t) = tor d S t + finite_strict_complete_distance.is_pow_of_succ (M := A.M) (S.map t : A.M.Sub κ) * Real.log |(q : ℝ)| := by
  unfold tor
  rw [d.height_scalar_mult_height_and_prime_bounds hS t hq, matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_eq_map (IsUnit.mk0 q hq),
    matroid_structure_entropy_decomposition_determinant_4.Sub.comap_smul_eq_comap (IsUnit.mk0 q hq)]
  ring

theorem tor_bottom_is_zero {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    tor d (⊥ : A.M.Sub ι) t = 0 := by
  unfold tor
  rw [d.height_trivial_submodule_zero bottom_submodule_is_good (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3 t), bot_inf_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3, d.degree_bot_eq_zero_height_and_prime_bounds_2, d.degree_bot_eq_zero_height_and_prime_bounds_2]
  ring

theorem tor_vanishes_for_product_matrix {a : ℕ} (c : Fin k) (n e e' : ℕ) (he : e' = e + n) {X : A.M.Sub (Fin e)}
    (hX : A.sub_module_closure_inductive X) : tor d X (poly_coeff_matrix_matrix_step_filtration_foundations (∏ m ∈ Finset.range n, F.linear_constraints a c m) e e') = 0 := by
  obtain ⟨s, hs⟩ := left_inverse_exists_for_product F (a := a) c n e e' he
  rw [← int_to_rat_matrix_coefficient_preservation, tor_eq_height_integer d hX]
  refine (height_zero_under_kernel_condition hX _ s ?_).1
  rw [hs, sub_self, integer_matrix_height_bounds.map_int_matrix_zero, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top]
  exact le_top

end spectral_character_approximation.arithmetic_geometry_heights.matrix_factorization_invertibility
