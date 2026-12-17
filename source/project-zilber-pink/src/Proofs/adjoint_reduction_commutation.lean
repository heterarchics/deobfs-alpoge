import Proofs.modular_matrix_reduction
import Proofs.orthogonality_matrix_construction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.modular_matrix_reduction
open Matrix almost_complex_lattice_automorphic.L
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem mul_integral_extension_automorphism_2 {n : ℕ} (A : sq_matrix n ℤ) (a : vec_2 n ℤ) : int_to_rat_coe (cast_vec_int_to_rat (A *ᵥ a)) = int_to_real_matrix_map A *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) := funext fun i => by
  simp [int_to_rat_coe, cast_vec_int_to_rat, mulVec, dotProduct]
theorem ad_cast_compat (g : vec_2 D.n ℤ) : int_to_real_matrix_map (ad D.L ℤ g) = ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat g)) := Matrix.ext fun i j => by
  simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul,
    Int.cast_id, eq_intCast, int_to_rat_coe, cast_vec_int_to_rat, Rat.cast_intCast]
theorem ad_real_linear_combination_of_singletons (t : vec_2 D.n ℝ) : ad D.L ℝ t = ∑ i, t i • int_to_real_matrix_map (ad D.L ℤ (Pi.single i 1)) := by
  rw [congrArg (ad D.L ℝ) (pi_eq_sum_univ' t), ad_finset_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ad_smul_linear_bilinear_symplectic_bounds, ad_cast_compat, single_map_id]
    exact congrArg (t i • ad D.L ℝ ·) (funext fun j => by simp [int_to_rat_coe, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])
theorem central_element_commutes_after_reduction {z : sq_matrix D.n ℤ} (h : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) (t : vec_2 D.n ℝ) :
    int_to_real_matrix_map z * ad D.L ℝ t = ad D.L ℝ t * int_to_real_matrix_map z := by
  simp only [ad_real_linear_combination_of_singletons t, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mul, h]
theorem eigenvector_transpose_commutation {z : sq_matrix D.n ℝ} (h : ∀ t, z * ad D.L ℝ t = ad D.L ℝ t * z) (y : vec_2 D.n ℝ) :
    zᵀ * neg_j_times_tau D.L y = neg_j_times_tau D.L y * z := by
  have e : ∀ t, ad D.L ℝ (z *ᵥ t) = z * ad D.L ℝ t := fun t => ext_iff_mulVec.2 fun w => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie t, mulVec_neg]
  have k : zᵀ * transpose_relation D.L ℝ = transpose_relation D.L ℝ * z := matrix_bilinear_form_injective fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, e, e, h a, mul_assoc]
  simp only [neg_j_times_tau, left_mult_conjugation, two_smul]
  linear_combination (norm := noncomm_ring) -(2 * (transpose_relation D.L ℝ * (h y * ad D.L ℝ y + ad D.L ℝ y * h y))) -
    k * (1 + 2 * ad D.L ℝ y ^ 2)
theorem zero_and_trivial_conditions {x : vec_2 D.n ℝ} (c : D.matrix_entrywise_bounded_analytic x) (I : Submodule ℤ (vec_2 D.n ℤ)) (h1 : ∀ a, spectral_sl2_analytic D x (cast_vec_int_to_rat a) → a ∈ I)
    (h2 : ∀ g, ∀ a ∈ I, ad D.L ℤ g *ᵥ a ∈ I) (a : vec_2 D.n ℤ) : ∃ t : ℤ, t ≠ 0 ∧ t • a ∈ I := by
  let ι : vec_2 D.n ℤ →ₗ[ℤ] vec_2 D.n ℚ := ((Int.castAddHom ℚ).compLeft (Fin D.n)).toIntLinearMap
  obtain ⟨V, hV⟩ : ∃ V : nat_le_mul_class D.n, V = Submodule.span ℚ (I.map ι : Set _) := ⟨_, rfl⟩
  have m : ∀ a ∈ I, cast_vec_int_to_rat a ∈ V := fun a k => hV ▸ Submodule.subset_span ⟨a, k, rfl⟩
  have submatrix_2 : ∀ (r : ℚ) (w : vec_2 D.n ℚ), int_to_rat_coe (r • w) = (r : ℝ) • int_to_rat_coe w := fun r w => funext fun i => Rat.cast_mul _ _
  have hd : ∀ w, spectral_sl2_analytic D x w → w ∈ V := fun w k => by
    obtain ⟨⟨d, d0⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) w
    choose A e using e
    replace e : cast_vec_int_to_rat A = (d : ℚ) • w := funext fun i => (e i).trans (zsmul_eq_mul _ _)
    exact (V.smul_mem_iff (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0))).1 (e ▸ m A (h1 A (by
      rw [spectral_sl2_analytic, e, submatrix_2, mulVec_smul, k, smul_zero])))
  have id : ∀ t, ∀ w ∈ V, ad D.L ℝ t *ᵥ int_to_rat_coe w ∈ real_span_lie V := fun t w k => by
    rw [hV] at k
    induction k using Submodule.span_induction with
    | mem w k =>
      obtain ⟨a, k, rfl⟩ := k
      rw [ad_real_linear_combination_of_singletons, sum_mulVec]
      refine sum_mem fun i _ => ?_
      rw [smul_mulVec]
      exact (real_span_lie V).smul_mem _ ((congrArg (· ∈ real_span_lie V) (mul_integral_extension_automorphism_2 _ a)).mp (coe_mem_real_span (m _ (h2 _ a k))))
    | zero => rw [show int_to_rat_coe (0 : vec_2 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]; exact zero_mem _
    | add v w _ _ a b => rw [coe_add_2, mulVec_add]; exact add_mem a b
    | smul r w _ a => rw [submatrix_2, mulVec_smul]; exact (real_span_lie V).smul_mem _ a
  have M := projection_satisfies_relation c.1
  have x1 : x ∈ real_span_lie V := real_span_mono.2 (fun w k => hd w (trivial_action_on_orthogonal_complement c.2 x M.2.2 _ (coe_mem_real_span k))) M.2.2
  have z : ∀ w, (∀ v ∈ V, w ⬝ᵥ transpose_relation D.L ℚ *ᵥ v = 0) → w = 0 := fun w k => funext fun j => Rat.cast_eq_zero.1 (congrFun
    (nondegenerate_on_span ⟨c.1, fun a _ b e => coe_mem_real_span_iff.1 (ad_real_mulVec_coe a b ▸ id _ b e), id x⟩ _ (coe_mem_real_span (hd w (nondegenerate_on_span (U := ⊤)
      ⟨c.1, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩ _ mem_real_span_top fun t _ => by
        rw [ad_skew_orthogonality, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, dotProduct_neg, neg_neg, rational_orthogonality_lifts_to_real k _ (ad_real_span_closure (id t) x x1)]))) (rational_orthogonality_lifts_to_real k)) j)
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := orthogonal_complement_projection V (fun w _ => z w) (cast_vec_int_to_rat a)
  rw [← sub_eq_zero.1 (z _ k_leq_R_bound), hV] at bound_iterated
  obtain ⟨⟨t, t0⟩, e⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ bound_iterated
  rw [Submodule.span_eq] at e
  obtain ⟨A, k, e⟩ := e
  exact ⟨t, nonZeroDivisors.ne_zero t0, (show A = t • a from funext fun i => Int.cast_injective (α := ℚ)
    ((congrFun e i).trans (congrFun (ι.map_smul t a) i).symm)) ▸ k⟩

theorem central_element_from_opaque_hypotheses (l_fixes_vector_c : uniform_scaling_bound) (m0 : galois_analytic_division_framework) (span_of_algebra_map_image : frobenius_lift_framework) (pc : expressible_by_small_circuit) (specialized_chart_implication : pair_transition_existence) (field_special_element_in_closure : F.special_element_in_closure) : central_element_commutation_transfer_structure_congruence := by
  intro D C σ y y' u h z hz N p
  have h_dir_consequence : ∀ σ x x' v a, C.is_Galois_equivariant_pair σ x x' v → spectral_sl2_analytic D x (cast_vec_int_to_rat a) → ∃ a', spectral_sl2_analytic D x' (cast_vec_int_to_rat a') ∧
      ∀ N, 0 < N → matrix_int_cast N (v N) *ᵥ indicator_index N a = indicator_index N a' := fun σ x x' v a k H => by
    obtain ⟨v', w, -⟩ := (m0 D (transfer_from_class C) σ x x' v k).1
    obtain ⟨a', H', l⟩ := specialized_chart_implication D (transfer_from_class C) σ x x' v _ (pc D D C C) k H
    obtain ⟨a', rfl, e⟩ := ((span_of_algebra_map_image D v v' w).1 _ _ l).2.2.2.2.2 a rfl
    exact ⟨a', H', fun N p => modular_matrix_vector_mul_compat.symm.trans (modular_vector_equiv_iff.1 (e N p))⟩
  obtain ⟨x, -, c⟩ := closure_nonempty_iff.1 ⟨y, (field_special_element_in_closure D).2.2 ⊤ y ⟨(C.wf _ _ _ _ h).1, fun _ _ _ _ => trivial, mem_real_span_top⟩⟩
  have q : 0 < 3 * N := by omega
  obtain ⟨x', v, k, e⟩ := (transfer_from_class C).tot _ σ y y' u q (dvd_mul_right _ _) h x c.1
  obtain ⟨v', w, k', -⟩ := (m0 D (transfer_from_class C) σ x x' v k).1
  have i_two_ge_one := fun N p => zmod_matrix_equiv_iff.1 (w.inv N p).1
  have inv_gamma_mul_eq_one := fun N p => zmod_matrix_equiv_iff.1 (w.inv N p).2
  simp only [map_mul, map_one] at i_two_ge_one inv_gamma_mul_eq_one
  have st : ∀ z ∈ {z : sq_matrix D.n ℤ | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z}, (int_to_real_matrix_map z)ᵀ * neg_j_times_tau D.L x = neg_j_times_tau D.L x * int_to_real_matrix_map z ∧
      ∃ z' ∈ {z : sq_matrix D.n ℤ | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z}, main_hypothesis_structure_hypothesis_chains_and_bounded_existence v' z z' := fun z hz => by
    have cm : ∀ N, 0 < N → ∀ g, matrix_int_cast N (v' N * z * v N) * matrix_int_cast N (ad D.L ℤ g) = matrix_int_cast N (ad D.L ℤ g) * matrix_int_cast N (v' N * z * v N) :=
      fun N p g => by
        have a := zmod_matrix_equiv_iff.1 (w.commutator_x N p g).1
        have b := congrArg (matrix_int_cast N) (hz (v N *ᵥ g))
        have delta_x_expansion_sum := i_two_ge_one N p
        have delta_eq_difference := inv_gamma_mul_eq_one N p
        simp only [map_mul] at a b ⊢
        generalize matrix_int_cast N (v N) = V, matrix_int_cast N (v' N) = V', matrix_int_cast N z = Z, matrix_int_cast N (ad D.L ℤ g) = G,
          matrix_int_cast N (ad D.L ℤ (v N *ᵥ g)) = G' at a b delta_x_expansion_sum delta_eq_difference ⊢
        linear_combination (norm := noncomm_ring) V' * Z * a + V' * b * V - V' * G' * delta_eq_difference * Z * V - V' * a * V' * Z * V +
          delta_x_expansion_sum * G * V' * Z * V
    let I : Submodule ℤ (vec_2 D.n ℤ) := AddSubgroup.toIntSubmodule
      { carrier := {a | ∃ b, ∀ N, 0 < N → matrix_int_cast N (v' N * z * v N) *ᵥ indicator_index N a = indicator_index N b}
        add_mem' := fun ⟨a, s⟩ ⟨b, t⟩ => ⟨a + b, fun N p => by rw [map_add, map_add, mulVec_add, s N p, t N p]⟩
        zero_mem' := ⟨0, fun N p => by rw [map_zero, mulVec_zero]⟩
        neg_mem' := fun ⟨a, s⟩ => ⟨-a, fun N p => by rw [map_neg, map_neg, mulVec_neg, s N p]⟩ }
    have s : ∀ i j, ∃ c, ∀ N : ℕ, 0 < N → (N : ℤ) ∣ (v' N * z * v N) i j - c := fun i j => by
      obtain ⟨t, t0, b, hb⟩ := zero_and_trivial_conditions c I (fun a H => by
        obtain ⟨a', H', s⟩ := h_dir_consequence _ _ _ _ a k H
        obtain ⟨b, -, t⟩ := h_dir_consequence _ _ _ _ (z *ᵥ a') k' (by
          rw [spectral_sl2_analytic, mul_integral_extension_automorphism_2, mulVec_mulVec, ← central_element_commutes_after_reduction hz, ← mulVec_mulVec, H', mulVec_zero])
        exact ⟨b, fun N p => by rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, s N p, ← t N p, modular_matrix_vector_mul_compat]⟩)
        (fun g a ⟨b, s⟩ => ⟨ad D.L ℤ g *ᵥ b, fun N p => by
          rw [modular_matrix_vector_mul_compat, modular_matrix_vector_mul_compat, mulVec_mulVec, cm N p, ← mulVec_mulVec, s N p]⟩) (Pi.single j 1)
      exact (theta_image_set (f := fun N => (v' N * z * v N) i j) (c := b i) (fun N N' p d => (zmod_matrix_equiv_iff.2 (by
        simp only [map_mul, zmod_matrix_equiv_iff.1 (w.galois_equivariant_pair_implies_approx_sequence N N' p d).1, zmod_matrix_equiv_iff.1 (w.galois_equivariant_pair_implies_approx_sequence N N' p d).2]) :
          congruent_mod_n N (v' N * z * v N) (v' N' * z * v N')) i j) t0 fun N p => by
            have := modular_vector_equiv_iff.2 (modular_matrix_vector_mul_compat.trans (hb N p)) i
            rwa [mulVec_smul, mulVec_single_one] at this).imp fun _ => And.right
    choose z' s using s
    replace s : ∀ N, 0 < N → matrix_int_cast N (v' N * z * v N) = matrix_int_cast N (of z') := fun N p => zmod_matrix_equiv_iff.1 fun i j => s i j N p
    exact ⟨eigenvector_transpose_commutation (central_element_commutes_after_reduction hz) x, of z', fun g => modular_matrix_injective fun N p => by rw [map_mul, map_mul, ← s N p, cm N p],
      fun N p => by rw [← s N p, map_mul, map_mul, mul_assoc _ (matrix_int_cast N (v N)), inv_gamma_mul_eq_one N p, mul_one]⟩
  obtain ⟨z', -, r⟩ := (st z hz).2
  obtain rfl := ring_equiv_fixes_zeta3 l_fixes_vector_c (posDef_simultaneous_diagonalization_lie (connectedComponentIn_subset _ _ c.1)) (fun N N' p d => (w.galois_equivariant_pair_implies_approx_sequence N N' p d).2)
    (fun N p => (w.inv N p).1) (C.wf _ _ _ _ k').2.2.1 _ st z hz z' r
  have d := dvd_mul_left N 3
  rw [zmod_matrix_equiv_iff, map_mul, map_mul, zmod_matrix_equiv_iff.1 ((C.wf _ _ _ _ h).2.2.2.1 N _ q d),
    ← zmod_matrix_equiv_iff.1 fun i j => (Int.natCast_dvd_natCast.2 d).trans (e i j), ← zmod_matrix_equiv_iff.1 (w.galois_equivariant_pair_implies_approx_sequence N _ q d).1]
  linear_combination (norm := noncomm_ring) inv_gamma_mul_eq_one N p * matrix_int_cast N z' * matrix_int_cast N (v N) - matrix_int_cast N (v N) * r N p * matrix_int_cast N (v N) -
    matrix_int_cast N (v N) * matrix_int_cast N z' * i_two_ge_one N p

end almost_complex_lattice_automorphic.transfer_structure_congruence.modular_matrix_reduction
