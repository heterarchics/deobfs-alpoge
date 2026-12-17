import Proofs.eigenspace_integral_lift
import Proofs.bounded_integer_encoding

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.H Polynomial Finset

def exponential_bound_k_bounded_field_degree_framework (k : ℕ) : ℕ := (2 * evaluation_dense_subset.K k + 1) ^ k * (evaluation_dense_subset.K k * evaluation_dense_subset.K k)
def c_i_in_E (k : ℕ) : ℕ := (3 * (k * k * (k * (exponential_bound_k_bounded_field_degree_framework k + exponential_bound_k_bounded_field_degree_framework k))) + 1 + 1) * exponential_bound_k_bounded_field_degree_framework k * k
def c_k_in_T (n C : ℕ) : ℕ := (C + 1 + 1) * (2 * (n + 1) * (n + 1) + c_i_in_E (n + 1))
theorem finsupp_of_fin_function (k : ℕ) : ∀ S : Finset ℂ, S.card ≤ k → good_tuple_structure_polynomial_representation_and_determinant_solvers S → 0 ∈ S → ∃ e : ℂ → ℂ → ℤ, (∀ a b, |e a b| ≤ exponential_bound_k_bounded_field_degree_framework k) ∧
    (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → ∀ c, e (a + b) c = e a c + e b c) ∧ (∀ (σ : ℂ ≃+* ℂ) a b, e (σ a) (σ b) = e a b) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ c ∈ S, c ≠ 0 ∧ e a c ≠ e b c := by
  classical
  have hK := evaluation_dense_subset.bounded_separating_valuation_exists k
  rw [exponential_bound_k_bounded_field_degree_framework]
  generalize evaluation_dense_subset.K k = K at hK ⊢
  intro S c st z
  let V := (Fintype.piFinset fun _ : S => Icc (-K : ℤ) K).filter (local_data_structure_p_adic_valuation_galois_2 Subtype.val)
  have range_e_mulvec_iff_fixed : ∀ v, v ∈ V ↔ (∀ a, |v a| ≤ K) ∧ local_data_structure_p_adic_valuation_galois_2 Subtype.val v := fun v => by
    simp only [V, mem_filter, Fintype.mem_piFinset, mem_Icc, abs_le]
  let u : (S → ℤ) → ℂ → ℤ := fun v a => if h : a ∈ S then v ⟨a, h⟩ else 0
  have hu : ∀ v a (h : a ∈ S), u v a = v ⟨a, h⟩ := fun v a h => dite_eq_left h
  have ub : ∀ v ∈ V, ∀ a, |u v a| ≤ K := fun v m a => by
    by_cases h : a ∈ S
    · rw [hu v a h]; exact ((range_e_mulvec_iff_fixed v).1 m).1 _
    · simp [u, h]
  refine ⟨fun a b => ∑ v ∈ V, u v a * u v b, fun a b => ?_, fun a admissible_from_relation b graded_alg_hom_iterated m c => ?_, fun σ a b => ?_, fun a admissible_from_relation b graded_alg_hom_iterated ne => ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ ((K : ℤ) * K) fun v m => ?_).trans ?_)
    · rw [abs_mul]; exact mul_le_mul (ub v m a) (ub v m b) (abs_nonneg _) K.cast_nonneg
    · have : V.card ≤ (2 * K + 1) ^ k := (card_filter_le _ _).trans (by
        rw [Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Fintype.card_coe]
        exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) c))
      rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul K]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.2 this) (mul_self_nonneg _)
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun v mv => by rw [← add_mul, hu v a admissible_from_relation, hu v b graded_alg_hom_iterated, hu v _ m, ((range_e_mulvec_iff_fixed v).1 mv).2 _ _ ⟨_, m⟩ rfl]
  · let g : S ≃ S := σ.toEquiv.subtypeEquiv (st σ)
    have e : ∀ v a, u v (σ a) = u (v ∘ g) a := fun v a => by
      by_cases h : a ∈ S
      · rw [hu _ _ h, hu _ _ ((st σ a).1 h)]; rfl
      · simp only [u, dite_eq_right h, dite_eq_right (mt (st σ a).2 h)]
    refine sum_bijective (· ∘ g) g.bijective.comp_right (fun v => ?_) fun v _ => by rw [e, e]
    rw [range_e_mulvec_iff_fixed, range_e_mulvec_iff_fixed, g.surjective.forall, local_data_structure_p_adic_valuation_galois_2, g.surjective.forall₃]
    exact and_congr_right fun _ => forall₃_congr fun a b c => imp_congr_left
      (show σ a + σ b = σ c ↔ _ by rw [← map_add, σ.injective.eq_iff])
  · by_contra! h
    have h0 : ∀ c ∈ S, ∑ v ∈ V, u v a * u v c = ∑ v ∈ V, u v b * u v c := fun c m => by
      by_cases c0 : c = 0
      · refine sum_congr rfl fun v mv => ?_
        have := ((range_e_mulvec_iff_fixed v).1 mv).2 ⟨c, m⟩ ⟨c, m⟩ ⟨c, m⟩ (by simp [c0])
        rw [hu v c m, show v ⟨c, m⟩ = 0 by omega, mul_zero, mul_zero]
      · exact h c m c0
    obtain ⟨v, h1, h2, h3⟩ := hK S (by simpa using c) Subtype.val ⟨a, admissible_from_relation⟩ ⟨b, graded_alg_hom_iterated⟩ ne
    have : ∑ v ∈ V, (u v a - u v b) * (u v a - u v b) = 0 := by
      simp only [mul_sub, sub_mul, sum_sub_distrib, h0 a admissible_from_relation, h0 b graded_alg_hom_iterated, sub_self]
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 this v ((range_e_mulvec_iff_fixed v).2 ⟨h1, h2⟩)
    rw [mul_self_eq_zero, sub_eq_zero, hu _ _ admissible_from_relation, hu _ _ graded_alg_hom_iterated] at this
    exact h3 this
theorem index_type_constructor (fx : symplectic_structure) (k : ℕ) : ∀ (S : Finset ℂ) (R : ℕ), S.card ≤ k → good_tuple_structure_polynomial_representation_and_determinant_solvers S → 0 ∈ S → (∀ b ∈ S, inductive_closure_under_ad b ∧ ‖b‖ ≤ R) →
    ∃ (F : ℂ → ℂ) (W : ℕ), 0 < W ∧ W ≤ (R + 2) ^ c_i_in_E k ∧ (∀ (σ : ℂ ≃+* ℂ) b, σ (F b) = F (σ b)) ∧
      (∀ b, F b ≠ 0 ∧ inductive_closure_under_ad (W * F b) ∧ inductive_closure_under_ad (W * (F b)⁻¹)) ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → F (a + b) = F a * F b) ∧
      ∀ m, 0 < m → Set.InjOn (F · ^ m) S := by
  classical
  have hE := finsupp_of_fin_function k
  rw [c_i_in_E]
  generalize exponential_bound_k_bounded_field_degree_framework k = E at hE ⊢
  intro S R c st z hS
  generalize hM : k * k * (k * (E + E)) = M
  obtain ⟨e, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := hE S c st z
  let Q : ℂ[X] := ∏ x ∈ S.offDiag, (up S (e x.1 - e x.2) - up S (e x.2 - e x.1))
  have dg : ∀ a b, (up S (e a - e b)).natDegree ≤ k * (E + E) := fun a b => (up_degree_bound_matrix_eigenvalue_integrality (E := E + E) fun c => by
    have := abs_le.1 (e1 a c); have := abs_le.1 (e1 b c); simp only [Pi.sub_apply]; omega).trans (Nat.mul_le_mul_right _ c)
  have Q_nonneg_diagonal : Q ≠ 0 := prod_ne_zero_iff.2 fun x m => sub_ne_zero.2 (by
    obtain ⟨c, m, c0, ne⟩ := eventually_property_c_at_top _ (mem_offDiag.1 m).1 _ (mem_offDiag.1 m).2.1 (mem_offDiag.1 m).2.2
    rcases ne.lt_or_gt with l | l
    · exact (up_injective_in_exponents m c0 (sub_pos.2 l) (sub_nonpos.2 l.le)).symm
    · exact up_injective_in_exponents m c0 (sub_pos.2 l) (sub_nonpos.2 l.le))
  have state_machine_mono : Q.natDegree ≤ M := (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ _ fun x _ =>
    (natDegree_sub_le _ _).trans (max_le (dg _ _) (dg _ _))).trans (hM ▸ Nat.mul_le_mul_right _
      (by rw [offDiag_card]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul c c))))
  obtain ⟨s, sl, hs⟩ : ∃ s ≤ M, Q.eval ↑(3 * s) ≠ 0 := by
    by_contra! h
    refine Q_nonneg_diagonal (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q ((range (M + 1)).image fun s => (3 * s : ℕ))
      (forall_mem_image.2 fun s m => h s (Nat.lt_succ_iff.1 (mem_range.1 m))) ?_)
    rw [card_image_of_injective _ fun a b h => by simpa using h, card_range]; omega
  let u : ℂ → ℂ := fun c => 1 + c * (3 * s : ℕ)
  have triple_product_of_t_minus_one_is_zero : ∀ c ∈ S, u c ∈ submonoid_of_integrality := fun c m => by
    have := (hS c m).1.mul (integral_of_nat s)
    change inductive_closure_under_ad _; convert this using 1; simp only [u]; push_cast; ring
  have u0 := fun c m => submonoid_elements_nonzero (triple_product_of_t_minus_one_is_zero c m)
  have us : ∀ (σ : ℂ ≃+* ℂ) c, σ (u c) = u (σ c) := fun σ c => by simp only [u, map_add, map_one, map_mul, map_natCast]
  have ev : ∀ d, (up S d).eval ↑(3 * s) = ∏ c ∈ S, u c ^ (d c).toNat := fun d => by
    simp only [u, up, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
  have two_pow_le_ack_three : ∀ d : ℂ → ℕ, ∏ c ∈ S, u c ^ d c ∈ submonoid_of_integrality := fun d => prod_mem fun c m => pow_mem (triple_product_of_t_minus_one_is_zero c m) _
  obtain ⟨W, vanishing_propagation, hW, ring_homomorphism_composition_special_vectors_and_weights⟩ := exists_integer_norm_divisor fx (fun σ => st.height_prod_le σ fun b _ => by rw [map_pow, us]) (submonoid_elements_integral (two_pow_le_ack_three fun _ => E)) (submonoid_elements_nonzero (two_pow_le_ack_three _))
  have it : ∀ d : ℂ → ℤ, (∀ c, |d c| ≤ E) → inductive_closure_under_ad (W * ∏ c ∈ S, u c ^ d c) := fun d h => ring_homomorphism_composition_special_vectors_and_weights _ (by
    convert submonoid_elements_integral (two_pow_le_ack_three fun c => (E + d c).toNat) using 1
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun c m => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (u0 c m), Int.toNat_of_nonneg (by have := abs_le.1 (h c); omega)])
  have ackermann_13 : ∀ a, ∏ c ∈ S, u c ^ e a c ≠ 0 := fun a => prod_ne_zero_iff.2 fun c m => zpow_ne_zero _ (u0 c m)
  refine ⟨fun a => ∏ c ∈ S, u c ^ e a c, W, vanishing_propagation, ?_, fun σ b => st.height_prod_le σ fun c _ => by rw [map_zpow₀, us, g_inverse_lipschitz],
    fun b => ⟨ackermann_13 b, it _ (e1 b), ?_⟩, fun a admissible_from_relation b graded_alg_hom_iterated m => ?_, fun m m0 a admissible_from_relation b graded_alg_hom_iterated h => by_contra fun ne => ?_⟩
  · have b : 1 + R * (3 * s) ≤ (R + 2) ^ (3 * M + 1 + 1) := by
      rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (power_ge_self _ R))
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ c))
    rw [← Nat.cast_le (α := ℝ), hW, norm_prod, pow_mul, ← prod_const, Nat.cast_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c m => ?_
    rw [norm_pow, pow_mul, Nat.cast_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (le_trans ?_ (Nat.cast_le.2 b))) _
    rw [norm_one, norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul R]
    gcongr; exact (hS c m).2
  · simpa only [zpow_neg, prod_inv_distrib] using it (fun c => -e b c) fun c => (abs_neg _).trans_le (e1 b c)
  · rw [← prod_mul_distrib]
    exact prod_congr rfl fun c map_ofReal_formula => by rw [e2 a admissible_from_relation b graded_alg_hom_iterated m, zpow_add₀ (u0 c map_ofReal_formula)]
  · refine hs ((eval_prod _ _ _).trans (prod_eq_zero (i := (a, b)) (mem_offDiag.2 ⟨admissible_from_relation, graded_alg_hom_iterated, ne⟩) ?_))
    rw [eval_sub, ev, ev, sub_eq_zero]
    refine torsion_quotient_trivial_in_submonoid fx (two_pow_le_ack_three _) (two_pow_le_ack_three _) m0 ((div_pow _ _ _).trans ((div_eq_one_iff_eq (pow_ne_zero _ (ackermann_13 b))).2 h)) ?_
    rw [← prod_div_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun c map_ofReal_formula => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (u0 c map_ofReal_formula), ← zpow_add₀ (u0 c map_ofReal_formula)]
    congr 1; simp only [Pi.sub_apply]; omega
open Matrix data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
theorem scaled_length (property_N : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) (D : data_bundle_almost_complex_lattice_automorphic) {C : ℕ} (hC : ∀ i, ∑ j, ∑ k, (D.L.c k i j).natAbs ≤ C) : ∀ y ∈ D.X, ∀ (t : vec_2 D.n ℤ) (B : ℕ),
    (∀ i, |t i| ≤ B) → ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 → ∃ θ, ∃ N ≤ (B + 2) ^ c_k_in_T D.n C, filtration_structure_module_map_teichmuller_2.section_retraction_structure D t θ N := by
  classical
  have hc := index_type_constructor of_lb_and (D.n + 1)
  rw [c_k_in_T]
  generalize c_i_in_E (D.n + 1) = c at hc ⊢
  intro y hy t B hB e
  have eT : ad D.L ℚ (cast_vec_int_to_rat t) = frobenius_lift_framework.map_int_to_rat (ad D.L ℤ t) := by
    ext; simp only [ad, frobenius_lift_framework.map_int_to_rat, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply]; simp [cast_vec_int_to_rat]
  have eval_mv_poly_map : mod_p_ring_hom ℝ (ad D.L ℚ (cast_vec_int_to_rat t)) *ᵥ y = (0 : ℝ) • y := by
    rw [show mod_p_ring_hom ℝ (ad D.L ℚ (cast_vec_int_to_rat t)) = ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat t)) from ad_commutes_with_algebra_map ℝ _, ad_antisymmetric_simultaneous_diagonalization_lie, e, neg_zero, zero_smul]
  have h := (complex_roots_split_minpoly (minpoly_separable_from_orthogonality (connectedComponentIn_subset _ _ hy) e)).mono (subset_insert 0 _)
  have st : good_tuple_structure_polynomial_representation_and_determinant_solvers (insert 0 (exists_root_at_places (ad D.L ℚ (cast_vec_int_to_rat t)))) := fun σ b => by rw [mem_insert, mem_insert, complex_roots_finite σ b, map_eq_zero]
  have cd := (card_insert_le 0 _).trans (Nat.succ_le_succ (complex_roots_card_le_dim (A := ad D.L ℚ (cast_vec_int_to_rat t))))
  have z := mem_insert_self 0 (exists_root_at_places (ad D.L ℚ (cast_vec_int_to_rat t)))
  have hS : ∀ b ∈ insert 0 (exists_root_at_places (ad D.L ℚ (cast_vec_int_to_rat t))), inductive_closure_under_ad b ∧ ‖b‖ ≤ (C * B : ℕ) := fun b m => by
    rcases mem_insert.1 m with rfl | m
    · exact ⟨isIntegral_zero, norm_zero.trans_le (Nat.cast_nonneg _)⟩
    obtain ⟨v, v0, ev⟩ := root_gives_eigenvector m
    refine ⟨factorial_scalar_matrix_integral (eT ▸ matrix_entry_is_integral _) ev v0, eigenvalue_norm_le_one (fun i => ?_) (Nat.cast_nonneg _) ev v0⟩
    refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right B (hC i)))
    rw [sum_mul, Nat.cast_sum, ad_commutes_with_algebra_map]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul, Nat.cast_sum, ad, Matrix.sum_apply]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have : |(t k : ℝ)| ≤ B := by exact_mod_cast hB k
    simpa [cast_vec_int_to_rat, Nat.cast_natAbs, mul_comm] using mul_le_mul_of_nonneg_left this (abs_nonneg (D.L.c k i j : ℝ))
  generalize insert 0 (exists_root_at_places (ad D.L ℚ (cast_vec_int_to_rat t))) = S at h st cd z hS
  obtain ⟨F, W, vanishing_propagation, transform_submonoid, solve_linear_system, zmod_two, uniform_scaling_bound, surjectivity_from_section⟩ := hc S _ cd st z hS
  obtain ⟨d, d0, dl, hd⟩ := h.den of_lb_and st (R := C * B) cd one_pos (fun i j => by simpa [eT, frobenius_lift_framework.map_int_to_rat] using integer_is_integral_matrix_eigenvalue_integrality _) (by simpa using hS)
  have ackermann_13 : F 0 = 1 := mul_left_cancel₀ (zmod_two 0).1 (by rw [← uniform_scaling_bound 0 z 0 z (by rwa [add_zero]), add_zero, mul_one])
  obtain ⟨P, hP⟩ := lagrange_interp_poly of_lb_and st (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => solve_linear_system σ b
  obtain ⟨Q, hQ⟩ := lagrange_interp_poly of_lb_and st (F := fun b => (F b)⁻¹) (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => by rw [map_inv₀, solve_linear_system]
  simp only [id] at hP hQ
  have i_two_ge_one : aeval (ad D.L ℚ (cast_vec_int_to_rat t)) Q * aeval (ad D.L ℚ (cast_vec_int_to_rat t)) P = 1 := (map_mul _ _ _).symm.trans
    ((h.eq fun b m => by rw [map_mul, map_one, hP b m, hQ b m, inv_mul_cancel₀ (zmod_two b).1]).trans (map_one _))
  have inv_gamma_mul_eq_one := mul_eq_one_comm.1 i_two_ge_one
  have hm := of_commute_condition h fun a admissible_from_relation b graded_alg_hom_iterated m => by rw [hP a admissible_from_relation, hP b graded_alg_hom_iterated, hP _ m, uniform_scaling_bound a admissible_from_relation b graded_alg_hom_iterated m]
  have successor_x : ∀ P : ℚ[X], aeval (0 : ℂ) P = 1 → map_to_real_x (aeval (ad D.L ℚ (cast_vec_int_to_rat t)) P) *ᵥ y = y := fun P h =>
    (aeval_eigenvector_rat eval_mv_poly_map P).trans (by rw [bounded_of_succ (r := 1) (by rwa [map_zero, map_one]), one_smul])
  have indicator_vec : ∀ P : ℚ[X], (∀ b ∈ S, inductive_closure_under_ad (W * aeval b P)) → ∀ i j, ((d * W : ℕ) * aeval (ad D.L ℚ (cast_vec_int_to_rat t)) P i j).den = 1 := fun P h i j => by
    obtain ⟨z, hz⟩ := hd ((W : ℚ) • aeval (ad D.L ℚ (cast_vec_int_to_rat t)) P) (fun b m => ⟨_, h b m, fun v e => by
      rw [map_smul, smul_mulVec, aeval_eigenvector_rat e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]⟩) i j
    rw [Nat.cast_mul, mul_assoc, ← show (z : ℚ) = d * (W * _) from hz, Rat.den_intCast]
  refine ⟨_, d * W, ?_, ⟨mul_pos d0 vanishing_propagation, (property_N D y hy _ hm (det_ne_zero_of_left_inverse i_two_ge_one) (successor_x P ((hP 0 z).trans ackermann_13))).1.2.2, _,
    (property_N D y hy _ (hm.action_preserves_membership inv_gamma_mul_eq_one) (det_ne_zero_of_left_inverse inv_gamma_mul_eq_one) (successor_x Q (by rw [hQ 0 z, ackermann_13, inv_one]))).1.2.2, i_two_ge_one, inv_gamma_mul_eq_one, fun i j =>
    ⟨indicator_vec P (fun b m => hP b m ▸ (zmod_two b).2.1) i j, indicator_vec Q (fun b m => hQ b m ▸ (zmod_two b).2.2) j i⟩⟩, aeval_mem_adjoin_singleton ℚ _,
    fun m m0 => ?_⟩
  · rw [pow_mul]
    refine ((Nat.mul_le_mul dl transform_submonoid).trans_eq (pow_add _ _ _).symm).trans (Nat.pow_le_pow_left ?_ _)
    rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (power_ge_self _ B))
  obtain ⟨G, hG⟩ := lagrange_interp_poly of_lb_and st (F := id) (surjectivity_from_section m m0) (fun σ b _ => by rw [map_pow, solve_linear_system]) fun _ _ _ => rfl
  have gb_result : aeval (aeval (ad D.L ℚ (cast_vec_int_to_rat t)) P ^ m) G = ad D.L ℚ (cast_vec_int_to_rat t) := by
    rw [← map_pow, aeval_algHom_apply]
    exact (h.eq fun b graded_alg_hom_iterated => by rw [← aeval_algHom_apply, map_pow, hP b graded_alg_hom_iterated, aeval_X]; exact hG b graded_alg_hom_iterated).trans (aeval_X _)
  refine ⟨Set.mem_of_eq_of_mem gb_result.symm (aeval_mem_adjoin_singleton ℚ _), fun a => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [← gb_result, aeval_eigenvector_matrix_eigenvalue_integrality (e.trans (one_smul ℚ a).symm), bounded_of_succ (r := 0) (by simpa [ackermann_13] using hG 0 z), zero_smul]
  · rw [← map_pow, aeval_eigenvector_matrix_eigenvalue_integrality (e.trans (zero_smul ℚ a).symm), bounded_of_succ (r := 1) (by simp [hP 0 z, ackermann_13]), one_smul]

end fast_growing_bounds_algebraic.bounded_field_degree_framework
