import Proofs.diophantine_approx
import Proofs.rational_eigenvalue_avoidance
import Proofs.commutant_theta_extension

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.cardinality_degree_inequality
open almost_complex_lattice_automorphic Matrix Finset tower_exp_and_integral_bounds K K.P
open almost_complex_lattice_automorphic.matrix_factorization_inductive hiding theta_function_properties_trace_identities_and_valuation_bounds main_hypothesis_bundle_derivations_valuations_frobenius analytic_path_structure triangular_group_structure OpSubgroupStructure

section
variable {S : K.Sc} {j : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {M N : algebraic_structure_data_centralizer_adjoin_approximation ι}
theorem matrix_column_property {r : ℕ} {A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r} {ϖ v : integer_vector r} {s : Finset (integer_vector r)} {col} : theta_function_properties_trace_identities_and_valuation_bounds (S.tower_10_pow_100 j) (def_height_bounds_and_constructions_4 A ϖ s col v) := fun p q => by
  rw [def_height_bounds_and_constructions_4, of_apply]
  split_ifs
  exacts [root_of_power_implies_root (S.f_preserves_bound j) 1 (by omega) (by rw [reindexed_product_function, show ∀ z : ℂ, z ^ 4 = z * z * (z * z) from fun z => by ring, shift_two]; simp), approx_zero_diophantine_approximation_main_3]
omit [Fintype ι] in
theorem Q_a_le_J : theta_function_properties_trace_identities_and_valuation_bounds (S.tower_10_pow_100 j) (1 : algebraic_structure_data_centralizer_adjoin_approximation ι) := fun p q => by rw [one_apply]; split_ifs; exacts [one_le_I_one, approx_zero_diophantine_approximation_main_3]
theorem det_bounded_by_cardinality {σ : Type} [Fintype σ] (a : Fintype.card σ ≤ S.tower_10_pow_100 1) (b : Fintype.card ι ≤ S.tower_10_pow_100 1) (f : ι → ι → σ) {R : ℕ} (l : S.tower_10_pow_100 4 ≤ R) :
    spectral_gap_data R (of fun p q => MvPolynomial.X (f p q) : Matrix ι ι (MvPolynomial σ ℤ)).det := by
  have : fast_growing_bounds_algebraic.analytic_path_structure R (of fun p q => MvPolynomial.X (f p q) : Matrix ι ι (MvPolynomial σ ℤ)).det := by
    rw [det_apply']
    refine mv_poly_height_bound_mono (valuation_finsum (R := S.tower_10_pow_100 3) ?_ fun e _ => mv_poly_height_bound_mono (mv_poly_height_bound_mul (R := S.tower_10_pow_100 2) (a.trans S.up) ?_ (mv_poly_height_bound_mono (product_card_bound_analytic_combinatorics a b
      fun i _ => variable_satisfies (iterate_R_ge_two (S.f_preserves_bound 1)) _) (S.approx_star 1 8)) (iterate_R_ge_two (S.f_preserves_bound 2))) (S.approx_star 2 8)) ((S.approx_star 3 4).trans l)
    · rw [card_univ, Fintype.card_perm]
      exact ((Nat.factorial_le b).trans (factorial_le_tower_exp _)).trans ((S.approx_star 1 1).trans S.up)
    · rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)]
      exact constant_polynomial_valuation (alpha_k_is_integer (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; exact Int.ofNat_le.2 (iterate_R_ge_two (S.f_preserves_bound 2))) (iterate_R_ge_two (S.f_preserves_bound 2)))
  exact ⟨this.1, fun m => by simpa using ((dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality R _ (algebraic_element_preserved_forward (Int.castRingHom ℂ) (this.2 m))).2.2.2.2.2.2 _ (Rat.cast_intCast _).symm).2⟩
variable (c : ∀ j, #(univ : Finset ι) ≤ S.tower_10_pow_100 j)
include c
omit [DecidableEq ι] in
theorem integral_closure_mul_diophantine_approximation_main_3 (a : theta_function_properties_trace_identities_and_valuation_bounds (S.tower_10_pow_100 j) M) (b : theta_function_properties_trace_identities_and_valuation_bounds (S.tower_10_pow_100 j) N) : theta_function_properties_trace_identities_and_valuation_bounds (S.tower_10_pow_100 (j + 2)) (M * N) := fun p q => submatrix_2 (c _) fun k _ => filter_mul_step (a p k) (b k q)
theorem integral_closure_transform {d : ℝ} {u : ℚ} (a : vanishing_ideal_cone_geometry (S.tower_10_pow_100 6) (d : ℂ)) (b : vanishing_ideal_cone_geometry (S.tower_10_pow_100 6) (u : ℂ)) (y : theta_function_properties_trace_identities_and_valuation_bounds (S.tower_10_pow_100 6) M) : theta_function_properties_trace_identities_and_valuation_bounds (S.tower_10_pow_100 12) (ceil_t_pow d u M) := fun p q =>
  filter_add_step (j := 11) (Q_a_le_J p q) (filter_mul_step (j := 10) (filter_mul_step (j := 9) (up (filter_mul_step (q_nonneg (c := 2) (iterate_R_ge_two (S.f_preserves_bound _))) b)) (property_preserved_under_inverse (filter_add_step (j := 8) one_le_I_one (filter_mul_step (j := 7) (up a)
    (approx_pow_diophantine_approximation_main_3 b (iterate_R_ge_two (S.f_preserves_bound _))))))) (filter_add_step (j := 9) (up (y p q)) (filter_mul_step (j := 8) (up b) (integral_closure_mul_diophantine_approximation_main_3 c y y p q))))
end
variable {F G : Sc}
theorem group_property_G (hG : separable_property F G) : bounded_le_260_statement G := by
  intro r A ϖ s col E η μ w hη _ R b l
  have eta_pos : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c : #s ≤ G R := (card_le_card_of_injOn (t := Fintype.piFinset fun _ => Icc (-1 : ℤ) 1) (wt A ϖ) (fun m a =>
    Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 (w.extract_witness_from_existential_bounded_field_degree_framework m a i))) fun m _ m' _ e => sub_eq_zero.1 (by_contra fun d => by
      have := w.pos _ d
      rw [mulVec_sub, ← w.vec_mul_matrix_col_expansion, ← w.vec_mul_matrix_col_expansion, sub_right_injective e, sub_self, dotProduct_zero] at this
      exact this.false)).trans (le_trans (by simp) ((two_pow_q_leq_C (a := 3) ((iterate_R_ge_two b).trans (Nat.le_add_right _ _))
        (l.trans (Nat.le_add_right _ _))).trans (((sc_from_growth hG.1 b).approx_star 0 1).trans (fin hG b 1))))
  refine ⟨c, fun p a i => ?_, fun I I' β t i => ?_⟩
  · obtain ⟨u, v⟩ := w.lift_equiv (P := fun m => (∀ i, 0 ≤ m i) ∧ ∑ i, m i ≤ #{m' ∈ s | ∑ i, m' i < ∑ i, m i}) (by simp) (fun m a i _ k =>
      ⟨fun j => add_nonneg (k.1 j) (by rw [Pi.single_apply]; split_ifs <;> simp), by
        have e : ∑ j, (m + Pi.single i 1 : integer_vector r) j = ∑ j, m j + 1 := by simp [sum_add_distrib]
        rw [e]
        exact k.2.trans_lt (Int.ofNat_lt.2 (card_lt_card ⟨monotone_filter_right _ fun _ _ h => by omega,
          fun h => (mem_filter.1 (h (mem_filter.2 ⟨a, by omega⟩))).2.false⟩))⟩) p a
    rw [abs_of_nonneg (u i)]
    exact (single_le_sum (fun j _ => u j) (mem_univ i)).trans (v.trans (Int.ofNat_le.2 ((card_filter_le _ _).trans c)))
  clear c
  obtain ⟨-, cn⟩ := t.sub i
  obtain ⟨_, ⟨σ, rfl⟩, m0, -⟩ := t.nd i
  let g := (I' i).orderEmbOfFin rfl
  have g1 : ∀ a, g a ∈ I' i := orderEmbOfFin_mem _ _
  have g2 : ∀ j ∈ I' i, ∃ a, g a = j := fun j a => (range_orderEmbOfFin _ rfl).ge a
  have re := fun a => w.basis_vector_is_reduced (g1 a)
  refine ⟨_, A.submatrix g g, fun a => def_height_bounds_and_constructions_4 A ϖ s col (Pi.single (g a) 1), fun a => -(η (g a) : ℂ)⁻¹, fun τ a => μ τ (g a),
    fun a => matrix_column_property (S := sc_from_growth hG.1 b) (j := 0), cn.1,
    by rw [transpose_submatrix, w.sym], (PosDef.of_dotProduct_mulVec_pos w.sym w.pos).submatrix g.injective, fun S ⟨a, b⟩ c => ?_,
    ⟨σ, fun z => ?_⟩, fun a => ⟨w.two _, w.col_vector_single_nonzero _, column_vector_is_algebraic_over_Q E, ?_, fun τ => by rw [commutator_with_dot_product_matrix, single_dotProduct, one_mul], fun b =>
      ⟨fun n => ⟨w.neg _ _ (g.injective.ne n), ?_⟩, ?_⟩⟩, ⟨w.p_adic_span_submodule, fun a => w.orbit_is_least_element.1.2 _ (g1 a)⟩,
    fun W h => w.orbit_is_least_element.2 ⟨h.1, fun j a => let ⟨b, e⟩ := g2 j a; e ▸ h.2 b⟩⟩
  · classical
    have := (cn.2 {j ∈ I' i | ∃ a ∈ S, g a = j} (filter_subset _ _) ⟨_, mem_filter.2 ⟨g1 a, a, b, rfl⟩⟩ fun j u k v z => by
      obtain ⟨-, a, b, rfl⟩ := mem_filter.1 u
      obtain ⟨d, rfl⟩ := g2 k v
      exact mem_filter.2 ⟨v, d, c a b d z, rfl⟩).ge
    exact Set.eq_univ_of_forall fun a => let ⟨_, _, u, e⟩ := mem_filter.1 (this (g1 a)); g.injective e ▸ u
  · obtain ⟨j, a, b⟩ := m0
    obtain ⟨d, rfl⟩ := g2 j a
    exact b (congrFun z d)
  · rw [matrix_is_symmetric, diagonal_conjugation_commutation eta_pos, smul_smul, prod_eq_single (g a) (fun j _ n => by simp [n]) (by simp)]
    simp [eta_pos]
  · have := w.neg _ _ (g.injective.ne n)
    have e : Pi.single (g a) 1 ⬝ᵥ A *ᵥ -Pi.single (g b) 1 = -A (g a) (g b) := by simp [mulVec_neg]
    have k := w.commutator_x (re a) (re b).neg_2 (by omega)
    rw [if_neg (by omega), zero_smul, sub_eq_zero] at k
    simp only [w.transfer_data_e7_padic_matrix_and_dense_action, Matrix.mul_smul, Matrix.smul_mul, k]
  · simp only [w.col_vector_norm_identity (re b), w.evaluation_structure_derivation_wronskian_galois_invariance, w.derivation_as_end, Int.cast_smul_eq_zsmul]
    simp

theorem compose_power_map (hG : separable_property F G) : centralizer_conjugation_existence G := by
  intro r A ϖ s col E η μ w hη extract_witness_from_existential_bounded_field_degree_framework R I I' β π h_block_diag_support _ norm_at_infty hR t
  classical
  have eta_pos : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  let c : integer_vector r → ℝ := fun b => (∏ i, η i ^ b i)⁻¹
  let Y := fun b => def_height_bounds_and_constructions_4 A ϖ s col b - (c b : ℂ) • (def_height_bounds_and_constructions_4 A ϖ s col b)ᵀ
  have c0 : ∀ b ∈ β, 0 < c b := fun b m => inv_pos.2 (by
    have := prod_pos (s := univ) fun i _ => zpow_pos (hη i).2 (b i)
    simp only [mul_zpow, prod_mul_distrib, ← _root_.zpow_mul] at this
    rwa [matrix_factorization_inductive.prod_neg_one_pow, show ∑ i, _ = _ from (dotProduct_comm _ _).trans
      ((t.compose_power_map b m).2.1 _ ⟨_, rfl⟩), zpow_zero, mul_one] at this)
  have x1 := fun b m => w.col_product_relations (t.compose_power_map b m).1
  have c0_prime_bound : ∀ b ∈ β, def_height_bounds_and_constructions_4 A ϖ s col b * ((def_height_bounds_and_constructions_4 A ϖ s col b)ᵀ * def_height_bounds_and_constructions_4 A ϖ s col b) = def_height_bounds_and_constructions_4 A ϖ s col b := fun b m => by
    rw [← mul_assoc, (x1 b m).1, linear_map_lift, col_diag_commute (d' := fun _ => 1) fun p q e => if_pos (by
      simpa using (w.up (t.compose_power_map b m).1 p.2).1.1 (e ▸ q.2)), diagonal_one, mul_one]
  have n0_times_c0_cubed_bound : ∀ b ∈ β, (def_height_bounds_and_constructions_4 A ϖ s col b)ᵀ * (def_height_bounds_and_constructions_4 A ϖ s col b)ᵀ = 0 := fun b m => by rw [← transpose_mul, (x1 b m).2.2, transpose_zero]
  have y2 : ∀ b ∈ β, Y b * Y b = -(c b : ℂ) • digit_weighted_with_piecewise_gamma fun p : s => (b ⬝ᵥ wt A ϖ p) ^ 2 := fun b m => by
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, x1 b m, n0_times_c0_cubed_bound b m, smul_zero, zero_sub, sub_zero, neg_smul]
    rw [← neg_add', ← smul_add, linear_map_lift, linear_map_lift, diagonal_add]
    refine congrArg (fun d => -((c b : ℂ) • diagonal d)) (funext fun p => ?_)
    obtain ⟨-, a, b⟩ := w.up (t.compose_power_map b m).1 p.2
    simp only [mem_filter, mem_univ, true_and]
    generalize _ ⬝ᵥ wt A ϖ p.1 = x at a b
    interval_cases x <;> simp
  have h_zero_set_cover : ∀ b ∈ β, Y b * (Y b * Y b) = -(c b : ℂ) • Y b := fun b m => by
    have a := (x1 b m).2.2
    have d := congrArg transpose (c0_prime_bound b m)
    simp only [transpose_mul, transpose_transpose, mul_assoc] at d
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, a, c0_prime_bound b m, n0_times_c0_cubed_bound b m, d, ← mul_assoc (def_height_bounds_and_constructions_4 A ϖ s col b) (def_height_bounds_and_constructions_4 A ϖ s col b),
      ← mul_assoc (def_height_bounds_and_constructions_4 A ϖ s col b)ᵀ (def_height_bounds_and_constructions_4 A ϖ s col b)ᵀ, zero_mul, mul_zero]
    module
  have point_y_coordinate : ∀ b ∈ β, ∀ b' ∈ β, b ≠ b' → Y b * Y b' = Y b' * Y b := fun b m b' m' n => by
    have k : ∀ u v, matrix_factorization_inductive.triangular_group_structure A I u → matrix_factorization_inductive.triangular_group_structure A I v → u ⬝ᵥ A *ᵥ v = 0 → Commute (def_height_bounds_and_constructions_4 A ϖ s col u) (def_height_bounds_and_constructions_4 A ϖ s col v) := fun u v a a' e =>
      sub_eq_zero.1 ((w.commutator_x a a' (by omega)).trans (by simp [e]))
    have e := (t.compose_power_map b m).2.2.2 b' m' n
    have a := (t.compose_power_map b m).1
    have a' := (t.compose_power_map b' m').1
    simp only [Y, w.transfer_data_e7_padic_matrix_and_dense_action]
    exact ((k _ _ a a' e).sub_right (((k _ _ a a'.neg_2 (by simp [mulVec_neg, e])).smul_right _).smul_right _)).sub_left
      ((((k _ _ a.neg_2 a' (by simp [e])).sub_right (((k _ _ a.neg_2 a'.neg_2 (by simp [mulVec_neg, e])).smul_right _).smul_right
        _)).smul_left _).smul_left _)
  have E_in_algebra : ∀ {M N : algebraic_structure_data_centralizer_adjoin_approximation s}, entries_in_ring E M → entries_in_ring E N → entries_in_ring E (M * N) := fun a b p q => sum_mem fun k _ => mul_mem (a p k) (b k q)
  have h_gamma_bound_9 : entries_in_ring E (1 : algebraic_structure_data_centralizer_adjoin_approximation s) := fun p q => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  let S := sc_from_ack 0 h_block_diag_support
  have cs : ∀ j, #(univ : Finset s) ≤ S.tower_10_pow_100 j := fun j => (card_univ.trans (Fintype.card_coe s)).trans_le (norm_at_infty.trans (S.up j.zero_le))
  have : Nonempty s := ⟨⟨0, w.z.1⟩⟩
  choose! pp qq of_symm_c using fun b (m : b ∈ β) => w.map_submodule_by_linear (t.compose_power_map b m).1
  have l_sq_le_g : S.tower_10_pow_100 (12 + 2 * #β) ≤ G R := by
    have a : #β ≤ #((univ : Finset s) ×ˢ (univ : Finset s)) := card_le_card_of_injOn (fun b => (pp b, qq b)) (fun _ _ => by simp)
      fun b m b' m' e => by
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact add_left_cancel ((of_symm_c b m).symm.trans (by rw [e1, e2, of_symm_c b' m']))
    rw [card_product] at a
    have a' := a.trans (matrix_mul_span_mem (x := R) (cs 0) (cs 0))
    have bound_iterated : 65536 ≤ nat_poly_bound_growth_bound_predicates R := h_block_diag_support.trans (power_ge_self R)
    have k_leq_R_bound := power_ge_self R
    exact (iterate_ack_le_ack_succ 4 _ _).trans ((ack_le_ack (by omega) (le_trans (by omega : R + (12 + 2 * #β) ≤ 4 * nat_poly_bound_growth_bound_predicates R) ((matrix_mul_span_mem (a := 4) (by omega) le_rfl).trans
      ((sc_from_growth hG.1 h_block_diag_support).approx_star 0 2)))).trans ((a_le_t_minus_invR_times_J hG.1 _).trans (((sc_from_growth hG.1 h_block_diag_support).bounded_succ_instance 1).ge.trans (fin hG h_block_diag_support 2))))
  have sY : ∀ b ∈ β, ∀ u : ℚ, (∃ k ≤ 80 * (Fintype.card s * Fintype.card s), (u : ℂ) = k) →
      theta_function_properties_trace_identities_and_valuation_bounds (S.tower_10_pow_100 12) (ceil_t_pow (c b) u (Y b)) ∧ theta_function_properties_trace_identities_and_valuation_bounds (S.tower_10_pow_100 12) (ceil_t_pow (c b) u (-Y b)) := fun b m u ⟨k, matrix_right_inverse, matrix_left_inverse⟩ => by
    have e : (c b : ℂ) = (∏ i, (η i : ℂ) ^ (pp b).1 i) * (∏ i, (η i : ℂ) ^ (qq b).1 i)⁻¹ := by
      simp only [c, of_symm_c b m, Pi.add_apply, zpow_add₀ (eta_pos _), prod_mul_distrib, mul_inv,
        mul_inv_cancel_left₀ (prod_ne_zero_iff.2 fun i _ => zpow_ne_zero ((pp b).1 i) (eta_pos i))]
      push_cast; rfl
    have c1 : vanishing_ideal_cone_geometry (S.tower_10_pow_100 1) (c b : ℂ) := by rw [e]; exact filter_mul_step (j := 0) (hR (pp b)) (property_preserved_under_inverse (hR (qq b)))
    have u1 : vanishing_ideal_cone_geometry (S.tower_10_pow_100 1) (u : ℂ) := matrix_left_inverse ▸ q_nonneg (matrix_right_inverse.trans ((matrix_mul_span_mem ((iterate_R_ge_two h_block_diag_support).trans (power_ge_self R)) (matrix_mul_span_mem (cs 0) (cs 0))).trans (S.approx_star 0 2)))
    have one_le_y_x : theta_function_properties_trace_identities_and_valuation_bounds (S.tower_10_pow_100 4) (Y b) := fun p q => block_extract_lower_right (matrix_column_property p q) (filter_mul_step c1 (matrix_column_property q p))
    exact ⟨integral_closure_transform cs (up c1) (up u1) fun p q => up (one_le_y_x p q), integral_closure_transform cs (up c1) (up u1) fun p q => (congrArg _ (zero_sub _)).mp (block_extract_lower_right approx_zero_diophantine_approximation_main_3 (one_le_y_x p q))⟩
  clear of_symm_c
  obtain ⟨K, K', global_lift_condition, ⟨kappa_injective, matrix_right_inverse⟩, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span⟩ : ∃ K K' : algebraic_structure_data_centralizer_adjoin_approximation s, (theta_function_properties_trace_identities_and_valuation_bounds (S.tower_10_pow_100 (12 + 2 * #β)) K ∧ theta_function_properties_trace_identities_and_valuation_bounds (S.tower_10_pow_100 (12 + 2 * #β)) K') ∧ (K * K' = 1 ∧ entries_in_ring E K ∧ entries_in_ring E K' ∧ Kᴴ * diagonal (fun p : s =>
      ∏ i, (η i : ℂ) ^ p.1 i) * K = diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧
      (∀ I₁, I ⊆ I₁ → matrix_factorization_inductive.seminorm_structure (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I₁) K K' ∧ matrix_factorization_inductive.seminorm_structure (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I₁) K' K) ∧
      (∀ T, ((∀ b ∈ β, T * Y b = Y b * T) → T * K = K * T) ∧ ((∀ b ∈ β, T * Y b = -Y b * T) → T * K = K' * T)) ∧
      (∀ Z, K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b) ∧ ∀ Z : algebraic_structure_data_centralizer_adjoin_approximation s, K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0 := by
    have scaling_factor_existence := fun b m => (t.compose_power_map b m).1
    clear y2 l_sq_le_g
    replace x1 := fun b m => (x1 b m).2.2
    clear t
    induction β using Finset.induction with
    | empty => exact ⟨1, 1, ⟨Q_a_le_J, Q_a_le_J⟩, ⟨by simp, h_gamma_bound_9, h_gamma_bound_9, by simp⟩, by simp [matrix_factorization_inductive.seminorm_structure], by simp⟩
    | insert b β n ih =>
      simp only [forall_mem_insert] at c0 x1 c0_prime_bound n0_times_c0_cubed_bound h_zero_set_cover scaling_factor_existence sY ⊢
      obtain ⟨G, G', log2_color_count, ⟨g_at_base, g1, g2, eta2_over_eta3_cubed⟩, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary, main_hypotheses_implication_lie_lattice_entry_bounds⟩ := ih c0.2 c0_prime_bound.2 n0_times_c0_cubed_bound.2 h_zero_set_cover.2
        (fun a m a' m' => point_y_coordinate a (mem_insert_of_mem m) a' (mem_insert_of_mem m')) sY.2 scaling_factor_existence.2 x1.2
      have cg : Commute (Y b) G := (integer_null_vector_existence_result _).1 fun a m => point_y_coordinate b (mem_insert_self _ _) a (mem_insert_of_mem m) fun e => n (e ▸ m)
      obtain ⟨u, u0, u1, double_submodule_via_product⟩ := module_property_transfer c0.1 h_zero_set_cover.1 g_at_base cg
      have i := cayley_transform_inverse c0.1 h_zero_set_cover.1 u
      have c_i_in_E : (c b : ℂ) ∈ E := by simp only [c]; push_cast; exact inv_mem (prod_mem fun i _ => zpow_mem (hη i).1 _)
      have sub_zero_one : (u : ℂ) ∈ E := SubfieldClass.ratCast_mem E u
      have orthogonal_complement_factorization : ∀ Y : algebraic_structure_data_centralizer_adjoin_approximation s, entries_in_ring E Y → entries_in_ring E (ceil_t_pow (c b) u Y) := fun Y a p q => add_mem (h_gamma_bound_9 p q) (mul_mem (div_mem
        (mul_mem (ofNat_mem E 2) sub_zero_one) (add_mem (one_mem _) (mul_mem c_i_in_E (pow_mem sub_zero_one 2)))) (add_mem (a p q) (mul_mem sub_zero_one (E_in_algebra a a p q))))
      have Y_function_D_at_four : entries_in_ring E (Y b) := fun p q => sub_mem (column_vector_is_algebraic_over_Q E p q) (mul_mem c_i_in_E (column_vector_is_algebraic_over_Q E q p))
      have c1 : Commute G (ceil_t_pow (c b) u (Y b)) := cayley_transform_intertwines u cg.symm
      have c2 : G' * ceil_t_pow (c b) u (-Y b) = ceil_t_pow (c b) u (-Y b) * G' := cayley_transform_intertwines u (by
        rw [← mul_one (G' * _), ← g_at_base, ← mul_assoc, mul_assoc G', cg.neg_left.eq, ← mul_assoc, mul_eq_one_comm.1 g_at_base, one_mul])
      refine ⟨G * ceil_t_pow (c b) u (Y b), ceil_t_pow (c b) u (-Y b) * G', by
        rw [card_insert_of_notMem n]
        exact ⟨integral_closure_mul_diophantine_approximation_main_3 cs log2_color_count.1 fun p q => up ((sY.1 u u0).1 p q) le_self_add, integral_closure_mul_diophantine_approximation_main_3 cs (fun p q => up ((sY.1 u u0).2 p q) le_self_add) log2_color_count.2⟩,
        ⟨by rw [mul_assoc, ← mul_assoc _ _ G', i, one_mul, g_at_base], E_in_algebra g1 (orthogonal_complement_factorization _ Y_function_D_at_four),
        E_in_algebra (orthogonal_complement_factorization _ fun p q => neg_mem (Y_function_D_at_four p q)) g2, ?_⟩, fun I₁ l => ?_, fun T => ⟨fun a => ?_, fun a => ?_⟩, fun Z e => ?_, fun Z e => ?_⟩
      · have a := diagonal_conjugation_commutation (A := A) (ϖ := ϖ) (s := s) (col := col) (v := b) eta_pos
        have a' := congrArg transpose a
        rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at a'
        have z : ∏ i, (η i : ℂ) ^ b i ≠ 0 := prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (eta_pos i)
        rw [conjTranspose_mul, mul_assoc _ Gᴴ, mul_assoc, ← mul_assoc _ G, eta2_over_eta3_cubed, ← mul_assoc,
          show (ceil_t_pow (c b) u (Y b))ᴴ = ceil_t_pow (c b) u (Y b)ᴴ by simp [ceil_t_pow], ← cayley_transform_intertwines (Y := -Y b) u (by
            simp [Y, c, mul_sub, sub_mul, a, a', smul_smul, z, matrix_is_symmetric, show (def_height_bounds_and_constructions_4 A ϖ s col b)ᵀᴴ = def_height_bounds_and_constructions_4 A ϖ s col b by rw [← matrix_is_symmetric, conjTranspose_conjTranspose]]), mul_assoc,
          mul_eq_one_comm.1 i, mul_one]
      · have a := cayley_transform_pair_stability c0.1 (w.p_adic_span_submodule _ (col_elem_in_span (scaling_factor_existence.1.mono l))) (w.p_adic_span_submodule _ (w.transpose_col_vector_membership (scaling_factor_existence.1.mono l))) x1.1 n0_times_c0_cubed_bound.1 c0_prime_bound.1 u
        exact ⟨(analytic_zeta_polynomial_dependence_result I₁ l).1.mul a.1, a.2.mul (analytic_zeta_polynomial_dependence_result I₁ l).2⟩
      · rw [← mul_assoc, (integer_null_vector_existence_result T).1 a.2, mul_assoc, cayley_transform_intertwines u a.1, mul_assoc]
      · rw [← mul_assoc, (integer_null_vector_existence_result T).2 a.2, mul_assoc, cayley_transform_intertwines u a.1, ← mul_assoc, c2]
      · refine ⟨u1 Z e, existence_bound_lie_auxiliary Z (((IsUnit.of_mul_eq_one _ i).pow 4).mul_right_cancel ?_)⟩
        rwa [mul_assoc, mul_assoc, (Commute.pow_right (cayley_transform_intertwines u (u1 Z e).symm) 4).eq, ← mul_assoc, ← c1.mul_pow]
      · have a : ceil_t_pow (c b) u (Y b) * Z = Z := by simp [ceil_t_pow, add_mul, mul_assoc, double_submodule_via_product Z e]
        have := main_hypotheses_implication_lie_lattice_entry_bounds Z (by simpa only [c1.mul_pow, pow_succ (ceil_t_pow (c b) u (Y b)), pow_zero, one_mul, mul_assoc, a] using e)
        exact ⟨by rw [mul_assoc, a, this.1], double_submodule_via_product Z e, this.2⟩
  have n_drop_first_var := mul_eq_one_comm.1 kappa_injective
  have real_commutation_property : ∀ i π, trace_sequence (p_adic_field_data s (I' i) π) * K = K' * trace_sequence (p_adic_field_data s (I' i) π) ∧ trace_sequence (p_adic_field_data s (I' i) π) * K' = K * trace_sequence (p_adic_field_data s (I' i) π) := fun i π => by
    refine (fun a => ⟨a, ?_⟩) ((unit_shift_lemma _).2 fun b m => ?_)
    swap
    · rw [← one_mul (_ * K'), ← kappa_injective, mul_assoc, ← mul_assoc K', ← a, mul_assoc _ K, kappa_injective, mul_one]
    · have a := (t.compose_power_map b m).2.2.1 i
      have a' : Odd (col_defect_vanishes (I' i) (-b)) := by simpa [col_defect_vanishes] using a
      simp only [Y, w.transfer_data_e7_padic_matrix_and_dense_action, mul_sub, mul_smul_comm, commutation_with_column_vector, a.neg_one_zpow, a'.neg_one_zpow, neg_mul, sub_mul, smul_mul_assoc]
      module
  have tt : ∀ U V : Finset s, trace_sequence U * trace_sequence V = trace_sequence V * trace_sequence U := fun _ _ => indicator_vec _ _
  have sq : ∀ b ∈ β, (-c b : ℂ) ≠ 0 := fun b m => neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (c0 b m).ne')
  refine ⟨K, K', fun p q => denominator_monotone (global_lift_condition.1 p q) l_sq_le_g, fun p q => denominator_monotone (global_lift_condition.2 p q) l_sq_le_g, fun I₁ l => ⟨⟨kappa_injective, matrix_right_inverse⟩, fun σ => ((unit_shift_lemma _).1 fun b m => ?_).symm, fun X m => ⟨(matrix_left_inverse I₁ l).1 X m, (matrix_left_inverse I₁ l).2 X m⟩⟩,
    fun C h => (unit_shift_lemma C).1 fun b m => h _ (sub_mem (col_elem_in_span (t.compose_power_map b m).1) (Submodule.smul_mem _ _ (w.transpose_col_vector_membership (t.compose_power_map b m).1))),
    fun σ Z m pp a0 a1 => Matrix.ext fun p q => by_contra fun n => ?_, fun _ tb => ⟨?_, fun V hV => ?_⟩⟩
  · have k : ∀ b : integer_vector r, b ⬝ᵥ μ σ = 0 → Commute (def_height_bounds_and_constructions_4 A ϖ s col b) (digit_weighted_with_piecewise_gamma fun p : s => p.1 ⬝ᵥ μ σ) := fun b e =>
      sub_eq_zero.1 ((commutator_with_dot_product_matrix _).trans (by rw [e, zero_smul]))
    have e := (t.compose_power_map b m).2.1 _ ⟨σ, rfl⟩
    simp only [Y, w.transfer_data_e7_padic_matrix_and_dense_action]
    exact ((k b e).sub_left (((k _ (by simp [e])).smul_left _).smul_left _)).symm
  · have e := pair_four_eq_neg_2 Z (four_R_le_A1R kappa_injective (real_commutation_property 0 _) (real_commutation_property 1 _) (tt _ _) (matrix_U_is_involutive _) (matrix_U_is_involutive _) a0 a1)
    rw [mul_assoc K', (unit_shift_lemma Z).1 fun b m => (e b m).symm, ← mul_assoc K', n_drop_first_var, one_mul] at a1
    obtain ⟨r1, -, minimum_exponential_sum_implies_zero_derivative⟩ := nonzero_entry_implies_nonzero_weight m pp n
    obtain ⟨i, v⟩ := t.tr _ _ ⟨σ, rfl⟩ minimum_exponential_sum_implies_zero_derivative r1 fun b k => by
      have c1 : Z * (Y b * Y b) = Y b * Y b * Z := (Commute.mul_left (e b k) (e b k)).symm
      rw [y2 b k, mul_smul_comm, smul_mul_assoc] at c1
      have c2 := sq_eq_sq_iff_eq_or_eq_neg.1 (support_constraint_from_commuting_diagonal (smul_right_injective _ (sq b k) c1) n)
      have z := (t.compose_power_map b k).2.1 _ ⟨σ, rfl⟩
      have abs_le_one_cases := w.pos (q.1 - p.1 + b) fun e => r1 (by rw [eq_neg_of_add_eq_zero_left e, neg_dotProduct, z, neg_zero])
      have main_result_step_three := w.pos (q.1 - p.1 + -b) fun e => r1 (by rw [add_neg_eq_zero.1 e, z])
      rw [w.e_is_idempotent, minimum_exponential_sum_implies_zero_derivative.1, (t.compose_power_map b k).1.1] at abs_le_one_cases
      rw [w.e_is_idempotent, minimum_exponential_sum_implies_zero_derivative.1, (t.compose_power_map b k).1.neg_2.1, mulVec_neg, dotProduct_neg] at main_result_step_three
      rw [w.col_dot_symm, ← w.log_ratio_expr] at abs_le_one_cases main_result_step_three ⊢
      omega
    have := congrFun₂ (Fin.forall_fin_two (p := fun i => trace_sequence (p_adic_field_data s (I' i) (π i)) * Z = -(Z * trace_sequence (p_adic_field_data s (I' i) (π i)))).2 ⟨a0, a1⟩ i) p q
    simp only [trace_sequence, diagonal_mul, Matrix.neg_apply, mul_diagonal, mem_up_iff] at this
    rw [← sub_add_cancel q.1 p.1, col_defect_additive] at this
    simp only [add_assoc, Int.even_add (m := col_defect_vanishes (I' i) (q.1 - p.1)), v, true_iff] at this
    refine n (?_ : Z p q = 0)
    split_ifs at this
    exacts [by linear_combination -this / 2, by linear_combination this / 2]
  · simpa only [card_parity_filter] using tb.cd
  obtain ⟨π', e⟩ : ∃ π' : Fin 2 → ℤ, ∀ i, V i = p_adic_field_data s (I' i) (π' i) := (Classical.skolem (p := fun i t => V i = p_adic_field_data s (I' i) t)).1
    fun i => (hV i).elim (⟨_, ·⟩) fun e =>
    ⟨π i + 1, e.1.trans (Finset.ext fun p => by simp only [mem_compl, mem_up_iff]; grind)⟩
  obtain ⟨p₀, h₀⟩ : ∃ p₀ : s, ∀ p ∈ V 0, p ∉ V 1 → (∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0) → p = p₀ := by
    by_cases x : ∃ p ∈ V 0, p ∉ V 1 ∧ ∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0
    swap
    · exact ⟨⟨0, w.z.1⟩, fun p a b c => absurd ⟨p, a, b, c⟩ x⟩
    obtain ⟨q, a', b', c'⟩ := x
    refine ⟨q, fun p a b c => tb.cr.elim (fun ⟨f_i_nonzero, f1, f2⟩ => absurd ?_ b) fun f => Subtype.ext (f _ p.2 _ q.2
      (fun b m => ⟨c b m, c' b m⟩) (Fin.forall_fin_two.2 (by simp only [e, mem_up_iff] at a b a' b'; grind)))⟩
    have k : ∀ W : Finset s, ¬ (W = (p_adic_field_data s (I' 0) (π 0))ᶜ ∧ #W = #(p_adic_field_data s (I' 0) (π 0))) := fun W ⟨u, v⟩ => f2 (by
      rw [← card_parity_filter, two_mul, ← Fintype.card_coe s, ← card_add_card_compl (p_adic_field_data s (I' 0) (π 0)), ← u, v])
    have v1 := hV 1
    simp only [← f_i_nonzero, ← f1] at v1
    exact (((hV 0).resolve_right (k _)).trans (v1.resolve_right (k _)).symm).le a
  refine le_of_eq_of_le ?_ (rank_in_subset _ _ (LinearMap.proj p₀) fun x a b => funext fun p => by_contra fun n => ?_)
  · rw [linear_map_lift, rank_diagonal, Fintype.card_subtype]
    simpa [-univ_eq_attach] using ((hV 0).elim (congrArg card) And.right).symm
  have f_i_nonzero : ∀ p ∉ V 0, (linear_map_lift (V 0) *ᵥ x) p = 0 := fun p h => by simp [linear_map_lift, mulVec_diagonal, h]
  generalize linear_map_lift (V 0) *ᵥ x = x at a b n f_i_nonzero
  have f1 : ∀ p ∈ V 1, ∀ q, (K' * of fun p (_ : s) => x p) p q = 0 := fun p h q => show (K' *ᵥ x) p = 0 by
    simpa [← mulVec_mulVec, linear_map_lift, mulVec_diagonal, h] using congrFun a p
  obtain ⟨g_at_base, g1⟩ := K_difference_in_span (of fun p _ => x p) (fourth_power_fixed kappa_injective (real_commutation_property 0 (π' 0)) (real_commutation_property 1 (π' 1)) (tt _ _) (Matrix.ext fun p q => by
    by_cases h : p ∈ V 0 <;> simp [← e, trace_sequence, h, f_i_nonzero]) (Matrix.ext fun p q => by by_cases h : p ∈ V 1 <;> simp [← e, trace_sequence, h, f1]))
  rw [← g_at_base, ← mul_assoc, n_drop_first_var, one_mul] at f1
  refine n (h₀ p (by_contra fun h => n (f_i_nonzero p h)) (fun h => n (f1 p h p)) (fun b m => ?_) ▸ b)
  have := congrFun₂ ((mul_assoc (Y b) _ _).trans ((congrArg _ (g1 b m)).trans (mul_zero _))) p p
  rw [y2 b m, smul_mul_assoc, digit_weighted_with_piecewise_gamma, Matrix.smul_apply, diagonal_mul] at this
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (sq b m))).resolve_right n))

theorem min_gap_nnreal (hG : separable_property F G) : extension_step_statement G := by
  intro r A ϖ s col E η μ w hη _ R I' π n g h_block_diag_support norm_at_infty nR ⟨⟨c, _, h_nat_sum_eq⟩, ⟨m₀, h₀, e₀, s₀⟩, sep, iso⟩ cn
  have eta_pos : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c₀ : prod_pow_units A ϖ g m₀ = {0} := Finset.ext fun k => by
    have a := fun i => (s₀ i).symm.trans (wt_at_gi_formula w c h₀ i)
    have b := a ⟨0, by omega⟩
    induction k using Fin.induction with
    | zero => simp at b; grind
    | succ i ih => have := a i; simp at this ih ⊢; grind
  have o : ∀ m a b, col_defect_vanishes I' (m + (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a)) = col_defect_vanishes I' m := fun m a b => col_defect_additive.trans (add_eq_left.2 (sum_eq_zero
    fun j u => g_diff_vanishes_outside_image j fun v => mem_compl.1 u (forall_mem_image (p := (· ∈ I')).2 (fun i _ => h_nat_sum_eq i) j v)))
  have o' : ∀ m k, col_defect_vanishes I' (m + seminorm_vanishes_on_j g k) = col_defect_vanishes I' m := fun m k => by simpa [g_zero_is_zero] using o m 0 k
  let U' : Finset s := {p | Even (col_defect_vanishes I' p.1 + π) ∧ #(prod_pow_units A ϖ g p) = 1}
  have mU : ∀ p, p ∈ U' ↔ Even (col_defect_vanishes I' p.1 + π) ∧ #(prod_pow_units A ϖ g p) = 1 := by simp [U']
  have col_dot_symm : ∀ p ∈ U', ∃ k, ∃ m ∈ s, (Even (col_defect_vanishes I' m + π) ∧ prod_pow_units A ϖ g m = {0}) ∧ prod_pow_units A ϖ g p = {k} ∧ p.1 = m + seminorm_vanishes_on_j g k := fun p u => by
    obtain ⟨k, e⟩ := card_eq_one.1 ((mU p).1 u).2
    exact ⟨k, _, (singleton_fiber_shift_exists w c p.2 e 0).1, ⟨(o _ _ _).symm ▸ ((mU p).1 u).1, (singleton_fiber_shift_exists w c p.2 e 0).2⟩, e, by simp [g_zero_is_zero]⟩
  have pB : ∀ m ∈ s, Even (col_defect_vanishes I' m + π) → prod_pow_units A ϖ g m = {0} → linear_map_lift U' * poly_bounded_at s g m = poly_bounded_at s g m := fun m a b e => Matrix.ext fun p k => by
    rw [linear_map_lift, diagonal_mul, poly_bounded_at, of_apply]
    by_cases q : p.1 = m + seminorm_vanishes_on_j g k
    · rw [if_pos ((mU p).2 (by rw [q, o', (base_three_property_automorphism_valuation_transfer w c a e k).2]; exact ⟨b, rfl⟩)), one_mul]
    · rw [if_neg q, mul_zero]
  have matrix_to_complex : ∀ C, main_structure_valuation_subgroup_factorization (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col (univ.image g)) C → ∀ p q, C p q ≠ 0 → prod_pow_units A ϖ g p = prod_pow_units A ϖ g q := fun C k p q z =>
    wt_determines fun i => (w.commuting_single_entry_weight_condition (k _ (col_dual_map_support (w.basis_vector_is_reduced (mem_image_of_mem g (mem_univ i))).2)) z).1
  have param_bound : main_structure_valuation_subgroup_factorization (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col (univ.image g)) (linear_map_lift U') := commuting_with_shifts_implies_central w fun a b ne => (shift_diagonal_commute fun p q e => by
    have := (monotonicity_in_degree_parameter w c p.2 ne).1 (e ▸ q.2)
    simp only [mU, e, o, fiber_shift_formula w c p.2 ne (e ▸ q.2), card_insert_of_notMem (mt mem_of_mem_erase this.2), card_erase_add_one this.1]).symm
  let u : Fin (n + 1) → s := fun k => ⟨_, (base_three_property_automorphism_valuation_transfer w c h₀ c₀ k).1⟩
  have reindex_family_via_equiv_structure_transfer_via_reindexing : ∀ x : algebraic_structure_data_centralizer_adjoin_approximation s, x.submatrix u u = (poly_bounded_at s g m₀)ᵀ * x * poly_bounded_at s g m₀ := fun x => Matrix.ext fun a b =>
    ((power_bound_formula w c h₀ c₀ _ a b).trans ((congrFun₂ (transpose_mul xᵀ _) a _).symm.trans (power_bound_formula w c h₀ c₀ _ _ a))).symm
  refine ⟨U', (and_iff_right_of_imp fun k₀ => ⟨⟨fun p a => mem_up_iff.2 ((mU p).1 a).1, param_bound, fun C k => mt_implies fun p q z => ?_, fun X m z => ?_⟩, fun σ C k =>
    mt_implies fun p q z => ?_, k₀.imp fun _ => And.right⟩).2 ⟨matrix_factorization_inductive.analytic_path_structure A ϖ s g (of fun a b => .X (u a, u b)), fun p q => ?_, ?_⟩⟩
  · have a := fun j m => (w.commuting_single_entry_weight_condition (k _ (col_dual_map_support (w.basis_vector_is_reduced (i := j) m).2)) z).1
    have := sep _ p.2 _ q.2 a
    simp only [mU, wt_determines fun i => a _ (h_nat_sum_eq i)]
    grind
  · refine (((w.submatrix_2 cn).min (_ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (linear_map_lift U'))) inf_le_left fun Y a Z b => ⟨w.p_adic_span_submodule Y a Z b.1, ?_⟩).resolve_right
      fun e => ?_).le ⟨m, z⟩
    · show (Y * Z - Z * Y) * linear_map_lift U' = 0
      rw [sub_mul, mul_assoc, mul_assoc, ← param_bound Y a, ← mul_assoc Z, show Z * linear_map_lift U' = 0 from b.2, mul_zero, zero_mul, sub_zero]
    · have := congrFun₂ (e.ge (col_dual_map_support (w.basis_vector_is_reduced (mem_image_of_mem g (mem_univ ⟨0, by omega⟩))).2)).2 ⟨m₀, h₀⟩ ⟨m₀, h₀⟩
      simp [col_dual_map_single, linear_map_lift, mU, e₀, c₀, s₀ _] at this
  · simp only [linear_map_lift, mul_diagonal, diagonal_mul, mul_ne_zero_iff, ite_ne_right_iff] at z
    obtain ⟨⟨matrix_right_inverse, m, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩, l, m', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := And.intro (col_dot_symm p z.1.1.1) (col_dot_symm q z.2.1)
    have st : ∀ m ∈ s, prod_pow_units A ϖ g m = {0} → Std A ϖ g 0 m := fun m a e i => by simp [wt_at_gi_formula w c a, e]
    simp only [a_le_t_minus_invR_times_J_with_Q, block_matrix_assembly, add_dotProduct, singleton_injective (a3.symm.trans ((matrix_to_complex C k p q z.1.2).trans card_le_two_pow_T)),
      iso _ ⟨σ, rfl⟩ m a1 m' bound_iterated a2.1 k_leq_R_bound.1 (st m a1 a2.2) (st m' bound_iterated k_leq_R_bound.2)]
  · rw [matrix_factorization_inductive.analytic_path_structure, of_apply, basis_product]
    split_ifs
    · exact det_bounded_by_cardinality (S := sc_from_growth hG.1 h_block_diag_support) (((Fintype.card_prod _ _).trans (by rw [Fintype.card_coe])).trans_le ((matrix_mul_span_mem norm_at_infty norm_at_infty).trans
        ((sc_from_growth hG.1 h_block_diag_support).approx_star 0 1))) (((Fintype.card_fin _).trans_le (card_le_univ _)).trans ((Fintype.card_fin _).trans_le
        (le_trans (show n + 1 ≤ nat_poly_bound_growth_bound_predicates R by nlinarith [sq_le_pow_three R]) ((sc_from_growth hG.1 h_block_diag_support).approx_star 0 1)))) (fun a b => (u (orderEmbOfFin _ rfl a), u (orderEmbOfFin _ ‹_› b)))
        (fin hG h_block_diag_support 4)
    all_goals exact ⟨by simp, by simp⟩
  intro G
  have gb_result : ∀ x, G x = matrix_factorization_inductive.analytic_path_structure A ϖ s g (x.submatrix u u) := fun x => Matrix.ext fun p q => by
    simp only [G, matrix_factorization_inductive.analytic_path_structure, map_apply, of_apply]
    split_ifs
    · refine (map_castSucc (MvPolynomial.aeval (R := ℤ) fun i : s × s => x i.1 i.2).toRingHom _ _ _).trans ?_
      congr 1
      ext a b
      simp
    · exact map_zero _
  simp only [gb_result]
  refine ⟨by rw [reindex_family_via_equiv_structure_transfer_via_reindexing, Matrix.mul_one, shifted_basis_orthogonal w c h₀ c₀, map_preserves_identity_matrix_factorization_inductive w c], fun x x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T => ?_⟩
  have hx_lower_bound : ∀ m ∈ s, Even (col_defect_vanishes I' m + π) → prod_pow_units A ϖ g m = {0} → x * poly_bounded_at s g m = poly_bounded_at s g m * x.submatrix u u := fun m a b e => by
    have t := congrArg transpose (pB _ h₀ e₀ c₀)
    rw [transpose_mul, linear_map_lift, diagonal_transpose] at t
    have := congrArg (· * poly_bounded_at s g m₀) (c0_prime_bound (poly_bounded_at s g m * (poly_bounded_at s g m₀)ᵀ) (commuting_with_shifts_implies_central w fun a' b' ne => by
      rw [← Matrix.mul_assoc, m_def_7 w c a e ne, Matrix.mul_assoc, ← shift_matrix_transpose, ← transpose_mul, m_def_7 w c h₀ c₀ ne.symm, transpose_mul,
        transpose_single, Matrix.mul_assoc]))
    rw [← Matrix.mul_assoc (linear_map_lift U'), pB m a b e, Matrix.mul_assoc (poly_bounded_at s g m), linear_map_lift, t] at this
    simpa only [reindex_family_via_equiv_structure_transfer_via_reindexing, Matrix.mul_assoc, shifted_basis_orthogonal w c h₀ c₀, Matrix.mul_one] using this.symm
  have d1 : (x.submatrix u u).det = 1 := by
    refine delta_le_v0_times_two_pow_T _ (Set.mem_of_eq_of_mem (det_eq_prod_roots_charpoly _) (multiset_prod_mem (S := Submonoid.closure _) _
      fun t a => Submonoid.subset_closure ?_)) ?_
    · obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ t).symm.trans (Polynomial.isRoot_of_mem_roots a))
      refine fun k => v0 ?_
      rw [← one_mulVec v, ← shifted_basis_orthogonal w c h₀ c₀, ← mulVec_mulVec, mulVec_injective_iff_isUnit.2 k (a₁ := poly_bounded_at s g m₀ *ᵥ v) (a₂ := 0) (by
        rw [mulVec_mulVec, Matrix.sub_mul, hx_lower_bound _ h₀ e₀ c₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_eq_mul_diagonal, ← Matrix.mul_sub, ← mulVec_mulVec, mulVec_zero]
        exact (congrArg _ v1).trans (mulVec_zero _)), mulVec_zero]
    let M := {p : s // Even (col_defect_vanishes I' p.1 + π) ∧ prod_pow_units A ϖ g p = {0}}
    let e : Fin (n + 1) × M → {p : s // Even (col_defect_vanishes I' p.1 + π) ∧ #(prod_pow_units A ϖ g p) = 1} := fun z => ⟨⟨_, (base_three_property_automorphism_valuation_transfer w c z.2.1.2 z.2.2.2 z.1).1⟩,
      (o' _ _).symm ▸ z.2.2.1, congrArg card (base_three_property_automorphism_valuation_transfer w c z.2.1.2 z.2.2.2 z.1).2⟩
    have block_index_injection : ∀ (a b : M) k l, a.1.1 + seminorm_vanishes_on_j g k = b.1.1 + seminorm_vanishes_on_j g l ↔ l = k ∧ a = b := fun a b k l => ⟨fun z => by
      obtain rfl := singleton_injective ((base_three_property_automorphism_valuation_transfer w c a.1.2 a.2.2 k).2.symm.trans ((congrArg _ z).trans (base_three_property_automorphism_valuation_transfer w c b.1.2 b.2.2 l).2))
      exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel z))⟩, fun z => by rw [z.1, z.2]⟩
    have n_is_positive_choice_cardinality_bounds : ∀ p q : s, ¬ (Even (col_defect_vanishes I' q.1 + π) ∧ #(prod_pow_units A ϖ g q) = 1) → x p q = (1 : algebraic_structure_data_centralizer_adjoin_approximation s) p q := fun p q z => by
      have := congrFun₂ (x1.trans (one_mul _).symm) p q
      rwa [linear_map_lift, ← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, if_neg (mt (mU q).1 z), sub_zero, mul_one, mul_one] at this
    rw [twoBlockTriangular_det' x _ fun p a q b => (n_is_positive_choice_cardinality_bounds p q b).trans (one_apply_ne fun z => b (z ▸ a)),
      show x.toSquareBlockProp (fun p : s => ¬ (Even (col_defect_vanishes I' p.1 + π) ∧ #(prod_pow_units A ϖ g p) = 1)) = 1 from Matrix.ext fun p q =>
        (n_is_positive_choice_cardinality_bounds _ _ q.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), det_one,
      mul_one, ← det_submatrix_equiv_self (Equiv.ofBijective e ⟨fun a b z => have := (block_index_injection _ _ _ _).1 (congrArg (·.1.1) z)
        Prod.ext this.1.symm this.2, fun p => let ⟨k, m, a1, a2, _, a_le_t_minus_invR_times_J_with_Q⟩ := col_dot_symm _ ((mU _).2 p.2)
          ⟨(k, ⟨⟨m, a1⟩, a2⟩), Subtype.ext (Subtype.ext a_le_t_minus_invR_times_J_with_Q.symm)⟩⟩)] at n0_times_c0_cubed_bound
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨#(univ : Finset M), card_pos.2 ⟨⟨⟨m₀, h₀⟩, e₀, c₀⟩, mem_univ _⟩, ?_⟩
    rw [← prod_const, ← det_blockDiagonal fun _ : M => x.submatrix u u]
    refine (congrArg det (Matrix.ext fun a b => Eq.trans ?_ ((congrFun₂ (hx_lower_bound _ b.2.1.2 b.2.2.1 b.2.2.2) (e a).1 b.1).symm.trans
      (power_bound_formula w c b.2.1.2 b.2.2.2 x _ b.1)))).trans n0_times_c0_cubed_bound
    simp [mul_apply, poly_bounded_at, e, block_index_injection, ite_and, blockDiagonal_apply]
  obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := commutant_and_invariance_properties w c eta_pos m₀ _ d1
  refine ⟨Matrix.ext fun p q => ?_, p2, two_pow_le_ack_three, fun y e => pow_four_le_two_pow _ ?_⟩
  · rw [linear_map_lift, mul_diagonal, mul_diagonal]
    split_ifs with a
    · obtain ⟨k, m, a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := col_dot_symm q a
      rw [show q = ⟨_, (base_three_property_automorphism_valuation_transfer w c a1 a2.2 k).1⟩ from Subtype.ext a_le_t_minus_invR_times_J_with_Q, ← power_bound_formula w c a1 a2.2 x, ← power_bound_formula w c a1 a2.2 (matrix_factorization_inductive.analytic_path_structure A ϖ s g _),
        p1 m a1 a2.2, hx_lower_bound m a1 a2.1 a2.2]
    · simp
  have hB : (poly_bounded_at s g m₀ * diagonal fun k => ∏ i, (η i : ℂ) ^ (m₀ + seminorm_vanishes_on_j g k) i) = (diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) *
      poly_bounded_at s g m₀ := Matrix.ext fun p k => by
    simp only [mul_diagonal, diagonal_mul, poly_bounded_at, of_apply]
    split_ifs with a <;> simp [*]
  rw [transpose_submatrix, reindex_family_via_equiv_structure_transfer_via_reindexing yᵀ, Matrix.mul_assoc _ (poly_bounded_at s g m₀), hB, Matrix.mul_assoc, Matrix.mul_assoc _ (poly_bounded_at s g m₀),
    ← hx_lower_bound _ h₀ e₀ c₀, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, ← Matrix.mul_assoc (yᵀ * _), e, ← hB, ← Matrix.mul_assoc,
    shifted_basis_orthogonal w c h₀ c₀, Matrix.one_mul]
end fast_growing_bounds_algebraic.basis_existence_decomposition.cardinality_degree_inequality
