module

public import Proofs.infimum_step_function_bound
public import Proofs.vandermonde_linear_factors
public import Proofs.lattice_sublattice_norm

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

private theorem eval_shift_by_prime_multiple (v : ℤ) {q : ℕ} (e : ℕ) (i : Fin q) :
    ite_choice ℤ (fun _ : Unit => i) * generalized_vandermonde_matrix_additive_combinatorics_sieve (P : ℕ) v q e = padic_matrix_height_bounds.ev (v + (P : ℕ) * (i : ℕ)) e := by
  ext k j
  simp [Matrix.mul_apply, ite_choice, generalized_vandermonde_matrix_additive_combinatorics_sieve, padic_matrix_height_bounds.ev_eq_pow]

private theorem relation_subadditivity_under_matrix_power (T : ring_like_structure_on_relation) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
    (set_indicator_representation : Matrix (Fin q) (Fin e) ℤ) :
    T.rel S ((U.pow (Fin q)).preimage_2 set_indicator_representation) ≤
      ∑ i : Fin q, T.rel S (U.preimage_2 (ite_choice ℤ (fun _ : Unit => i) * set_indicator_representation)) := by
  classical
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_pow_eq_inf_comap]
  have key : ∀ s : Finset (Fin q), T.rel S ((s.inf fun i => U.preimage_2 (ite_choice ℤ fun _ : Unit => i)).preimage_2 set_indicator_representation) ≤
      ∑ i ∈ s, T.rel S (U.preimage_2 (ite_choice ℤ (fun _ : Unit => i) * set_indicator_representation)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.inf_empty, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_top, Finset.sum_empty]
      exact le_of_eq (T.rel_zero_of_le le_top)
    · intro a s ha ih
      rw [Finset.inf_insert, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, Finset.sum_insert ha, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
      set valuation_embedding_lifting := U.preimage_2 (ite_choice ℤ (fun _ : Unit => a) * set_indicator_representation) with h_analytic_at
      set field_bound_b_exponential := (s.inf fun i => U.preimage_2 (ite_choice ℤ fun _ : Unit => i)).preimage_2 set_indicator_representation with h_kappa_prop
      refine (distance_structure_entropy_decomposition_determinant.rel_triangle_ineq T.todistance_structure_entropy_decomposition_determinant S (S ⊓ valuation_embedding_lifting) (valuation_embedding_lifting ⊓ field_bound_b_exponential)).trans ?_
      rw [T.rel_inf_eq_rel]
      refine add_le_add le_rfl (le_trans ?_ ih)
      rw [inf_comm valuation_embedding_lifting field_bound_b_exponential]
      exact distance_structure_entropy_decomposition_determinant.rel_meet_contract T.todistance_structure_entropy_decomposition_determinant S field_bound_b_exponential valuation_embedding_lifting
  exact key Finset.univ

private theorem cast_zmod_to_nat_mod (v : ℤ) : a1_2 P (v : ZMod P) = (v : algebraic_closure_zmod P) := by
  unfold a1_2
  rw [ZMod.natCast_val, ZMod.cast_intCast]
  exact dvd_refl _

private theorem trunc_matrix_identity_for_zmod (v : ℤ) (q e : ℕ) :
    trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P (v : ZMod P))) q e =
      matrix_map_int_to_ring (algebraic_closure_zmod P) (trunc ℤ q e * left_J_negation !![(1 : ℤ), v; 0, 1] e) := by
  have hg : (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P (v : ZMod P)) : Matrix (Fin 2) (Fin 2) (algebraic_closure_zmod P)) = !![1, -(v : algebraic_closure_zmod P); 0, 1] := by
    simp [one_point_matrix_matrix_step_filtration_foundations, zmod_to_one_point, cast_zmod_to_nat_mod]
  have hinv : (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P (v : ZMod P))) e)⁻¹ = left_J_negation !![(1 : algebraic_closure_zmod P), (v : algebraic_closure_zmod P); 0, 1] e := by
    apply Matrix.inv_eq_left_inv
    rw [← mul_anti, hg, Matrix.mul_fin_two, ← matrix_fn_identity (A := algebraic_closure_zmod P) e]
    congr 1
    rw [Matrix.one_fin_two]
    simp
  unfold trunc_times_inverse
  rw [hinv]
  show _ = (trunc ℤ q e * left_J_negation !![(1 : ℤ), v; 0, 1] e).map (Int.castRingHom (algebraic_closure_zmod P))
  rw [Matrix.map_mul, matrix_fn_commutes_with_map]
  congr 1
  · ext i j
    simp [trunc]
  · congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem sub_preserved_under_matrix_map (T : ring_like_structure_on_relation) {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : T.Sub ι}
    (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ := by
  refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono g ho).trans ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow] at hx ⊢
  intro k
  have hsum : (∑ i, fun _ : Unit => g k i • x i) ∈ T.o.1 :=
    Submodule.sum_mem _ fun i _ => by
      have h1 := Submodule.smul_mem _ (g k i) (hx i)
      convert h1 using 1
      all_goals (try (funext u; exact (int_smul_eq_zsmul T.mod _ _).symm))
  convert hsum using 1
  funext u
  simp only [Finset.sum_apply, mulVec_apply_x]
  exact Finset.sum_congr rfl fun c _ => by
    exact int_smul_eq_zsmul T.mod _ _

private theorem mod_p_matrix_equality {q e : ℕ} {sign_matching_condition M : Matrix (Fin q) (Fin e) ℤ} (h : ∀ i j, ((P : ℕ) : ℤ) ∣ sign_matching_condition i j - M i j) :
    matrix_map_int_to_ring (algebraic_closure_zmod P) sign_matching_condition = matrix_map_int_to_ring (algebraic_closure_zmod P) M := by
  ext i j
  simp only [matrix_map_int_to_ring, Matrix.map_apply]
  have := (CharP.intCast_eq_zero_iff (algebraic_closure_zmod P) (P : ℕ) _).2 (h i j)
  push_cast at this
  exact sub_eq_zero.1 this

private theorem sum_bound_padic_val (𝔟 : integral_element_structure A.M) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (E e : ℕ)
    (monic_power_data : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, infimum_def P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤
      q * E * 𝔟.rank_in_subset - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((basis_to_module_map P 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P (v : ZMod P))) q e)) := by
  classical
  obtain ⟨sign_matching_condition, V, L, h_eval_eq_17, h_lv_zero, h_intro_var_60, -⟩ := vandermonde_factorization_with_divisibility (P : ℕ) P.2 v hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := A.conjugate_tau P (𝔟.b e) with h_s_def_3
  set set_indicator_representation := generalized_vandermonde_matrix_additive_combinatorics_sieve (P : ℕ) v q e with h_indicator_repr
  have hSP : (A.pl P).T.is_admissible_sub S := (A.approx_dual_basis P (𝔟.b e)).1
  have h_valuation_eq : ∀ (ι : Type) [Fintype ι], (A.pl P).T.o.pow ι ∈ (A.pl P).T.C ι := fun ι _ => (A.pl P).T.pointwise_bound ι ((A.pl P).T.o_in_C_unit ι)
  set U : (A.pl P).T.Sub Unit := (A.pl P).T.nat_poly_bound_growth_bound_predicates (E : ℝ) ((A.pl P).T.o.pow Unit) with hU
  have existence_special_eigenvector : ∀ i : Fin q, infimum_def P 𝔟 (v + (P : ℕ) * (i : ℕ)) E +
      ((A.pl P).T.rel (S.map (padic_matrix_height_bounds.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal ≤ E * 𝔟.rank_in_subset ∧
      (A.pl P).T.rel (S.map (padic_matrix_height_bounds.ev (v + (P : ℕ) * (i : ℕ)) e)) U ≠ ⊤ := by
    intro i
    set s : ℤ := v + (P : ℕ) * (i : ℕ) with hs
    set I := A.conjugate_tau P (𝔟.box_sum_over_finite_set ((s : ℚ), 1)) with eq_i_def
    have hIP : (A.pl P).T.is_admissible_sub I := (A.approx_dual_basis P _).1
    have h_rank_eq : (A.pl P).T.rank_in_subset I = 𝔟.rank_in_subset := by
      rw [eq_i_def, (A.approx_dual_basis P _).2, 𝔟.norm_of_eq_step_size (p := ((s : ℚ), 1)) (by simp)]
    have hρ : 0 ≤ 𝔟.rank_in_subset := h_rank_eq ▸ ENNReal.toReal_nonneg
    have hY : S.map (padic_matrix_height_bounds.ev s e) ≤ I := by
      refine (A.op_commutes_with P (padic_matrix_height_bounds.ev s e) (𝔟.b e)).trans ((A.conjugate_tau P).monotone ?_)
      rw [padic_matrix_height_bounds.ev_eq]
      exact le_iSup (fun e => (𝔟.b e).map (row_vector_from_pair ((s : ℚ), 1) e)) e
    have hsum := padic_matrix_height_bounds.rel_join_additivity (T := (A.pl P).T) hIP hY (Nat.cast_nonneg (α := ℝ) E)
    rw [h_rank_eq] at hsum
    have kernel_nonzero : (A.pl P).T.rel I (S.map (padic_matrix_height_bounds.ev s e) ⊔ (A.pl P).T.nat_poly_bound_growth_bound_predicates (E : ℝ) I) + (A.pl P).T.rel (S.map (padic_matrix_height_bounds.ev s e)) U ≠ ⊤ := by
      rw [hsum]; exact ENNReal.ofReal_ne_top
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 kernel_nonzero
    refine ⟨?_, h2⟩
    have h_to_real_sum := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) hρ)] at h_to_real_sum
    have hle : infimum_def P 𝔟 s E ≤ ((A.pl P).T.rel I (S.map (padic_matrix_height_bounds.ev s e) ⊔ (A.pl P).T.nat_poly_bound_growth_bound_predicates (E : ℝ) I)).toReal := by
      unfold infimum_def
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact ENNReal.toReal_nonneg⟩ e
    linarith
  have height_bound_bilinear : ∀ i : Fin q, (A.pl P).T.rel (S.map (padic_matrix_height_bounds.ev (v + (P : ℕ) * (i : ℕ)) e)) U =
      (A.pl P).T.rel S (U.preimage_2 (ite_choice ℤ (fun _ : Unit => i) * set_indicator_representation)) := by
    intro i
    rw [h_indicator_repr, eval_shift_by_prime_multiple, distance_structure_entropy_decomposition_determinant.rel_map_commutation (A.pl P).T.todistance_structure_entropy_decomposition_determinant]
  set B := (A.pl P).T.nat_poly_bound_growth_bound_predicates (E : ℝ) ((A.pl P).T.o.pow (Fin q)) with b_def
  set C' := (A.pl P).T.nat_poly_bound_growth_bound_predicates ((E : ℝ) - w) ((A.pl P).T.o.pow (Fin q)) with h_c_def_3
  have h_dep_2 : U.pow (Fin q) = B := by
    rw [hU, b_def, ring_like_structure_on_relation.sub_pow_unit_eq_id, ring_like_structure_on_relation.power_le_exp_ge_two (T := (A.pl P).T) _ (by simpa [ring_like_structure_on_relation.sub_pow_unit_eq_id] using h_valuation_eq Unit)]
  have hBC : B ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.power_in_span _ _ (h_valuation_eq _)
  have one_point_weighted_sum_probabilistic_independence_bounds : S ⊓ B.preimage_2 set_indicator_representation ≤ C'.preimage_2 sign_matching_condition := by
    set Z := S ⊓ B.preimage_2 set_indicator_representation with z_def_3
    have hZC : Z ∈ (A.pl P).T.C (Fin e) := (A.pl P).T.inf_map_2 set_indicator_representation S hSP.1 B hBC
    have hXC : Z.map sign_matching_condition ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.map_preserves sign_matching_condition Z hZC
    have h_sieve_params : (Z.map sign_matching_condition).map V ≤ B := by
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← h_eval_eq_17]; exact matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 inf_le_right
    have hc0 : ((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')
    have h_aeval_eq_submodule : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      have logHeight_nat_bound : (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) =
          (((P : ℕ) ^ (q - 1) * (q - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      rw [logHeight_nat_bound, padicValInt.of_nat]
    have hell : matroid_structure_entropy_decomposition_determinant_4.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        (Z.map sign_matching_condition) = (A.pl P).T.nat_poly_bound_growth_bound_predicates (w : ℝ) (Z.map sign_matching_condition) := by
      rw [A.cross_rel P (Z.map sign_matching_condition) hXC _ hc0, h_aeval_eq_submodule]
    have h_submodule_pow_le : (A.pl P).T.nat_poly_bound_growth_bound_predicates (w : ℝ) (Z.map sign_matching_condition) ≤ B := by
      rw [← hell]
      calc matroid_structure_entropy_decomposition_determinant_4.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
            (Z.map sign_matching_condition) = ((Z.map sign_matching_condition).map V).map L := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp L V (Z.map sign_matching_condition), h_lv_zero]
        _ ≤ B.map L := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono L h_sieve_params
        _ ≤ B := by
          rw [b_def, ← ring_like_structure_on_relation.phi_map_matrix_commutes (T := (A.pl P).T) _ L (h_valuation_eq _)]
          exact (ring_like_structure_on_relation.strict_mono_iff (T := (A.pl P).T) _ ((A.pl P).T.map_preserves L _ (h_valuation_eq _)) (h_valuation_eq _)).2 (sub_preserved_under_matrix_map (A.pl P).T L le_rfl)
    have hX : Z.map sign_matching_condition ≤ C' := by
      have h2 : (A.pl P).T.nat_poly_bound_growth_bound_predicates (w : ℝ) C' = B := by
        rw [h_c_def_3, b_def, ← ring_like_structure_on_relation.add_apply_2 (T := (A.pl P).T) _ _ (h_valuation_eq _)]; congr 1; ring
      refine (ring_like_structure_on_relation.strict_mono_iff (T := (A.pl P).T) (w : ℝ) hXC ((A.pl P).T.power_in_span _ _ (h_valuation_eq _))).1 ?_
      rw [h2]; exact h_submodule_pow_le
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 hX
  have hrel : (A.pl P).T.rel (S.map sign_matching_condition) C' ≤ (A.pl P).T.rel S (B.preimage_2 set_indicator_representation) := by
    rw [distance_structure_entropy_decomposition_determinant.rel_map_commutation (A.pl P).T.todistance_structure_entropy_decomposition_determinant, ← (A.pl P).T.rel_inf_eq_rel S (B.preimage_2 set_indicator_representation)]
    exact distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties (A.pl P).T.todistance_structure_entropy_decomposition_determinant S one_point_weighted_sum_probabilistic_independence_bounds
  have house_pow_le_pow_house : (A.pl P).T.rel S (B.preimage_2 set_indicator_representation) ≤ ∑ i : Fin q, (A.pl P).T.rel (S.map (padic_matrix_height_bounds.ev (v + (P : ℕ) * (i : ℕ)) e)) U := by
    rw [← h_dep_2]
    refine (relation_subadditivity_under_matrix_power (A.pl P).T S U set_indicator_representation).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (height_bound_bilinear i).symm
  have hfin : ∑ i : Fin q, (A.pl P).T.rel (S.map (padic_matrix_height_bounds.ev (v + (P : ℕ) * (i : ℕ)) e)) U ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (existence_special_eigenvector i).2
  set X := S.map sign_matching_condition with h_ratio_quantity_eq
  have x_in_cubic_curve : X ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.map_preserves sign_matching_condition S hSP.1
  have h_subset_orbit : X ≤ (A.pl P).T.o.pow (Fin q) := sub_preserved_under_matrix_map (A.pl P).T sign_matching_condition hSP.2.1
  have hconv := ring_like_structure_on_relation.convex_on (T := (A.pl P).T) x_in_cubic_curve h_subset_orbit
  set t : ℝ := (E : ℝ) - w with t_def
  have main_hypothesis_bundle_instance : 1 ≤ t := by rw [t_def]; linarith
  have cross_rel_zero : (A.pl P).T.cross_rel X 0 = 0 := by
    unfold ring_like_structure_on_relation.cross_rel
    rw [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (T := (A.pl P).T) (h_valuation_eq _), (A.pl P).T.rel_zero_of_le h_subset_orbit]; rfl
  have cross_rel_bound : t * (A.pl P).T.cross_rel X 1 ≤ (A.pl P).T.cross_rel X t := by
    have height_of_finite_family_nonneg : 0 < t := by linarith
    have ha : (0 : ℝ) ≤ 1 - 1 / t := by rw [sub_nonneg, div_le_one height_of_finite_family_nonneg]; exact main_hypothesis_bundle_instance
    have hb : (0 : ℝ) ≤ 1 / t := by positivity
    have hab : (1 - 1 / t) + 1 / t = (1 : ℝ) := by ring
    have := hconv.2 (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 height_of_finite_family_nonneg.le) ha hb hab
    simp only [smul_eq_mul, mul_zero, zero_add, cross_rel_zero] at this
    rw [one_div_mul_cancel height_of_finite_family_nonneg.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left this height_of_finite_family_nonneg.le
    rw [← mul_assoc, mul_one_div_cancel height_of_finite_family_nonneg.ne', one_mul] at h3
    exact h3
  have left_kernel_of_one_minus_eps : finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((basis_to_module_map P 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P (v : ZMod P))) q e)) =
      (A.pl P).T.cross_rel X 1 := by
    rw [trunc_matrix_identity_for_zmod, ← mod_p_matrix_equality P h_intro_var_60]
    exact red_eq_pl P sign_matching_condition (𝔟.b e)
  have sum_swap : t * (A.pl P).T.cross_rel X 1 ≤ ∑ i : Fin q, ((A.pl P).T.rel (S.map (padic_matrix_height_bounds.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal := by
    refine cross_rel_bound.trans ?_
    rw [← ENNReal.toReal_sum fun i _ => (existence_special_eigenvector i).2]
    exact ENNReal.toReal_mono hfin (hrel.trans house_pow_le_pow_house)
  have finsum_eq_sum_eval_bound : ∑ i : Fin q, infimum_def P 𝔟 (v + (P : ℕ) * (i : ℕ)) E +
      ∑ i : Fin q, ((A.pl P).T.rel (S.map (padic_matrix_height_bounds.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal ≤ q * E * 𝔟.rank_in_subset := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (existence_special_eigenvector i).1).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [left_kernel_of_one_minus_eps]
  linarith

theorem sum_bound_mod_p {𝔟 : integral_element_structure A.M} (h : 𝔟.bdd_above_condition) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, infimum_def P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤ 2 * q ^ 2 * 𝔟.rank_in_subset + E * prime_exponent_existence P 𝔟 (v : ZMod P) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := vandermonde_factorization_with_divisibility (P : ℕ) P.2 v hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with h_w_def_2
  have hρ : 0 ≤ 𝔟.rank_in_subset := by
    rw [← 𝔟.norm_of_eq_step_size (p := ((0 : ℚ), (1 : ℚ))) (by simp), ← (A.approx_dual_basis P _).2]
    exact ENNReal.toReal_nonneg
  have add_order_eq_n_2 : 0 ≤ prime_exponent_existence P 𝔟 (v : ZMod P) q := nonneg_additive_combinatorics_sieve_5 P h _ q
  have left_kernel_of_one_minus_eps : finite_strict_complete_distance.theta_log_map (field_supremum_map P 𝔟 (v : ZMod P) q) ≤ q * 𝔟.rank_in_subset := by
    have := add_order_eq_n_2; unfold prime_exponent_existence at this; linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_or_gt E w with monic_power_data | monic_power_data
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast monic_power_data.trans hw
    have h2 : 0 ≤ (E : ℝ) * prime_exponent_existence P 𝔟 (v : ZMod P) q := mul_nonneg (Nat.cast_nonneg E) add_order_eq_n_2
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg zero_character_bounded_denominator hρ)
    calc ∑ i : Fin q, infimum_def P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.rank_in_subset :=
          Finset.sum_le_sum fun i _ => infimum_upper_bound P 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.rank_in_subset := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * q ^ 2 * 𝔟.rank_in_subset + E * prime_exponent_existence P 𝔟 (v : ZMod P) q := by nlinarith
  · have w_plus_one_le_e : (w : ℝ) + 1 ≤ E := by exact_mod_cast monic_power_data
    have key := fun e => sum_bound_padic_val          P 𝔟 v hq E e w_plus_one_le_e
    have hlim := tendsto_z_map P 𝔟              (v : ZMod P) q
    have hle : ∑ i : Fin q, infimum_def P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤
        q * E * 𝔟.rank_in_subset - ((E : ℝ) - w) * finite_strict_complete_distance.theta_log_map (field_supremum_map P 𝔟 (v : ZMod P) q) :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.rank_in_subset)) key
    have h_pos_weight : (w : ℝ) * finite_strict_complete_distance.theta_log_map (field_supremum_map P 𝔟 (v : ZMod P) q) ≤ 2 * q ^ 2 * 𝔟.rank_in_subset := by
      rcases le_or_gt 0 (finite_strict_complete_distance.theta_log_map (field_supremum_map P 𝔟 (v : ZMod P) q)) with j_squared_eq_neg_one | j_squared_eq_neg_one
      · calc (w : ℝ) * finite_strict_complete_distance.theta_log_map (field_supremum_map P 𝔟 (v : ZMod P) q) ≤ (2 * q) * (q * 𝔟.rank_in_subset) :=
              mul_le_mul hw' left_kernel_of_one_minus_eps j_squared_eq_neg_one (by positivity)
          _ = 2 * q ^ 2 * 𝔟.rank_in_subset := by ring
      · have : (w : ℝ) * finite_strict_complete_distance.theta_log_map (field_supremum_map P 𝔟 (v : ZMod P) q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) j_squared_eq_neg_one.le
        nlinarith [mul_nonneg (mul_nonneg zero_character_bounded_denominator zero_character_bounded_denominator) hρ]
    unfold prime_exponent_existence
    nlinarith

end additive_combinatorics_sieve
