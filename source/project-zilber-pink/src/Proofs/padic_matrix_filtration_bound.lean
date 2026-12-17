module
public import Proofs.unipotent_lattice_error
public import Proofs.field_integral_step
public import Proofs.infimum_def_properties
public import Proofs.matrix_truncation_identities
public import Proofs.scaled_section_bounds
public import Proofs.vandermonde_factorization_2
public import Proofs.valuation_multiplicative_props
public import Proofs.matrix_image_galois_connection
public import Proofs.rel_map_sup_adjunction
public import Proofs.trunc_adjugate_symplectic
public import Proofs.padic_relative_measure

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

theorem matrix_map_factorization {O : Type} [CommRing O] {P : Nat.Primes} {ι : O →+* algebraic_closure_zmod P} (u : O) {q e : ℕ} {sign_matching_condition : Matrix (Fin q) (Fin e) O}
    (h_intro_var_60 : ∀ i j, ((P : ℕ) : O) ∣ sign_matching_condition i j -
      (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (trunc ℤ q e) * left_J_negation !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) :
    sign_matching_condition.map ι = trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) q e := by
  have differentiability_of_matrix_determinant : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).det = 1 := by
    simp [Matrix.det_fin_two]
  rw [← unipotent_upper_map_eq ι u, map_trunc_adjugate_identity ι differentiability_of_matrix_determinant q e]
  have hadj : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).adjugate = !![(1 : O), u; 0, 1] := by
    rw [Matrix.adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have pred_trace : (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (trunc ℤ q e) : Matrix (Fin q) (Fin e) O) = trunc O q e := by
    ext i j; simp [trunc]
  rw [hadj, ← pred_trace]
  have hP : ι ((P : ℕ) : O) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero (algebraic_closure_zmod P) (P : ℕ)
  ext i j
  simp only [Matrix.map_apply]
  obtain ⟨c, hc⟩ := h_intro_var_60 i j
  have := congrArg ι hc
  rw [map_sub, map_mul, hP, zero_mul] at this
  exact sub_eq_zero.1 this

namespace field_bridge_data
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓)

theorem sub_pow_matrix_rel_inequality (T : ring_like_structure_on_relation) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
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

theorem sub_map_bound_by_pow (T : ring_like_structure_on_relation) {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : T.Sub ι}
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

theorem sum_bound_padic_val {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)} (Z : reduction_data_field_valuation_galois B ι R) (𝔟 : integral_element_structure M)
    (u : O) {q : ℕ} (hq : 1 ≤ q) (E e : ℕ)
    (monic_power_data : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, B.infimum_def 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      q * E * 𝔟.rank_in_subset - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        finite_strict_complete_distance.theta_log_map (M := R) ((Z.basis_to_module_map 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) q e)) := by
  classical
  obtain ⟨sign_matching_condition, V, L, h_eval_eq_17, h_lv_zero, h_intro_var_60, -⟩ := vandermonde_integer_factorization_with_divisibility (P : ℕ) P.2 u hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := B.conjugate_tau (𝔟.b e) with h_s_def_3
  have hSP : B.T.is_admissible_sub S := (B.approx_dual_basis (𝔟.b e)).1
  set X := B.graph_is_open sign_matching_condition S with h_ratio_quantity_eq
  have h_valuation_eq : ∀ (κ : Type) [Fintype κ], B.T.o.pow κ ∈ B.T.C κ := fun κ _ => B.T.pointwise_bound κ (B.T.o_in_C_unit κ)
  set U : B.T.Sub Unit := B.T.nat_poly_bound_growth_bound_predicates (E : ℝ) (B.T.o.pow Unit) with hU
  have term_speccz : ∀ i : Fin q, B.graph_is_open (row_vector_from_pair (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S =
      X.map (ite_choice ℤ (fun _ : Unit => i) * V) := by
    intro i
    rw [← B.to_map_sub, B.op_inverse_composition]
    congr 1
    ext k j
    have hij := congrFun (congrFun h_eval_eq_17 i) j
    simp only [generalized_vandermonde_matrix_field_valuation_galois] at hij
    simp only [row_vector_from_pair, one_pow, mul_one]
    rw [hij]
    simp [Matrix.mul_apply, ite_choice]
    rfl
  have existence_special_eigenvector : ∀ i : Fin q, B.infimum_def 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      (B.T.rel (B.graph_is_open (row_vector_from_pair (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤ E * 𝔟.rank_in_subset ∧
      B.T.rel (B.graph_is_open (row_vector_from_pair (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ := by
    intro i
    set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
    set I := B.conjugate_tau (𝔟.box_sum_over_finite_set (algebraMap O 𝔽 s, 1)) with eq_i_def
    have hIP : B.T.is_admissible_sub I := (B.approx_dual_basis _).1
    have h_rank_eq : B.T.rank_in_subset I = 𝔟.rank_in_subset := by
      rw [eq_i_def, (B.approx_dual_basis _).2, 𝔟.norm_of_eq_step_size (p := (algebraMap O 𝔽 s, 1)) (by simp)]
    have hρ : 0 ≤ 𝔟.rank_in_subset := h_rank_eq ▸ ENNReal.toReal_nonneg
    have hY : B.graph_is_open (row_vector_from_pair (s, 1) e) S ≤ I := by
      refine (B.op_commutes_with (row_vector_from_pair (s, 1) e) (𝔟.b e)).trans (B.conjugate_tau.monotone ?_)
      have height_bound_bilinear : (toF (𝔽 := 𝔽) (row_vector_from_pair (s, 1) e) : Matrix Unit (Fin e) 𝔽) = row_vector_from_pair (algebraMap O 𝔽 s, 1) e := by
        rw [toF, pair_operation_commutes_with_ring_map, map_one]
      rw [height_bound_bilinear]
      exact le_iSup (fun e => (𝔟.b e).map (row_vector_from_pair (algebraMap O 𝔽 s, 1) e)) e
    have hsum := entropy_decomposition_determinant.padic_matrix_height_bounds.rel_join_additivity (T := B.T) hIP hY (Nat.cast_nonneg (α := ℝ) E)
    rw [h_rank_eq] at hsum
    have kernel_nonzero : B.T.rel I (B.graph_is_open (row_vector_from_pair (s, 1) e) S ⊔ B.T.nat_poly_bound_growth_bound_predicates (E : ℝ) I) +
        B.T.rel (B.graph_is_open (row_vector_from_pair (s, 1) e) S) U ≠ ⊤ := by
      rw [hsum]; exact ENNReal.ofReal_ne_top
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 kernel_nonzero
    refine ⟨?_, h2⟩
    have h_to_real_sum := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) hρ)] at h_to_real_sum
    have hle : B.infimum_def 𝔟 s E ≤ (B.T.rel I (B.graph_is_open (row_vector_from_pair (s, 1) e) S ⊔ B.T.nat_poly_bound_growth_bound_predicates (E : ℝ) I)).toReal := by
      unfold infimum_def
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact ENNReal.toReal_nonneg⟩ e
    linarith
  have height_bound_bilinear : ∀ i : Fin q, B.T.rel (B.graph_is_open (row_vector_from_pair (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U =
      B.T.rel X (U.preimage_2 (ite_choice ℤ (fun _ : Unit => i) * V)) := by
    intro i
    rw [term_speccz i, distance_structure_entropy_decomposition_determinant.rel_map_commutation B.T.todistance_structure_entropy_decomposition_determinant]
  set matrix_entrywise_norm_bound_p_adic_valuation_galois_2 := B.T.nat_poly_bound_growth_bound_predicates (E : ℝ) (B.T.o.pow (Fin q)) with b_def
  set C' := B.T.nat_poly_bound_growth_bound_predicates ((E : ℝ) - w) (B.T.o.pow (Fin q)) with h_c_def_3
  have h_dep_2 : U.pow (Fin q) = matrix_entrywise_norm_bound_p_adic_valuation_galois_2 := by
    rw [hU, b_def, ring_like_structure_on_relation.sub_pow_unit_eq_id, ring_like_structure_on_relation.power_le_exp_ge_two (T := B.T) _ (by simpa [ring_like_structure_on_relation.sub_pow_unit_eq_id] using h_valuation_eq Unit)]
  have hBC : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ∈ B.T.C (Fin q) := B.T.power_in_span _ _ (h_valuation_eq _)
  have hXC : X ∈ B.T.C (Fin q) := B.field_bridge sign_matching_condition S hSP.1
  have one_point_weighted_sum_probabilistic_independence_bounds : X ⊓ matrix_entrywise_norm_bound_p_adic_valuation_galois_2.preimage_2 V ≤ C' := by
    set definable_by_bounded_degree_polynomials := X ⊓ matrix_entrywise_norm_bound_p_adic_valuation_galois_2.preimage_2 V with z_def_3
    have hZC : definable_by_bounded_degree_polynomials ∈ B.T.C (Fin q) := B.T.inf_map_2 V X hXC matrix_entrywise_norm_bound_p_adic_valuation_galois_2 hBC
    have h_proper_analytic_3 : definable_by_bounded_degree_polynomials.map V ≤ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 := matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 inf_le_right
    have hc0 : ((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')
    have h_aeval_eq_submodule : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      have logHeight_nat_bound : (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) =
          (((P : ℕ) ^ (q - 1) * (q - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      rw [logHeight_nat_bound, padicValInt.of_nat]
    have hell : matroid_structure_entropy_decomposition_determinant_4.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        definable_by_bounded_degree_polynomials = B.T.nat_poly_bound_growth_bound_predicates (w : ℝ) definable_by_bounded_degree_polynomials := by
      rw [B.val_is_valuation definable_by_bounded_degree_polynomials hZC _ hc0, h_aeval_eq_submodule]
    have h_submodule_pow_le : B.T.nat_poly_bound_growth_bound_predicates (w : ℝ) definable_by_bounded_degree_polynomials ≤ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 := by
      rw [← hell, ← h_lv_zero, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp L V definable_by_bounded_degree_polynomials]
      refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono L h_proper_analytic_3).trans ?_
      rw [b_def, ← ring_like_structure_on_relation.phi_map_matrix_commutes (T := B.T) _ L (h_valuation_eq _)]
      exact (ring_like_structure_on_relation.strict_mono_iff (T := B.T) _ (B.T.map_preserves L _ (h_valuation_eq _)) (h_valuation_eq _)).2
        (sub_map_bound_by_pow B.T L le_rfl)
    have h2 : B.T.nat_poly_bound_growth_bound_predicates (w : ℝ) C' = matrix_entrywise_norm_bound_p_adic_valuation_galois_2 := by
      rw [h_c_def_3, b_def, ← ring_like_structure_on_relation.add_apply_2 (T := B.T) _ _ (h_valuation_eq _)]; congr 1; ring
    refine (ring_like_structure_on_relation.strict_mono_iff (T := B.T) (w : ℝ) hZC (B.T.power_in_span _ _ (h_valuation_eq _))).1 ?_
    rw [h2]; exact h_submodule_pow_le
  have hrel : B.T.rel X C' ≤ B.T.rel X (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.preimage_2 V) := by
    rw [← B.T.rel_inf_eq_rel X (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.preimage_2 V)]
    exact distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties B.T.todistance_structure_entropy_decomposition_determinant X one_point_weighted_sum_probabilistic_independence_bounds
  have house_pow_le_pow_house : B.T.rel X (matrix_entrywise_norm_bound_p_adic_valuation_galois_2.preimage_2 V) ≤
      ∑ i : Fin q, B.T.rel (B.graph_is_open (row_vector_from_pair (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U := by
    rw [← h_dep_2]
    refine (sub_pow_matrix_rel_inequality B.T X U V).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (height_bound_bilinear i).symm
  have hfin : ∑ i : Fin q, B.T.rel (B.graph_is_open (row_vector_from_pair (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (existence_special_eigenvector i).2
  have h_subset_orbit : X ≤ B.T.o.pow (Fin q) :=
    ((B.iso (Fin q)).monotone (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono sign_matching_condition ((B.iso (Fin e)).symm.monotone hSP.2.1))).trans (B.matrix_property_2 sign_matching_condition)
  have hconv := ring_like_structure_on_relation.convex_on (T := B.T) hXC h_subset_orbit
  set t : ℝ := (E : ℝ) - w with t_def
  have main_hypothesis_bundle_instance : 1 ≤ t := by rw [t_def]; linarith
  have cross_rel_zero : B.T.cross_rel X 0 = 0 := by
    unfold ring_like_structure_on_relation.cross_rel
    rw [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (T := B.T) (h_valuation_eq _), B.T.rel_zero_of_le h_subset_orbit]; rfl
  have cross_rel_bound : t * B.T.cross_rel X 1 ≤ B.T.cross_rel X t := by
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
  have left_kernel_of_one_minus_eps : finite_strict_complete_distance.theta_log_map (M := R) ((Z.basis_to_module_map 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) q e)) =
      B.T.cross_rel X 1 := by
    rw [← matrix_map_factorization u h_intro_var_60]
    exact Z.matrix_sub_property_3 sign_matching_condition (𝔟.b e)
  have sum_swap : t * B.T.cross_rel X 1 ≤
      ∑ i : Fin q, (B.T.rel (B.graph_is_open (row_vector_from_pair (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal := by
    refine cross_rel_bound.trans ?_
    rw [← ENNReal.toReal_sum fun i _ => (existence_special_eigenvector i).2]
    exact ENNReal.toReal_mono hfin (hrel.trans house_pow_le_pow_house)
  have finsum_eq_sum_eval_bound : ∑ i : Fin q, B.infimum_def 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      ∑ i : Fin q, (B.T.rel (B.graph_is_open (row_vector_from_pair (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤
        q * E * 𝔟.rank_in_subset := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (existence_special_eigenvector i).1).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [left_kernel_of_one_minus_eps]
  linarith

theorem sum_bound_mod_p {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)} (Z : reduction_data_field_valuation_galois B ι R) {𝔟 : integral_element_structure M}
    (h : 𝔟.bdd_above_condition) (u : O) {q : ℕ} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, B.infimum_def 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      2 * q ^ 2 * 𝔟.rank_in_subset + E * Z.prime_exponent_existence 𝔟 ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := vandermonde_integer_factorization_with_divisibility (P : ℕ) P.2 u hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with h_w_def_2
  set x : OnePoint (algebraic_closure_zmod P) := ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) with hx
  have hρ : 0 ≤ 𝔟.rank_in_subset := by
    rw [← 𝔟.norm_of_eq_step_size (p := ((0 : 𝔽), (1 : 𝔽))) (by simp), ← (B.approx_dual_basis _).2]
    exact ENNReal.toReal_nonneg
  have add_order_eq_n_2 : 0 ≤ Z.prime_exponent_existence 𝔟 x q := Z.nonneg_additive_combinatorics_sieve_5 h x q
  have left_kernel_of_one_minus_eps : finite_strict_complete_distance.theta_log_map (Z.field_supremum_map 𝔟 x q) ≤ q * 𝔟.rank_in_subset := by
    have := add_order_eq_n_2; unfold reduction_data_field_valuation_galois.prime_exponent_existence at this; linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_or_gt E w with monic_power_data | monic_power_data
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast monic_power_data.trans hw
    have h2 : 0 ≤ (E : ℝ) * Z.prime_exponent_existence 𝔟 x q := mul_nonneg (Nat.cast_nonneg E) add_order_eq_n_2
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg zero_character_bounded_denominator hρ)
    calc ∑ i : Fin q, B.infimum_def 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.rank_in_subset :=
          Finset.sum_le_sum fun i _ => B.infimum_upper_bound 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.rank_in_subset := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * q ^ 2 * 𝔟.rank_in_subset + E * Z.prime_exponent_existence 𝔟 x q := by nlinarith
  · have w_plus_one_le_e : (w : ℝ) + 1 ≤ E := by exact_mod_cast monic_power_data
    have key := fun e => B.sum_bound_padic_val        Z 𝔟 u hq E e w_plus_one_le_e
    have hlim := Z.tendsto_z_map 𝔟              x q
    have hle : ∑ i : Fin q, B.infimum_def 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
        q * E * 𝔟.rank_in_subset - ((E : ℝ) - w) * finite_strict_complete_distance.theta_log_map (Z.field_supremum_map 𝔟 x q) :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.rank_in_subset)) key
    have h_pos_weight : (w : ℝ) * finite_strict_complete_distance.theta_log_map (Z.field_supremum_map 𝔟 x q) ≤ 2 * q ^ 2 * 𝔟.rank_in_subset := by
      rcases le_or_gt 0 (finite_strict_complete_distance.theta_log_map (Z.field_supremum_map 𝔟 x q)) with j_squared_eq_neg_one | j_squared_eq_neg_one
      · calc (w : ℝ) * finite_strict_complete_distance.theta_log_map (Z.field_supremum_map 𝔟 x q) ≤ (2 * q) * (q * 𝔟.rank_in_subset) :=
              mul_le_mul hw' left_kernel_of_one_minus_eps j_squared_eq_neg_one (by positivity)
          _ = 2 * q ^ 2 * 𝔟.rank_in_subset := by ring
      · have : (w : ℝ) * finite_strict_complete_distance.theta_log_map (Z.field_supremum_map 𝔟 x q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) j_squared_eq_neg_one.le
        nlinarith [mul_nonneg (mul_nonneg zero_character_bounded_denominator zero_character_bounded_denominator) hρ]
    unfold reduction_data_field_valuation_galois.prime_exponent_existence
    nlinarith

end field_bridge_data
end additive_combinatorics_sieve.Field
