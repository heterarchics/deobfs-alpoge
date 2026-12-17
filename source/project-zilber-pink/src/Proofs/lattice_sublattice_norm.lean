module

public import Proofs.entropy_step_convolution
public import Proofs.convex_cone_partial_sums
public import Proofs.matrix_map_submodule_elimination
public import Proofs.measurable_weight_convexity
public import Proofs.scaled_power_increment_density
public import Proofs.indicator_matrix_lattice
public import Proofs.submodule_relation_props

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

theorem map_fromCols (R : Type) [CommRing R] {ι ι' κ : Type} (a : Matrix κ ι ℤ) (b : Matrix κ ι' ℤ) :
    matrix_map_int_to_ring R (Matrix.fromCols a b) = Matrix.fromCols (matrix_map_int_to_ring R a) (matrix_map_int_to_ring R b) := by
  ext i j
  cases j <;> rfl

theorem identity_matrix_as_inl_embedding (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : left_inclusion_matrix ι κ = indicator_matrix_entropy_decomposition_determinant_3 ℤ (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [left_inclusion_matrix, indicator_matrix_entropy_decomposition_determinant_3]

theorem swap_equiv_matrix_form (R : Type) [CommRing R] (ι κ : Type) [DecidableEq ι] [DecidableEq κ] :
    matrix_map_int_to_ring R (left_inclusion_matrix ι κ) = indicator_matrix_entropy_decomposition_determinant_3 R (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [matrix_map_int_to_ring, left_inclusion_matrix, indicator_matrix_entropy_decomposition_determinant_3]

theorem pl_T_pow_eq_scalar_map {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes) (κ : Type) [Fintype κ] [DecidableEq κ] :
    (A.pl P).T.nat_poly_bound_growth_bound_predicates 1 ((A.pl P).T.o.pow κ) = ((A.pl P).T.o.pow κ).map (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) := by
  have hmem : (A.pl P).T.o.pow κ ∈ (A.pl P).T.C κ := (ring_like_structure_on_relation.full_space_is_valid (T := (A.pl P).T) (ι := κ)).1.1
  have hP : ((P : ℕ) : ℤ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  rw [A.cross_rel P _ hmem _ hP]
  have h1 : padicValInt (P : ℕ) ((P : ℕ) : ℤ) = 1 := padicValInt.self P.2.one_lt
  rw [h1]
  norm_num

theorem rel_ne_top_additive_combinatorics_sieve (T : ring_like_structure_on_relation) {ι : Type} [Fintype ι] {B : T.Sub ι} (hB : B ≤ T.o.pow ι) :
    T.rel B (T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow ι)) ≠ ⊤ := by
  have h := (ring_like_structure_on_relation.full_space_is_valid (T := T) (ι := ι)).1.rel_scaled_by_t (t := 1) zero_le_one
  refine ne_top_of_le_ne_top ?_ (T.rel_mono_left_modular_lattice_metric_3 hB _)
  rw [h]
  exact ENNReal.ofReal_ne_top

theorem pl_map_le_red {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.rank_in_subset ((A.conjugate_tau P S).map t) ≤ finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((A.red P S).map (matrix_map_int_to_ring _ t)) := by
  set T := (A.pl P).T with hT
  set u : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) with hu
  set S₂ : A.M.Sub (ι ⊕ κ) := S.sum_submodule ⊤ with hS₂
  have h_pow_bound_3 : ((P : ℕ) : ℚ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hmem : T.o.pow κ ∈ T.C κ := (ring_like_structure_on_relation.full_space_is_valid (T := T) (ι := κ)).1.1
  have h_zero_locus_prop : S₂.map (matrix_map_int_to_ring ℚ u) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro z _
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
    refine ⟨Sum.elim 0 (((P : ℕ) : ℚ)⁻¹ • z), ?_, ?_⟩
    · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup]
      refine ⟨?_, ?_⟩
      · exact S.1.zero_mem
      · simp
    · rw [map_fromCols, matrix_vec_mul_fromCols]
      funext k
      simp only [Pi.add_apply, mulVec_apply_x, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, _root_.smul_zero,
        Finset.sum_const_zero, zero_add, Pi.smul_apply, _root_.smul_smul]
      rw [Finset.sum_eq_single k]
      · simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Int.cast_natCast, mul_inv_cancel₀ h_pow_bound_3, _root_.one_smul]
      · intro b _ hb
        simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hb), smul_eq_mul,
          mul_zero, Int.cast_zero, zero_mul, _root_.zero_smul]
      · intro h
        exact absurd (Finset.mem_univ k) h
  have scalar_matrix_zero : matrix_map_int_to_ring (algebraic_closure_zmod P) (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) = 0 := by
    ext i j
    simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  have one_point_weighted_sum_probabilistic_independence_bounds : (A.red P S₂).map (matrix_map_int_to_ring (algebraic_closure_zmod P) u) = (A.red P S).map (matrix_map_int_to_ring (algebraic_closure_zmod P) t) := by
    rw [hS₂, A.dual_map_preserves_submodule_join, matroid_structure_entropy_decomposition_determinant_3.red_top_is_top_ring_hom_reduction_properties, hu, map_fromCols, scalar_matrix_zero, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup,
      matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot, sup_bot_eq]
  have h_avg_point_map : (A.conjugate_tau P S₂).map u = (A.conjugate_tau P S).map t ⊔ T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow κ) := by
    rw [hS₂, A.sub_module_cond, matroid_structure_entropy_decomposition_determinant_3.matrix_sub_top_eq_pow, hu, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, pl_T_pow_eq_scalar_map]
  have key := (A.image_map_matrix_compatibility P u S₂).2
  rw [h_zero_locus_prop, matroid_structure_entropy_decomposition_determinant_3.red_top_is_top_ring_hom_reduction_properties, matroid_structure_entropy_decomposition_determinant_3.matrix_sub_top_eq_pow, one_point_weighted_sum_probabilistic_independence_bounds, h_avg_point_map] at key
  set Y := (A.conjugate_tau P S).map t with h_y_def_4
  set Z := (A.red P S).map (matrix_map_int_to_ring (algebraic_closure_zmod P) t) with z_def_3
  set h_card_bound_42 := T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow κ) with pi_def_eq
  have hY : Y ≤ T.o.pow κ := scaled_increment_density.map_le_o_pow t (A.approx_dual_basis P S).1.2.1
  have hπ : h_card_bound_42 ≤ T.o.pow κ := T.infl_bound_via 1 zero_le_one _ hmem
  have analytic_approx_3 : T.rel (T.o.pow κ) h_card_bound_42 = T.rel (T.o.pow κ) (Y ⊔ h_card_bound_42) + T.rel Y h_card_bound_42 := by
    rw [T.rel_add le_sup_right (sup_le hY hπ), T.rel_sup_right_eq_submodule_relation_properties]
  have hR1 : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ =
      (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := (A.res P).M.rel_add bot_le le_top
  have f2 : T.rel (T.o.pow κ) h_card_bound_42 ≠ ⊤ := rel_ne_top_additive_combinatorics_sieve T (le_refl (T.o.pow κ))
  have h_sum_bound_12 : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ = T.rel (T.o.pow κ) h_card_bound_42 := by
    have e1 : finite_strict_complete_distance.theta_log_map (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) = T.rank_in_subset (T.o.pow κ) := by
      rw [← matroid_structure_entropy_decomposition_determinant_3.red_top_is_top_ring_hom_reduction_properties P (A := A) (ι := κ), A.preserves_lattice_configuration_box_element, ← (A.approx_dual_basis P ⊤).2, matroid_structure_entropy_decomposition_determinant_3.matrix_sub_top_eq_pow]
    have f1 := finite_strict_complete_distance.rel_C_L_finite (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) ⊥
    rw [← ENNReal.toReal_eq_toReal_iff' f1 f2]
    exact e1
  have hb : T.rel (T.o.pow κ) (Y ⊔ h_card_bound_42) ≠ ⊤ := ne_top_of_le_ne_top f2 (analytic_approx_3 ▸ le_self_add)
  have hle : T.rel Y h_card_bound_42 ≤ (A.res P).M.rel Z ⊥ := by
    have h : T.rel (T.o.pow κ) (Y ⊔ h_card_bound_42) + T.rel Y h_card_bound_42 ≤ T.rel (T.o.pow κ) (Y ⊔ h_card_bound_42) + (A.res P).M.rel Z ⊥ := by
      calc T.rel (T.o.pow κ) (Y ⊔ h_card_bound_42) + T.rel Y h_card_bound_42 = (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := by
            rw [← analytic_approx_3, ← h_sum_bound_12, hR1]
        _ ≤ T.rel (T.o.pow κ) (Y ⊔ h_card_bound_42) + (A.res P).M.rel Z ⊥ := by gcongr
    exact (ENNReal.add_le_add_iff_left hb).1 h
  exact ENNReal.toReal_mono (finite_strict_complete_distance.rel_C_L_finite _ _) hle

theorem pl_T_le {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) :
    (A.pl P).T.nat_poly_bound_growth_bound_predicates 1 ((A.pl P).T.o.pow ι) ≤ ((A.pl P).T.nat_poly_bound_growth_bound_predicates 1 ((A.pl P).T.o.pow κ)).preimage_2 t := by
  rw [pl_T_pow_eq_scalar_map, pl_T_pow_eq_scalar_map, ← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  have hc : t * (((P : ℕ) : ℤ) • (1 : Matrix ι ι ℤ)) = (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) * t := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hc, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (scaled_increment_density.map_le_o_pow t le_rfl)

theorem decomposition_additive_combinatorics_sieve {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {X : T.Sub ι} (hX : T.is_admissible_sub X)
    (t : Matrix κ ι ℤ) (hπ : T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow ι) ≤ (T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow κ)).preimage_2 t) :
    T.rank_in_subset X = T.rank_in_subset (X.map t) + T.rank_in_subset (X ⊓ (T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow κ)).preimage_2 t) := by
  set power_one_comp := T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow ι) with h_pi_4
  set power_composition := T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow κ) with pi_kappa_pos
  set W := X ⊓ power_composition.preimage_2 t with hW
  have h1 : X ⊓ power_one_comp ≤ W := inf_le_inf_left X hπ
  have h2 : W ≤ X := inf_le_left
  have hsum : T.rel X power_one_comp = T.rel (X.map t) power_composition + T.rel W power_one_comp := by
    rw [← T.rel_inf_eq_rel X power_one_comp, T.rel_add h1 h2, T.rel_inf_eq_rel X, T.rel_map_commutation]
    congr 1
    apply T.rel_meet_congr
    rw [← inf_assoc, inf_eq_left.2 h2]
  have hfin : T.rel X power_one_comp ≠ ⊤ := rel_ne_top_additive_combinatorics_sieve T hX.2.1
  have ha : T.rel (X.map t) power_composition ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_self_add)
  have hb : T.rel W power_one_comp ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_add_self)
  show (T.rel X power_one_comp).toReal = (T.rel (X.map t) power_composition).toReal + (T.rel W power_one_comp).toReal
  rw [hsum, ENNReal.toReal_add ha hb]

theorem pl_inf_le_red_inf {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.rank_in_subset (A.conjugate_tau P S ⊓ ((A.pl P).T.nat_poly_bound_growth_bound_predicates 1 ((A.pl P).T.o.pow κ)).preimage_2 t) ≤
      finite_strict_complete_distance.theta_log_map (M := (A.res P).M) (A.red P S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring (algebraic_closure_zmod P) t) ⊥) := by
  set T := (A.pl P).T with hT
  set u' : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) with hu'
  set K : A.M.Sub (ι ⊕ κ) := S.sum_submodule ⊤ ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ u') ⊥ with hK
  have hA := pl_map_le_red P (left_inclusion_matrix ι κ) K
  have uniform_avg_decomp : A.conjugate_tau P K = (A.conjugate_tau P S).sum_submodule (T.o.pow κ) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 u' ⊥ := by
    rw [hK, show S.sum_submodule ⊤ ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ u') ⊥ = matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff u' (S.sum_submodule ⊤) from rfl,
      matroid_structure_entropy_decomposition_determinant_3.eq_inf_x P u' _, A.sub_module_cond, matroid_structure_entropy_decomposition_determinant_3.matrix_sub_top_eq_pow]
  have h1 : A.conjugate_tau P S ⊓ (T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow κ)).preimage_2 t ≤ (A.conjugate_tau P K).map (left_inclusion_matrix ι κ) := by
    letI : Module ℤ T.W := T.mod
    rw [uniform_avg_decomp, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    have x_eq_phi_zero : x ∈ (A.conjugate_tau P S).1 := matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 inf_le_left hx
    have hxt : x ∈ ((T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow κ)).preimage_2 t).1 := matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 inf_le_right hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, pl_T_pow_eq_scalar_map, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists] at hxt
    obtain ⟨y, hy, hyx⟩ := hxt
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
    refine ⟨Sum.elim x y, ?_, ?_⟩
    · have hm1 : Sum.elim x y ∈ ((A.conjugate_tau P S).sum_submodule (T.o.pow κ)).1 := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup]
        exact ⟨x_eq_phi_zero, hy⟩
      have exponential_inverse_for_level_two : Sum.elim x y ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 u' (⊥ : T.Sub κ)).1 := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matrix_vec_mul_fromCols]
        show multiplicative_action_instance T.W t x + multiplicative_action_instance T.W (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) y ∈ (⊥ : T.Sub κ).1
        rw [action_neg_invariant, hyx, add_neg_cancel]
        exact Submodule.zero_mem _
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier]
      exact ⟨hm1, exponential_inverse_for_level_two⟩
    · rw [identity_matrix_as_inl_embedding, indicator_matrix_mulVec]
      rfl
  have h2 : (A.red P K).map (matrix_map_int_to_ring (algebraic_closure_zmod P) (left_inclusion_matrix ι κ)) ≤
      A.red P S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring (algebraic_closure_zmod P) t) ⊥ := by
    have hK' := matroid_structure_entropy_decomposition_determinant_3.red_commut_with_map P u' (S.sum_submodule ⊤) ⊥
    rw [A.dual_map_preserves_submodule_join, matroid_structure_entropy_decomposition_determinant_3.red_top_is_top_ring_hom_reduction_properties, matroid_structure_entropy_decomposition_determinant_3.red_of_bot_is_bot] at hK'
    refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hK').trans ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have coordinate_satisfies_H : z ∈ ((A.red P S).sum_submodule ⊤).1 := matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 inf_le_left hz
    have hz2 : z ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring (algebraic_closure_zmod P) u') ⊥).1 := matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 inf_le_right hz
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier]
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup] at coordinate_satisfies_H
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, map_fromCols, matrix_vec_mul_fromCols] at hz2
    have hpr : multiplicative_action_instance (A.res P).M.W (matrix_map_int_to_ring (algebraic_closure_zmod P) (left_inclusion_matrix ι κ)) z = fun i => z (.inl i) := by
      rw [swap_equiv_matrix_form, indicator_matrix_mulVec]
    rw [hpr]
    have h0 : matrix_map_int_to_ring (algebraic_closure_zmod P) (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) = 0 := by
      ext i j
      simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul, neg_zero]
    rw [h0, graded_map_preserves_zero, add_zero] at hz2
    have exponential_inverse_for_level_two : (fun i => z (.inl i)) ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring (algebraic_closure_zmod P) t) (⊥ : (A.res P).M.Sub κ)).1 := by
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x]
      exact hz2
    exact ⟨coordinate_satisfies_H.1, exponential_inverse_for_level_two⟩
  have hW : T.rank_in_subset (A.conjugate_tau P S ⊓ (T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow κ)).preimage_2 t) ≤ T.rank_in_subset ((A.conjugate_tau P K).map (left_inclusion_matrix ι κ)) :=
    ENNReal.toReal_mono (rel_ne_top_additive_combinatorics_sieve T (scaled_increment_density.map_le_o_pow _ (A.approx_dual_basis P K).1.2.1))
      (T.rel_mono_left_modular_lattice_metric_3 h1 _)
  exact hW.trans (hA.trans ((finite_strict_complete_distance.val_strictMono_x (M := (A.res P).M)).monotone h2))

theorem red_eq_pl {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((A.red P S).map (matrix_map_int_to_ring _ t)) = (A.pl P).T.rank_in_subset ((A.conjugate_tau P S).map t) := by
  apply le_antisymm
  · have hsplit := finite_strict_complete_distance.rank_map_decomposition (M := (A.res P).M) (matrix_map_int_to_ring (algebraic_closure_zmod P) t) (A.red P S)
    have hrk := decomposition_additive_combinatorics_sieve (A.approx_dual_basis P S).1 t (pl_T_le P t)
    have hk := pl_inf_le_red_inf P t S
    have hlg : finite_strict_complete_distance.theta_log_map (M := (A.res P).M) (A.red P S) = (A.pl P).T.rank_in_subset (A.conjugate_tau P S) := by
      rw [A.preserves_lattice_configuration_box_element, (A.approx_dual_basis P S).2]
    linarith
  · exact pl_map_le_red P t S

end additive_combinatorics_sieve
