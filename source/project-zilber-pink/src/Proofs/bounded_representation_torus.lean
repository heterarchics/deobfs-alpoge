import Proofs.uniform_matrix_integrality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds inverse_representative_determinant_product toR_jacobian_eq up)
open W (multiplicative_submultiplicative)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T (poly_eval_comp clear)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y v : vec_2 D.n ℝ} {T : ℝ}
  {m : ℕ} {V : sq_matrix D.n ℤ} {R : Fin D.n → matrix_over g ℤ}

theorem matrix_injective_from_charpoly {κ : Type} {A A' : Matrix κ κ ℤ} (h : int_matrix_to_real_matrix_quadratic_form_bounds A = int_matrix_to_real_matrix_quadratic_form_bounds A') : A = A' :=
  Matrix.ext fun i j => Int.cast_injective (α := ℝ) (congrFun (congrFun h i) j)
theorem map_preserves_integer_linear_combination {a : ℕ} {κ : Type} [Fintype κ] (c : κ → ℤ) (b : κ → vec_2 a ℤ) : int_to_real_matrix_map (∑ i, c i • b i) = ∑ i, (c i : ℝ) • int_to_real_matrix_map (b i) :=
  funext fun j => by simp [int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat]
theorem main_existence_from_ten_hypotheses {U : nat_le_mul_class D.n} (a : D.good_sequence_properties U y) (b : ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.minimal_sub_object y) (s : D.sd y = 0) :
    ∀ u ∈ real_span_lie U, ∀ u' ∈ real_span_lie U, ad D.L ℝ u *ᵥ u' = 0 := by
  have c := ad_real_span_pair_closure (L := D.L) fun x m x' m' => coe_mem_real_span (b x m x' m')
  have z : real_span_lie (D.minimal_sub_object y) ⊓ D.pp y = ⊥ := Submodule.finrank_eq_zero.1 ((finrank_meet_eq_double_dim (strong_implies_weak_condition (projection_satisfies_relation a.1))).trans (congrArg (2 * ·) s))
  have k : ∀ u ∈ real_span_lie U, ad D.L ℝ y *ᵥ u = 0 := fun u m => z.le ⟨c y a.2.2 u m, u, rfl⟩
  have e : D.minimal_sub_object y ≤ D.exists_commute U := sInf_le ⟨fun x m x' m' => mem_iff_ad_zero.2 fun w n => by
    rw [twisted_discriminant, mem_iff_ad_zero.1 m w n, mem_iff_ad_zero.1 m' w n, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero],
    mem_span_iff_ad_zero.2 fun u m => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, k u m, neg_zero]⟩
  refine fun u m u' m' => quadratic_form_definite a.1 ?_
  rw [bilinear_form_equality (k (ad D.L ℝ u *ᵥ u') (sub_implies_lie_sub a.2.1 u m u' m')), ad_skew_orthogonality, mem_span_iff_ad_zero.1 (real_span_mono.2 e (c u m u' m')) u m, mulVec_zero, dotProduct_zero,
    neg_neg]
variable (D l) in
def toroidal_decomposition_data (y : vec_2 D.n ℝ) (T : ℝ) (U : Set (vec_2 D.n ℤ)) : Prop := y ∈ Submodule.span ℝ (int_to_real_matrix_map '' U) ∧ ∀ u ∈ U, over_morphism_component_properties l *ᵥ int_to_real_matrix_map u = int_to_real_matrix_map u ∧
  ad D.L ℝ y *ᵥ int_to_real_matrix_map u = 0 ∧ evaluation_norm_bound D y (int_to_real_matrix_map u) ≤ T ∧ ∀ u' ∈ U, ad D.L ℝ (int_to_real_matrix_map u) *ᵥ int_to_real_matrix_map u' = 0
theorem tor (nu : ackermann_growth_bounds_3) (scalar_mul_preserves_valuation : bounded_rational_solution_existence_bounded_complex_field_properties) (n : ℕ) : ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) g l r τ B q m V R y (Z : ℕ) (T : ℝ) (P : gl_int D.n), D.n ≤ n →
    transfer_structure_embedding_tower_proportionality (g := g) D l r τ B q → bounded_representation_data l r m V R → y ∈ symplectic_structure D (over_morphism_component_properties l) → multiplicative_submultiplicative D Z y → 2 ≤ T → D.n ≤ T → m ≤ T → Z ≤ T →
    (∀ i, evaluation_norm_bound D y (int_to_real_matrix_map (P.1ᵀ i)) ≤ T) → ∃ U, toroidal_decomposition_data D l y (T ^ c) U := by
  obtain ⟨c₀, scalar_mul_preserves_valuation⟩ := equiv_extension_preserves_injectivity scalar_mul_preserves_valuation n
  obtain ⟨c₁, -, nu⟩ := nu n
  refine ⟨1 + (6 * c₀ + (1 + (6 * c₀ + 3))), fun D g l r τ B q m V R y Z T P n1 h z hy ⟨_, s, N, height_bound_implications, U, u1, double_submodule_via_product, triangular_action_conditions, triple_product_of_t_minus_one_is_zero⟩ t t1 t2 sum_bounded_by_next_growth hP => ?_⟩
  obtain ⟨c, c1, scalar_mul_preserves_valuation⟩ := scalar_mul_preserves_valuation D.n n1
  have cs := fun v w => ((nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2 v w).2
  have ad_orthogonality := main_existence_from_ten_hypotheses u1 double_submodule_via_product s
  choose b bound_iterated k_leq_R_bound using fun i => triple_product_of_t_minus_one_is_zero (P.1ᵀ i)
  replace bound_iterated : ∀ i, int_to_real_matrix_map (b i) ∈ real_span_lie U := fun i => coe_mem_real_span (bound_iterated i)
  have card_le_two_pow_T : ∀ i, ∀ x ∈ real_span_lie U, ((N : ℝ) • int_to_real_matrix_map (P.1ᵀ i) - int_to_real_matrix_map (b i)) ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0 := fun i x m => LinearMap.mem_ker
    (f := dotProductBilin ℝ ℝ ((N : ℝ) • int_to_real_matrix_map (P.1ᵀ i) - int_to_real_matrix_map (b i)) ∘ₗ (transpose_relation D.L ℝ).mulVecLin).1 (real_span_le_iff.2 (fun x m => by
      have := congrArg (Rat.cast : ℚ → ℝ) (k_leq_R_bound i x m)
      change ((N : ℝ) • int_to_real_matrix_map (P.1ᵀ i) - int_to_real_matrix_map (b i)) ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_rat_coe x = 0
      simpa [int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, dotProduct, mulVec, transpose_relation] using this) m)
  have N2 : (N : ℝ) ≤ T := (Nat.cast_le.2 height_bound_implications).trans sum_bounded_by_next_growth
  have block_matrix_assembly : ∀ i, evaluation_norm_bound D y (int_to_real_matrix_map (b i)) ≤ T ^ 3 := fun i => by
    have e := card_le_two_pow_T i _ (bound_iterated i)
    have := cs (int_to_real_matrix_map (P.1ᵀ i)) (int_to_real_matrix_map (b i))
    rw [sub_dotProduct, smul_dotProduct, ← neg_eq_iff_eq_neg.2 (bilinear_form_equality (ad_orthogonality y u1.2.2 _ (bound_iterated i))), smul_eq_mul] at e
    refine (bounded_pairwise_distance hy.1 (int_to_real_matrix_map (b i))).eq_or_lt.elim (fun o => o ▸ by positivity) fun o => le_of_mul_le_mul_right ?_ o
    calc _ = N ^ 2 * (int_to_real_matrix_map (P.1ᵀ i) ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_real_matrix_map (b i)) ^ 2 := by
          linear_combination (evaluation_norm_bound D y (int_to_real_matrix_map (b i)) - N * (int_to_real_matrix_map (P.1ᵀ i) ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_real_matrix_map (b i))) * e
      _ ≤ T ^ 2 * (T * evaluation_norm_bound D y (int_to_real_matrix_map (b i))) := by
          gcongr
          exact this.trans (mul_le_mul_of_nonneg_right (hP i) o.le)
      _ = _ := by ring
  obtain ⟨ρ, e0⟩ : ∃ ρ : Fin D.n → vec_2 D.n ℤ, ∀ j i, (ρ j i : ℝ) = m * int_to_real_matrix_map (P.1ᵀ j) ⬝ᵥ transpose_relation D.L ℝ *ᵥ (over_morphism_component_properties l *ᵥ int_to_real_matrix_map (b i) - int_to_real_matrix_map (b i)) :=
    ⟨fun j i => P.1ᵀ j ⬝ᵥ transpose_relation D.L ℤ *ᵥ V *ᵥ b i - 2 * m * P.1ᵀ j ⬝ᵥ transpose_relation D.L ℤ *ᵥ b i, fun j i => by
      rw [Int.cast_sub, Int.cast_mul, ← dot_product_cast_compat, ← dot_product_cast_compat, matrix_mul_cast_commutes, show V.map _ = _ from z.hV]
      simp only [smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, mulVec_sub, dotProduct_smul, dotProduct_add,
        dotProduct_sub, smul_eq_mul]
      push_cast
      ring⟩
  have w : ∀ x : vec_2 D.n ℝ, (∀ s ∈ Set.range ρ, int_to_real_matrix_map s ⬝ᵥ x = 0) ↔ over_morphism_component_properties l *ᵥ ∑ i, x i • int_to_real_matrix_map (b i) = ∑ i, x i • int_to_real_matrix_map (b i) := fun x => by
    have : ∀ j, int_to_real_matrix_map (ρ j) ⬝ᵥ x = m * int_to_real_matrix_map (P.1ᵀ j) ⬝ᵥ transpose_relation D.L ℝ *ᵥ (over_morphism_component_properties l *ᵥ ∑ i, x i • int_to_real_matrix_map (b i) - ∑ i, x i • int_to_real_matrix_map (b i)) := fun j => by
      rw [mulVec_sum, ← Finset.sum_sub_distrib, mulVec_sum, dotProduct_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mulVec_smul, ← smul_sub, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_left_comm, ← e0, mul_comm, int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, Rat.cast_intCast]
    simp only [Set.forall_mem_range, this, mul_eq_zero_iff_left (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne')]
    refine ⟨fun k => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (M_nonsingular D.mem) (dotProduct_eq_zero _ fun v => ?_)),
      fun k j => by rw [k, sub_self, mulVec_zero, dotProduct_zero]⟩
    obtain ⟨c, rfl⟩ := vector_decomposition_by_partition P v
    rw [dotProduct_comm, sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_dotProduct, k, smul_zero]
  obtain ⟨v, v1, v2, -⟩ := scalar_mul_preserves_valuation ⌊T ^ 4⌋₊ (Set.range ρ) (by
    rintro _ ⟨j, rfl⟩ i
    have k : ∀ u, evaluation_norm_bound D y u ≤ T ^ 3 → |int_to_real_matrix_map (P.1ᵀ j) ⬝ᵥ transpose_relation D.L ℝ *ᵥ u| ≤ T ^ 2 := fun u h =>
      abs_bound_from_square t ((cs _ _).trans (product_bound_by_power_diophantine_bounded_representation (i := 1) (j := 3) t ((hP j).trans_eq (pow_one T).symm) h (bounded_pairwise_distance hy.1 u)))
    rw [Int.natCast_floor_eq_floor (by positivity), Int.le_floor, Int.cast_abs, e0, abs_mul, Nat.abs_cast, mulVec_sub, dotProduct_sub]
    exact product_bound_by_power_diophantine_bounded_representation t (t2.trans_eq (pow_one T).symm) ((abs_sub _ _).trans ((add_le_add (k _ ((quadratic_form_invariant_under_l_action h hy _).trans_le (block_matrix_assembly i))) (k _ (block_matrix_assembly i))).trans
      (p_ne_two_jet_integral_uniqueness t 2))) (abs_nonneg _))
  have v3 : ∀ j i, |(v j i : ℝ)| ≤ T ^ (6 * c₀) := fun j i => le_trans (by exact_mod_cast (v1 j).1 i)
    ((up t (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) c).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))
  have bound_g_by_beta_J : ∀ j, int_to_real_matrix_map (∑ i, v j i • b i) ∈ real_span_lie U := fun j => Set.mem_of_eq_of_mem (map_preserves_integer_linear_combination (v j) b)
    (sum_mem fun i _ => Submodule.smul_mem _ _ (bound_iterated i))
  have height_one_spectrum_at_five : ∀ j, int_to_real_matrix_map (∑ i, v j i • b i) = ∑ i, int_to_real_matrix_map (v j) i • int_to_real_matrix_map (b i) := fun j => (map_preserves_integer_linear_combination _ _).trans (by simp only [int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, Rat.cast_intCast])
  refine ⟨Set.range fun j => ∑ i, v j i • b i, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := vector_decomposition_by_partition P y
    have m1 := sub_mem (Submodule.smul_mem _ (N : ℝ) u1.2.2) (sum_mem (t := Finset.univ) fun i _ => Submodule.smul_mem _ (c i) (bound_iterated i))
    have e : (N : ℝ) • y = ∑ i, c i • int_to_real_matrix_map (b i) := sub_eq_zero.1 (quadratic_form_definite hy.1 (by
      rw [bilinear_form_equality (ad_orthogonality y u1.2.2 _ m1), neg_eq_zero]
      nth_rw 1 [hc]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, card_le_two_pow_T i _ m1, smul_zero]))
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 triangular_action_conditions.ne')).1 (Set.mem_of_eq_of_mem e (Submodule.mem_comap
      (f := Fintype.linearCombination ℝ fun i => int_to_real_matrix_map (b i)).1 (Submodule.span_le.2 ?_ (v2 c ((w c).2 (by rw [← e, mulVec_smul, hy.2]))))))
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨j, rfl⟩, height_one_spectrum_at_five j⟩
  rintro _ ⟨j, rfl⟩
  refine ⟨(height_one_spectrum_at_five j).symm ▸ (w _).1 fun s hs => ?_, ad_orthogonality y u1.2.2 _ (bound_g_by_beta_J j), ?_, Set.forall_mem_range.2 fun i => ad_orthogonality _ (bound_g_by_beta_J j) _ (bound_g_by_beta_J i)⟩
  · simpa [int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, dotProduct] using congrArg (Int.cast : ℤ → ℝ) ((v1 j).2 s hs)
  have block_extract_lower_right : ∀ (f : Fin D.n → ℝ) k, (∀ i, |f i| ≤ T ^ k) → |∑ i, v j i * f i| ≤ T ^ (1 + (6 * c₀ + k)) := fun f k h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
      (product_bound_by_power_diophantine_bounded_representation t (v3 j i) (h i) (abs_nonneg _))).trans (by
        rw [nsmul_eq_mul, Finset.card_fin]; exact product_bound_by_power_diophantine_bounded_representation t (t1.trans_eq (pow_one T).symm) le_rfl (by positivity)))
  rw [bilinear_form_equality (ad_orthogonality y u1.2.2 _ (bound_g_by_beta_J j)), map_preserves_integer_linear_combination]
  simp only [mulVec_sum, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  simp only [dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]
  exact (neg_le_abs _).trans (block_extract_lower_right _ _ fun i => block_extract_lower_right _ _ fun i' => abs_bound_from_square t ((cs _ _).trans (product_bound_by_power_diophantine_bounded_representation t (block_matrix_assembly i) (block_matrix_assembly i') (bounded_pairwise_distance hy.1 _))))
theorem commutative_matrix_set_from_good_vectors (h : transfer_structure_embedding_tower_proportionality D l r τ B q) (z : bounded_representation_data l r m V R) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) {U : Set (vec_2 D.n ℤ)} {k : ℕ} (u : toroidal_decomposition_data D l y (T ^ k) U)
    (t : 2 ≤ T) (t1 : m ≤ T) (t2 : B + q ≤ T) : ∃ U' : Set (matrix_over g ℤ), cast_to_complex (τ y) ∈ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' U') ∧ ∀ A ∈ U',
      anti_commutes_with_J (int_matrix_to_real_matrix_quadratic_form_bounds A) ∧ cast_to_complex (τ y) * int_matrix_to_real_matrix_quadratic_form_bounds A = int_matrix_to_real_matrix_quadratic_form_bounds A * cast_to_complex (τ y) ∧ ((transformed_trace_formula A : ℤ) : ℝ) ≤ T ^ (1 + (2 + k)) ∧ ∀ A' ∈ U', A * A' = A' * A := by
  obtain ⟨Z, integer_matrix_one, total_scale⟩ := exists_commute h
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  have matrix_right_inverse : ∀ a ∈ U, ∀ A ∈ Z, A * matrix_int_to_zmod R a = matrix_int_to_zmod R a * A := fun a m A m' => matrix_injective_from_charpoly (by
    rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, z.hR, mul_smul_comm, smul_mul_assoc, (integer_matrix_one A m').2.2.2 _ (u.2 a m).1])
  refine ⟨_, (total_scale y hy).2 m V R z U u.1, ?_⟩
  rintro A (⟨a, m, rfl⟩ | m)
  · obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := u.2 a m
    obtain ⟨bound_iterated, k_leq_R_bound⟩ := z.trace_JAJA h hy a1
    have c : cast_to_complex (τ y) * int_matrix_to_real_matrix_quadratic_form_bounds (matrix_int_to_zmod R a) = int_matrix_to_real_matrix_quadratic_form_bounds (matrix_int_to_zmod R a) * cast_to_complex (τ y) := by rw [z.hR, mul_smul_comm, smul_mul_assoc, commutation_under_fixed_and_killed h hy a1 a2]
    refine ⟨bound_iterated, c, (trace_JAJA_eq_integer (reindexed_product_function h hy) bound_iterated c).ge.trans (k_leq_R_bound.trans (product_bound_by_power_diophantine_bounded_representation t (t2.trans_eq (pow_one T).symm) (product_bound_by_power_diophantine_bounded_representation t (pow_le_pow_left₀
      (Nat.cast_nonneg _) t1 2) a3 (bounded_pairwise_distance hy.1 _)) (mul_nonneg (sq_nonneg _) (bounded_pairwise_distance hy.1 _)))), ?_⟩
    rintro A' (⟨a', m', rfl⟩ | m')
    · have := (h.lie _ _ a1 (u.2 a' m').1).2
      rw [a_le_t_minus_invR_times_J_with_Q a' m', rho_linear_map_apply, rho_linear_map_apply, rho_linear_map_apply, map_zero, sub_eq_zero] at this
      exact matrix_injective_from_charpoly (by rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, z.hR, z.hR, smul_mul_smul_comm, smul_mul_smul_comm, this])
    · exact (matrix_right_inverse a m A' m').symm
  · refine ⟨(integer_matrix_one A m).2.1, (total_scale y hy).1 A m, le_trans (by exact_mod_cast (integer_matrix_one A m).2.2.1) (le_trans (a := (B : ℝ)) (by linarith)
      (le_self_pow₀ (one_le_two.trans t) (by omega))), ?_⟩
    rintro A' (⟨a', m', rfl⟩ | m')
    exacts [matrix_right_inverse a' m' A m, (integer_matrix_one A m).1 A' m']
theorem inj (h : transfer_structure_embedding_tower_proportionality D l r τ B q) : Set.InjOn τ (symplectic_structure D (over_morphism_component_properties l)) := fun x hx y hy e => by
  have d := tau_difference_formula h hx hy
  rw [e, sub_self, eq_comm, smul_eq_zero_iff_right two_ne_zero] at d
  have f : over_morphism_component_properties l *ᵥ (x - y) = x - y := by rw [mulVec_sub, hx.2, hy.2]
  have b := alpha_adjoint_bilinear h hx f
  rw [d, mul_zero, zero_mul, sub_self, eq_comm, smul_eq_zero_iff_right two_ne_zero] at b
  have t := (h.main_result_step_one x hx _ (fiber_dim_preservation h hx.2 f)).1 ⟨_, rfl⟩
  rw [rho_linear_map_apply, b, zero_pow two_ne_zero, trace_zero, eq_comm, mul_eq_zero_iff_left (by exact_mod_cast h.inv.2.2.2.2.ne')] at t
  replace t := quadratic_form_definite hx.1 t
  rw [mulVec_sub, ad_self_zero, zero_sub, neg_eq_zero] at t
  exact cocycle_fiber_injective hy.1 hx.1 hy.1 ((determinant_of_identity_is_zero t).trans (determinant_of_identity_is_zero (ad_self_zero y)).symm)

theorem domain_regular_implies_bounded_theta (k : domain_regular_axiom) : implication_chain_to_bounded_theta := fun gamma_existence_2 nu combine_tori scalar_mul_preserves_valuation n g q => by
  obtain ⟨c, real_commutation_property⟩ := real_commutation_property gamma_existence_2 combine_tori n g q
  obtain ⟨c', tr⟩ := tor nu scalar_mul_preserves_valuation n
  refine ⟨c * (1 + (2 + c')), fun D l r τ B n1 s1 matrix_right_inverse h => ⟨jet_implies h k, inj h, fun y hy => ⟨fun x hx => ?_, fun Z one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩⟩⟩
  · have e := alpha_mul_x_zero_iff ((Matrix.mul_assoc _ _ _).trans (annihilation_product_zero h hx hy))
    refine ⟨_, left_ne_zero_of_mul (b := (tau_matrix (τ y) * ((1 - int_to_real_add_hom r (D.co y x)) * fromRows (1 : triplet_structure g) (0 : triplet_structure g) :) :).det) ?_, e⟩
    rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + _),
      mul_eq_one_comm.1 (low h hy (co_y_x_fixed_by_l_and_pm h hx hy).1 (co_y_x_fixed_by_l_and_pm h hx hy).2).2, Matrix.one_mul, tau_matrix, fromCols_mul_fromRows]
    simp
  obtain ⟨m, V, R, z, real_commutation_property⟩ := real_commutation_property D l r τ B n1 s1 matrix_right_inverse h
  obtain ⟨⟨t, t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩, real_commutation_property⟩ := real_commutation_property Z
  obtain ⟨P, δ, real_commutation_property⟩ := real_commutation_property y hy one_point_weighted_sum_probabilistic_independence_bounds
  refine ⟨⟨δ, fun i j => (real_commutation_property.left_kernel_of_one_minus_eps i j).trans ((le_self_pow₀ (one_le_two.trans t) (by omega)).trans_eq (pow_mul _ _ _).symm)⟩, fun s => ?_⟩
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 sum_bounded_by_next_growth real_commutation_property.hP
  obtain ⟨U', u1, double_submodule_via_product⟩ := commutative_matrix_set_from_good_vectors h z hy u t t2 opaque_implication_3
  exact ⟨U', u1, fun A a => ⟨integrality_iff_after_embedding.1 (double_submodule_via_product A a).1, by exact_mod_cast (double_submodule_via_product A a).2.2.1.trans_eq (pow_mul _ _ _).symm, (double_submodule_via_product A a).2.2.2⟩⟩

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
