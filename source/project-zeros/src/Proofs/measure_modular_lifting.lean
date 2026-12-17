module
public import Proofs.theta_element_zmod_lift
public import Proofs.field_sieve_parametric_estimate
public import Proofs.nonempty_inj_on
public import Proofs.crt_vector_independence
public import Proofs.modular_splitting_homomorphism
public import Proofs.house_coefficient_bounds
public import Proofs.modular_density_bounds
public import Proofs.shifted_family_ideal_membership
public import Proofs.cardinality_power_bounds
public import Proofs.field_encoding_injectivity
public import Proofs.repr_coefficient_house_bound

@[expose] public section

open MeasureTheory

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.measure_valuation_modular
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

theorem outer_measure_monotone_crt_zmod_function_equivalences {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact measureReal_mono (fun o ho => h o ho)

theorem measure_subadditive_union {A B C : product_finite_type → Prop} (h : ∀ o, A o → B o ∨ C o) : probability_x A ≤ probability_x B + probability_x C := by
  unfold probability_x
  calc well_typed_assignment.real {o | A o} ≤ well_typed_assignment.real ({o | B o} ∪ {o | C o}) := measureReal_mono (fun o ho => h o ho)
    _ ≤ well_typed_assignment.real {o | B o} + well_typed_assignment.real {o | C o} := measureReal_union_le _ _

def monotone_in_eta {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {v : ℤ} {convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)}
    {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {L L' : product_finite_type → ℤ} {η η' : ℝ} (M : lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η) (h : η ≤ η') :
    lifting_data_additive_combinatorics_sieve W n v convolution_arg_2 convolution_arg I₀ L L' η' :=
  { M with Z_satisfies_relation := M.Z_satisfies_relation.trans h, valuation_inequality_via_constant_substitution := M.valuation_inequality_via_constant_substitution.trans h, dist_bound_4 := M.dist_bound_4.trans h }

theorem mul_val_reduction_mod_p_pow (p n : ℕ) [NeZero p] (y : ZMod (p ^ (n + 1))) :
    (p : ZMod (p ^ (n + 1))) * ((((y.val : ℕ) : ZMod (p ^ n)).val : ℕ) : ZMod (p ^ (n + 1))) =
      (p : ZMod (p ^ (n + 1))) * y := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mod_add_div y.val (p ^ n)]
  have h0 : (p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
    rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, h0, zero_mul, add_zero]

theorem val_add_mul_mod_p_pow (p n : ℕ) [NeZero p] (a y : ZMod (p ^ (n + 1))) (v : ℤ) :
    (((a + (v : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) - (v : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) =
      ((a.val : ℕ) : ZMod (p ^ n)) := by
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  simp only [ZMod.natCast_val]
  rw [ZMod.cast_add hd, ZMod.cast_mul hd, ZMod.cast_intCast hd]
  ring

end additive_combinatorics_sieve.Field.field_galois_approximation.measure_valuation_modular

namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve.bounded_ideal_data
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}
  (T : w.bounded_ideal_data ω Y ζ)


theorem main_existence_result_crt_twisted_module_construction (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n : ℕ}
    (hIn : w.tendsto_to_zero_transverse_tendsto ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (evals_vanish : Y < (P : ℕ))
    (h_diag : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.supported_by_K_only ^ 10 ≤ S)
    (hζ : ζ ≤ S⁻¹ ^ 300) {E : Fin 2 → product_finite_type → ZMod ((P : ℕ) ^ n)}
    (hE : w.valid_modular_assignment P n (parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N') E (T.V β N')) (hτ : w.error_bound_expression_field_sieve_construction S P n Y N' ≤ 1) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S) :
    Nonempty (lifting_data_additive_combinatorics_sieve (w.core P).W' n (T.coefficient_mod_p P n (false, u)) (E 0) (T.scaled_lift_zmod P n (E 1)) (w.bounded_finset_field_sieve_construction Y N')
      (T.log2_T_plus_one β N' (false, u)) (T.log2_T_plus_one β N' (true, u + T.u P)) (w.log_weighted_bound_field_sieve_construction S P n Y N')) := by
  classical
  have h_weighted_homog_sum : P ∈ w.multiplicative_submultiplicative := hIn hP
  have hP0 : 0 < (P : ℕ) := P.2.pos
  haveI : NeZero (P : ℕ) := ⟨hP0.ne'⟩
  have q_pos_3 : 0 < (P : ℕ) ^ (n + 1) := pow_pos hP0 _
  have h_r_bound_le_qy : 1 ≤ Y := by omega
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = Y * N' / (P : ℕ) ^ (n + 1) := ⟨_, rfl⟩
  have zero_lt_c1 : 0 < c₁ := hc₁ ▸ Nat.div_pos hQ q_pos_3
  haveI : NeZero c₁ := ⟨zero_lt_c1.ne'⟩
  have hcle : c₁ * (P : ℕ) ^ (n + 1) ≤ Y * N' := hc₁ ▸ Nat.div_mul_le_self _ _
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr (w.basis_poly_term β).index_nonempty
  obtain ⟨ρ', residue_field_alg_inst, total_index_bound, iN, eigenvalue_2_decomposition_partial, residue_map_decomp⟩ := modular_splitting_homomorphism.decompose_finsupp_low_high w β h_weighted_homog_sum n c₁
  obtain ⟨morphism_data_spectral_diophantine_framework, spectral_diophantine_witness⟩ : ∃ f : product_finite_type → 𝓞 L, f = T.shifted_family β N' (false, u) := ⟨_, rfl⟩
  obtain ⟨Lt, h_exp_growth⟩ : ∃ f : product_finite_type → 𝓞 L, f = T.shifted_family β N' (true, u + T.u P) := ⟨_, rfl⟩
  have height_unity_bound : ∀ (l : Bool × 𝓞 L) (o : product_finite_type),
      T.shifted_family β N' l (extend_fin_fun (w.bounded_finset_field_sieve_construction Y N') (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N') o)) = T.shifted_family β N' l o := by
    intro l o
    exact (ring_of_integers_embedding L).injective (T.v_beta_N_prime_l_bound β hY hN l _ o (left_inverse_of _ _))
  obtain ⟨half_dim_intersection, h_half_dim⟩ : ∃ f : 𝓞 L → vec_mod_q w.D (c₁ * (P : ℕ) ^ (n + 1)),
      f = basis_repr_to_zmod (w.basis_poly_term β) (c₁ * (P : ℕ) ^ (n + 1)) := ⟨_, rfl⟩
  have hiv : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.basis_poly_term β).repr z j ∧
      (w.basis_poly_term β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → lift_vec_to_O (w.basis_poly_term β) (half_dim_intersection z) = z := by
    intro z hz
    refine (w.basis_poly_term β).ext_elem fun j => ?_
    rw [additive_combinatorics_sieve.Field.basis_repr_rounding, h_half_dim]
    simp only [basis_repr_to_zmod]
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt (hz j).1 (hz j).2
  obtain ⟨monic_poly_invertibility_envelope, h_witness_12⟩ : ∃ f : 𝓞 L → ρ', f = fun z => (eigenvalue_2_decomposition_partial.symm (half_dim_intersection z)).2 := ⟨_, rfl⟩
  have h_entropy_bound_2 : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.basis_poly_term β).repr z j ∧
      (w.basis_poly_term β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → eigenvalue_2_decomposition_partial (w.sieve_map_definition P (n + 1) z, monic_poly_invertibility_envelope z) = half_dim_intersection z := by
    intro z hz
    have h := residue_map_decomp (eigenvalue_2_decomposition_partial.symm (half_dim_intersection z)).1 (eigenvalue_2_decomposition_partial.symm (half_dim_intersection z)).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, hiv z hz] at h
    rw [h, h_witness_12]
    exact Equiv.apply_symm_apply eigenvalue_2_decomposition_partial (half_dim_intersection z)
  obtain ⟨dec, exists_f⟩ : ∃ f : ZMod ((P : ℕ) ^ (n + 1)) × ρ' → ℤ,
      f = fun ar => ring_of_integers_embedding L (lift_vec_to_O (w.basis_poly_term β) (eigenvalue_2_decomposition_partial ar)) := ⟨_, rfl⟩
  have h_repr_nonneg : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.basis_poly_term β).repr z j ∧
      (w.basis_poly_term β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → dec (w.sieve_map_definition P (n + 1) z, monic_poly_invertibility_envelope z) = ring_of_integers_embedding L z := by
    intro z hz
    rw [exists_f]
    simp only
    rw [h_entropy_bound_2 z hz, hiv z hz]
  have h_frobenius_defect_eq : Function.Injective dec := by
    intro a b h
    rw [exists_f] at h
    exact eigenvalue_2_decomposition_partial.injective (additive_combinatorics_sieve.Field.repr_map_injective (w.basis_poly_term β) ((ring_of_integers_embedding L).injective h))
  have h_reindex_eq_2 : ∀ o, w.sieve_map_definition P (n + 1) (Lt o) = w.sieve_map_definition P (n + 1) (morphism_data_spectral_diophantine_framework o) +
      ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
        ((((T.difference_map_zmod β N' P n o).val : ℕ) : ZMod ((P : ℕ) ^ n)).val : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro o
    rw [measure_valuation_modular.mul_val_reduction_mod_p_pow, h_exp_growth, spectral_diophantine_witness, T.teichmuller_galois_expansion β hIn hP hn, T.teichmuller_galois_expansion β hIn hP hn, T.mod_shift_by_P hIn hP hn]
    ring
  obtain ⟨good, cone_satisfaction⟩ : ∃ g : product_finite_type → Prop, g = fun o => ∀ j,
      (0 ≤ (w.basis_poly_term β).repr (morphism_data_spectral_diophantine_framework o) j ∧ (w.basis_poly_term β).repr (morphism_data_spectral_diophantine_framework o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.basis_poly_term β).repr (Lt o) j ∧ (w.basis_poly_term β).repr (Lt o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) :=
    ⟨_, rfl⟩
  obtain ⟨φ, phi_def⟩ : ∃ f : ((m : w.bounded_finset_field_sieve_construction Y N') → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))) →
      ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ',
      f = fun x => (w.sieve_map_definition P (n + 1) (morphism_data_spectral_diophantine_framework (extend_fin_fun _ x)),
        (((T.difference_map_zmod β N' P n (extend_fin_fun _ x)).val : ℕ) : ZMod ((P : ℕ) ^ n)),
        monic_poly_invertibility_envelope (morphism_data_spectral_diophantine_framework (extend_fin_fun _ x)), monic_poly_invertibility_envelope (Lt (extend_fin_fun _ x))) := ⟨_, rfl⟩
  obtain ⟨quadruple_with_auxiliary_type, h_log_height_bound_8⟩ : ∃ G : Set ((m : w.bounded_finset_field_sieve_construction Y N') → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))),
      G = {x | good (extend_fin_fun _ x)} := ⟨_, rfl⟩
  have weights_nonzero : ∀ x ∈ quadruple_with_auxiliary_type, ∀ j,
      (0 ≤ (w.basis_poly_term β).repr (morphism_data_spectral_diophantine_framework (extend_fin_fun _ x)) j ∧
        (w.basis_poly_term β).repr (morphism_data_spectral_diophantine_framework (extend_fin_fun _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.basis_poly_term β).repr (Lt (extend_fin_fun _ x)) j ∧
        (w.basis_poly_term β).repr (Lt (extend_fin_fun _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) := by
    intro x hx
    rw [h_log_height_bound_8, Set.mem_setOf_eq, cone_satisfaction] at hx
    exact hx
  have hφ : Set.InjOn φ quadruple_with_auxiliary_type := by
    intro x hx x' hx' h
    have hx1 := weights_nonzero x hx
    have hx2 := weights_nonzero x' hx'
    rw [phi_def] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have morphism_data_eq : morphism_data_spectral_diophantine_framework (extend_fin_fun _ x) = morphism_data_spectral_diophantine_framework (extend_fin_fun _ x') := by
      apply (ring_of_integers_embedding L).injective
      rw [← h_repr_nonneg _ (fun j => (hx1 j).1), ← h_repr_nonneg _ (fun j => (hx2 j).1), h1, h3]
    have lt_eq_x : Lt (extend_fin_fun _ x) = Lt (extend_fin_fun _ x') := by
      apply (ring_of_integers_embedding L).injective
      rw [← h_repr_nonneg _ (fun j => (hx1 j).2), ← h_repr_nonneg _ (fun j => (hx2 j).2), h_reindex_eq_2, h_reindex_eq_2, h1, h2, h4]
    rw [spectral_diophantine_witness] at morphism_data_eq
    rw [h_exp_growth] at lt_eq_x
    have := shifted_family_ideal_membership.evaluation_coincidence_implies_index_coincidence T β hY hN hP u morphism_data_eq lt_eq_x
    rwa [left_inverse_of, left_inverse_of] at this
  obtain ⟨ℓ, h_lift_sum⟩ : ∃ f : ((m : w.bounded_finset_field_sieve_construction Y N') → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))) → ℤ,
      f = fun x => ring_of_integers_embedding L (morphism_data_spectral_diophantine_framework (extend_fin_fun _ x)) := ⟨_, rfl⟩
  obtain ⟨mirror_pair_fn, f_exists_2⟩ : ∃ f : ((m : w.bounded_finset_field_sieve_construction Y N') → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))) → ℤ,
      f = fun x => ring_of_integers_embedding L (Lt (extend_fin_fun _ x)) := ⟨_, rfl⟩
  have hℓ : ∀ x ∈ quadruple_with_auxiliary_type, ℓ x = dec ((φ x).1, (φ x).2.2.1) := by
    intro x hx
    rw [h_lift_sum, phi_def]
    exact (h_repr_nonneg _ fun j => (weights_nonzero x hx j).1).symm
  have h_mem_prime_factors : ∀ x ∈ quadruple_with_auxiliary_type, mirror_pair_fn x = dec ((φ x).1 + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
      (((φ x).2.1.val : ℕ) : ZMod ((P : ℕ) ^ (n + 1))), (φ x).2.2.2) := by
    intro x hx
    rw [f_exists_2, phi_def]
    simp only
    rw [← h_reindex_eq_2]
    exact (h_repr_nonneg _ fun j => (weights_nonzero x hx j).2).symm
  have cardinality_bound_8 := monotonicity_cardinality_bounds.cardinality_of_indexed_fin_family w hY hN
  have hcard : Fintype.card (ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : w.bounded_finset_field_sieve_construction Y N') → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))) := by
    have hr : Fintype.card ρ' * (P : ℕ) ^ (n + 1) = (c₁ * (P : ℕ) ^ (n + 1)) ^ Fintype.card w.D := by
      have h := Fintype.card_congr eigenvalue_2_decomposition_partial
      rw [Fintype.card_prod, ZMod.card, main_construction_data_additive_combinatorics_sieve.card_finite_type_eq_q_pow] at h
      rw [mul_comm]
      exact h
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, cardinality_bound_8]
    exact monotonicity_cardinality_bounds.power_bound_via_Y_N_prime hd h_r_bound_le_qy evals_vanish hr hcle
  have derivation_evaluation_and_height_bounds := T.galois_approximation_extension_crt_twisted_module_construction β hIn hP hn hE
  have h_box_reduction : uniform_random_variable (shifted_pair (E 0) (T.scaled_lift_zmod P n (E 1))) := by
    have := indep_equiv_map derivation_evaluation_and_height_bounds.1 (piFinTwoEquiv fun _ => ZMod ((P : ℕ) ^ n))
    exact this
  have h_product_finite : ∀ (i : Fin 2) (o : product_finite_type),
      T.pair_integer_valuations β N' P n i (extend_fin_fun (w.bounded_finset_field_sieve_construction Y N') (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N') o)) = T.pair_integer_valuations β N' P n i o :=
    fun i o => depends_on_preserved_under (T.depends_on_set β hY hN i) o
  have apply_extension : probability_x (fun o => (E 0 o, T.scaled_lift_zmod P n (E 1) o) ≠
      ((((φ (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N') o)).1.val : ℕ) : ZMod ((P : ℕ) ^ n)) -
        ((T.coefficient_mod_p P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ n)) * (φ (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N') o)).2.1,
        (φ (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N') o)).2.1)) ≤ 2 * parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N' := by
    have h0 := derivation_evaluation_and_height_bounds.2 0
    have h1 := derivation_evaluation_and_height_bounds.2 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    calc _ ≤ probability_x (fun o => E 0 o ≠ slice_by_fixed_q ((P : ℕ) ^ n) (T.pair_integer_valuations β N' P n 0) o) +
          probability_x (fun o => T.scaled_lift_zmod P n (E 1) o ≠ slice_by_fixed_q ((P : ℕ) ^ n) (T.pair_integer_valuations β N' P n 1) o) := by
          apply measure_valuation_modular.measure_subadditive_union
          intro o ho
          by_contra kernel_nonzero_2
          push_neg at kernel_nonzero_2
          apply ho
          rw [kernel_nonzero_2.1, kernel_nonzero_2.2, phi_def]
          simp only [slice_by_fixed_q]
          rw [← h_product_finite 0 o, ← h_product_finite 1 o]
          simp only [main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.pair_integer_valuations, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Int.cast_natCast]
          rw [spectral_diophantine_witness, T.teichmuller_galois_expansion β hIn hP hn, measure_valuation_modular.val_add_mul_mod_p_pow]
      _ ≤ parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N' + parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N' := add_le_add h0 h1
      _ = 2 * parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N' := by ring
  have h_norm_sq_bound_4 : probability_x (fun o => coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N') o ∉ quadruple_with_auxiliary_type) ≤
      2 * Fintype.card w.D * (2 * (4 * w.supported_by_K_only ^ 7 * S⁻¹ ^ 200) + ((P : ℕ) ^ (n + 1) : ℕ) / ((Y : ℝ) * N')) := by
    have hb := modular_density_bounds.joint_density_bound T β hY hN q_pos_3 hQ (t := 4 * w.supported_by_K_only ^ 7 * S⁻¹ ^ 200) (u := u)
      (u' := u + T.u P) (fun o j => house_coefficient_bounds.coefficient_bounds_under_house_hypothesis T β hP hY hN hS hζ hu o j)
    rw [← hc₁] at hb
    refine le_trans (measure_valuation_modular.outer_measure_monotone_crt_zmod_function_equivalences ?_) hb
    intro o ho hg
    apply ho
    rw [h_log_height_bound_8, Set.mem_setOf_eq, cone_satisfaction, spectral_diophantine_witness, h_exp_growth]
    beta_reduce
    rw [height_unity_bound, height_unity_bound]
    exact hg
  have h_tau0_nonneg : 0 ≤ parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N' := by unfold parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime; positivity
  have h_loc_component : 4 * parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N' + 2 * probability_x (fun o => coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N') o ∉ quadruple_with_auxiliary_type) ≤ w.error_bound_expression_field_sieve_construction S P n Y N' := by
    unfold main_construction_data_additive_combinatorics_sieve.error_bound_expression_field_sieve_construction
    push_cast at h_norm_sq_bound_4 ⊢
    nlinarith [h_norm_sq_bound_4]
  have hτ' : 4 * parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N' + 2 * probability_x (fun o => coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N') o ∉ quadruple_with_auxiliary_type) ≤ 1 := h_loc_component.trans hτ
  obtain ⟨M⟩ := span_relation_cone_pairing_decomposition.nonempty_under_inj_on (w.core P).W' h_box_reduction φ hφ hcard ℓ mirror_pair_fn dec h_frobenius_defect_eq hℓ h_mem_prime_factors (T.coefficient_mod_p P n (false, u)) h_tau0_nonneg apply_extension hτ'
  have hf1 : (fun o => ℓ (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N') o)) = T.log2_T_plus_one β N' (false, u) := by
    funext o
    rw [h_lift_sum, spectral_diophantine_witness]
    beta_reduce
    rw [height_unity_bound]
    rfl
  have hf2 : (fun o => mirror_pair_fn (coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N') o)) = T.log2_T_plus_one β N' (true, u + T.u P) := by
    funext o
    rw [f_exists_2, h_exp_growth]
    beta_reduce
    rw [height_unity_bound]
    rfl
  rw [hf1, hf2] at M
  refine ⟨measure_valuation_modular.monotone_in_eta M ?_⟩
  have hM1 : 1 ≤ w.scaled_count Y N' := by
    unfold main_construction_data_additive_combinatorics_sieve.scaled_count
    rw [Nat.one_le_div_iff (by omega)]
    calc Y ≤ Y * N' := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (Y * N') ^ Fintype.card w.D := Nat.le_self_pow (by omega) _
  unfold main_construction_data_additive_combinatorics_sieve.log_weighted_bound_field_sieve_construction
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply monotonicity_cardinality_bounds.monotonicity_of_sqrt_three_tau_power (by have := nonneg_modular_update_probability (fun o => coordinate_projection_probabilistic_independence_bounds (w.bounded_finset_field_sieve_construction Y N') o ∉ quadruple_with_auxiliary_type); positivity) h_loc_component
  · have := Real.log_natCast_nonneg (Fintype.card ((m : w.bounded_finset_field_sieve_construction Y N') → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))))
    linarith
  · rw [cardinality_bound_8]
    linarith [monotonicity_cardinality_bounds.log_card_fiber_bound h_r_bound_le_qy hM1]

end main_construction_data_additive_combinatorics_sieve.bounded_ideal_data

end additive_combinatorics_sieve.Field.field_galois_approximation
