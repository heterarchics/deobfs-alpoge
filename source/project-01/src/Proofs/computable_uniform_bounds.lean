import Proofs.computable_lattice_bounds
import Proofs.lattice_height_bounds
import Proofs.computable_covering_pair

namespace matrix_quadratic_forms_2

open Matrix NumberField Module discriminant_bound_number_field galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure generic_point_structure

variable {M β : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem constant_bound_from_divisibility (h : height_bound_family M C) (level : ∀ g, bounding_constant_definition g ∣ M g) (b : ℕ) :
    computable_matrix_existence fun _ => b := computable_height_function_existence h level b

theorem computable_uniform_bound_exists_matrix_quadratic_forms {f : ℕ × ℕ → ℕ} {k : ℕ → ℕ} (hf : Computable f) (hk : Computable k) :
    ∃ m : ℕ → ℕ, Computable m ∧ ∀ n, ∀ g ≤ k n, f (n, g) ≤ m n :=
  ⟨fun n => ((List.range (k n + 1)).map fun g => f (n, g)).sum, by fun_prop, fun n _ => le_sum_range_map_matrix_quadratic_forms_2 fun g => f (n, g)⟩

theorem identity_satisfies_bound (h : elimination_height_bounds.exists_computable_pair_relation_with_computability) : computable_matrix_existence id := by
  obtain ⟨M, C, hM, hC, h, level⟩ := existence_computable_covering_pair h
  obtain ⟨S, hS, s⟩ := conditional_set_family
  have h_computable_11 : Computable fun n => 32 * n := by fun_prop
  obtain ⟨m, cm, hm⟩ := computable_uniform_bound_exists_matrix_quadratic_forms (hM.comp .snd) h_computable_11
  have bound_card_product_function_space := discriminant_log_bound_coefficient_is_computable
  have cp : Computable bounding_function_n := by
    unfold bounding_function_n
    fun_prop
  obtain ⟨D, continuous_sum_fderiv_complex_part_sq, hD⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, power_tower_base (bounding_function_n n + m n) = D n :=
    ⟨_, Computable.comp (f := power_tower_base) (by unfold power_tower_base; fun_prop) (galois_stabilizer_arithmetic.prime_ideal_containment_set.add cp cm), fun _ => rfl⟩
  obtain ⟨c, cc, hc⟩ := computable_uniform_bound_exists_matrix_quadratic_forms (f := fun x => ((List.range (D x.1 + 1)).map (C x.2)).sum)
    (galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_nat_list_sum (galois_stabilizer_arithmetic.prime_ideal_containment_set.map (by fun_prop) (hC.comp (Computable.snd.comp .fst) .snd))) h_computable_11
  replace hc (n g) (l : g ≤ 32 * n) (d) (l' : d ≤ D n) : C g d ≤ c n := (le_sum_range_map_matrix_quadratic_forms_2 _ l').trans (hc n g l)
  obtain ⟨e, ce, he⟩ := computable_uniform_bound_exists_matrix_quadratic_forms
    (f := fun x => M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2)) (by fun_prop) h_computable_11
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((bounded_integer_lists_iterated ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_nat_list_sum (galois_stabilizer_arithmetic.prime_ideal_containment_set.map computability_bounded_lists_params (galois_stabilizer_arithmetic.prime_ideal_containment_set.computable_list_length_computable_function_closure_5 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧ ∀ n, Y n =
      discriminant_log_bound_coefficient (D n) * (auxiliary_bound_expression_matrix_quadratic_forms n n * (auxiliary_bound_expression_matrix_quadratic_forms n n).factorial + auxiliary_bound_expression_matrix_quadratic_forms n n + 1) := by
    obtain ⟨P, mv_polynomial_C_valid, p⟩ : ∃ P : ℕ → ℕ, Computable P ∧ ∀ n, auxiliary_bound_expression_matrix_quadratic_forms n n = P n := by
      unfold auxiliary_bound_expression_matrix_quadratic_forms
      generalize discriminant_log_bound_coefficient = τ, bounding_function_n = d at bound_card_product_function_space cp ⊢
      exact ⟨fun n => d n + n + 3 ^ (τ (d n) * (n * n.factorial + n + 1)), by fun_prop, fun _ => rfl⟩
    simp only [p]
    generalize discriminant_log_bound_coefficient = τ at bound_card_product_function_space ⊢
    exact ⟨fun n => τ (D n) * (P n * (P n).factorial + P n + 1), by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => S ((W (3 ^ (c n * (1 + Y n) + D n)) + 1) ^ e n + 16 * n) + 3 ^ (c n * (1 + Y n) + D n),
    by fun_prop, fun n K _ A σ U t u hb (hA : _ ≤ n) hK good x => ?_⟩
  specialize hm n
  specialize hD n
  specialize hc n
  specialize he n
  specialize y n
  beta_reduce
  generalize m n = m, D n = D, c n = c, e n = e, Y n = Y at hm hD hc he y ⊢
  have g₁ : 8 * galois_stabilizer_spec.dim A ≤ 32 * n := by omega
  have g₄ : 8 * galois_stabilizer_spec.dim A * 4 ≤ 32 * n := by omega
  obtain ⟨Ω, factor, own, k⟩ := matrix_lattice_dichotomy n n K A σ U t u hb hA hK good x
  obtain ⟨j, affine_transform, pr⟩ := polarized_implies_complex_structure_exists factor.1
  refine ⟨Ω, j, factor, ?_, affine_transform, ?_⟩
  · obtain ⟨M₀, z_sub_x_ne_zero, θ⟩ := h (8 * galois_stabilizer_spec.dim A)
    obtain ⟨L, _, z, rfl, deg, field_sum_sq_bound⟩ := own _ (bounding_function_n n + m) M₀ z_sub_x_ne_zero
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg field_sum_sq_bound
    have le : n ≤ auxiliary_bound_expression_matrix_quadratic_forms n n := le_add_right le_add_self
    exact (z.period_matrix_height_bound M₀ z_sub_x_ne_zero (le_add_left deg) (θ.log_height_quadratic_bound z (hc _ g₁ _ deg)
      (field_sum_sq_bound.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, z_sub_x_ne_zero, θ⟩ := h (8 * galois_stabilizer_spec.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (bounded_lattice_from_property (b := bounding_function_n n + m) M₀ z_sub_x_ne_zero le_self_add
    (le_add_left (hm _ g₄)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (affine_transform.shifted_n.isotropic_implies_rank_bound
    (H := 3 ^ (c * (1 + Y) + D)) M₀ z_sub_x_ne_zero (level _) (le_add_right ?_) fun V ⟨hV, N, hN, lattice_span⟩ => ?_)).mono le_self_add
  · rw [height_bound_exponent_matrix_quadratic_forms, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, field_sum_sq_bound⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [lattice_span, ← lattice_mem_iff_integer_combination_matrix_quadratic_forms, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg field_sum_sq_bound
  rw [← y] at field_sum_sq_bound
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_from_log_height (θ.log_height_quadratic_bound z (hc _ g₄ _ deg) field_sum_sq_bound)⟩

theorem computable_two_arg_lattice_bound_from_inputs (hβ : Computable β) (f : computable_lattice_bound_exists_matrix_quadratic_forms_3) (q : computable_degree_bound_for_number_field) (s : computable_matrix_existence β) :
    computable_two_arg_lattice_bound β := by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := s
  have := iterated_bound_fn_is_computable
  have hH : Computable fun x : ℕ × ℕ => Q (iterated_bound_fn (β x.1 + 8 + x.2.factorial) + S x.1 +
      (9 * β x.1 + (F (S x.1 + 16 * β x.1 + x.2)).factorial)) := by
    generalize iterated_bound_fn = p at this ⊢
    fun_prop
  refine ⟨fun n k => Q (iterated_bound_fn (β n + 8 + k.factorial) + S n + (9 * β n + (F (S n + 16 * β n + k)).factorial)),
    hH, fun n k K _ A σ U t u hb hA hK good x Ω ⟨sym_implies, N, hN, ker, exp⟩ => ?_⟩
  obtain ⟨W, j, factor, low, affine_transform, span⟩ := s n K A σ U t u hb hA hK good x
  have inside := f _ _ (S n + 16 * β n + k) _ W j Ω (by omega) factor affine_transform (span.mono (by omega))
    ⟨sym_implies, N, hN, ker, fun v ratio_le_sum_cross => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S n + 16 * β n))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v ratio_le_sum_cross) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := finite_split_primes_bound K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := existence_of_abelian_variety_with_torsion (A := embed_real_vector A) (g := galois_stabilizer_spec.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ sym_implies hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := number_field_extension_with_discriminant_bound (n := β n + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.unit_is_type_fn k₀ r)
    (by omega) k₀ le_add_self fun _ => B.torus_section k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end matrix_quadratic_forms_2
