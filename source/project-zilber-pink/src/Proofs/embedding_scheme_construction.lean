module

public import Proofs.complexity_subadditivity_bounds
public import Proofs.approximation_limit_structure

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset Nat_index_type} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem basis_element_injective (s : zeta_measure_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × evaluation_continuity_factorization I j => encode_triple s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  have h1 := congrFun h (.inl false)
  have h2 := congrFun h (.inl true)
  simp [encode_triple] at h1 h2
  rw [h1.1, h2.1, evaluation_continuity_factorization.map_bot_injective h1.2]

def scheme_auxiliary_construction (s : zeta_measure_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (E : Finset ℝ) (j : ℕ) : embedding_data_embedding_scheme_construction (bool_or_finset_sum E) where
  U := ρ × κ × evaluation_continuity_factorization I j
  X := pair_type_definition ρ κ I j
  c u := s.v u.1 u.2.1
  l u := encode_triple s I E j u.1 u.2.1 u.2.2
  inj := basis_element_injective s I E j

theorem inl_false_eval_embedding_scheme_construction (φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_measure_structure Nat_index_type ρ κ) :
    (scheme_auxiliary_construction s I E j).val φ (.inl false) (beta_minus_scaled_x_function s I E j (.inl false)) =
      φ.sup_valuation_ratio (scaled_indicator s I E j) (beta_minus_scaled_x_function s I E j) := by
  unfold embedding_data_embedding_scheme_construction.val
  congr 1
  · funext z
    simp only [embedding_data_embedding_scheme_construction.to_function, scheme_auxiliary_construction, scaled_indicator]
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ =>
      (Fintype.sum_prod_type _).trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
        by dsimp only; congr 1))
  · funext v a
    rcases v with (_ | _) | e <;> simp [beta_minus_scaled_x_function]

def scheme_nonvanishing_construction (φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (v : Matrix ρ κ ℤ) (s' : zeta_measure_structure Nat_index_type ρ' κ') (I : Finset Nat_index_type) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (scheme_auxiliary_construction s' I E j).c u ≠ 0) : growth_data_sorting_network_permutation_bounds ρ κ E :=
  ⟨φ, v, scheme_auxiliary_construction s' I E j, beta_minus_scaled_x_function s' I E j (.inl false), h⟩

theorem combined_eval (φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_measure_structure Nat_index_type ρ κ) (s' : zeta_measure_structure Nat_index_type ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (scheme_auxiliary_construction s' I E j).c u ≠ 0) :
    φ.sup_valuation_ratio (scaled_indicator (s.height_sum_le_bounded_arithmetic_instances_3 s') I E j) (beta_minus_scaled_x_function (s.height_sum_le_bounded_arithmetic_instances_3 s') I E j) =
      (scheme_nonvanishing_construction φ s.v s' I j h).evaluated_function (fiber_equiv_of_constant_function s.x I E j) fun i => s.β i - weighted_integral (s.x i) I j := by
  obtain ⟨omega_singleton⟩ := evaluation_continuity_factorization.omega_S_nonempty hj
  rw [← inl_false_eval_embedding_scheme_construction, growth_data_sorting_network_permutation_bounds.evaluated_function]
  refine (embedding_data_embedding_scheme_construction.val_equality_via_partial_embedding φ (.inl false) (N := scheme_auxiliary_construction (s.height_sum_le_bounded_arithmetic_instances_3 s') I E j)
    (N' := (scheme_nonvanishing_construction φ s.v s' I j h).multivariate_eval (fiber_equiv_of_constant_function s.x I E j))
    (fun | .inl u => (.inl u.1, .inl u.2.1, u.2.2) | .inr u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    iterate 2 simp [scheme_auxiliary_construction, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option]
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) <;> simp [scheme_auxiliary_construction, growth_data_sorting_network_permutation_bounds.multivariate_eval, scheme_nonvanishing_construction, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option]
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) v
    · simp only [growth_data_sorting_network_permutation_bounds.multivariate_eval]
      rw [growth_data_sorting_network_permutation_bounds.encoding_injective_iff]
      rcases v with (_ | _) | a
      iterate 2
        change _ ↔ _ ∧ ω = ω'
        simp [scheme_auxiliary_construction, encode_triple, property_R_monotone_with_params, evaluation_continuity_factorization.map_bot_injective.eq_iff]
      · simp only [scheme_auxiliary_construction, encode_triple, property_R_monotone_with_params, indexed_setoid_lookup, fiber_equiv_of_constant_function, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, Sum.elim_inl,
          Prod.mk.injEq, Sum.inl.injEq]
        refine and_congr_right fun h => ?_
        subst h
        exact Setoid.ker_def.symm
    all_goals rcases v with (_ | _) | a <;>
      simp [scheme_auxiliary_construction, growth_data_sorting_network_permutation_bounds.multivariate_eval, growth_data_sorting_network_permutation_bounds.cone_target_map, scheme_nonvanishing_construction, encode_triple, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option]
  · exact h.elim (fun ⟨r, i, hr⟩ => ⟨.inl (r, i, omega_singleton), by simpa [growth_data_sorting_network_permutation_bounds.multivariate_eval, scheme_nonvanishing_construction] using hr⟩)
      fun ⟨u, hu⟩ => ⟨.inr u, hu⟩
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) <;>
      simp [growth_data_sorting_network_permutation_bounds.multivariate_eval, growth_data_sorting_network_permutation_bounds.wt, growth_data_sorting_network_permutation_bounds.cone_target_map, property_R_monotone_with_params, scheme_auxiliary_construction, encode_triple, beta_minus_scaled_x_function, scheme_nonvanishing_construction, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3,
        zeta_measure_structure.extract_fin_option]

theorem c0_tendsto_zero (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (log_ratio_expr p.2 * (p.2 + 1)) + K' / p.1)
      seq_elem (𝓝 0) := by
  have h2 : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hw : Tendsto (fun j : ℕ => log_ratio_expr j * (j + 1)) atTop (𝓝 0) := by
    have h := (((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)).const_mul 4).sqrt
    rw [mul_zero, Real.sqrt_zero] at h
    refine h.congr fun j => ?_
    rw [Function.comp_apply, log_ratio_expr, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  have hL := ((tendsto_const_div_atTop_nhds_zero_nat K').comp tendsto_fst).mono_left
    (curry_le_prod (m := (hyperfilter ℕ : Filter ℕ)))
  have hj := Tendsto.curry (la := atTop) (lb := (hyperfilter ℕ : Filter ℕ)) (lc := 𝓝 0)
    (f := fun L j : ℕ => (L : ℝ) * (2 / 2 ^ j) + K * (log_ratio_expr j * (j + 1))) (.of_forall fun L => by
      simpa using ((h2.const_mul (L : ℝ)).add (hw.const_mul K)).mono_left Nat.hyperfilter_le_atTop)
  rw [← add_zero (0 : ℝ)]
  exact hj.add hL

theorem eventually_pos_and_large (j₀ : ℕ) : ∀ᶠ p in seq_elem, 0 < p.1 ∧ j₀ ≤ p.2 := by
  unfold seq_elem
  exact eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL =>
    ((eventually_ge_atTop j₀).filter_mono Nat.hyperfilter_le_atTop).mono fun j hj => ⟨hL, hj⟩)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
