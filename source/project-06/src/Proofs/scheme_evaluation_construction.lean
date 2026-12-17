module

public import Proofs.split_eval_error_bound
public import Proofs.ultrafilter_limit_entropy

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset Nat_index_type} {j : ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem single_term_injective (s : zeta_function_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (E : Finset ℝ) (j : ℕ) :
    Function.Injective fun u : ρ × κ × evaluation_continuity_factorization I j => encode_triple s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrFun h (.inl false))
  obtain ⟨h3, -⟩ := Prod.ext_iff.1 (congrFun h (.inl true))
  rw [show i = i' from Sum.inl.inj h1, show ω = ω' from evaluation_continuity_factorization.eval_bot_injective h2, show r = r' from Sum.inr.inj h3]

def scheme_auxiliary_construction (s : zeta_function_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (E : Finset ℝ) (j : ℕ) : embedding_data_embedding_scheme_construction (bool_or_finset_sum E) where
  U := ρ × κ × evaluation_continuity_factorization I j
  X := pair_type_definition ρ κ I j
  c u := s.v u.1 u.2.1
  l u := encode_triple s I E j u.1 u.2.1 u.2.2
  inj := single_term_injective s I E j

theorem scheme_evaluation_at_base_point (φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_function_structure Nat_index_type ρ κ) :
    (scheme_auxiliary_construction s I E j).val φ (.inl false) (beta_minus_scaled_x_function s I E j (.inl false)) = φ.sup_valuation_ratio (pairing_map s I E j) (beta_minus_scaled_x_function s I E j) := by
  have h1 : (scheme_auxiliary_construction s I E j).to_function = pairing_map s I E j := funext fun z => by
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ => (Fintype.sum_prod_type _).trans ?_)
    exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ite_congr_of_iff_setoid_quotient_action Iff.rfl
  refine congrArg₂ φ.sup_valuation_ratio h1 (funext₂ fun p a => ?_)
  rcases p with (_ | _) | _ <;> simp [beta_minus_scaled_x_function]

def scheme_nonvanishing_construction (φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (v : Matrix ρ κ ℤ) (s' : zeta_function_structure Nat_index_type ρ' κ') (I : Finset Nat_index_type) (j : ℕ)
    (h : (∃ r i, v r i ≠ 0) ∨ ∃ u, (scheme_auxiliary_construction s' I E j).c u ≠ 0) : growth_data_sorting_network_permutation_bounds ρ κ E :=
  ⟨φ, v, scheme_auxiliary_construction s' I E j, beta_minus_scaled_x_function s' I E j (.inl false), h⟩

theorem scheme_evaluation_compatibility (φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_function_structure Nat_index_type ρ κ) (s' : zeta_function_structure Nat_index_type ρ' κ') (hj : #I ≤ j)
    (h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (scheme_auxiliary_construction s' I E j).c u ≠ 0) :
    φ.sup_valuation_ratio (pairing_map (s.eval_finset_sum_valuation_height_bounds_5 s') I E j) (beta_minus_scaled_x_function (s.eval_finset_sum_valuation_height_bounds_5 s') I E j) =
      (scheme_nonvanishing_construction φ s.v s' I j h).evaluated_function (fiber_equiv_of_constant_function s.x I E j) fun i => s.β i - scaled_entropy_integral (s.x i) I j := by
  have := evaluation_continuity_factorization.nonempty_when_card_le_j hj
  rw [← scheme_evaluation_at_base_point]
  refine (embedding_data_embedding_scheme_construction.val_eq_under_partial_embedding (N := scheme_auxiliary_construction (s.eval_finset_sum_valuation_height_bounds_5 s') I E j) (N' := (scheme_nonvanishing_construction φ s.v s' I j h).multivariate_eval (fiber_equiv_of_constant_function s.x I E j))
    φ _ (Sum.elim (fun u => (.inl u.1, .inl u.2.1, u.2.2)) fun u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ (growth_data_sorting_network_permutation_bounds.relation_c_nonzero ..) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) p
    · refine Prod.ext_iff.trans (Iff.trans ?_ (growth_data_sorting_network_permutation_bounds.relation_encoding_inj_iff ..).symm)
      rcases p with (_ | _) | a
      · exact and_congr (by simp [scheme_auxiliary_construction, encode_triple, top_index]) evaluation_continuity_factorization.eval_bot_injective.eq_iff
      · exact and_congr (by simp [scheme_auxiliary_construction, encode_triple, top_index]) evaluation_continuity_factorization.eval_bot_injective.eq_iff
      · refine (and_congr_right fun hi => ?_).trans (and_congr_left' (by simp [scheme_auxiliary_construction, encode_triple, top_index]))
        obtain rfl : i = i' := Sum.inl.inj (Sum.inl.inj hi)
        rfl
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine Iff.trans ?_ Sum.inr_injective.eq_iff.symm
      rcases p with (_ | _) | a <;> simp [scheme_nonvanishing_construction, scheme_auxiliary_construction, encode_triple, zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object]
  · rintro (_ | _) <;> rfl

theorem c0_tendsto_zero (K K' : ℝ) :
    Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) * (2 / 2 ^ p.2) + K * (eval_option_pl_u p.2 * (p.2 + 1)) + K' / p.1) seq_elem (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => (2 / 2 ^ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 : Tendsto (fun j : ℕ => eval_option_pl_u j * (j + 1)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 / 2 ^ (j + 1) * 4) atTop (𝓝 (0 * 4)) :=
      ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp (tendsto_add_atTop_nat 1)).mul_const 4
    have h4 := h3.sqrt
    rw [zero_mul, Real.sqrt_zero] at h4
    refine h4.congr fun j => ?_
    rw [eval_option_pl_u, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ j + 1), ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_curry_iff.2 ?_
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_const_div_atTop_nhds_zero_nat K') (ε / 2) (half_pos hε)] with L hL
  have h5 := (h1.const_mul (L : ℝ)).add (h2.const_mul K)
  rw [mul_zero, mul_zero, add_zero] at h5
  refine ((Metric.tendsto_nhds.1 h5 (ε / 2) (half_pos hε)).mono fun j hj => ?_).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  rw [dist_zero_right] at hL hj ⊢
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem eventually_positive_second_component (j₀ : ℕ) : ∀ᶠ p in seq_elem, 0 < p.1 ∧ j₀ ≤ p.2 := by
  refine eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL => ?_)
  exact ((eventually_ge_atTop j₀).mono fun j hj => ⟨hL, hj⟩).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
