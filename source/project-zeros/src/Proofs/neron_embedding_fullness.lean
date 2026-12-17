module

public import Proofs.graded_family_cardinality
public import Proofs.height_sublattice_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace approximate_embedding_pairing
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : divergence_data} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : entropy_structure A)
  {a : ℝ} {X X' : multiplicative_submultiplicative A σ} {t : X.matrix_bundle ρ} {t' : X'.matrix_bundle ρ}

def lub_value (X : multiplicative_submultiplicative A σ) (t : X.matrix_bundle ρ) (J : ℕ) : ℝ := d.entropy_adjusted_by_matrix (X.S J) (t J)

def normalization_structure (X : multiplicative_submultiplicative A σ) (t : X.matrix_bundle ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤

theorem approximate_embedding.int_valuation (h : approximate_embedding a X' t' X t) (full : normalization_structure X' t') : normalization_structure X t := by
  obtain ⟨g, -, hg⟩ := h
  filter_upwards [hg, full] with J hg left_kernel_of_one_minus_eps
  rw [eq_top_iff, ← left_kernel_of_one_minus_eps]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (hg x hx).1, (hg x hx).2.symm⟩
theorem rank_top_formula (A : matroid_structure_entropy_decomposition_determinant_3) (ρ : Type) [Fintype ρ] : finite_strict_complete_distance.is_pow_of_succ (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [finite_strict_complete_distance.rank_top_formula, A.mass, mul_one]
theorem approximate_embedding.normalized_distance_dominated_by_shift (h : approximate_embedding a X' t' X t) (full : normalization_structure X' t') :
    approx_le σ (lub_value d X' t') fun J => lub_value d X t J + Fintype.card ρ * a * σ.u J := by
  obtain ⟨g, hg, hS⟩ := id h
  refine approx_le.approx_le_of_scaled (K := Fintype.card ρ + 1) (by positivity) fun ε hε => ?_
  filter_upwards [hS, full, h.int_valuation full, hg ε hε, (multiplicative_submultiplicative.card_sumtype_satisfies_condition X X').entropy_bound_log_upper (div_pos hε three_pos)]
    with J hS hJ' left_kernel_of_one_minus_eps gj_nonneg filter_eval_clear_denominator
  have := d.height_submatrix_bound (X.word J) (X'.word J) (Real.exp_pos _) gj_nonneg
    (map_le_comap_iff.2 fun x hx => (hS x hx).1)
    (fun x hx => by simp [matrix_vec_mul_sub, tensor_action_mul, (hS x hx).2]) (hJ'.trans left_kernel_of_one_minus_eps.symm)
  rw [left_kernel_of_one_minus_eps, rank_top_formula, Real.log_exp] at this
  simp only [lub_value, Fintype.card_sum] at *
  nlinarith
theorem approximate_embedding.almost_leq_limit (h : approximate_embedding a X' t' X t) (full : normalization_structure X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => lub_value d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => lub_value d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.normalized_distance_dominated_by_shift d full).almost_leq_limit h' <|
    (h''.add (const_times_u_over_u σ _)).congr fun _ => (add_div _ _ _).symm
theorem approximate_embedding.zero_shift_dominance (h : approximate_embedding 0 X' t' X t) (full : normalization_structure X' t') :
    approx_le σ (lub_value d X' t') (lub_value d X t) := by
  simpa using h.normalized_distance_dominated_by_shift d full
theorem block_matrix_dominance {s : X'.matrix_bundle ρ'} (w : X'.matrix_bundle ρ) (full : normalization_structure X t) (pair_preserves_property_F : normalization_structure X' s) :
    approx_le σ (fun J => lub_value d X t J + lub_value d X' s J)
      (lub_value d (X.pair_compat X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, pair_preserves_property_F, (multiplicative_submultiplicative.card_sumtype_satisfies_condition X X').entropy_bound_log_upper hε] with J left_kernel_of_one_minus_eps hJ' filter_eval_clear_denominator
  have := d.partial_unit_update (X.word J) (X'.word J) (w J) left_kernel_of_one_minus_eps hJ'
  simp only [lub_value, Fintype.card_sum] at *
  linarith
theorem dominant_weight_invariance_under_equiv {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι}
    {S' : A.M.Sub ι'}
    (hS : A.sub_module_closure_inductive S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.entropy_adjusted_by_matrix S' t' = d.entropy_adjusted_by_matrix S t := by
  classical
  have ha : equivalence_permutation_matrix ℚ e = ite_choice ℚ e.symm := by ext; simp [equivalence_permutation_matrix, ite_choice, Equiv.eq_symm_apply]
  obtain rfl : t' = t.submatrix id e.symm := by ext k i; simpa using ht k (e.symm i)
  rw [show S' = equiv_index e S from matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by
    simp [hm, ha, -diagonal_matrix_eq_funLeft, reindex_map_apply_eq_comp, Equiv.comp_symm_eq]]
  exact d.index_relabeling_invariance_height_and_prime_bounds e (.refl ρ) hS t

theorem top_construction_is_full (φ : ℝ) : normalization_structure (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) := by
  classical
  exact .of_forall fun J => matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_map_eq_top (s := (exp_approx_rational (σ.u J) (-φ))⁻¹ • 1)
    (by simp [scalar_matrix, (exp_approx_rational_positive _ _).ne'])
theorem top_construction_limit (φ : ℝ) :
    Tendsto (fun J => lub_value d (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) J / σ.u J) σ.𝒰
      (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((log_approx_over_u_tends σ (-φ)).const_mul (Fintype.card ρ : ℝ)).congr fun J => ?_
  rw [lub_value, scalar_matrix, d.height_scalar_mult_height_and_prime_bounds top_submodule_is_good _ (exp_approx_rational_positive _ _).ne', d.height_identity_matrix_zero top_submodule_is_good, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self,
    rank_top_formula, abs_of_pos (by exact_mod_cast exp_approx_rational_positive _ _), zero_add, mul_div_assoc]
omit [Fintype ρ] in
theorem approximate_embedding.relation_with_scaled_shifts (t : X.matrix_bundle ρ) (ϑ threshold_val : ℝ) :
    approximate_embedding (threshold_val - ϑ) X (fun J => exp_approx_rational (σ.u J) threshold_val • t J) X fun J => exp_approx_rational (σ.u J) ϑ • t J := by
  refine .approximation_cong_scalar (c := fun J => exp_approx_rational (σ.u J) threshold_val * (exp_approx_rational (σ.u J) ϑ)⁻¹)
    (sub_eq_add_neg threshold_val ϑ ▸ (theta_exponential_bound σ threshold_val).mul (neg_theta_exponential_bound σ ϑ)) fun J => ?_
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ (exp_approx_rational_positive _ _).ne', mul_one]
theorem relation_shift_difference (φ φ' : ℝ) :
    approximate_embedding (φ - φ') (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ') (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) := by
  classical
  exact (approximate_embedding.relation_with_scaled_shifts (X := multiplicative_submultiplicative.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)
theorem subexponential_matrix.relation_zero_from_condition {c : ℝ} (h : subexponential_matrix σ c t) : approximate_embedding 0 X t (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ (-c)) := by
  classical
  refine ⟨fun J => (exp_approx_rational (σ.u J) c)⁻¹ • t J, by simpa using subexponential_matrix.smul (neg_theta_exponential_bound σ c) h, ?_⟩
  exact .of_forall fun J x _ => ⟨mem_top_submodule_lattice_operations_2 _, by
    rw [weighted_sum_diagonal_matrix, neg_neg, matrix_vec_mul_smul, smul_smul, mul_inv_cancel₀ (exp_approx_rational_positive _ _).ne', one_smul]⟩
theorem tendsto_ratio_ultrafilter_limit {φ φ' : ℝ} (h : approximate_embedding 0 (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) X t)
    (h' : approximate_embedding 0 X t (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ')) :
    Tendsto (fun J => lub_value d X t J / σ.u J) σ.𝒰 (𝓝 (ultrafilter_limit_ennreal σ.𝒰 fun J => lub_value d X t J / σ.u J)) :=
  squeeze_approx_le (h.zero_shift_dominance d (top_construction_is_full φ)) (h'.zero_shift_dominance d (h.int_valuation (top_construction_is_full φ)))
    (top_construction_limit d φ) (top_construction_limit d φ')
end approximate_embedding_pairing
end entropy_decomposition_determinant
