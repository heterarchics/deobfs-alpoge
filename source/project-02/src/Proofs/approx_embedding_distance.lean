module

public import Proofs.graded_family_constructions
public import Proofs.submodule_height_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace approximate_embedding_pairing
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
variable {A : adelic_structure} {σ : divergence_data} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : entropy_structure A)
  {a : ℝ} {X X' : multiplicative_submultiplicative A σ} {t : X.matrix_bundle ρ} {t' : X'.matrix_bundle ρ}

def atom_2 (X : multiplicative_submultiplicative A σ) (t : X.matrix_bundle ρ) (J : ℕ) : ℝ := d.entropy_adjusted_by_matrix (X.S J) (t J)

def valuation_filter_convergence_property (X : multiplicative_submultiplicative A σ) (t : X.matrix_bundle ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤

theorem approximate_embedding.int_valuation (h : approximate_embedding a X' t' X t) (full : valuation_filter_convergence_property X' t') : valuation_filter_convergence_property X t := by
  obtain ⟨g, -, h⟩ := h
  filter_upwards [h, full] with J h full
  refine top_le_iff.1 (full ▸ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (h x hx).1, (h x hx).2.symm⟩

theorem val_top_formula (A : adelic_structure) (ρ : Type) [Fintype ρ] : finite_strict_complete_distance.neg_log (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [finite_strict_complete_distance.val_top_formula, A.mass, mul_one]

theorem approximate_embedding.approx_disturbance_bound (h : approximate_embedding a X' t' X t) (full : valuation_filter_convergence_property X' t') :
    almost_leq σ (atom_2 d X' t') fun J => atom_2 d X t J + Fintype.card ρ * a * σ.u J := by
  have pair_preserves_property_F := h.int_valuation full
  obtain ⟨g, n, h⟩ := h
  refine .almost_leq_of_scaled (K := Fintype.card ρ + 3) (by positivity) fun ε hε => ?_
  filter_upwards [h, full, pair_preserves_property_F, n ε hε, (X.card_is_finite.add X'.card_is_finite).bound_log_quadratic hε] with J h full pair_preserves_property_F n entropy_bound_m
  have := d.fin_to_finsupp_bounded_degree_polynomial_finiteness_3 (X.word J) (X'.word J) (Real.exp_pos _) n (t := t J) (t' := t' J)
    (submodule_map_le_comap_iff.2 fun x hx => (h x hx).1)
    (fun x hx => by rw [matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff, matrix_toLin_sub_apply, mulVec_mul_assoc, (h x hx).2, sub_self])
    (full.trans pair_preserves_property_F.symm)
  rw [pair_preserves_property_F, val_top_formula, Real.log_exp] at this
  unfold atom_2
  linarith

theorem approximate_embedding.almost_leq_limit (h : approximate_embedding a X' t' X t) (full : valuation_filter_convergence_property X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => atom_2 d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => atom_2 d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.approx_disturbance_bound d full).almost_leq_limit h' (by simpa only [add_div] using h''.add (const_normalized_tendsto σ _))

theorem approximate_embedding.zero_error_same_limit (h : approximate_embedding 0 X' t' X t) (full : valuation_filter_convergence_property X' t') : almost_leq σ (atom_2 d X' t') (atom_2 d X t) := by
  simpa only [mul_zero, zero_mul, add_zero] using h.approx_disturbance_bound d full

theorem additive_distance_full {s : X'.matrix_bundle ρ'} (w : X'.matrix_bundle ρ) (full : valuation_filter_convergence_property X t) (pair_preserves_property_F : valuation_filter_convergence_property X' s) :
    almost_leq σ (fun J => atom_2 d X t J + atom_2 d X' s J) (atom_2 d (X.binary_sum X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, pair_preserves_property_F, (X.card_is_finite.add X'.card_is_finite).bound_log_quadratic hε] with J full pair_preserves_property_F entropy_bound_m
  have := d.triangular_map (X.word J) (X'.word J) (w J) full pair_preserves_property_F
  unfold atom_2
  linarith

theorem distance_equivariant {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.sub_module_closure_inductive S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.entropy_adjusted_by_matrix S' t' = d.entropy_adjusted_by_matrix S t := by
  have key : ∀ z : ι → A.M.W, base_tag_true A.M.W (equivalence_permutation_matrix ℚ e) z = fun k => z (e.symm k) :=
    matrix_vecMul_of_selection_matrix e.symm _ (fun k => by simp [equivalence_permutation_matrix]) fun k i h => by simp [equivalence_permutation_matrix, ← Equiv.eq_symm_apply, h]
  have h₁ : S' = bounded_equiv e S := ext_of_mem fun x => (hm x).trans
    ⟨fun h => ⟨_, h, by simp [key]⟩, by rintro ⟨z, hz, rfl⟩; simpa [key, Function.comp_def] using hz⟩
  have h₂ : t' = t.submatrix (Equiv.refl ρ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.d_invariant_under_equiv e (Equiv.refl ρ) hS]

theorem top_filtration_is_full (φ : ℝ) : valuation_filter_convergence_property (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) := .of_forall fun J => by
  classical
  rw [scalar_matrix, submodule_map_smul_matrix_eq (exp_approx_rational_positive _ _).ne'.isUnit, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem tendsto_scaled_ratio_limit (φ : ℝ) :
    Tendsto (fun J => atom_2 d (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) J / σ.u J) σ.𝒰 (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((log_normalized_tendsto σ (-φ)).const_mul _).congr fun J => ?_
  have pos := exp_approx_rational_positive (σ.u J) (-φ)
  rw [atom_2, scalar_matrix, d.degree_rational_scaling top_vanishing _ pos.ne', d.d_of_identity_eq_zero top_vanishing, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, val_top_formula, zero_add,
    ← Rat.cast_abs, abs_of_pos pos, mul_div_assoc]

omit [Fintype ρ] in
theorem approximate_embedding.pow_step (t : X.matrix_bundle ρ) (ϑ threshold_val : ℝ) :
    approximate_embedding (threshold_val - ϑ) X (fun J => exp_approx_rational (σ.u J) threshold_val • t J) X fun J => exp_approx_rational (σ.u J) ϑ • t J :=
  .approx_scalar_family ((hasSubexpConstant_exp σ threshold_val).mul (hasSubexpConstant_inv_exp σ ϑ)) fun J => by
    rw [smul_smul, inv_mul_cancel_right₀ (exp_approx_rational_positive _ _).ne']

theorem relation_shift_composition_approximate_embedding_pairing (φ φ' : ℝ) : approximate_embedding (φ - φ') (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ') (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) := by
  classical
  exact (approximate_embedding.pow_step (X := multiplicative_submultiplicative.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)

theorem subexponential_matrix.zero_shift_relation_consequence {c : ℝ} (h : subexponential_matrix σ c t) : approximate_embedding 0 X t (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ (-c)) := by
  refine ⟨_, (h.smul (hasSubexpConstant_inv_exp σ (- -c))).mono (by linarith), .of_forall fun J x _ => ⟨top_sub_contains_all _, ?_⟩⟩
  rw [scalar_matrix_pairing, matrix_toLin_smul_apply, smul_smul, mul_inv_cancel₀ (exp_approx_rational_positive _ _).ne', one_smul]

theorem tendsto_ratio_from_relations {φ φ' : ℝ} (h : approximate_embedding 0 (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ) X t)
    (h' : approximate_embedding 0 X t (multiplicative_submultiplicative.top A σ ρ) (scalar_matrix σ ρ φ')) :
    Tendsto (fun J => atom_2 d X t J / σ.u J) σ.𝒰 (𝓝 (ultrafilter_limit_ennreal σ.𝒰 fun J => atom_2 d X t J / σ.u J)) :=
  squeeze_tendsto_normalized (h.zero_error_same_limit d (top_filtration_is_full φ)) (h'.zero_error_same_limit d (h.int_valuation (top_filtration_is_full φ)))
    (tendsto_scaled_ratio_limit d φ) (tendsto_scaled_ratio_limit d φ')

end approximate_embedding_pairing
end entropy_decomposition_determinant
