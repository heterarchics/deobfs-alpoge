module

public import Proofs.cone_error_bound_2
public import Proofs.cone_decomposition_validity
public import Proofs.quadratic_eval_decomposition
public import Proofs.frobenius_twist_sum_properties
public import Proofs.outer_measure_properties
public import Proofs.good_regime_eventual_bounds
public import Proofs.kernel_equivariance_local
public import Proofs.inner_product_boxplus_ops

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.row_update_energy_increment
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

def decode_equiv {σ : Type} [DecidableEq σ] {m : ℕ} (i j : σ) (hij : i ≠ j) (s : ZMod m) :
    (σ → ZMod m) ≃ (σ → ZMod m) where
  toFun f := Function.update f i (f i + s * f j)
  invFun f := Function.update f i (f i - s * f j)
  left_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update, hij.symm]
    · simp [Function.update, h]
  right_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update, hij.symm]
    · simp [Function.update, h]

theorem row_update_pointwise_eq {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → product_finite_type → ZMod m) {i j : σ} (hij : i ≠ j)
    (s : ZMod m) : (fun ω α => update_add_multiple_additive_combinatorics_sieve E i j s α ω) = fun ω => decode_equiv i j hij s fun α => E α ω := by
  funext ω α
  by_cases hα : α = i
  · subst hα; simp [update_add_multiple_additive_combinatorics_sieve, decode_equiv, Function.update]
  · simp [update_add_multiple_additive_combinatorics_sieve, decode_equiv, Function.update, hα]

theorem independence_add_right {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → product_finite_type → ZMod m}
    (hE : uniform_random_variable fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (s : ZMod m) :
    uniform_random_variable fun ω α => update_add_multiple_additive_combinatorics_sieve E i j s α ω := by
  rw [row_update_pointwise_eq E hij s]
  exact independent_family_measure.indep_equiv_map hE (decode_equiv i j hij s)

theorem row_update_preserves_equidistribution {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → product_finite_type → ZMod m) {i j : σ} (hij : i ≠ j)
    (s : ZMod m) : measurable_wrt (fun ω α => update_add_multiple_additive_combinatorics_sieve E i j s α ω) (fun ω α => E α ω) := by
  rw [row_update_pointwise_eq E hij s]
  exact independent_family_measure.loc_composed_measurable (fun ω α => E α ω) (decode_equiv i j hij s)

theorem equidistribution_implies_equal_expectation {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ}
    (h : measurable_wrt Z Z') (h' : measurable_wrt Z' Z) : kernel_quotient_path_construction W Z = kernel_quotient_path_construction W Z' := W_eq_of_mutual_equiv h h'

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)

open Classical in
theorem energy_increment_formula (N : Finset (OnePoint (ZMod p))) {v : OnePoint (ZMod p)} (boolean_component_weight : v ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : product_finite_type → Γ₁} {R : product_finite_type → Γ} {Z₀ : product_finite_type → Θ}
    (hT : Loc T) (h_galois_scaling : uniform_random_variable R) (hi : Indep Z₀ R) (hfix : ∀ w ∈ N, stabilizer_of_coloring Z₀ (z w)) (h_torus : measurable_wrt T Z₀) (t : ℝ≥0)
    (r : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p (insert v N) (Function.update z v (t • kernel_quotient_path_construction W (shifted_pair T R))) r) ^ 2 =
      norm_from_origin (fibonacci_map_zmod_p p (insert v N) (Function.update z v (t • kernel_quotient_path_construction W T)) r) ^ 2 + (t : ℝ) ^ 2 * H R := by
  have hTR : Indep T R := hi.mono h_torus (independent_family_measure.indep_self R)
  have hF : t • kernel_quotient_path_construction W (shifted_pair T R) = t • kernel_quotient_path_construction W T ⊞₂ t • kernel_quotient_path_construction W R := by
    rw [(indep_pair_map_add_and_orthogonal hTR).1, inner_product_identities.smul_dist_add]
  rw [hF]
  let ρ := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p
  have hlift : ∀ u : W.M.F, (fun w => Function.update (Function.extend ρ z 0) (ρ v) u (ρ w)) =
      Function.update z v u := by
    intro u; funext w
    by_cases hw : w = v
    · subst hw; simp
    · rw [Function.update_of_ne hw, Function.update_of_ne (fun h => hw (ρ.injective h)),
        ρ.injective.extend_apply]
  have hconv : ∀ u : W.M.F, fibonacci_map_zmod_p p (insert v N) (Function.update z v u) r =
      limit_of_frobenius_twists p (insert (ρ v) (Finset.map ρ N)) (Function.update (Function.extend ρ z 0) (ρ v) u) (ρ r) := by
    intro u
    rw [← Finset.map_insert, module_map_teichmuller.teichmuller_lift_aggregation.sum_index_reindexing, hlift u]
  rw [hconv, hconv]
  have hw : ρ v ∉ Finset.map ρ N := by
    rw [Finset.mem_map' ρ]; exact boolean_component_weight
  have numerator_block_neg : ∀ w ∈ Finset.map ρ N, stabilizer_of_coloring Z₀ (Function.extend ρ z 0 w) := by
    intro w hw'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hw'
    rw [ρ.injective.extend_apply]
    exact hfix a ha
  exact quadratic_decomposition_with_update p (Finset.map ρ N) (Function.extend ρ z 0) hw hT h_galois_scaling hi numerator_block_neg h_torus t (ρ r)

section vanishing_on_fh
variable {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)

theorem row_op_preserves_condition (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) {E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable fun ω α => E α ω) (s : ℤ) :
    stabilizer_of_coloring (fun ω α => E α ω) (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)) s) := by
  have kernel_nonzero_2 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  exact (Cone.transform_output_property S hb (independence_add_right hE kernel_nonzero_2 _)).mono (row_update_preserves_equidistribution E kernel_nonzero_2 _)

theorem row_op_preserves_condition_via_equidistribution (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) {E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable fun ω α => E α ω) {Θ : Type} {Z₀ : product_finite_type → Θ} (h_indep_29 : measurable_wrt (fun ω α => E α ω) Z₀)
    (w : OnePoint (ZMod p)) : stabilizer_of_coloring Z₀ (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j))) w) := by
  induction w using OnePoint.rec with
  | infty => simp only [one_point_elim_weight]; rw [OnePoint.elim_infty]; exact filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z₀
  | coe a =>
    simp only [one_point_elim_weight]
    exact (row_op_preserves_condition S j b hb hE _).mono h_indep_29

open Classical in
theorem energy_increment_with_row_op (N : Finset (OnePoint (ZMod p))) {v : OnePoint (ZMod p)} (boolean_component_weight : v ∉ N)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) {E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω)
    {Γ₁ Γ Θ : Type} [Fintype Γ] {T : product_finite_type → Γ₁} {R : product_finite_type → Γ} {Z₀ : product_finite_type → Θ} (hT : Loc T) (h_galois_scaling : uniform_random_variable R)
    (hi : Indep Z₀ R) (h_indep_29 : measurable_wrt (fun ω α => E α ω) Z₀) (h_torus : measurable_wrt T Z₀) (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    norm_from_origin (fibonacci_map_zmod_p p (insert v N) (Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)))) v
                     (t • kernel_quotient_path_construction W (shifted_pair T R))) r) ^ 2 =
      norm_from_origin (fibonacci_map_zmod_p p (insert v N) (Function.update (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)))) v
        (t • kernel_quotient_path_construction W T)) r) ^ 2 + (t : ℝ) ^ 2 * H R :=
  energy_increment_formula N boolean_component_weight _ hT h_galois_scaling hi (fun w _ => row_op_preserves_condition_via_equidistribution S j b hb hE h_indep_29 w) h_torus t r

end vanishing_on_fh

end additive_combinatorics_sieve.row_update_energy_increment
