module

public import Proofs.sieve_weight_construction
public import Proofs.large_sieve_bound_3
public import Proofs.module_extension_map
public import Proofs.norm_sieve_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_bound_exists_sieve_cone_convolution_main_constructions.smul {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y x e δ) {c : ℝ≥0} (hc : 1 ≤ c) :
    approximation_bound_exists_sieve_cone_convolution_main_constructions w ω (c • y) (fun P => c • x P) (c * e) (c * δ) := by
  obtain ⟨g, hg0, independent_on_Z, hm⟩ := h
  have hm' := hm
  unfold prime_weight_structure.weight_exception_sum_bound at hm'
  have hδ : 0 ≤ δ := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hm'
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨fun P => c * g P, fun P => mul_nonneg hc0 (hg0 P), ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (c * g P) = c * ∑ P ∈ ω.S, ω.w P * g P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left independent_on_Z hc0
  · refine prime_weight_structure.weight_exception_sum_bound.mono ω hm (by nlinarith) fun P _ hP => ?_
    show dist (w.residual_map P (c • y)) (c • x P) ≤ c * g P + c * δ
    rw [w.operator_homogeneity P c y, normed_smul_metric_space.dist_smul_nnreal]
    have := mul_le_mul_of_nonneg_left hP hc0
    linarith

theorem approximation_bound_exists_sieve_cone_convolution_main_constructions.smul_shrink {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y x e δ) (hδ : 0 ≤ δ) {c : ℝ≥0} (hc : c ≤ 1) :
    approximation_bound_exists_sieve_cone_convolution_main_constructions w ω (c • y) (fun P => c • x P) (c * e) δ := by
  obtain ⟨g, hg0, independent_on_Z, hm⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨fun P => c * g P, fun P => mul_nonneg hc0 (hg0 P), ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (c * g P) = c * ∑ P ∈ ω.S, ω.w P * g P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left independent_on_Z hc0
  · refine prime_weight_structure.weight_exception_sum_bound.mono ω hm le_rfl fun P _ hP => ?_
    show dist (w.residual_map P (c • y)) (c • x P) ≤ c * g P + δ
    rw [w.operator_homogeneity P c y, normed_smul_metric_space.dist_smul_nnreal]
    have h1 := mul_le_mul_of_nonneg_left hP hc0
    have h2 : (c : ℝ) * δ ≤ δ := mul_le_of_le_one_left hδ hc1
    linarith

theorem approximation_bound_exists_sieve_cone_convolution_main_constructions.move {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {y : w.W.M.F} {x x' : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ η : ℝ} (h : approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y x e δ) (hη : 0 ≤ η) (hx : ∀ P ∈ ω.S, dist (x P) (x' P) ≤ η) :
    approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y x' (e + η) δ := by
  obtain ⟨g, hg0, independent_on_Z, hm⟩ := h
  refine ⟨fun P => g P + η, fun P => add_nonneg (hg0 P) hη, ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (g P + η) = ∑ P ∈ ω.S, ω.w P * g P + η := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.gaussian_sum_one_dim_bound, one_mul]
    rw [e1]
    linarith
  · refine prime_weight_structure.weight_exception_sum_bound.mono ω hm le_rfl fun P hP hd => ?_
    show dist (w.residual_map P y) (x' P) ≤ g P + η + δ
    have h1 := dist_triangle (w.residual_map P y) (x P) (x' P)
    have h2 := hx P hP
    have h3 : dist (w.residual_map P y) (x P) ≤ g P + δ := hd
    linarith

theorem approximation_bound_exists_sieve_cone_convolution_main_constructions.single_step {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y x e δ) (matrix_block_diagonal_support : partition_block) (hb_cast_k : norm_from_origin (matrix_block_diagonal_support.top w.W) ^ 2 ≤ S ^ 2) {ϱ : ℝ≥0}
    (h_kernel_cond : (ϱ : ℝ) ≤ S) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + S ^ 4) (B + S ^ 30) ∧
      approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y' (fun P => spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.single_step (w.A.res P) matrix_block_diagonal_support ϱ (x P)) e (δ + S⁻¹ ^ 12) := by
  exact existence_of_rational_approximation_y_prime hreg hy hR hB h matrix_block_diagonal_support hb_cast_k h_kernel_cond

theorem approximation_bound_exists_sieve_cone_convolution_main_constructions.list_step {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 6) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y x e δ) (l : List (partition_block × ℝ≥0)) (hl : (l.length : ℝ) ≤ S)
    (hb_cast_k : ∀ b ∈ l, norm_from_origin (b.1.top w.W) ^ 2 ≤ S ^ 2 ∧ (b.2 : ℝ) ≤ S)
    (h_degree_bound_10 : B + l.length * S ^ 30 ≤ G) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + l.length * S ^ 4) (B + l.length * S ^ 30) ∧
      approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y' (fun P => l.foldr (fun b z => spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.single_step (w.A.res P) b.1 b.2 z) (x P)) e
        (δ + l.length * S⁻¹ ^ 12) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  induction l with
  | nil =>
    refine ⟨y, ?_, ?_⟩
    · simpa using hy
    · simpa using h
  | cons b l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl h_degree_bound_10 ⊢
    have h_last_bound_3 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have h_self_pow : (0 : ℝ) ≤ S ^ 30 := by positivity
    have e0 : ((l.length : ℝ) + 1) * S ^ 30 = l.length * S ^ 30 + S ^ 30 := by ring
    obtain ⟨one_le_y_x, hy1, hc1⟩ := ih (by linarith) (fun c hc => hb_cast_k c (List.mem_cons_of_mem b hc)) (by linarith)
    have hR1 : R + l.length * S ^ 4 ≤ S ^ 7 := by
      have h5 := mul_le_mul_of_nonneg_right (by linarith : (l.length : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 4)
      have bounded_height_and_index_main_implication : S * S ^ 4 = S ^ 5 := by ring
      have h_pow_le_pow : S ^ 5 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
      have h_iterate_growth := mul_le_mul_of_nonneg_right (by linarith [hreg.1.1] : (2 : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 6)
      have h_weight : S * S ^ 6 = S ^ 7 := by ring
      linarith
    obtain ⟨y2, hy2, norm_inv_two_complex_le_one⟩ := existence_of_rational_approximation_y_prime hreg hy1 hR1 (by linarith) hc1 b.1 (hb_cast_k b List.mem_cons_self).1
      (hb_cast_k b List.mem_cons_self).2
    refine ⟨y2, hy2.mono (le_of_eq (by ring)) (le_of_eq (by ring)), ?_⟩
    have eval_rename_sum_inr_eq_aeval_map : δ + ((l.length : ℝ) + 1) * S⁻¹ ^ 12 = δ + l.length * S⁻¹ ^ 12 + S⁻¹ ^ 12 := by ring
    rw [eval_rename_sum_inr_eq_aeval_map]
    exact norm_inv_two_complex_le_one

theorem existence_sieve_cone_convolution_main_constructions {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → product_finite_type → 𝓞 L} {B e : ℝ} (h : w.approximation_with_fixed_radius ω S n a V B e) :
    ∃ y : w.W.M.F, w.IsRat y (S ^ 3) B ∧
      ∀ E : (P : Nat.Primes) → σ → product_finite_type → ZMod ((P : ℕ) ^ n), (∀ P ∈ ω.S, w.valid_modular_assignment P n (delta_i S) (E P) V) →
        approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y (fun P => w.omega_is_good.cone_module_from_family P n (a P) (E P)) e 0 := by
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hd⟩ := h
  refine ⟨y, hy, fun E hE => ⟨f, rational_in_zmultiples_implies_zero, hfe, prime_weight_structure.zero_of_all ω fun P hP => ?_⟩⟩
  show dist (w.residual_map P y) (w.omega_is_good.cone_module_from_family P n (a P) (E P)) ≤ f P + 0
  rw [add_zero]
  exact hd P hP (E P) (hE P hP)

private theorem ext_map_compat (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (y : w.A.M.F) :
    w.residual_map P (Ext.field_ext_module_map.module_extension_map w.toExt y) = w.A.field_map P y := by
  rw [w.prime_indexed_map_coincides hP]
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  simp only [masking_structure.field_map, reduction_data_field_valuation_galois.field_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, Ext.field_ext_module_map.module_extension_map, matroid_structure_entropy_decomposition_determinant_3.red_step_commutes]
  rw [w.truncation_pointwise_compatibility, w.red_ext_eq (w.prime_index_pair P hP).1.P (w.prime_index_pair P hP).2 (w.prime_index_pair P hP).1.ι]
  rfl

theorem existence_integer_valued {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} (hω : w.tendsto_to_zero_transverse_tendsto ω) {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → product_finite_type → ℤ} {B e : ℝ}
    (h : w.omega_is_good.approximation_with_fixed_radius ω S n a V B e) :
    ∃ y : w.W.M.F, w.IsRat y (S ^ 3) B ∧
      ∀ E : (P : Nat.Primes) → σ → product_finite_type → ZMod ((P : ℕ) ^ n), (∀ P ∈ ω.S, additive_combinatorics_sieve.valid_modular_assignment (delta_i S) (E P) V) →
        approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y (fun P => w.omega_is_good.cone_module_from_family P n (a P) (E P)) e 0 := by
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hd⟩ := h
  refine ⟨Ext.field_ext_module_map.module_extension_map w.toExt y, ⟨Ext.field_ext_module_map.field_ext_w_preserves_integrality w.toExt hy.fin, ?_, ?_, ?_⟩,
    fun E hE => ⟨f, rational_in_zmultiples_implies_zero, hfe, prime_weight_structure.zero_of_all ω fun P hP => ?_⟩⟩
  · rw [← hy.mean]
    exact step_function_structure_entropy_decomposition_determinant.map_preserves_mean (w.ext Unit) (fun U => Ext.field_ext_module_map.ext_preserves_rank w.toExt U)
      (Ext.field_ext_module_map.ext_top_is_top w.toExt) y
  · exact (probabilistic_independence_bounds.order_iso_preserves_truncation_and (w.ext Unit) (fun U => Ext.field_ext_module_map.ext_preserves_rank w.toExt U)
      (Ext.field_ext_module_map.ext_top_is_top w.toExt) (δ := 0)).1 hy.range
  · rw [Ext.field_ext_module_map.field_ext_w_degree_formula w.toExt hy.fin]
    exact hy.ht
  · show dist (w.residual_map P (Ext.field_ext_module_map.module_extension_map w.toExt y)) (w.omega_is_good.cone_module_from_family P n (a P) (E P)) ≤ f P + 0
    rw [add_zero]
    convert hd P hP (E P) (hE P hP) using 2
    congr 1
    exact ext_map_compat w (hω hP) y

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
