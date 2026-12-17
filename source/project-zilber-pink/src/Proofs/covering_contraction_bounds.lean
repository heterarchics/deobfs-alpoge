module
public import Proofs.galois_field_data_construction
public import Proofs.weighted_prime_exception
import Proofs.bounded_path_discretization
import Proofs.submodule_validity_measure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

private theorem discriminant_set_nonempty : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [h] at h0
  exact_mod_cast h0

private theorem projection_via_prime_embedding {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (y : w.W.M.F) : w.truncated_composition_in_kernel P y = w.field_map (w.prime_index_pair P hP) y := by
  unfold main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel
  rw [dif_pos hP]
  rfl

private theorem large_values_bound {ω : prime_weight_structure} (hω : w.monotone_predicate_le ω) (f : transcendental_witness L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hK : 0 < K) (hB : ∀ T : Finset (transcendental_witness L), ∑ q ∈ T, f q * w.normalized_log_norm_field_ext_galois_submodule q ≤ B) :
    ω.weight_exception_sum_bound ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.multiplicative_submultiplicative, f (w.prime_index_pair P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.multiplicative_submultiplicative then f (w.prime_index_pair P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    intro P
    simp only [hg]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hd := discriminant_set_nonempty w
  have hT := hB (ω.S.attach.image fun P => w.prime_index_pair P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : transcendental_witness L => q.1.P) hPQ))] at hT
  have key : ∑ P ∈ ω.S.attach, g P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ P ∈ ω.S.attach, f (w.prime_index_pair P.1 (hω P.2)) * w.normalized_log_norm_field_ext_galois_submodule (w.prime_index_pair P.1 (hω P.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [hg, dif_pos (hω P.2), additive_combinatorics_sieve.Field.Ext.normalized_log_norm_field_ext_galois_submodule, main_construction_data_additive_combinatorics_sieve.prime_index_pair]
    field_simp
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le
  refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.from_weighted_log_bound ω g hg0 hK hsum) le_rfl ?_
  intro P _ h hP
  simpa [hg, dif_pos hP] using h

theorem sum_approximation_with_local_control {x x' : w.W.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.approximation_sequence x R B e)
    (hx' : w.approximation_sequence x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.W.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.finite_step_range_condition (y ⊞₂ z) ∧
      step_function_threshold_probabilistic_independence_bounds (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.conductor_sum (y ⊞₂ z) ≤ B + B' + w.supported_by_K_only * S * (2 * S / δ) ∧
      ∀ (ω : prime_weight_structure), w.monotone_predicate_le ω → ∀ (K : ℝ), 0 < K →
        ω.weight_exception_sum_bound ((Fintype.card w.D : ℝ) * (B + B' + w.supported_by_K_only * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
          dist (w.truncated_composition_in_kernel P (y ⊞₂ z)) (w.truncated_composition_in_kernel P y ⊞₂ w.truncated_composition_in_kernel P z) ^ 2 ≤ 8 * S * K ∧
            dist y z ^ 2 ≤ dist (w.truncated_composition_in_kernel P y) (w.truncated_composition_in_kernel P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, det_nonzero⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, h_main_bound_2⟩ :=
    additive_combinatorics_sieve.Field.masking_structure.product_approximation_with_prime_weights w.tomasking_structure w.entropy_admissible.box hy₀ hz₀ hδ hS hS'
  have r_nonneg : 0 ≤ R := entropy_decomposition_determinant.probabilistic_independence_bounds.step_function_threshold_probabilistic_independence_bounds.s_nonneg hy₀.range (additive_combinatorics_sieve.Field.submodule_measure_validity.sub_unit_trivial w.toExt)
  have hS0 : 0 < S := by linarith
  have hc : 0 ≤ w.supported_by_K_only * S := mul_nonneg (by linarith [w.entropy_admissible.hundred]) hS0.le
  have hq : 0 < 2 * S / δ := div_pos (by linarith) hδ
  have nonvanishing_log_representation : Real.log (2 * S / δ) ≤ 2 * S / δ := (Real.log_le_sub_one_of_pos hq).trans (by linarith)
  have hH : B + B' + w.supported_by_K_only * S * Real.log (2 * S / δ) ≤ B + B' + w.supported_by_K_only * S * (2 * S / δ) := by
    linarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation hc]
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5.trans hH, ?_⟩
  intro ω hω K hK
  refine prime_weight_structure.weight_exception_sum_bound.mono ω (large_values_bound w hω f rational_in_zmultiples_implies_zero hK fun T => (bilinear_form_sub_left T).trans hH) le_rfl ?_
  intro P h_weighted_homog_sum hP
  have hSp : P ∈ w.multiplicative_submultiplicative := hω h_weighted_homog_sum
  have hSK : 8 * S * f (w.prime_index_pair P hSp) ≤ 8 * S * K :=
    mul_le_mul_of_nonneg_left (hP hSp).le (by linarith)
  obtain ⟨hr1, norm_inv_two_real_le_one⟩ := h_main_bound_2 (w.prime_index_pair P hSp)
  simp only [projection_via_prime_embedding w hSp]
  exact ⟨hr1.trans hSK, norm_inv_two_real_le_one.trans (add_le_add le_rfl hSK)⟩

theorem dist_bound_via_local_conditions (P : Nat.Primes) (x x' : w.W.M.F) : dist (w.truncated_composition_in_kernel P x) (w.truncated_composition_in_kernel P x') ≤ dist x x' := by
  unfold main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel
  split_ifs with hP
  · exact additive_combinatorics_sieve.Field.masking_structure.map_is_lipschitz_one_lattice_configuration_box_element w.tomasking_structure _ x x'
  · simp

theorem dist_bound_via_covering {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.approximation_sequence x R B e)
    (hx' : w.approximation_sequence x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) (h : ω.weight_exception_sum_bound ε fun P => dist (w.truncated_composition_in_kernel P x) (w.truncated_composition_in_kernel P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.supported_by_K_only * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  have r_nonneg : 0 ≤ R := by
    obtain ⟨y₀, hy₀, -⟩ := hx
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.step_function_threshold_probabilistic_independence_bounds.s_nonneg hy₀.range (additive_combinatorics_sieve.Field.submodule_measure_validity.sub_unit_trivial w.toExt)
  have hS0 : 0 ≤ S := by linarith
  obtain ⟨y, z, hyx, hzx, -, -, -, cubic_diophantine_bound_for_helper_fn⟩ := w.sum_approximation_with_local_control hx hx' hδ hS hS'
  obtain ⟨P, -, hP1, -, hP2⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω h (cubic_diophantine_bound_for_helper_fn ω hω K hK)) hε
  have hr1 := w.dist_bound_via_local_conditions P y x
  have norm_inv_two_real_le_one := w.dist_bound_via_local_conditions P x' z
  have h_map_degree : dist (w.truncated_composition_in_kernel P y) (w.truncated_composition_in_kernel P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.truncated_composition_in_kernel P y) (w.truncated_composition_in_kernel P x) (w.truncated_composition_in_kernel P x') (w.truncated_composition_in_kernel P z)
    rw [dist_comm x' z] at norm_inv_two_real_le_one
    linarith
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have pfaffian_as_determinant_of_submatrix : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.truncated_composition_in_kernel P y) (w.truncated_composition_in_kernel P z) := dist_nonneg
  have moller_character_formula : 0 ≤ dist y z := dist_nonneg
  have hyz : dist y z ≤ dist (w.truncated_composition_in_kernel P y) (w.truncated_composition_in_kernel P z) + s := by
    nlinarith [mul_nonneg ha0 hs0]
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem approximation_sequence.mono {x : w.W.M.F} {R R' B B' e e' : ℝ} (h : w.approximation_sequence x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.approximation_sequence x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hB⟩, hd.trans he⟩

theorem approximation_sequence.perturbation {x x' : w.W.M.F} {R B e r : ℝ} (h : w.approximation_sequence x R B e) (hx : dist x x' ≤ r) :
    w.approximation_sequence x' R B (e + r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy, (dist_triangle y x x').trans (by linarith)⟩

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
