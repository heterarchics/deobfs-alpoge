import Proofs.special_linear_generation

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair transported_element)

namespace witt_congruence_const_coeff

variable {p : ℕ} [Fact p.Prime]

theorem witt_const_coeff_congruent_mod_p_pow {n : ℕ} (hn : 0 < n) {x y : witt_vector_over_Zp p} (hxy : (p : witt_vector_over_Zp p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : witt_vector_over_Zp p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.positive_valuation_set p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem witt_const_coeff_map_congruent_matrices {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (witt_vector_over_Zp p)}
    (hgh : ∀ a b, (p : witt_vector_over_Zp p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => witt_const_coeff_congruent_mod_p_pow hn (hgh a b)

theorem witt_const_coeff_commutes_with_det {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (witt_vector_over_Zp p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem integral_mul_preserves_integrality {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (witt_vector_over_Zp p)} {g : Matrix B B (witt_vector_over_Zp p)}
    (hL : matrix_factorization_of_submodule L) (hg : IsUnit g.det) : matrix_factorization_of_submodule (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.positive_valuation_set p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← witt_const_coeff_commutes_with_det]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g', Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold matrix_factorization_of_submodule
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem witt_matrix_product_entry_congruence {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (witt_vector_over_Zp p)) {g h : Matrix B B (witt_vector_over_Zp p)}
    (hgh : ∀ a b, (p : witt_vector_over_Zp p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : witt_vector_over_Zp p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end witt_congruence_const_coeff

open witt_congruence_const_coeff in
theorem preserves_congruent_matrices_instance : witt_congruence_const_coeff := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨differentiability_of_matrix_determinant, homogeneous_component_preserved_under_move⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a one_point_weighted_sum_probabilistic_independence_bounds hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, witt_const_coeff_commutes_with_det, ← witt_const_coeff_map_congruent_matrices hn hgh, ← witt_const_coeff_commutes_with_det]
    exact (differentiability_of_matrix_determinant.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, box_extension_bound⟩ := homogeneous_component_preserved_under_move Z L a one_point_weighted_sum_probabilistic_independence_bounds hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h_cone_admissibility⟩ := box_extension_bound ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) one_point_weighted_sum_probabilistic_independence_bounds (integral_mul_preserves_integrality (hL i) differentiability_of_matrix_determinant) (witt_matrix_product_entry_congruence (L i) hgh)
    have hi : witt_congruence_pair (transported_element hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := h_cone_admissibility i
    rw [hc] at hi
    exact hi

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
