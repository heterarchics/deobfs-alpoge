module

public import Proofs.matrix_predicate_preservation
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.probabilistic_independence

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive corner_distance_structure transported_element)

namespace witt_congruence_const_coeff

variable {p : ℕ} [Fact p.Prime]

theorem witt_const_coeff_congruent_mod_p_pow {n : ℕ} (hn : 0 < n) {x y : witt_vector_over_Zp p} (hxy : (p : witt_vector_over_Zp p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : witt_vector_over_Zp p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) hc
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
    (hL : matrix_linear_independent L) (hg : IsUnit g.det) : matrix_linear_independent (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← witt_const_coeff_commutes_with_det]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g', Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold matrix_linear_independent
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
  obtain ⟨det_bound_divisibility, homogeneous_component_preserved_under_move⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a one_point_weighted_sum_probabilistic_independence_bounds hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, witt_const_coeff_commutes_with_det, ← witt_const_coeff_map_congruent_matrices hn hgh, ← witt_const_coeff_commutes_with_det]
    exact (det_bound_divisibility.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, box_extension_bound⟩ := homogeneous_component_preserved_under_move Z L a one_point_weighted_sum_probabilistic_independence_bounds hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h_cone_admissibility⟩ := box_extension_bound ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) one_point_weighted_sum_probabilistic_independence_bounds (integral_mul_preserves_integrality (hL i) det_bound_divisibility) (witt_matrix_product_entry_congruence (L i) hgh)
    have hi : corner_distance_structure (transported_element hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := h_cone_admissibility i
    rw [hc] at hi
    exact hi

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
