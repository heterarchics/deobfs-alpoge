module
public import Proofs.vojta_integral_functional
public import Proofs.galois_filtration_valuation_ext

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem small (p : transcendental_witness L) (y : h.W.M.F) (n : (h.A.res p.1.P).M.F) (hn : is_nonpositive_on_special_set n) :
    p_adic_norm_formula (proj_onto_set y) ≤ dist (h.field_map p y) n := by
  have hK := special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)
  have hK' := special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := (h.A.res p.1.P).M.F)
  have hpc := projection_properties_probabilistic_independence_bounds_3 hK.1 hK.2 y
  have hθ : global_stabilizer (proj_onto_set y) := hpc.1
  have hinv : global_stabilizer (h.field_map p (proj_onto_set y)) := fun g => by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, ← h.restriction_commutes_with_map, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, hθ g]
  have hny := (h.map_preserves_lattice_configuration_box_element_3 p y).2
  have theta_norm_eq := (h.map_preserves_lattice_configuration_box_element_3 p (proj_onto_set y)).2
  have hd := h.map_is_lipschitz_one_lattice_configuration_box_element p y (proj_onto_set y)
  have h2 : fin_sum_inclusion y (proj_onto_set y) ≤ fin_sum_inclusion (h.field_map p y) (h.field_map p (proj_onto_set y)) := by
    unfold fin_sum_inclusion
    rw [hny, theta_norm_eq]
    have := pow_le_pow_left₀ dist_nonneg hd 2
    linarith
  have h1 : fin_sum_inclusion y (proj_onto_set y) = p_adic_norm_formula (proj_onto_set y) ^ 2 := hpc.2.1
  have p_prime_complex_def := projection_properties_probabilistic_independence_bounds_3 hK'.1 hK'.2 (h.field_map p y)
  have h3 : fin_sum_inclusion (h.field_map p y) (h.field_map p (proj_onto_set y)) ≤ fin_sum_inclusion (proj_onto_set (h.field_map p y)) (h.field_map p (proj_onto_set y)) :=
    p_prime_complex_def.2.2.1 _ hinv
  have h4 : ∀ a b : (h.A.res p.1.P).M.F, fin_sum_inclusion a b ≤ p_adic_norm_formula a * p_adic_norm_formula b := fun a b => by
    have hab : |p_adic_norm_formula a - p_adic_norm_formula b| ≤ dist a b := abs_dist_sub_le a b 0
    have hsq : (p_adic_norm_formula a - p_adic_norm_formula b) ^ 2 ≤ dist a b ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    unfold fin_sum_inclusion
    nlinarith
  have h5 : p_adic_norm_formula (proj_onto_set (h.field_map p y)) ≤ dist (h.field_map p y) n := by
    have quadratic_form_real_part_nonnegativity : proj_onto_set n = 0 := (zero_iff_projection_zero n).1 hn
    have hl := (katet_metric_space.proj_is_lipschitz_one (hK'.1.closed_convex_cone_implies_closed_convex_nonempty hK'.2)).dist_le_mul (h.field_map p y) n
    simp only [NNReal.coe_one, one_mul] at hl
    calc p_adic_norm_formula (proj_onto_set (h.field_map p y)) = dist (proj_onto_set (h.field_map p y)) (proj_onto_set n) := by rw [quadratic_form_real_part_nonnegativity]; rfl
      _ ≤ dist (h.field_map p y) n := hl
  have ha : 0 ≤ p_adic_norm_formula (proj_onto_set y) := dist_nonneg
  have hb : 0 ≤ p_adic_norm_formula (proj_onto_set (h.field_map p y)) := dist_nonneg
  have log_bound_2 : p_adic_norm_formula (proj_onto_set y) ^ 2 ≤ p_adic_norm_formula (proj_onto_set (h.field_map p y)) * p_adic_norm_formula (proj_onto_set y) := by
    have := h4 (proj_onto_set (h.field_map p y)) (h.field_map p (proj_onto_set y))
    rw [theta_norm_eq] at this
    linarith
  have hle : p_adic_norm_formula (proj_onto_set y) ≤ p_adic_norm_formula (proj_onto_set (h.field_map p y)) := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact hle.trans h5

end masking_structure

end additive_combinatorics_sieve.Field
