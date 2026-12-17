import Proofs.sieve_approximation_implications
import Proofs.normed_cone_structure
import Proofs.projection_orth_decomp
import Proofs.riemann_sum_norm_bounds
import Proofs.submodule_coloring_predicate

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.structure_lt_m.polynomial_function_family.density_prime_property_implications
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.structure_lt_m

section weight_exception_sum_bound
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n)

theorem prime_property_closed_under_sum_and_conjunction {m m' : ℝ} {q q' : Nat.Primes → Prop} (h : S.weight_exception_sum_bound m q) (h' : S.weight_exception_sum_bound m' q') :
    S.weight_exception_sum_bound (m + m') fun P => q P ∧ q' P := by
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hn => ⟨hq P hP fun hb => hn (Finset.mem_union_left _ hb),
    hq' P hP fun hb => hn (Finset.mem_union_right _ hb)⟩⟩
  have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le B B'
  linarith

theorem prime_property_implies_existence {m : ℝ} {q : Nat.Primes → Prop} (h : S.weight_exception_sum_bound m q) (hlt : m < S.W.card) : ∃ P ∈ S.W, q P := by
  obtain ⟨B, hB, hq⟩ := h
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  have hsub : S.W ⊆ B := fun P hP => by
    by_contra hn
    exact kernel_nonzero P hP (hq P hP hn)
  have hc : (S.W.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
  linarith

end weight_exception_sum_bound

theorem opaque_proposition_density_prime_property_implications_2 : axioms_hypotheses_additivity_imply_sparse_additivity := by
  intro _ _ h_equivariant_perm A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := h_equivariant_perm S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP hn E hE => ?_⟩
  have hU : proper_analytic_action_data (fun ω α => E α ω) := hE.1
  have t := hT P hP hn E hE
  simp only at t
  show dist (A.field_map P (y ⊞₂ y')) (S.ζ P E (a + b)) ≤ _
  rw [(S.property_row_ops_weighted_comb P hP).add E a b hU]
  exact t

theorem opaque_proposition_density_prime_property_implications_3 : axioms_hypotheses_imply_single_config_norm_bounds := by
  intro _ _ analytic_const_impl A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := prime_property_implies_existence S (prime_property_closed_under_sum_and_conjunction S h hF) hlt
  have hd : dist (A.field_map P y) (S.ζ P E a) ≤ e := hT E hE
  have hU : proper_analytic_action_data (fun ω α => E α ω) := hE.1
  obtain ⟨-, hn, -⟩ := analytic_const_impl S P E a a hP hU
  have hm : (S.ζ P E a).step_mean = 0 := (S.property_row_ops_weighted_comb P hP).mean E a hU
  have key : ∀ x z : (A.res P).M.F, |p_adic_norm_formula x - p_adic_norm_formula z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  refine ⟨?_, ?_, ?_⟩
  · rw [← matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P y, ← hn]
    exact (key _ _).trans hd
  · have hc : A.field_map P y.is_rat_of = (A.field_map P y).is_rat_of := by
      rw [show y.is_rat_of = y.translate_step (-y.step_mean) from rfl, matroid_structure_entropy_decomposition_determinant_3.proj_translation, ← matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_3 P y]
      rfl
    have hz : (S.ζ P E a).is_rat_of = S.ζ P E a := by
      rw [show (S.ζ P E a).is_rat_of = (S.ζ P E a).translate_step (-(S.ζ P E a).step_mean) from rfl, hm, neg_zero]
      simp
    rw [← matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P y.is_rat_of, hc, ← hn, ← hz]
    exact (key _ _).trans ((step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (L := (A.res P).M.Sub Unit) (A.res P).mass _ _).trans hd)
  · have t := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist (L := (A.res P).M.Sub Unit) (A.res P).mass (A.field_map P y) (S.ζ P E a)
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_3, hm, sub_zero] at t
    exact t.trans hd

theorem opaque_proposition_density_prime_property_implications_4 : axioms_hypotheses_imply_close_pair_existence := by
  intro _ _ h_symplectic_invariance analytic_const_impl _ A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, ⟨⟨h1, h2⟩, E, hE⟩, hX⟩ :=
    prime_property_implies_existence S (prime_property_closed_under_sum_and_conjunction S (prime_property_closed_under_sum_and_conjunction S (prime_property_closed_under_sum_and_conjunction S h h') hF) (h_symplectic_invariance S y y' hy hy')) hlt
  obtain ⟨-, -, hd, hip⟩ := hX
  have d1 : dist (A.field_map P y) (S.ζ P E a) ≤ e := h1 E hE
  have d2 : dist (A.field_map P y') (S.ζ P E b) ≤ e' := h2 E hE
  have hU : proper_analytic_action_data (fun ω α => E α ω) := hE.1
  obtain ⟨hdist, -, h_length_bound_2⟩ := analytic_const_impl S P E a b hP hU
  obtain ⟨-, hnb, -⟩ := analytic_const_impl S P E b a hP hU
  have minimizer_stability : dist (A.field_map P y) (A.field_map P y') ≤ dist y y' := by
    simpa using (matroid_structure_entropy_decomposition_determinant_3.map_is_lipschitz_one_lattice_configuration_box_element (A := A) P).dist_le_mul y y'
  have dist_increases := matroid_structure_entropy_decomposition_determinant_3.integral_monotone_in_distance (A := A) P y y'
  constructor
  · rw [← hdist]
    have q := dist_dist_dist_le (A.field_map P y) (A.field_map P y') (S.ζ P E a) (S.ζ P E b)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · rw [← h_length_bound_2]
    have i_two_ge_one := cross_inner_product_approx (A.field_map P y) (A.field_map P y') (S.ζ P E b)
    have inv_gamma_mul_eq_one := cross_inner_product_approx (S.ζ P E b) (A.field_map P y) (S.ζ P E a)
    rw [hermitian_trace_form_symmetric (S.ζ P E b) (A.field_map P y), hermitian_trace_form_symmetric (S.ζ P E b) (S.ζ P E a), hnb] at inv_gamma_mul_eq_one
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4] at i_two_ge_one
    have hg : 0 ≤ h_mu_property S b 0 := Real.sqrt_nonneg _
    have m1 : p_adic_norm_formula y * dist (A.field_map P y') (S.ζ P E b) ≤ e' * p_adic_norm_formula y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (norm_nonneg_normed_cone_structure_3 _)
    have double_poly_map : h_mu_property S b 0 * dist (A.field_map P y) (S.ζ P E a) ≤ e * h_mu_property S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have delta_x_expansion_sum := abs_le.1 i_two_ge_one
    have delta_eq_difference := abs_le.1 inv_gamma_mul_eq_one
    rw [abs_le]
    constructor <;> linarith [delta_x_expansion_sum.1, delta_x_expansion_sum.2, delta_eq_difference.1, delta_eq_difference.2]

end bounded_height_framework.E.structure_lt_m.polynomial_function_family.density_prime_property_implications
