import Proofs.sieve_approximation_implications
import Proofs.normed_cone_structure_laws
import Proofs.orthogonal_pair_projection
import Proofs.telescoping_integral_bounds
import Proofs.submodule_vanishing_filter

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.density_prime_property_implications
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.homogeneous_eval_membership_relation

section almost_every_def
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n)

theorem prime_property_closed_under_sum_and_conjunction {m m' : ℝ} {q q' : Nat.Primes → Prop} (h : S.almost_every_def m q) (h' : S.almost_every_def m' q') :
    S.almost_every_def (m + m') fun P => q P ∧ q' P := by
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hn => ⟨hq P hP fun hb => hn (Finset.mem_union_left _ hb),
    hq' P hP fun hb => hn (Finset.mem_union_right _ hb)⟩⟩
  have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le B B'
  linarith

theorem prime_property_implies_existence {m : ℝ} {q : Nat.Primes → Prop} (h : S.almost_every_def m q) (hlt : m < S.W.card) : ∃ P ∈ S.W, q P := by
  obtain ⟨B, hB, hq⟩ := h
  by_contra kernel_nonzero_3
  push_neg at kernel_nonzero_3
  have hsub : S.W ⊆ B := fun P hP => by
    by_contra hn
    exact kernel_nonzero_3 P hP (hq P hP hn)
  have hc : (S.W.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
  linarith

end almost_every_def

theorem opaque_proposition_density_prime_property_implications_2 : axioms_hypotheses_additivity_imply_sparse_additivity := by
  intro _ _ h_equivariant_perm A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := h_equivariant_perm S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP hn E hE => ?_⟩
  have hU : uniform_random_variable (fun ω α => E α ω) := hE.1
  have t := hT P hP hn E hE
  simp only at t
  show dist (A.res_functorial_map P (y ⊞₂ y')) (S.ζ P E (a + b)) ≤ _
  rw [(S.weighted_sum_is_homomorphism P hP).add E a b hU]
  exact t

theorem opaque_proposition_density_prime_property_implications_3 : axioms_hypotheses_imply_single_config_norm_bounds := by
  intro _ _ analytic_const_impl A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := prime_property_implies_existence S (prime_property_closed_under_sum_and_conjunction S h hF) hlt
  have hd : dist (A.res_functorial_map P y) (S.ζ P E a) ≤ e := hT E hE
  have hU : uniform_random_variable (fun ω α => E α ω) := hE.1
  obtain ⟨-, hn, -⟩ := analytic_const_impl S P E a a hP hU
  have hm : (S.ζ P E a).step_mean = 0 := (S.weighted_sum_is_homomorphism P hP).mean E a hU
  have key : ∀ x z : (A.res P).M.F, |norm_from_origin x - norm_from_origin z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  refine ⟨?_, ?_, ?_⟩
  · rw [← adelic_structure.map_preserves_lattice_configuration_box_element_4 P y, ← hn]
    exact (key _ _).trans hd
  · have hc : A.res_functorial_map P y.shift_by_neg_mean = (A.res_functorial_map P y).shift_by_neg_mean := by
      rw [show y.shift_by_neg_mean = y.bounded_shift (-y.step_mean) from rfl, adelic_structure.proj_translation, ← adelic_structure.projection_preserves_mean_and_support P y]
      rfl
    have hz : (S.ζ P E a).shift_by_neg_mean = S.ζ P E a := by
      rw [show (S.ζ P E a).shift_by_neg_mean = (S.ζ P E a).bounded_shift (-(S.ζ P E a).step_mean) from rfl, hm, neg_zero]
      simp
    rw [← adelic_structure.map_preserves_lattice_configuration_box_element_4 P y.shift_by_neg_mean, hc, ← hn, ← hz]
    exact (key _ _).trans ((step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (L := (A.res P).M.Sub Unit) (A.res P).mass _ _).trans hd)
  · have t := step_function_structure_entropy_decomposition_determinant.abs_coord_le_dist (L := (A.res P).M.Sub Unit) (A.res P).mass (A.res_functorial_map P y) (S.ζ P E a)
    rw [adelic_structure.projection_preserves_mean_and_support, hm, sub_zero] at t
    exact t.trans hd

theorem opaque_proposition_density_prime_property_implications_4 : axioms_hypotheses_imply_close_pair_existence := by
  intro _ _ h_symplectic_invariance analytic_const_impl _ A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, ⟨⟨h1, h2⟩, E, hE⟩, hX⟩ :=
    prime_property_implies_existence S (prime_property_closed_under_sum_and_conjunction S (prime_property_closed_under_sum_and_conjunction S (prime_property_closed_under_sum_and_conjunction S h h') hF) (h_symplectic_invariance S y y' hy hy')) hlt
  obtain ⟨-, -, hd, hip⟩ := hX
  have d1 : dist (A.res_functorial_map P y) (S.ζ P E a) ≤ e := h1 E hE
  have d2 : dist (A.res_functorial_map P y') (S.ζ P E b) ≤ e' := h2 E hE
  have hU : uniform_random_variable (fun ω α => E α ω) := hE.1
  obtain ⟨hdist, -, h_length_bound_2⟩ := analytic_const_impl S P E a b hP hU
  obtain ⟨-, hnb, -⟩ := analytic_const_impl S P E b a hP hU
  have realized_L_lipschitz : dist (A.res_functorial_map P y) (A.res_functorial_map P y') ≤ dist y y' := by
    simpa using (adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element (A := A) P).dist_le_mul y y'
  have dist_increases := adelic_structure.distance_increases_under_map_lattice_configuration_box_element (A := A) P y y'
  constructor
  · rw [← hdist]
    have q := dist_dist_dist_le (A.res_functorial_map P y) (A.res_functorial_map P y') (S.ζ P E a) (S.ζ P E b)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · rw [← h_length_bound_2]
    have choice_I2_lower_bound := bregman_abs_lipschitz (A.res_functorial_map P y) (A.res_functorial_map P y') (S.ζ P E b)
    have choice_alpha_exponential_bound := bregman_abs_lipschitz (S.ζ P E b) (A.res_functorial_map P y) (S.ζ P E a)
    rw [dist_symm_normed_cone_structure (S.ζ P E b) (A.res_functorial_map P y), dist_symm_normed_cone_structure (S.ζ P E b) (S.ζ P E a), hnb] at choice_alpha_exponential_bound
    rw [adelic_structure.map_preserves_lattice_configuration_box_element_4] at choice_I2_lower_bound
    have hg : 0 ≤ kernel_induced_distance S b 0 := Real.sqrt_nonneg _
    have m1 : norm_from_origin y * dist (A.res_functorial_map P y') (S.ζ P E b) ≤ e' * norm_from_origin y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (norm_nonneg_normed_cone_structure_2 _)
    have max_val_second_pair : kernel_induced_distance S b 0 * dist (A.res_functorial_map P y) (S.ζ P E a) ≤ e * kernel_induced_distance S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have aeval_ring_hom_transcendence_composite_result := abs_le.1 choice_I2_lower_bound
    have j_cusp_form_discriminant_decay := abs_le.1 choice_alpha_exponential_bound
    rw [abs_le]
    constructor <;> linarith [aeval_ring_hom_transcendence_composite_result.1, aeval_ring_hom_transcendence_composite_result.2, j_cusp_form_discriminant_decay.1, j_cusp_form_discriminant_decay.2]

end bounded_height_framework.E.homogeneous_eval_membership_relation.approximation_transfer_3.density_prime_property_implications
