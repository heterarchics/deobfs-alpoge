module
public import Proofs.field_sieve_approximation_2
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_commutes
public import Proofs.reduction_map_congruence
public import Proofs.weighted_prime_exception
public import Proofs.entropy_distance_bounds
public import Proofs.renaming_group_projection
import Proofs.lattice_step_functions
import Proofs.step_function_lipschitz_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem rel_implies {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (y : w.W.M.F) : w.truncated_composition_in_kernel P y = w.field_map (w.prime_index_pair P hP) y := by
  simp [truncated_composition_in_kernel, prime_index_pair, hP]

theorem projection_is_contraction_field_sieve_construction_3 (P : Nat.Primes) (y z : w.W.M.F) : dist (w.truncated_composition_in_kernel P y) (w.truncated_composition_in_kernel P z) ≤ dist y z := by
  by_cases hP : P ∈ w.multiplicative_submultiplicative
  · simp only [truncated_composition_in_kernel, dif_pos hP]
    exact masking_structure.map_is_lipschitz_one_lattice_configuration_box_element _ _ y z
  · simp only [truncated_composition_in_kernel, dif_neg hP, dist_self]
    exact dist_nonneg

theorem projection_is_homogeneous_nnreal (P : Nat.Primes) (t : ℝ≥0) (y : w.W.M.F) : w.truncated_composition_in_kernel P (t • y) = t • w.truncated_composition_in_kernel P y := by
  by_cases hP : P ∈ w.multiplicative_submultiplicative
  · simp only [truncated_composition_in_kernel, dif_pos hP, masking_structure.field_map]
    exact reduction_data_field_valuation_galois.proj_smul_x _ t y
  · simp only [truncated_composition_in_kernel, dif_neg hP]
    simp

theorem projection_commutes_with_negation (P : Nat.Primes) (y : w.W.M.F) : w.truncated_composition_in_kernel P y.is_rat_of = (w.truncated_composition_in_kernel P y).is_rat_of := by
  by_cases hP : P ∈ w.multiplicative_submultiplicative
  · simp only [truncated_composition_in_kernel, dif_pos hP, masking_structure.field_map]
    exact reduction_data_field_valuation_galois.lift_proj_commutes _ y
  · simp only [truncated_composition_in_kernel, dif_neg hP]
    exact step_function_structure_entropy_decomposition_determinant.norm_zero_orthogonal_pair_lattice_steps.symm

theorem projection_preserves_zero (P : Nat.Primes) : w.truncated_composition_in_kernel P 0 = 0 := by
  by_cases hP : P ∈ w.multiplicative_submultiplicative
  · simp only [truncated_composition_in_kernel, dif_pos hP, masking_structure.field_map]
    have h0 := reduction_data_field_valuation_galois.proj_smul_x (w.res ⟨⟨P, w.ι P hP⟩, w.good_func_indep P hP⟩) 0 (0 : w.W.M.F)
    simpa only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] using h0
  · simp only [truncated_composition_in_kernel, dif_neg hP]

section h_section_18
variable {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative)
include hP

theorem projection_is_module_homogeneous (g : equiv_relabeling_as_monodromy_matrix) (y : w.W.M.F) : w.truncated_composition_in_kernel P (g • y) = g • w.truncated_composition_in_kernel P y := by
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, w.rel_implies hP, w.rel_implies hP]
  exact masking_structure.restriction_commutes_with_map _ _ g y

theorem scaled_polynomial_bound (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : w.W.M.F) : w.truncated_composition_in_kernel P (w.W.map_submodule_by_linear g y) = (w.A.res P).map_submodule_by_linear g (w.truncated_composition_in_kernel P y) := by
  rw [w.rel_implies hP, w.rel_implies hP]
  exact masking_structure.restriction_commutes_with_map _ _ g y

theorem projection_preserves_norm_and_component (y : w.W.M.F) : (w.truncated_composition_in_kernel P y).step_mean = y.step_mean ∧ p_adic_norm_formula (w.truncated_composition_in_kernel P y) = p_adic_norm_formula y := by
  rw [w.rel_implies hP]
  exact masking_structure.map_preserves_lattice_configuration_box_element_3 _ _ y

theorem projection_preserves_integrality {y : w.W.M.F} {R : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w.truncated_composition_in_kernel P y) R := by
  rw [w.rel_implies hP]
  exact reduction_data_field_valuation_galois.preserves_congruence _ h

theorem projection_commutes_with_F_embedding (x : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.exact_normal_structure) : w.truncated_composition_in_kernel P (w.W.F x) = (w.A.res P).F x := by
  rw [w.rel_implies hP]
  exact masking_structure.res_map_compatibility _ _ x hx

theorem projection_commutes_with_limit {Γ : Type} {Z : saturation_set → Γ} (h : Loc Z) : w.truncated_composition_in_kernel P (gamma_condition w.W Z) = gamma_condition (w.A.res P) Z := by
  exact w.projection_commutes_with_F_embedding hP _ (probabilistic_independence_bounds.kernel_quotient_valid h)

theorem eval_sum_eq_sum_res (I : Finset pair_index_type_entropy_decomposition_determinant) : w.truncated_composition_in_kernel P (indexed_module_construction w.W I) = indexed_module_construction (w.A.res P) I := by
  exact w.projection_commutes_with_F_embedding hP _ (probabilistic_independence_bounds.top_level_finset_satisfies_property I)

end h_section_18

theorem IsRat.g {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) (g : equiv_relabeling_as_monodromy_matrix) : w.IsRat (g • y) R B := by
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  exact h.map_submodule_by_linear g

theorem card_D_pos : 0 < Fintype.card w.D := by
  rw [← Module.finrank_eq_card_basis w.b]
  exact Module.finrank_pos

theorem card_D_le_bound : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := by
  exact w.entropy_admissible.norm_le_total_norm

theorem card_D_eq_finrank : Fintype.card w.D = Module.finrank ℚ L := by
  exact (Module.finrank_eq_card_basis w.b).symm

theorem card_D_ge_one : 1 ≤ Fintype.card w.D := w.card_D_pos

section ultrafilter_growth_data
variable {ω : prime_weight_structure} {S G : ℝ} (h : w.ultrafilter_growth_data ω S G)
include h

theorem ultrafilter_growth_data.omega_is_good : additive_combinatorics_sieve.ultrafilter_growth_data ω S G := h.1

theorem ultrafilter_growth_data.omega_is_valid : w.monotone_predicate_le ω := h.2.1

theorem ultrafilter_growth_data.bound_le_S : w.supported_by_K_only ≤ S := by
  have h1 : (1 : ℝ) ≤ w.supported_by_K_only := le_trans (by norm_num) w.entropy_admissible.hundred
  exact le_trans (le_self_pow₀ h1 (by norm_num)) h.2.2

theorem ultrafilter_growth_data.nat_exp_growth_bound : (Fintype.card w.D : ℝ) ≤ S := by
  exact le_trans w.card_D_le_bound h.bound_le_S

theorem ultrafilter_growth_data.card_D_sqrt_S_le_half_S : (Fintype.card w.D : ℝ) * Real.sqrt S ≤ S / 2 := by
  have hc := w.entropy_admissible.hundred
  have hS : w.supported_by_K_only ^ 10 ≤ S := h.2.2
  have z_sub_x_ne_zero : (100 : ℝ) ^ 8 ≤ w.supported_by_K_only ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
  have h4 : 4 * w.supported_by_K_only ^ 2 ≤ S := by
    have : w.supported_by_K_only ^ 10 = w.supported_by_K_only ^ 8 * w.supported_by_K_only ^ 2 := by ring
    nlinarith [sq_nonneg w.supported_by_K_only]
  have hS0 : 0 ≤ S := le_trans (by positivity) h4
  set s := Real.sqrt S with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg S
  have hss : s ^ 2 = S := Real.sq_sqrt hS0
  have h2 : 2 * w.supported_by_K_only ≤ s := by nlinarith
  have hd : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  nlinarith

end ultrafilter_growth_data

section parameter_size_constraints_complexity_degree_bounds
variable {σ : Type} [Fintype σ] [DecidableEq σ] {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {q : σ → ℕ}

theorem parameter_size_constraints_complexity_degree_bounds.omega_is_good (h : w.parameter_size_constraints_complexity_degree_bounds ω S n q) : additive_combinatorics_sieve.parameter_size_constraints_complexity_degree_bounds ω S n q := by
  intro α
  refine ⟨?_, (h α).2⟩
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  exact le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hd) (h α).1

end parameter_size_constraints_complexity_degree_bounds

theorem counting_bound_main {ω : prime_weight_structure} (hω : w.monotone_predicate_le ω) (f : transcendental_witness L → ℝ) (hf : ∀ q, 0 ≤ f q) {B K : ℝ}
    (hB : ∀ T : Finset (transcendental_witness L), ∑ q ∈ T, f q * w.normalized_log_norm_field_ext_galois_submodule q ≤ B) (hK : 0 < K) :
    ω.weight_exception_sum_bound ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.multiplicative_submultiplicative, f (w.prime_index_pair P hP) < K := by
  classical
  have moller_character_formula : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.card_D_pos
  let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.multiplicative_submultiplicative then f (w.prime_index_pair P hP) else 0
  have hg : ∀ P, 0 ≤ g P := fun P => by
    simp only [g]
    split_ifs
    · exact hf _
    · exact le_rfl
  let φ : {P // P ∈ ω.S} → transcendental_witness L := fun P => w.prime_index_pair P.1 (hω P.2)
  have hinj : Set.InjOn φ (ω.S.attach : Set {P // P ∈ ω.S}) := by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun p : transcendental_witness L => p.1.P) hPQ)
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) * (f (φ P) * w.normalized_log_norm_field_ext_galois_submodule (φ P)) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [g, φ, dif_pos (hω P.2), Ext.normalized_log_norm_field_ext_galois_submodule, prime_index_pair]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ ω.S.attach.image φ, f q * w.normalized_log_norm_field_ext_galois_submodule q := by
          rw [Finset.mul_sum, Finset.sum_image hinj]
      _ ≤ (Fintype.card w.D : ℝ) * B := mul_le_mul_of_nonneg_left (hB _) moller_character_formula.le
  have hm := ω.from_weighted_log_bound g hg hK hsum
  refine prime_weight_structure.weight_exception_sum_bound.mono (ω := ω) (h := hm) (hε := le_rfl) (hQ := fun P _ hlt hP => ?_)
  simpa only [g, dif_pos hP] using hlt

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
