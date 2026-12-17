module

public import Proofs.weighted_sum_truncation
public import Proofs.galois_field_decomposition
public import Proofs.telescoping_sum_norm_squared
public import Proofs.approximation_independence
public import Proofs.independence_factorization
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.independent_family_props
public import Proofs.kernel_equivariance_local
public import Proofs.equidistribution_density

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

instance prime_fact_from_main_structure (E : main_structure_spectral_character_approximation L) : Fact E.P.Prime := ⟨(E.p.1.P).prop⟩

theorem truncation_pointwise_compatibility (E : main_structure_spectral_character_approximation L) {j r q : ℕ} (h : j ≤ r) (X : product_finite_type → vec_mod_q E.w.D q) (ω : product_finite_type) (c : E.w.D) :
    E.lift_to_power j X ω c = residual_map E.P j (E.lift_to_power r X ω c) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ (Fact.out : E.P.Prime).ne_zero⟩
  simp only [main_structure_spectral_character_approximation.lift_to_power, additive_combinatorics_sieve.Field.basis_repr_to_zmod, residual_map]
  rw [ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow _ h)]

def reduce_mod_prime_power (E : main_structure_spectral_character_approximation L) {r : ℕ} (j : ℕ) (V : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) : product_finite_type → vec_mod_q E.w.D (E.P ^ j) :=
  fun ω c => residual_map E.P j (V ω c)

theorem truncation_functional_compatibility (E : main_structure_spectral_character_approximation L) {j r q : ℕ} (h : j ≤ r) (X : product_finite_type → vec_mod_q E.w.D q) :
    E.lift_to_power j X = reduce_mod_prime_power E j (E.lift_to_power r X) :=
  funext fun ω => funext fun c => truncation_pointwise_compatibility E h X ω c

theorem reduction_equality_characterization (E : main_structure_spectral_character_approximation L) {j r : ℕ} (h : j ≤ r) (V : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) (ω ω' : product_finite_type) :
    reduce_mod_prime_power E j V ω = reduce_mod_prime_power E j V ω' ↔ ∀ c, ∀ l < j, tensor_decomposition_constrained E.P l (V ω c) = tensor_decomposition_constrained E.P l (V ω' c) := by
  rw [funext_iff]
  exact forall_congr' fun c => convex_finset_sum_and_digit_independence.truncation_iff_low_digits_agree h

def coefficient_extraction_map_main_energy_and_height_bounds (E : main_structure_spectral_character_approximation L) {r : ℕ} (V : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) : Fin r × E.w.D → product_finite_type → ZMod E.P :=
  fun a ω => tensor_decomposition_constrained E.P (a.1 : ℕ) (V ω a.2)

theorem coefficient_map_preserves_independence (E : main_structure_spectral_character_approximation L) {r : ℕ} {V : product_finite_type → vec_mod_q E.w.D (E.P ^ r)} (hU : uniform_random_variable V) :
    uniform_random_variable fun ω a => coefficient_extraction_map_main_energy_and_height_bounds E V a ω := by
  let f : vec_mod_q E.w.D (E.P ^ r) → (Fin r × E.w.D → ZMod E.P) := fun v a => tensor_decomposition_constrained E.P (a.1 : ℕ) (v a.2)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun v v' boolean_component_weight => funext fun c => convex_finset_sum_and_digit_independence.digits_determine_zmod fun i hi => ?_, ?_⟩
    · exact congrFun boolean_component_weight (⟨i, hi⟩, c)
    · simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, additive_combinatorics_sieve.Field.vec_mod_q]
      rw [← pow_mul]
  exact convex_finset_sum_and_digit_independence.bijective_map_preserves_independent hU hf

theorem height_bound_via_local (E : main_structure_spectral_character_approximation L) {j : ℕ} {Z : product_finite_type → vec_mod_q E.w.D (E.P ^ j)} (h : Loc Z) :
    H Z ≤ (j : ℝ) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
  refine (entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.entropy_bound_local h).trans (le_of_eq ?_)
  simp only [additive_combinatorics_sieve.Field.vec_mod_q, Fintype.card_fun, ZMod.card]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

def index_set_upto_j (E : main_structure_spectral_character_approximation L) (r j : ℕ) : Finset (Fin r × E.w.D) :=
  Finset.univ.filter fun a => (a.1 : ℕ) < j + 1

def weighted_divisor_sum (E : main_structure_spectral_character_approximation L) {r : ℕ} (σ : ℕ → ℝ) (V : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) : E.w.W.M.F :=
  span_of_finset_pairwise (Finset.range r) fun j => (σ j - σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (reduce_mod_prime_power E (j + 1) V)

theorem eq_weighted_divisor_sum (E : main_structure_spectral_character_approximation L) (σ : ℕ → ℝ) {r q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) :
    E.weighted_sum_motive σ r X = weighted_divisor_sum E σ (E.lift_to_power r X) := by
  unfold main_structure_spectral_character_approximation.weighted_sum_motive weighted_divisor_sum
  refine convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun j hj => ?_
  rw [truncation_functional_compatibility E (Nat.succ_le_of_lt (Finset.mem_range.1 hj)) X]

theorem height_bound_sigma_weighted (E : main_structure_spectral_character_approximation L) {r : ℕ} (σ : ℕ → ℝ) {V : product_finite_type → vec_mod_q E.w.D (E.P ^ r)}
    (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hU : uniform_random_variable V) :
    norm_from_origin (weighted_divisor_sum E σ V) ^ 2 ≤
      Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 := by
  have : E.w.W.IsDense := additive_combinatorics_sieve.Field.Ext.is_dense_field_ext E.w.toExt
  have weighted_monomial_function := coefficient_map_preserves_independence E hU
  obtain ⟨h_all_in_k0, hI⟩ := indep_pi_iff.1 weighted_monomial_function
  have hx : ∀ a, is_nonpositive_on_special_set (kernel_quotient_path_construction E.w.W (coefficient_extraction_map_main_energy_and_height_bounds E V a)) ∧ stabilizer_of_coloring (coefficient_extraction_map_main_energy_and_height_bounds E V a) (kernel_quotient_path_construction E.w.W (coefficient_extraction_map_main_energy_and_height_bounds E V a)) :=
    fun a => ⟨loc_implies_of_construction (h_all_in_k0 a).1, W_Z_satisfies_predicate (h_all_in_k0 a).1⟩
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family hI hx
  have hF : ∀ j < r, kernel_quotient_path_construction E.w.W (reduce_mod_prime_power E (j + 1) V) = span_of_finset_pairwise (index_set_upto_j E r j) fun a => kernel_quotient_path_construction E.w.W (coefficient_extraction_map_main_energy_and_height_bounds E V a) := by
    intro j hj
    refine indep_conditional_expectation_factorization weighted_monomial_function _ fun ω ω' => ?_
    rw [reduction_equality_characterization E (Nat.succ_le_of_lt hj) V ω ω']
    simp only [index_set_upto_j, Finset.mem_filter, Finset.mem_univ, true_and, coefficient_extraction_map_main_energy_and_height_bounds]
    constructor
    · intro h a ha
      exact h a.2 a.1 ha
    · intro h c l hl
      exact h (⟨l, by omega⟩, c) hl
  have hK : ∀ j ∈ Finset.range r, kernel_quotient_path_construction E.w.W (reduce_mod_prime_power E (j + 1) V) ∈ 𝒦 := by
    intro j hj
    rw [hF j (Finset.mem_range.1 hj)]
    exact (convex_finset_sum_and_digit_independence.cone_mem_cone cone_indep_bounds).span_of_finset_pairwise fun a _ => hmem a
  have hloc : ∀ j, Loc (reduce_mod_prime_power E j V) := fun j => Loc.comp hU.1 (fun v c => residual_map E.P j (v c))
  have h_sum_elim_eq : ∀ a b, a ≤ b → b < r → measurable_wrt (reduce_mod_prime_power E (a + 1) V) (reduce_mod_prime_power E (b + 1) V) := by
    intro a b hab hb ω ω' hω
    have e := (reduction_equality_characterization E (by omega : b + 1 ≤ r) V ω ω').1 hω
    exact (reduction_equality_characterization E (by omega : a + 1 ≤ r) V ω ω').2 fun c l hl => e c l (by omega)
  have hip : ∀ a ∈ Finset.range r, ∀ b ∈ Finset.range r,
      inner_product_form (kernel_quotient_path_construction E.w.W (reduce_mod_prime_power E (a + 1) V)) (kernel_quotient_path_construction E.w.W (reduce_mod_prime_power E (b + 1) V)) ≤
        ((min a b + 1 : ℕ) : ℝ) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    rcases le_total a b with hab | hab
    · rw [inner_symm_normed_cone_structure, inner_W_eq_H (hloc (b + 1)) (h_sum_elim_eq a b hab hb), min_eq_left hab]
      exact height_bound_via_local E (hloc _)
    · rw [inner_W_eq_H (hloc (a + 1)) (h_sum_elim_eq b a hab ha), min_eq_right hab]
      exact height_bound_via_local E (hloc _)
  unfold weighted_divisor_sum
  rw [norm_squared_expansion_main_energy_and_height_bounds cone_indep_bounds _ _ _ hK]
  have hΔ : ∀ a, (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) = σ a - σ (a + 1) :=
    fun a => Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ a)))
  calc ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
        (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) * (((σ b - σ (b + 1)).toNNReal : ℝ≥0) : ℝ) *
          inner_product_form (kernel_quotient_path_construction E.w.W (reduce_mod_prime_power E (a + 1) V)) (kernel_quotient_path_construction E.w.W (reduce_mod_prime_power E (b + 1) V))
      ≤ ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
          (σ a - σ (a + 1)) * (σ b - σ (b + 1)) * ((min a b + 1 : ℕ) : ℝ) *
            (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        rw [hΔ, hΔ, mul_assoc _ _ (Fintype.card E.w.D * Real.log (E.P : ℝ))]
        exact mul_le_mul_of_nonneg_left (hip a ha b hb)
          (mul_nonneg (sub_nonneg.2 (hσ (Nat.le_succ a))) (sub_nonneg.2 (hσ (Nat.le_succ b))))
    _ = Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 := by
        rw [← double_sum_min_identity_main_energy_and_height_bounds σ r h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

end spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds

end
