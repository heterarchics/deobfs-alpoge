module
public import Proofs.submodule_step_truncation
public import Proofs.height_map_lower_bound
public import Proofs.submodule_filtration_interpolation
public import Proofs.basis_matrix_lift_properties
public import Proofs.house_bound_coefficients

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

namespace house_bound_integral_matrix
open Polynomial NumberField

section Dom
variable {L : Type} [Field L] [NumberField L]

def structure_ambient_group_axioms (H : ℝ) (N : ℕ) (p : L[X]) : Prop := ∀ n, house (p.coeff n) ≤ H ^ N * (N.choose n : ℝ)

theorem house_of_one : house (1 : L) = 1 := by
  calc house (1 : L) = house ((1 : L) ^ 0) := by rw [pow_zero]
    _ = 1 := by rw [house_pow, pow_zero]

theorem house_of_zero_house_bound_integral_matrix : house (0 : L) = 0 := by
  have := house_nat_mul (0 : L) 0
  simpa using this

theorem house_bound_for_one (H : ℝ) : structure_ambient_group_axioms H 0 (1 : L[X]) := by
  intro n
  rcases n with _ | n
  · simp [house_of_one]
  · simp [coeff_one, house_of_zero_house_bound_integral_matrix]

theorem house_bound_mul_house_bound_integral_matrix {H : ℝ} (hH : 0 ≤ H) {a b : ℕ} {p q : L[X]} (hp : structure_ambient_group_axioms H a p) (hq : structure_ambient_group_axioms H b q) :
    structure_ambient_group_axioms H (a + b) (p * q) := by
  intro n
  rw [coeff_mul]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, house (p.coeff x.1 * q.coeff x.2)
      ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (H ^ a * (a.choose x.1 : ℝ)) * (H ^ b * (b.choose x.2 : ℝ)) := by
        refine Finset.sum_le_sum fun x _ => (house_mul_le _ _).trans ?_
        exact mul_le_mul (hp _) (hq _) (house_nonneg _) (by positivity)
    _ = H ^ (a + b) * ((a + b).choose n : ℝ) := by
        rw [Nat.add_choose_eq, Nat.cast_sum, Finset.mul_sum, pow_add]
        refine Finset.sum_congr rfl fun x _ => ?_
        push_cast
        ring

theorem house_bound_pow {H : ℝ} (hH : 0 ≤ H) {a : ℕ} {p : L[X]} (m : ℕ) (hp : structure_ambient_group_axioms H a p) : structure_ambient_group_axioms H (m * a) (p ^ m) := by
  induction m with
  | zero => simpa using house_bound_for_one (L := L) H
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact house_bound_mul_house_bound_integral_matrix hH ih hp

theorem house_bound_finset_prod {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (a : ι → ℕ) (f : ι → L[X])
    (hf : ∀ i ∈ s, structure_ambient_group_axioms H (a i) (f i)) : structure_ambient_group_axioms H (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using house_bound_for_one (L := L) H
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact house_bound_mul_house_bound_integral_matrix hH (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem house_bound_pair_determinant {H : ℝ} {x : L × L} (h1 : house x.1 ≤ H) (h2 : house x.2 ≤ H) : structure_ambient_group_axioms H 1 (additive_combinatorics_sieve.linear_poly_from_pair x) := by
  intro n
  rcases n with _ | _ | n
  · simpa [additive_combinatorics_sieve.linear_poly_from_pair, coeff_C] using h2
  · simpa [additive_combinatorics_sieve.linear_poly_from_pair, coeff_C, coeff_X] using h1
  · simp [additive_combinatorics_sieve.linear_poly_from_pair, coeff_C, coeff_X, house_of_zero_house_bound_integral_matrix, Nat.choose_eq_zero_of_lt (show 1 < n + 1 + 1 by omega)]

theorem coeff_house_bound {H : ℝ} (hH : 0 ≤ H) {N : ℕ} {p : L[X]} (hp : structure_ambient_group_axioms H N p) (n : ℕ) :
    house (p.coeff n) ≤ (2 * H) ^ N := by
  refine (hp n).trans ?_
  rw [mul_pow, mul_comm ((2 : ℝ) ^ N)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH N)
  exact_mod_cast Nat.choose_le_two_pow N n

end Dom

section approximation_property_auxiliary_submodule_constructions
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

def integral_pair_from_E (E : h.matrix_family_structure k) (v : Fin k) (a : Fin 2) : 𝓞 L × 𝓞 L := (E.parameterized_level_map v a 0, E.parameterized_level_map v a 1)

def integral_matrix_construction (E : h.matrix_family_structure k) (s : Fin k → ℕ) (e : ℕ) :
    Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L) := fun r c =>
  Sum.elim (fun j : Fin e => ((∏ v, additive_combinatorics_sieve.linear_poly_from_pair (integral_pair_from_E E v 0) ^ s v) * X ^ (j : ℕ)).coeff r)
    (fun p => (additive_combinatorics_sieve.basis_polynomial_construction.basis_polynomial s e (integral_pair_from_E E) p).coeff r) c

theorem E_g_eq_algebraMap (E : h.matrix_family_structure k) (v : Fin k) (a b : Fin 2) : E.g v a b = algebraMap (𝓞 L) L (E.parameterized_level_map v a b) := by
  rw [E.cast v]
  rfl

theorem determinant_map_commutes {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R × R) :
    (additive_combinatorics_sieve.linear_poly_from_pair x).map f = additive_combinatorics_sieve.linear_poly_from_pair (f x.1, f x.2) := by
  simp [additive_combinatorics_sieve.linear_poly_from_pair]

theorem map_commutes_house_bound_integral_matrix {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Fin k → ℕ) (e : ℕ)
    (q : Fin k → Fin 2 → R × R) (p : Σ v, Fin (s v)) :
    (additive_combinatorics_sieve.basis_polynomial_construction.basis_polynomial s e q p).map f = additive_combinatorics_sieve.basis_polynomial_construction.basis_polynomial s e (fun v a => (f (q v a).1, f (q v a).2)) p := by
  simp only [additive_combinatorics_sieve.basis_polynomial_construction.basis_polynomial, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod, determinant_map_commutes]

theorem E_to_q_eq_algebraMap_pair (E : h.matrix_family_structure k) :
    submodule_step_entropy_bounds.filtration_interpolation.pair_eval E = fun v a => (algebraMap (𝓞 L) L (integral_pair_from_E E v a).1, algebraMap (𝓞 L) L (integral_pair_from_E E v a).2) := by
  funext v a
  simp only [submodule_step_entropy_bounds.filtration_interpolation.pair_eval, integral_pair_from_E, E_g_eq_algebraMap]

theorem toF_integral_matrix_eq (E : h.matrix_family_structure k) (s : Fin k → ℕ) (e : ℕ) :
    toF (integral_matrix_construction E s e) = submodule_step_entropy_bounds.filtration_interpolation.block_matrix E s e := by
  ext r c
  rcases c with j | p
  · show algebraMap (𝓞 L) L (((∏ v, additive_combinatorics_sieve.linear_poly_from_pair (integral_pair_from_E E v 0) ^ s v) * X ^ (j : ℕ)).coeff r) =
      (submodule_step_entropy_bounds.filtration_interpolation.product_polynomial_from_edges E s * X ^ (j : ℕ)).coeff r
    rw [← Polynomial.coeff_map, submodule_step_entropy_bounds.filtration_interpolation.product_formula_filtration_interpolation, E_to_q_eq_algebraMap_pair]
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, determinant_map_commutes, Polynomial.map_X]
  · show algebraMap (𝓞 L) L ((additive_combinatorics_sieve.basis_polynomial_construction.basis_polynomial s e (integral_pair_from_E E) p).coeff r) =
      (additive_combinatorics_sieve.basis_polynomial_construction.basis_polynomial s e (submodule_step_entropy_bounds.filtration_interpolation.pair_eval E) p).coeff r
    rw [← Polynomial.coeff_map, map_commutes_house_bound_integral_matrix, E_to_q_eq_algebraMap_pair]

theorem field_matrix_house_bound (E : h.matrix_family_structure k) {s : Fin k → ℕ} {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (r : Fin (e + ∑ v, s v)) (c : Fin e ⊕ (Σ v, Fin (s v))) :
    house (submodule_step_entropy_bounds.filtration_interpolation.block_matrix E s e r c) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
  have h_alg_indep_apply : (0 : ℝ) ≤ E.H := Nat.cast_nonneg _
  have h_intertwining : (1 : ℝ) ≤ 2 * (E.H : ℝ) := by
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith
  have h_linear_map : ∀ v a, structure_ambient_group_axioms (E.H : ℝ) 1 (additive_combinatorics_sieve.linear_poly_from_pair (submodule_step_entropy_bounds.filtration_interpolation.pair_eval E v a)) := by
    intro v a
    refine house_bound_pair_determinant ?_ ?_
    · show house (E.g v a 0) ≤ E.H
      rw [E_g_eq_algebraMap]
      exact E.bound v a 0
    · show house (E.g v a 1) ≤ E.H
      rw [E_g_eq_algebraMap]
      exact E.bound v a 1
  rcases c with j | p
  · show house ((submodule_step_entropy_bounds.filtration_interpolation.product_polynomial_from_edges E s * X ^ (j : ℕ)).coeff r) ≤ _
    have hπ : structure_ambient_group_axioms (E.H : ℝ) (∑ v, s v) (submodule_step_entropy_bounds.filtration_interpolation.product_polynomial_from_edges E s) := by
      rw [submodule_step_entropy_bounds.filtration_interpolation.product_formula_filtration_interpolation]
      have := house_bound_finset_prod h_alg_indep_apply Finset.univ (fun v => s v * 1)
        (fun v => additive_combinatorics_sieve.linear_poly_from_pair (submodule_step_entropy_bounds.filtration_interpolation.pair_eval E v 0) ^ s v) (fun v _ => house_bound_pow h_alg_indep_apply (s v) (h_linear_map v 0))
      simpa using this
    rw [coeff_mul_X_pow']
    split_ifs
    · exact (coeff_house_bound h_alg_indep_apply hπ _).trans (pow_le_pow_right₀ h_intertwining (by omega))
    · rw [house_of_zero_house_bound_integral_matrix]
      positivity
  · show house ((additive_combinatorics_sieve.basis_polynomial_construction.basis_polynomial s e (submodule_step_entropy_bounds.filtration_interpolation.pair_eval E) p).coeff r) ≤ _
    have hc := house_bound_mul_house_bound_integral_matrix h_alg_indep_apply (house_bound_mul_house_bound_integral_matrix h_alg_indep_apply (house_bound_pow h_alg_indep_apply (p.2 : ℕ) (h_linear_map p.1 0))
      (house_bound_pow h_alg_indep_apply (additive_combinatorics_sieve.basis_polynomial_construction.complementary_degree_offset s e p.1 - p.2) (h_linear_map p.1 1)))
      (house_bound_finset_prod h_alg_indep_apply (Finset.univ.erase p.1) (fun u => 3 * s u * 1)
        (fun u => additive_combinatorics_sieve.linear_poly_from_pair (submodule_step_entropy_bounds.filtration_interpolation.pair_eval E u 0) ^ (3 * s u)) fun u _ => house_bound_pow h_alg_indep_apply _ (h_linear_map u 0))
    simp only [mul_one] at hc
    rw [additive_combinatorics_sieve.basis_polynomial_construction.degree_sum_identity he p] at hc
    exact coeff_house_bound h_alg_indep_apply hc _

theorem integral_matrix_mulVec_injective (E : h.matrix_family_structure k) (h₀ : E.bounded_prime_predicate (0, 1)) {s : Fin k → ℕ} {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) : Function.Injective (integral_matrix_construction E s e).mulVec := by
  intro x y hxy
  have hd : (integral_matrix_construction E s e).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hL : (submodule_step_entropy_bounds.filtration_interpolation.block_matrix E s e).mulVec (fun i => algebraMap (𝓞 L) L ((x - y) i)) = 0 := by
    rw [← toF_integral_matrix_eq]
    funext r
    have := RingHom.map_mulVec (algebraMap (𝓞 L) L) (integral_matrix_construction E s e) (x - y) r
    rw [hd] at this
    simpa [toF, Function.comp_def] using this.symm
  have h0 := submodule_step_entropy_bounds.filtration_interpolation.mulvec_injective_at_zero E h₀ he hL
  funext i
  have hi : algebraMap (𝓞 L) L ((x - y) i) = algebraMap (𝓞 L) L 0 := by
    simpa using congrFun h0 i
  have := FaithfulSMul.algebraMap_injective (𝓞 L) L hi
  exact sub_eq_zero.1 (by simpa using this)

end approximation_property_auxiliary_submodule_constructions

end house_bound_integral_matrix

namespace submodule_step_entropy_bounds
open house_bound_integral_matrix NumberField
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem main_step_existence : ∃ C : ℕ, 1 ≤ C ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ (E : h.matrix_family_structure k), E.bounded_prime_predicate (0, 1) →
    ∀ {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}, h.antitone_word_structure E s W → ∀ (n : ℤ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      ∃ isomorphism_data_affine_map_intertwining : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) (𝓞 L),
        Function.Injective (at_4 h.ω isomorphism_data_affine_map_intertwining).mulVec ∧
        matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (at_4 h.ω isomorphism_data_affine_map_intertwining)) ((C * (2 * E.H) ^ (e + ∑ v, s v - 1) : ℕ) : ℝ) ∧
        ((sub_infimum E s n e).sum_submodule (matrix_step_filtration_foundations.singletons_iInf fun p : (Σ v, Fin (s v)) =>
            (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))).map (toF isomorphism_data_affine_map_intertwining) =
          sub_infimum E s (n + 1) (e + ∑ v, s v) := by
  obtain ⟨c0, hc0, hypothesis_name⟩ := coefficients_bounded_by_house h.ω
  set S : ℝ := ∑ d, house ((h.ω d : 𝓞 L) : L) with hS
  refine ⟨⌈c0 * S⌉₊ + 1, by omega, ?_⟩
  intro k _ E h₀ s W hW n e he
  refine ⟨integral_matrix_construction E s e, injective_mulVec_preserved_under_map h.ω (integral_matrix_mulVec_injective E h₀ he), ?_, ?_⟩
  · intro p q
    show |(((h.ω.repr (integral_matrix_construction E s e p.1 q.1 * h.ω q.2) p.2 : ℤ) : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_intCast]
    refine (hypothesis_name _ _).trans ?_
    have hg : house ((integral_matrix_construction E s e p.1 q.1 : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by
      have := congrFun (congrFun (toF_integral_matrix_eq E s e) p.1) q.1
      simp only [toF, Matrix.map_apply] at this
      have hx : ((integral_matrix_construction E s e p.1 q.1 : 𝓞 L) : L) = algebraMap (𝓞 L) L (integral_matrix_construction E s e p.1 q.1) := rfl
      rw [hx, this]
      exact field_matrix_house_bound E he p.1 q.1
    have hw : house ((h.ω q.2 : 𝓞 L) : L) ≤ S :=
      Finset.single_le_sum (f := fun d => house ((h.ω d : 𝓞 L) : L)) (fun d _ => house_nonneg _)
        (Finset.mem_univ q.2)
    have hm : house (((integral_matrix_construction E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S := by
      have hmul : (((integral_matrix_construction E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) =
          ((integral_matrix_construction E s e p.1 q.1 : 𝓞 L) : L) * ((h.ω q.2 : 𝓞 L) : L) := by push_cast; rfl
      rw [hmul]
      exact (house_mul_le _ _).trans (mul_le_mul hg hw (house_nonneg _) (by positivity))
    have hceil : c0 * S ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (c0 * S)]
    calc c0 * house (((integral_matrix_construction E s e p.1 q.1 * h.ω q.2 : 𝓞 L)) : L)
        ≤ c0 * ((2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) * S) := mul_le_mul_of_nonneg_left hm hc0
      _ = (c0 * S) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) := by ring
      _ ≤ ((⌈c0 * S⌉₊ + 1 : ℕ) : ℝ) * (2 * (E.H : ℝ)) ^ (e + ∑ v, s v - 1) :=
          mul_le_mul_of_nonneg_right hceil (by positivity)
      _ = _ := by push_cast; ring
  · rw [toF_integral_matrix_eq]
    have reduce_polynomial_identity_to_S : ∀ p : Σ v, Fin (s v),
        ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) = ((n + 1 : ℤ) : ℝ) * s p.1 - p.2 := fun p => by
      push_cast
      ring
    simp only [reduce_polynomial_identity_to_S]
    exact submodule_step_entropy_bounds.filtration_interpolation.step_operator_advances E h₀ hW n he

end submodule_step_entropy_bounds

namespace submodule_step_coloring_bounds

alias main_step_existence := submodule_step_entropy_bounds.main_step_existence

end submodule_step_coloring_bounds
end additive_combinatorics_sieve.Field
