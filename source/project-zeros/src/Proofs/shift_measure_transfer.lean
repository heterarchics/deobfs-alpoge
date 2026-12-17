module
public import Proofs.sieve_weight_construction
public import Proofs.binomial_cone_transform
public import Proofs.binomial_triangular_matrix
public import Proofs.reduction_modulo_prime_power
public import Proofs.uniform_random_var_equiv
public import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem inverse_pair_right {R : Type} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    cone_evaluation_bounds.binomial_power_matrix s (cone_evaluation_bounds.binomial_power_matrix (-s) Z) = Z := by
  unfold cone_evaluation_bounds.binomial_power_matrix
  rw [Matrix.mulVec_mulVec, cone_evaluation_bounds.multiplicative_cone_evaluation_bounds_3, add_neg_cancel, cone_evaluation_bounds.at_zero_is_one, Matrix.one_mulVec]

private theorem inverse_pair_left {R : Type} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    cone_evaluation_bounds.binomial_power_matrix (-s) (cone_evaluation_bounds.binomial_power_matrix s Z) = Z := by
  unfold cone_evaluation_bounds.binomial_power_matrix
  rw [Matrix.mulVec_mulVec, cone_evaluation_bounds.multiplicative_cone_evaluation_bounds_3, neg_add_cancel, cone_evaluation_bounds.at_zero_is_one, Matrix.one_mulVec]

private def shift_reindex_equiv {ν Λ R : Type} [CommRing R] {r : ℕ} (s : Λ → R) (h : (Fin (r + 1) × ν) × Λ → R) :
    ((Fin (r + 1) × ν) × Λ → R) ≃ ((ν × Fin (r + 1)) × Λ → R) where
  toFun f y := cone_evaluation_bounds.binomial_power_matrix (-s y.2) (fun i => f ((i, y.1.1), y.2) + h ((i, y.1.1), y.2)) y.1.2
  invFun g x := cone_evaluation_bounds.binomial_power_matrix (s x.2) (fun k => g ((x.1.2, k), x.2)) x.1.1 - h x
  left_inv f := by
    funext x
    obtain ⟨⟨i, j⟩, τ⟩ := x
    show cone_evaluation_bounds.binomial_power_matrix (s τ) (cone_evaluation_bounds.binomial_power_matrix (-s τ) (fun i => f ((i, j), τ) + h ((i, j), τ))) i - h ((i, j), τ) =
      f ((i, j), τ)
    rw [inverse_pair_right]
    ring
  right_inv g := by
    funext y
    obtain ⟨⟨j, k⟩, τ⟩ := y
    show cone_evaluation_bounds.binomial_power_matrix (-s τ) (fun i => (cone_evaluation_bounds.binomial_power_matrix (s τ) (fun k => g ((j, k), τ)) i - h ((i, j), τ)) + h ((i, j), τ)) k =
      g ((j, k), τ)
    simp only [sub_add_cancel]
    rw [inverse_pair_left]

private theorem filter_measure_monotone_filter_measure_lattice {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono fun o ho => h o ho

private theorem outer_measure_subadditive_outer_measure_and_shift_bounds (A B : product_finite_type → Prop) : probability_x (fun o => A o ∨ B o) ≤ probability_x A + probability_x B :=
  measureReal_union_le _ _

private theorem measure_le_sum_of_measures {ι : Type} [Fintype ι] (A : ι → product_finite_type → Prop) :
    probability_x (fun o => ∃ i, A i o) ≤ ∑ i, probability_x (A i) := by
  unfold probability_x
  have hU : {o | ∃ i, A i o} = ⋃ i, {o | A i o} := by
    ext o
    simp
  rw [hU]
  exact measureReal_iUnion_fintype_le _


open Classical in
theorem modular_shift_transfer (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {ν : Type} [Fintype ν]
    [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m] (ϖ : 𝓞 L) (X : Fin (r + 1) × ν → product_finite_type → vec_mod_q w.D q₁)
    (T : product_finite_type → Fin (r + 1) × ν → vec_mod_q w.D m) (Z : ν × Fin (r + 1) → product_finite_type → vec_mod_q w.D (q₁ * m))
    (c : (Fin (r + 1) × ν → vec_mod_q w.D m) → Fin (r + 1) × ν → 𝓞 L) {ε₁ ε₂ : ℝ}
    (one_point_weighted_sum_probabilistic_independence_bounds : probability_x (fun o => ∃ x : Fin (r + 1) × ν,
                                                                ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w.twisted_module_map 1 (Z (x.2, l)) o ≠
                                                                  w.twisted_module_map 1 (X x) o + (q₁ : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x) ≤ ε₂)
    (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n))
    (hF : w.evasion_condition_field_sieve_construction_2 P n ε₁ F fun x => w.twisted_module_map 1 (X x)) (h_obtain_5 : uniform_random_variable (shifted_pair (fun o i => F i o) T)) :
    w.evasion_condition_field_sieve_construction_2 P n (ε₂ + (r + 1) * ε₁)
      (fun y o => cone_evaluation_bounds.binomial_power_matrix (-w.sieve_map_definition P n (y.2 • ϖ)) (fun i => F ((i, y.1.1), y.2) o +
        w.sieve_map_definition P n (y.2 • ((q₁ : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2)
      fun y => w.twisted_module_map 1 (Z y) := by
  let ρ : ((ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.arrowCongr (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)) (Equiv.refl _)
  refine ⟨?_, ?_⟩
  · have h_approx_cond_14 := uniform_random_variable.rel_update h_obtain_5 fun t => (shift_reindex_equiv (fun τ => w.sieve_map_definition P n (τ • ϖ))
      (fun x => w.sieve_map_definition P n (x.2 • ((q₁ : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (t x.1) -
        ((q₁ * m : ℕ) : 𝓞 L) * c t x.1)))).trans ρ
    have h1 := independent_family_measure.indep_equiv_map (uniform_random_variable.fst_2 h_approx_cond_14) ρ.symm
    convert h1 using 1
    · funext o
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    all_goals first | rfl | (classical exact inferInstance)
  · rintro ⟨j, k⟩ τ'
    have logHeight_nat_bound : ∀ a : ℕ, τ' • (a : 𝓞 L) = a := fun a => by
      first
        | simp
        | (rw [← nsmul_one, smul_comm, smul_one])
        | exact map_natCast (MulSemiringAction.toRingHom _ (𝓞 L) τ') a
    have house_pow_le_pow_house : ∀ (a : 𝓞 L) (e : ℕ), w.sieve_map_definition P n (a ^ e) = w.sieve_map_definition P n a ^ e := fun a e => by
      rw [w.sieve_map_unfold hP, w.sieve_map_unfold hP, map_pow]
    have hε₁ : 0 ≤ ε₁ := le_trans measureReal_nonneg (hF.2 (0, j) τ')
    refine (filter_measure_monotone_filter_measure_lattice (B := fun o => (∃ x : Fin (r + 1) × ν,
          ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
              w.twisted_module_map 1 (Z (x.2, l)) o ≠
            w.twisted_module_map 1 (X x) o + (q₁ : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x) ∨
        ∃ i : Fin (r + 1), F ((i, j), τ') o ≠ w.sieve_map_definition P n (τ' • w.twisted_module_map 1 (X (i, j)) o)) ?_).trans ?_
    · intro o kernel_nonzero_2
      by_contra hc
      push_neg at hc
      obtain ⟨hfr, hFi⟩ := hc
      apply kernel_nonzero_2
      have key : cone_evaluation_bounds.binomial_power_matrix (w.sieve_map_definition P n (τ' • ϖ)) (fun l => w.sieve_map_definition P n (τ' • w.twisted_module_map 1 (Z (j, l)) o)) =
          fun i => F ((i, j), τ') o + w.sieve_map_definition P n (τ' • ((q₁ : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (T o (i, j)) -
            ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, j))) := by
        funext i
        rw [cone_evaluation_bounds.expansion_formula_sieve_main_bound]
        beta_reduce
        rw [hFi i, ← map_add, ← smul_add, ← add_sub_assoc, ← hfr (i, j)]
        dsimp only
        rw [Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_mul', smul_mul', w.reduction_multiplicative_field_sieve_construction hP, w.reduction_multiplicative_field_sieve_construction hP, smul_pow', logHeight_nat_bound, w.reduction_of_nat_cast hP, house_pow_le_pow_house]
      show cone_evaluation_bounds.binomial_power_matrix (-w.sieve_map_definition P n (τ' • ϖ)) (fun i => F ((i, j), τ') o + w.sieve_map_definition P n (τ' • ((q₁ : 𝓞 L) *
          lift_vec_to_O (w.basis_poly_term 1) (T o (i, j)) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, j)))) k =
        w.sieve_map_definition P n (τ' • w.twisted_module_map 1 (Z (j, k)) o)
      rw [← key, inverse_pair_left]
    · refine (outer_measure_subadditive_outer_measure_and_shift_bounds _ _).trans (add_le_add one_point_weighted_sum_probabilistic_independence_bounds ?_)
      refine (measure_le_sum_of_measures _).trans ?_
      calc ∑ i : Fin (r + 1), probability_x (fun o => F ((i, j), τ') o ≠ w.sieve_map_definition P n (τ' • w.twisted_module_map 1 (X (i, j)) o))
          ≤ ∑ _i : Fin (r + 1), ε₁ := Finset.sum_le_sum fun i _ => hF.2 (i, j) τ'
        _ = (r + 1) * ε₁ := by simp [Finset.sum_const, nsmul_eq_mul]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.shift_measure_transfer
