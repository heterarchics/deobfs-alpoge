module

public import Proofs.crt_zmod_combination
public import Proofs.cone_distance_bound
public import Proofs.basis_projection_commutation
public import Proofs.cone_module_reindexing
public import Proofs.zmod_lift_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence.sieve_currying_reduction

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem power_map_bijective_finite_ring {R : Type*} [CommRing R] [Finite R] (r : ℕ) (s : R) :
    Function.Bijective (cone_evaluation_bounds.binomial_power_matrix (r := r) s) := by
  have hu : IsUnit (cone_evaluation_bounds.binomial_lower_triangular_matrix r s) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp [cone_evaluation_bounds.binomial_lower_triangular_matrix]
    · intro i l hli
      simp [cone_evaluation_bounds.binomial_lower_triangular_matrix, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]
  have hs : Function.Surjective (cone_evaluation_bounds.binomial_lower_triangular_matrix r s).mulVec := Matrix.mulVec_surjective_iff_isUnit.2 hu
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem single_index_reduction {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (B : Fin (0 + 1) → partition_block) (ϱ : ℝ≥0)
    (y : W.M.F) : spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.foldl_step_construction W B ϱ y = spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.single_step W (B 0) ϱ y := by
  first | rfl | simp [spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.foldl_step_construction, List.finRange_succ] | simp [spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.foldl_step_construction]

def block_2 (κ : Type) (r : ℕ) (D γ : Type) : (κ × Fin (r + 1) → D → γ) ≃ (Fin 1 × κ → Fin (r + 1) × D → γ) where
  toFun f x det_valuation := f (x.2, det_valuation.1) det_valuation.2
  invFun g ν j := g (0, ν.1) (ν.2, j)
  left_inv f := rfl
  right_inv g := by
    funext x det_valuation
    rcases x with ⟨a, k⟩
    rw [Fin.fin_one_eq_zero a]

theorem sieve_error_bound_sieve_currying_reduction {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (hq3_2 : q₃ = q₂ * m)
    (hcard : (Fintype.card (κ × Fin (r + 1) × w.D) : ℝ) ≤ S) (h_det_norm_lower_bound : valuation_and_integral_element_tools ω S n q₂)
    (h_parameter_size_constraints : parameter_size_constraints_complexity_degree_bounds ω S n fun _ : κ × Fin (r + 1) × w.D => q₃) (v : ℤ)
    (Z : κ × Fin (r + 1) → product_finite_type → vec_mod_q w.D q₂) (U : κ × Fin (r + 1) → product_finite_type → vec_mod_q w.D m)
    (hZU : uniform_random_variable (shifted_pair (fun o ν => Z ν o) fun o ν => U ν o)) (matrix_block_diagonal_support : partition_block) (hb_cast_k : matrix_block_diagonal_support.Is fun o ν => U ν o)
    (hoff : matrix_block_diagonal_support.is_compatible_with fun o ν => Z ν o) {P : Nat.Primes} (hP : P ∈ ω.S)
    (F₀ : κ × Fin (r + 1) → product_finite_type → w.D → ZMod ((P : ℕ) ^ n))
    (Q : κ × Fin (r + 1) → product_finite_type → w.D → Fin (q₂ / (P : ℕ) ^ n))
    (affine_theta_formula : uniform_random_variable (shifted_pair (shifted_pair (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o))
    (hX : ∀ x j, probability_x (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂)
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ ν : κ × Fin (r + 1) × w.D, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A ν.1 ν.2.1)) (ϱ : ℝ≥0)
    (h_coe_to_nnreal_le : (ϱ : ℝ) ≤ S) (h_kernel_cond : ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ)
    (ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → vec_mod_q w.D m) → ZMod ((P : ℕ) ^ n)) :
    dist (single_step (w.A.res P) matrix_block_diagonal_support ϱ (w.omega_is_good.cone_module_from_family P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1)
        (fun (ν : κ × Fin (r + 1) × w.D) o =>
          cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)))
      (w.omega_is_good.cone_module_from_family P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1)) ≤
      6 * S ^ (-13 : ℝ) := by
  classical
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.pos.ne'⟩
  haveI := (w.core P).dense
  let finrank_eigenspace_bound_and_ker_condition : (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.ofBijective _ (power_map_bijective_finite_ring r (v : ZMod ((P : ℕ) ^ n)))
  let option_eval_logheight : (Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f det_valuation => finrank_eigenspace_bound_and_ker_condition (fun l => f (l, det_valuation.2)) det_valuation.1
      invFun := fun f det_valuation => finrank_eigenspace_bound_and_ker_condition.symm (fun l => f (l, det_valuation.2)) det_valuation.1
      left_inv := fun f => by funext det_valuation; simp
      right_inv := fun f => by funext det_valuation; simp }
  let forcing_extension_basic : (κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) ≃ (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f ν => finrank_eigenspace_bound_and_ker_condition (fun l => f (ν.1, l) ν.2.2) ν.2.1
      invFun := fun g ν j => finrank_eigenspace_bound_and_ker_condition.symm (fun i => g (ν.1, i, j)) ν.2
      left_inv := fun f => by funext ν j; simp
      right_inv := fun g => by funext ν; simp }
  let Ψ : (κ × Fin (r + 1) → vec_mod_q w.D m) → κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) := fun t ν => ψ ν t
  let e : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) ≃ κ × Fin (r + 1) × w.D :=
    { toFun := fun i => (i.1.2, i.2.1, i.2.2)
      invFun := fun ν => ((0, ν.1), (ν.2.1, ν.2.2))
      left_inv := by
        rintro ⟨⟨a, k⟩, l, j⟩
        rw [Fin.fin_one_eq_zero a]
      right_inv := fun _ => rfl }
  let X : Fin (0 + 1) × κ → product_finite_type → Fin (r + 1) × w.D → ZMod q₂ := fun x o det_valuation => Z (x.2, det_valuation.1) o det_valuation.2
  let T : product_finite_type → (κ × Fin (r + 1) → vec_mod_q w.D m) := fun o ν => U ν o
  let f_def_2 : Fin (0 + 1) × κ → product_finite_type → Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) :=
    fun x o det_valuation => F₀ (x.2, det_valuation.1) o det_valuation.2
  let Q' : Fin (0 + 1) × κ → product_finite_type → Fin (r + 1) × w.D → Fin (q₂ / (P : ℕ) ^ n) :=
    fun x o det_valuation => Q (x.2, det_valuation.1) o det_valuation.2
  let A' : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ℕ → ℝ → ℝ≥0 := fun i => A i.1.2 i.2.1
  let φ' : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → (κ × Fin (r + 1) → vec_mod_q w.D m) →
      ((Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ZMod ((P : ℕ) ^ n)) →
      (Fin (0 + 1) × κ → Fin (r + 1) × w.D → Fin (q₂ / (P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n) :=
    fun i t _ _ => ψ (e i) t
  have h_le_smul_symm : Loc T := hZU.1.comp Prod.snd
  have hU' : uniform_random_variable (shifted_pair (fun o x => X x o) T) := by
    have h := independent_family_measure.indep_equiv_map hZU ((block_2 κ r w.D (ZMod q₂)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  have h_proper_action_12 : uniform_random_variable (shifted_pair (shifted_pair (fun o x => f_def_2 x o) fun o x => Q' x o) T) := by
    have h := independent_family_measure.indep_equiv_map affine_theta_formula
      (((block_2 κ r w.D _).prodCongr (block_2 κ r w.D _)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  have h_antidiag_card_bound : (Fintype.card ((Fin (0 + 1) × κ) × (Fin (r + 1) × w.D)) : ℝ) ≤ S := by
    rw [Fintype.card_congr e]
    exact hcard
  have h_apply_3 : H (shifted_pair (fun o x => X x o) T) ≤ S ^ 2 := by
    refine (additive_combinatorics_sieve.entropy_upper_bound_log_card hU'.1).trans ?_
    have pow_le_house_pow : Fintype.card ((Fin (0 + 1) × κ → Fin (r + 1) × w.D → ZMod q₂) × (κ × Fin (r + 1) → vec_mod_q w.D m)) =
        q₃ ^ Fintype.card (κ × Fin (r + 1) × w.D) := by
      rw [hq3_2]
      simp only [vec_mod_q, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      ring
    rw [pow_le_house_pow, Nat.cast_pow, Real.log_pow]
    have h_last_bound_3 : 0 ≤ Real.log (q₃ : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    by_cases kernel_nonzero_2 : Nonempty (κ × Fin (r + 1) × w.D)
    · have hl : Real.log (q₃ : ℝ) ≤ S := (h_parameter_size_constraints kernel_nonzero_2.some).1
      calc (Fintype.card (κ × Fin (r + 1) × w.D) : ℝ) * Real.log q₃ ≤ S * S :=
            mul_le_mul hcard hl h_last_bound_3 (by linarith)
        _ = S ^ 2 := by ring
    · rw [Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 kernel_nonzero_2)]
      simp only [Nat.cast_zero, zero_mul]
      positivity
  have hB' : ∀ l : Fin (0 + 1), matrix_block_diagonal_support.Is (shifted_pair T fun o (x : {x : Fin (0 + 1) × κ // x.1 < l}) => X x o) := by
    intro l
    unfold partition_block.Is at hb_cast_k ⊢
    rw [← hb_cast_k]
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      exact congrArg Prod.fst h
    · intro h
      refine Prod.ext h (funext fun x => absurd x.2 ?_)
      have h1 : x.1.1 = l := Fin.ext (by have := x.1.1.isLt; have := l.isLt; omega)
      rw [h1]
      exact lt_irrefl _
  have h_y_bound_2 : ∀ l : Fin (0 + 1), matrix_block_diagonal_support.is_compatible_with fun o (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) => X x o := by
    intro l
    refine ⟨hoff.1.comp (fun z (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) (det_valuation : Fin (r + 1) × w.D) =>
      z (x.1.2, det_valuation.1) det_valuation.2), fun a b hab => ?_⟩
    have h := hoff.2 hab
    rw [Setoid.ker_def] at h ⊢
    exact congrArg (fun z (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) (det_valuation : Fin (r + 1) × w.D) =>
      z (x.1.2, det_valuation.1) det_valuation.2) h
  have construction_bound := cone_distance_bound_sieve_cone_convolution_main_constructions_2 (w.omega_is_good.sys P h7) hS (h_det_norm_lower_bound P hP) h_antidiag_card_bound X hU' h_apply_3 (fun _ => matrix_block_diagonal_support) hB' h_y_bound_2
    f_def_2 Q' h_proper_action_12 (fun x j => hX (x.2, j.1) j.2) option_eval_logheight A' (fun i => hA (e i)) ϱ h_coe_to_nnreal_le (fun i μ _ => h_kernel_cond (e i) μ)
    (fun _ => 1) φ' (fun _ _ _ _ _ _ _ _ => rfl)
  rw [single_index_reduction] at construction_bound
  simp only [Units.val_one, one_mul] at construction_bound
  have g_lt_encard : ∀ E : product_finite_type → (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ZMod ((P : ℕ) ^ n),
      w.omega_is_good.cone_module_from_family P n A' (fun i o => E o i) = (w.omega_is_good.core P).core_morphism_map (additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P h7) n A' E) := by
    intro E
    simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family, additive_combinatorics_sieve.Cone.cone_module_from_family, additive_combinatorics_sieve.core_linear_map]
    congr 1
    funext i
    simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
  have analytic_data : uniform_random_variable fun o (ν : κ × Fin (r + 1) × w.D) =>
      cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 :=
    independent_family_measure.indep_equiv_map affine_theta_formula.fst_2.fst_2 forcing_extension_basic
  have h_proper_analytic_20 : uniform_random_variable fun o (ν : κ × Fin (r + 1) × w.D) =>
      cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o := by
    let Φ : ((κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
        (κ × Fin (r + 1) → vec_mod_q w.D m) ≃
        ((κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
        (κ × Fin (r + 1) → vec_mod_q w.D m) :=
      { toFun := fun z => ((forcing_extension_basic z.1.1 + Ψ z.2, z.1.2), z.2)
        invFun := fun z => ((forcing_extension_basic.symm (z.1.1 - Ψ z.2), z.1.2), z.2)
        left_inv := fun z => by simp
        right_inv := fun z => by simp }
    have h := independent_family_measure.indep_equiv_map affine_theta_formula Φ
    have h2 : uniform_random_variable (shifted_pair (shifted_pair (fun o (ν : κ × Fin (r + 1) × w.D) =>
        cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)
        fun o x => Q x o) T) := by
      convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
    exact h2.fst_2.fst_2
  have L1 : w.omega_is_good.cone_module_from_family P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
        cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o) =
      (w.omega_is_good.core P).core_morphism_map (additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P h7) n A' fun o i =>
        option_eval_logheight (f_def_2 i.1 o) i.2 + φ' i (T o) (fun j => option_eval_logheight (f_def_2 j.1 o) j.2) fun x => Q' x o) := by
    rw [← additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_invariant_under_reindexing w.omega_is_good P n e hA h_proper_analytic_20]
    exact g_lt_encard (fun o i =>
        option_eval_logheight (f_def_2 i.1 o) i.2 + φ' i (T o) (fun j => option_eval_logheight (f_def_2 j.1 o) j.2) fun x => Q' x o)
  have L2 : w.omega_is_good.cone_module_from_family P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
        cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1) =
      (w.omega_is_good.core P).core_morphism_map (additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P h7) n A' fun o i => option_eval_logheight (f_def_2 i.1 o) i.2) := by
    rw [← additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_invariant_under_reindexing w.omega_is_good P n e hA analytic_data]
    exact g_lt_encard (fun o i => option_eval_logheight (f_def_2 i.1 o) i.2)
  rw [L1, L2]
  show dist (single_step (w.omega_is_good.A.res P) matrix_block_diagonal_support ϱ _) _ ≤ _
  rw [← basis_projection_commutation.commutation_of_single_basis_projection (w.omega_is_good.core P) hb_cast_k h_le_smul_symm ϱ, (w.omega_is_good.core P).core_map_is_isometry.dist_eq]
  exact construction_bound.trans_eq (by norm_num)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence.sieve_currying_reduction
