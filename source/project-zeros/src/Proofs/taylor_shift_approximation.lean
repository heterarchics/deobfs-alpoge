module

public import Proofs.crt_zmod_combination
public import Proofs.matrix_transfer_construction
public import Proofs.binomial_triangular_matrix
public import Proofs.cone_decomposition_validity
public import Proofs.cone_module_reindexing
public import Proofs.galois_valuation_combining
public import Proofs.entropy_distance_bounds
public import Proofs.perm_group_action_commutes
public import Proofs.projection_contraction_props
import Proofs.entropy_dependence_restriction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence.grid_function_type

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem inverse_pair_left {R : Type*} [CommRing R] {r : ℕ} (s : R) (y : Fin (r + 1) → R) :
    cone_evaluation_bounds.binomial_power_matrix (-s) (cone_evaluation_bounds.binomial_power_matrix s y) = y := by
  unfold cone_evaluation_bounds.binomial_power_matrix
  rw [Matrix.mulVec_mulVec, cone_evaluation_bounds.multiplicative_cone_evaluation_bounds_3, neg_add_cancel, cone_evaluation_bounds.at_zero_is_one, Matrix.one_mulVec]

def taylor_shift_equiv {R : Type*} [CommRing R] {κ Λ : Type*} {r : ℕ} (s : R) :
    ((κ × Fin (r + 1)) × Λ → R) ≃ ((κ × Fin (r + 1)) × Λ → R) where
  toFun z x := cone_evaluation_bounds.binomial_power_matrix s (fun l => z ((x.1.1, l), x.2)) x.1.2
  invFun z x := cone_evaluation_bounds.binomial_power_matrix (-s) (fun l => z ((x.1.1, l), x.2)) x.1.2
  left_inv z := funext fun x => congrFun (inverse_pair_left s fun l => z ((x.1.1, l), x.2)) x.1.2
  right_inv z := funext fun x => by
    have h := congrFun (inverse_pair_left (-s) fun l => z ((x.1.1, l), x.2)) x.1.2
    rw [neg_neg] at h
    exact h

theorem galois_conjugate_bound (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n : ℕ) {q : ℕ}
    (Z : product_finite_type → vec_mod_q w.D q) (F₀ : product_finite_type → w.D → ZMod ((P : ℕ) ^ n)) (Q : product_finite_type → w.D → Fin (q / (P : ℕ) ^ n))
    (hX : ∀ j, probability_x (fun o => (((Z o j).val : ℕ) : ℤ) ≠
      (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q)
    (τ' : L ≃ₐ[ℚ] L) :
    probability_x (fun o => basis_evaluation_map (w.basis_poly_term 1) (fun τ : L ≃ₐ[ℚ] L =>
                   (w.ring_hom_map P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) (F₀ o) τ' ≠
                   w.sieve_map_definition P n (τ' • w.twisted_module_map 1 Z o)) ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q := by
  classical
  have hrd : ∀ a, w.sieve_map_definition P n a = w.ring_hom_map P hP n a := fun a => by rw [main_construction_data_additive_combinatorics_sieve.sieve_map_definition, dif_pos hP]; rfl
  have hsub : ∀ o, basis_evaluation_map (w.basis_poly_term 1) (fun τ : L ≃ₐ[ℚ] L =>
        (w.ring_hom_map P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) (F₀ o) τ' ≠
        w.sieve_map_definition P n (τ' • w.twisted_module_map 1 Z o) →
      ∃ j : w.D, (((Z o j).val : ℕ) : ℤ) ≠ (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ) := by
    intro o ho
    by_contra hc
    push_neg at hc
    apply ho
    have y_in_orbit : F₀ o = fun j => ((((Z o j).val : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
      funext j
      have h := congrArg (fun z : ℤ => (z : ZMod ((P : ℕ) ^ n))) (hc j)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val] at h
      rw [Int.cast_natCast]
      exact h.symm
    rw [y_in_orbit, hrd]
    simp only [basis_evaluation_map, main_construction_data_additive_combinatorics_sieve.twisted_module_map, additive_combinatorics_sieve.Field.lift_vec_to_O, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm τ' (((Z o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
  calc _ ≤ probability_x (fun o => ∃ j : w.D, (((Z o j).val : ℕ) : ℤ) ≠
          (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) :=
        MeasureTheory.measureReal_mono (fun o ho => hsub o ho)
    _ ≤ ∑ j : w.D, probability_x (fun o => (((Z o j).val : ℕ) : ℤ) ≠
          (((F₀ o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q o j : ℕ) : ℤ)) := outer_measure_subadditivity.outer_measure_subadditivity_2 _
    _ ≤ ∑ _j : w.D, (((P : ℕ) ^ n : ℕ) : ℝ) / q := Finset.sum_le_sum fun j _ => hX j
    _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem approximation_distance_bound_taylor_shift_galois_bound {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ]
    (hcard : (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q₂ : ℕ} [NeZero q₂]
    (h_det_norm_lower_bound : valuation_and_integral_element_tools ω S n q₂) {P : Nat.Primes} (hP : P ∈ ω.S) (h_remaining_assumption : (n : ℝ) * Real.log P ≤ S)
    (Z : κ × Fin (r + 1) → product_finite_type → vec_mod_q w.D q₂)
    (F₀ : κ × Fin (r + 1) → product_finite_type → w.D → ZMod ((P : ℕ) ^ n))
    (Q : κ × Fin (r + 1) → product_finite_type → w.D → Fin (q₂ / (P : ℕ) ^ n))
    {m : ℕ} [NeZero m] (U : κ × Fin (r + 1) → product_finite_type → vec_mod_q w.D m)
    (affine_theta_formula : uniform_random_variable (shifted_pair (shifted_pair (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o))
    (hX : ∀ x j, probability_x (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂)
    (v : ℤ) (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ ν : κ × Fin (r + 1) × w.D, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A ν.1 ν.2.1)) (ϱ : ℝ≥0)
    (h_coe_to_nnreal_le : (ϱ : ℝ) ≤ S) (h_kernel_cond : ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ)
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n))
    (hE : w.evasion_condition_field_sieve_construction_2 P n (delta_i S) E fun ν => w.twisted_module_map 1 (Z ν)) :
    dist (w.omega_is_good.cone_module_from_family P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1))
      (construct_modular_element w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ S ^ (-5 : ℝ) := by
  classical
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hPs : P ∈ w.multiplicative_submultiplicative := hreg.2.1 hP
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · unfold construct_modular_element additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set
    simp only [dif_neg h7]
    rw [modular_pair_constructions.sum_zero_is_zero_group_action_rational_approximation (fun _ _ => rfl), modular_pair_constructions.sum_zero_is_zero_group_action_rational_approximation (fun _ _ => rfl), dist_self]
    exact Real.rpow_nonneg hS0.le _
  haveI := (w.core P).dense
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have card_sum_bound_3 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis (w.basis_poly_term 1), NumberField.RingOfIntegers.rank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  let eq : (L ≃ₐ[ℚ] L) ≃ w.D := Fintype.equivOfCardEq card_sum_bound_3
  let poly_ring : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) := fun τ' =>
    (w.ring_hom_map P hPs n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (basis_evaluation_map (w.basis_poly_term 1) poly_ring) := w.bijectivity_of_composed_map hPs n
  let obtain_divisibility : vec_mod_q w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) := Equiv.ofBijective _ hb
  let iterated_tower_bounds : (κ × Fin (r + 1) → vec_mod_q w.D ((P : ℕ) ^ n)) ≃ ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    ((Equiv.piCongrRight fun _ => obtain_divisibility).trans (Equiv.curry _ _ _).symm).trans (taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n)))
  let T1 : (κ × Fin (r + 1) → vec_mod_q w.D ((P : ℕ) ^ n)) ≃ ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    ((Equiv.piCongrRight fun _ => eq.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _).symm).trans
      (taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n)))
  have hF0 : uniform_random_variable fun o x => F₀ x o := affine_theta_formula.fst_2.fst_2
  have hG : uniform_random_variable fun o => iterated_tower_bounds (fun y => F₀ y o) := hF0.comp (equiv_is_valid iterated_tower_bounds)
  have spectrum_map_composition_2 : uniform_random_variable fun o => T1 (fun y => F₀ y o) := hF0.comp (equiv_is_valid T1)
  have fourier_parity : uniform_random_variable fun o (y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) => E y o := by convert hE.1
  have hX2 : uniform_random_variable fun o => taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) :=
    fourier_parity.comp (equiv_is_valid (taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n))))
  have hA' : ∀ x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A x.1.1 x.1.2) :=
    fun x => hA (x.1.1, x.1.2, eq x.2)
  have le_2 : ∀ x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ), A x.1.1 x.1.2 0 μ ≤ ϱ :=
    fun x μ _ => h_kernel_cond (x.1.1, x.1.2, eq x.2) μ
  let e1 : κ × Fin (r + 1) × w.D ≃ (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) :=
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) eq.symm)
  have hasFDeriv_re_of_hasDerivAt := additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_invariant_under_reindexing w.omega_is_good P n e1 hA' (E := fun x o => T1 (fun y => F₀ y o) x) spectrum_map_composition_2
  have hLHS : w.omega_is_good.cone_module_from_family P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1)
      (fun (ν : κ × Fin (r + 1) × w.D) o => cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1) =
      w.omega_is_good.cone_module_from_family P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
        (fun x o => T1 (fun y => F₀ y o) x) := by
    refine Eq.trans ?_ hasFDeriv_re_of_hasDerivAt
    congr 1
    funext ν o
    obtain ⟨k, i, j⟩ := ν
    show _ = cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (k, l) o (eq (eq.symm j))) i
    rw [Equiv.apply_symm_apply]
  have h_algebra_map_eq : construct_modular_element w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E =
      w.omega_is_good.cone_module_from_family P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
        (fun x o => taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) x) := rfl
  have g_lt_encard : ∀ F : product_finite_type → (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n),
      w.omega_is_good.cone_module_from_family P n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2) (fun x o => F o x) =
        (w.omega_is_good.core P).core_morphism_map (additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P h7) n (fun x => A x.1.1 x.1.2) F) := by
    intro F
    simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family, additive_combinatorics_sieve.Cone.cone_module_from_family, additive_combinatorics_sieve.core_linear_map]
    congr 1
    funext i
    simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
  have h_finrank_sum_eq := g_lt_encard fun o => T1 (fun y => F₀ y o)
  have finrank_dual_sum := g_lt_encard fun o => taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o)
  beta_reduce at h_finrank_sum_eq finrank_dual_sum
  rw [hLHS, h_algebra_map_eq, h_finrank_sum_eq, finrank_dual_sum, (w.omega_is_good.core P).core_map_is_isometry.dist_eq]
  let g : Matrix (L ≃ₐ[ℚ] L) (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ n)) := fun τ' τ'' => poly_ring τ' (w.basis_poly_term 1 (eq τ''))
  have coeff_eval_eq : ∀ y : vec_mod_q w.D ((P : ℕ) ^ n), Matrix.mulVec g (fun τ'' => y (eq τ'')) = obtain_divisibility y := by
    intro y
    funext τ'
    simp only [Matrix.mulVec, dotProduct, g, obtain_divisibility, Equiv.ofBijective_apply, basis_evaluation_map]
    exact (Finset.sum_congr rfl fun x _ => mul_comm _ _).trans
      (Equiv.sum_comp eq (fun j => y j * poly_ring τ' (w.basis_poly_term 1 j)))
  have hgu : IsUnit g := Matrix.mulVec_surjective_iff_isUnit.1 fun t =>
    ⟨fun τ'' => obtain_divisibility.symm t (eq τ''), by rw [coeff_eval_eq (obtain_divisibility.symm t), Equiv.apply_symm_apply]⟩
  have hgl := spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.product_matrix_transfer_cone_invariant (w.omega_is_good.sys P h7) (b := fun k : κ × Fin (r + 1) => A k.1 k.2)
    (fun k => hA (k.1, k.2, eq 1)) hgu.unit spectrum_map_composition_2
  have h_g_dominates : ∀ o (x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)),
      ∑ d, g x.2 d * T1 (fun y => F₀ y o) (x.1, d) = iterated_tower_bounds (fun y => F₀ y o) x := by
    rintro o ⟨⟨k, i⟩, τ'⟩
    show ∑ d, g τ' d * cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (k, l) o (eq d)) i =
      cone_evaluation_bounds.binomial_power_matrix (v : ZMod ((P : ℕ) ^ n)) (fun l => obtain_divisibility (F₀ (k, l) o) τ') i
    simp only [cone_evaluation_bounds.binomial_power_matrix, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← coeff_eval_eq (F₀ (k, l) o)]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have h_deriv_eq : additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P h7) n (fun x : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A x.1.1 x.1.2)
      (fun o => T1 (fun y => F₀ y o)) =
      additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P h7) n (fun x => A x.1.1 x.1.2) (fun o => iterated_tower_bounds (fun y => F₀ y o)) := by
    rw [← hgl, IsUnit.unit_spec]
    congr 1
    funext o x
    exact h_g_dominates o x
  rw [h_deriv_eq]
  refine (additive_combinatorics_sieve.Cone.cone_lipschitz_in_F (w.omega_is_good.sys P h7) hA' le_2 hG hX2).trans ?_
  set u : ℝ := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hS0
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have cover_by_balls : S * u = 1 := mul_inv_cancel₀ hS0.ne'
  have h_measure_bound_3 : delta_i S = u ^ 20 := by simp only [additive_combinatorics_sieve.delta_i, hu]
  have hd : (Fintype.card w.D : ℝ) ≤ S := main_construction_data_additive_combinatorics_sieve.ultrafilter_growth_data.card_D_le_S w hreg
  have norm_inv_two_rat_le_one : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  have integrality_iff_real_cast : (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ u ^ 80 := by
    rw [div_le_iff₀ norm_inv_two_rat_le_one]
    calc (((P : ℕ) ^ n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ n * (S * u) ^ 80 := by
          rw [cover_by_balls, one_pow, mul_one, Nat.cast_pow]
      _ = u ^ 80 * (((P : ℕ) : ℝ) ^ n * S ^ 80) := by ring
      _ ≤ u ^ 80 * q₂ := mul_le_mul_of_nonneg_left (h_det_norm_lower_bound P hP) (by positivity)
  have hc0 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ + delta_i S ≤ 2 * u ^ 20 := by
    have h1 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ ≤ S * u ^ 80 := by
      rw [mul_div_assoc]; exact mul_le_mul hd integrality_iff_real_cast (by positivity) hS0.le
    have h2 : S * u ^ 80 ≤ u ^ 20 := by
      calc S * u ^ 80 = (S * u) * u ^ 79 := by ring
        _ = u ^ 79 := by rw [cover_by_balls, one_mul]
        _ ≤ u ^ 20 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have height_bound_bilinear : ∀ y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L),
      probability_x (fun o => obtain_divisibility (F₀ y.1 o) y.2 ≠ E y o) ≤
        (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₂ + delta_i S := by
    intro y
    have h1 := galois_conjugate_bound w hPs n (Z y.1) (F₀ y.1) (Q y.1) (hX y.1) y.2
    have h2 := hE.2 y.1 y.2
    calc probability_x (fun o => obtain_divisibility (F₀ y.1 o) y.2 ≠ E y o)
        ≤ probability_x (fun o => obtain_divisibility (F₀ y.1 o) y.2 ≠ w.sieve_map_definition P n (y.2 • w.twisted_module_map 1 (Z y.1) o)) +
          probability_x (fun o => E (y.1, y.2) o ≠ w.sieve_map_definition P n (y.2 • w.twisted_module_map 1 (Z y.1) o)) := by
          refine (MeasureTheory.measureReal_mono ?_).trans (MeasureTheory.measureReal_union_le _ _)
          intro o ho
          by_contra hc
          simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
          exact ho (hc.1.trans hc.2.symm)
      _ ≤ _ := add_le_add h1 h2
  have hp : probability_x (fun o => iterated_tower_bounds (fun y => F₀ y o) - taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) ≤
      2 * u ^ 19 := by
    have hsub : probability_x (fun o => iterated_tower_bounds (fun y => F₀ y o) - taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) ≤
        probability_x (fun o => ∃ y : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L), obtain_divisibility (F₀ y.1 o) y.2 ≠ E y o) := by
      refine MeasureTheory.measureReal_mono ?_
      intro o ho
      by_contra hc
      simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
      apply ho
      rw [sub_eq_zero]
      exact congrArg (taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n))) (funext hc)
    refine (hsub.trans (outer_measure_subadditivity.outer_measure_subadditivity_2 _)).trans ((Finset.sum_le_sum fun y _ => height_bound_bilinear y).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ ≤ S * (2 * u ^ 20) := mul_le_mul hcard hc0 (by rw [h_measure_bound_3]; positivity) hS0.le
      _ = 2 * u ^ 19 * (S * u) := by ring
      _ = 2 * u ^ 19 := by rw [cover_by_balls, mul_one]
  have hD : Loc fun o => iterated_tower_bounds (fun y => F₀ y o) - taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) :=
    (Loc.shifted_pair hG.1 hX2.1).comp fun z => z.1 - z.2
  have nonvanishing_log_representation : Real.log (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) : ℝ) ≤ S * S := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
    have h0 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    exact mul_le_mul hcard h_remaining_assumption h0 hS0.le
  have hp0 : 0 ≤ probability_x (fun o => iterated_tower_bounds (fun y => F₀ y o) - taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o) ≠ 0) := by
    unfold probability_x; exact measureReal_nonneg
  have h_u_pow_eq : 2 * u ^ 19 ≤ u ^ 18 := by
    have e : 2 * u ^ 19 = (2 * u) * u ^ 18 := by ring
    rw [e]; exact mul_le_of_le_one_left (by positivity) (by linarith)
  have h_binomial_expansion : Real.binEntropy (probability_x fun o => iterated_tower_bounds (fun y => F₀ y o) - taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n))
      (fun y => E y o) ≠ 0) ≤ 3 * u ^ 13 := by
    refine (binomial_entropy_power_bound hp0
      (hp.trans (h_u_pow_eq.trans (pow_le_one₀ hu0.le (by linarith))))).trans ?_
    have h1 := Real.rpow_le_rpow hp0 (hp.trans h_u_pow_eq) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h2 : (u ^ 18) ^ ((3 : ℝ) / 4) ≤ u ^ 13 := by
      rw [← Real.rpow_natCast u 18, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast u 13]
      exact Real.rpow_le_rpow_of_exponent_ge hu0 (by linarith) (by norm_num)
    linarith
  have h_second_component_20 : H (fun o => iterated_tower_bounds (fun y => F₀ y o) - taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o)) ≤
      (u ^ 6 / 4) ^ 2 := by
    have hH := entropy_bound_by_cardinality hD 0
    have intertwining_structured_decomposition_partition_3 := mul_le_mul hp nonvanishing_log_representation (Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos)) (by positivity)
    have h_complexity_bound_8 : 2 * u ^ 19 * (S * S) = 2 * u ^ 17 := by
      calc 2 * u ^ 19 * (S * S) = 2 * u ^ 17 * ((S * u) * (S * u)) := by ring
        _ = 2 * u ^ 17 := by rw [cover_by_balls]; ring
    have apply_bound_lemma : u ^ 17 ≤ u ^ 13 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hfin : 5 * u ^ 13 ≤ (u ^ 6 / 4) ^ 2 := by
      have e1 : (u ^ 6 / 4) ^ 2 = u ^ 12 / 16 := by ring
      have e2 : 5 * u ^ 13 = (5 * u) * u ^ 12 := by ring
      rw [e1, e2]
      have h_u_pow_twelve : 0 ≤ u ^ 12 := by positivity
      nlinarith
    linarith
  have hsq : √(H (fun o => iterated_tower_bounds (fun y => F₀ y o) - taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o))) ≤
      u ^ 6 / 4 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ u ^ 6 / 4)]
    exact Real.sqrt_le_sqrt h_second_component_20
  have bounded_height_and_index_main_implication : S ^ (-5 : ℝ) = u ^ 5 := by
    rw [Real.rpow_neg hS0.le, hu, inv_pow]; norm_cast
  rw [bounded_height_and_index_main_implication]
  calc 4 * (ϱ : ℝ) * √(H fun o => iterated_tower_bounds (fun y => F₀ y o) - taylor_shift_equiv (v : ZMod ((P : ℕ) ^ n)) (fun y => E y o))
      ≤ 4 * S * (u ^ 6 / 4) := mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by linarith)
    _ = (S * u) * u ^ 5 := by ring
    _ = u ^ 5 := by rw [cover_by_balls, one_mul]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence.grid_function_type
