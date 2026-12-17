module

public import Proofs.sieve_height_bound
public import Proofs.cone_update_independence
public import Proofs.cone_symmetry_result
public import Proofs.prime_integral_sieve
public import Proofs.cone_module_rational_approx
public import Proofs.cone_decomposition_slices
public import Proofs.zmod_lift_equidistribution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
namespace norm_transfer_and_onepoint_embedding
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

theorem vanishing_of_constant_function {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (N : Finset (OnePoint (ZMod p)))
    (s : OnePoint (positive_valuation_set p)) :
    limit_of_frobenius_twists p (N.map (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from p)) (fun _ => (0 : M.F)) s = 0 := by
  have h1 := sum_scaling_zmod (M := M) (p := p) (z := fun _ => (0 : M.F)) (s := s) N 1
  have h2 := norm_independent_of_basepoint_probabilistic_independence_bounds_3 (M := M) p (N.map (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from p)) (fun _ => (0 : M.F)) (factorization_exponent_stability_result p 1 s) s
  simp only [normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3] at h1
  rw [h1, norm_smul_nnreal] at h2
  have hp : (1 : ℝ) < ((p : ℝ≥0) ^ 1 : ℝ≥0) := by
    have := (Fact.out : p.Prime).one_lt
    simp only [pow_one, NNReal.coe_natCast]
    exact_mod_cast this
  have h0 : p_adic_norm_formula (limit_of_frobenius_twists p (N.map (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from p)) (fun _ => (0 : M.F)) s) = 0 := by
    have hn := norm_nonneg_normed_cone_structure_3 (limit_of_frobenius_twists p (N.map (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from p)) (fun _ => (0 : M.F)) s)
    nlinarith
  exact dist_eq_zero.mp h0

theorem norm_subadditivity_norm_transfer_and_onepoint_embedding {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) : p_adic_norm_formula (fibonacci_map_zmod_p p N z s) ≤ ∑ v ∈ N, p_adic_norm_formula (z v) := by
  unfold fibonacci_map_zmod_p
  have hl := sum_dist_le_sum_dist (M := M) p (N.map (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from p)) (fun v => z (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from p) v))
    (fun _ => 0) (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from p s)
  rw [vanishing_of_constant_function] at hl
  refine hl.trans (le_of_eq ?_)
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Function.leftInverse_invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from p).injective v]
  rfl

theorem square_difference_bound_norm_transfer_and_onepoint_embedding {A A' δ M : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hδ : 0 ≤ δ) (exp_cancel : A' - δ ≤ A)
    (hM : A' ≤ M) : A' ^ 2 - 2 * M * δ ≤ A ^ 2 := by
  rcases le_or_gt δ A' with h | h
  · nlinarith
  · nlinarith

theorem square_upper_bound {B B' δ M : ℝ} (hB : 0 ≤ B) (h_lin_form_bound : B ≤ B' + δ) (hM : B' ≤ M) (hδ : 0 ≤ δ) :
    B ^ 2 ≤ B' ^ 2 + 2 * M * δ + δ ^ 2 := by
  nlinarith

variable (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {n : ℕ} {T poly_bounded_at lo hi h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → saturation_set → ℤ) (c : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k)

def int_to_onepoint_embedding (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin k → OnePoint (algebraic_closure_zmod P) :=
  fun v => ((c v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))

def int_to_onepoint_extend (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin (k + 1) → OnePoint (algebraic_closure_zmod P) :=
  fun v => Fin.lastCases OnePoint.infty (int_to_onepoint_embedding P c) v

theorem norm_transfer_under_map (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    p_adic_norm_formula (fibonacci_map_zmod_p (P : ℕ) C Z r) = p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (C.map (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)))
      (fun s => (w.core P).core_morphism_map (Z (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)) s))) (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ) r)) := by
  rw [← ((w.core P).embedding_preserves_gram_and_norm (fibonacci_map_zmod_p (P : ℕ) C Z r) 0).2]
  unfold fibonacci_map_zmod_p Core.core_morphism_map
  rw [commorphism_preserves_weighted_sum]

theorem cast_commutes_with_map (P : Nat.Primes) [Fact (P : ℕ).Prime] (u : ℤ) :
    entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ) (K := algebraic_closure_zmod P) ((u : ZMod P) : OnePoint (ZMod P)) = ((u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := by
  simp [entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from]

open Classical in
theorem main_inequality_large (P : Nat.Primes) (h_weighted_homog_sum : P ∈ ω.S) (hT : 100 ≤ T) (hn : n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α))
    (homogeneous_approx_bound : 100 ≤ poly_bounded_at) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at) (he₁ : e₁ ≤ poly_bounded_at)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg)
    (prime_lower_bound : ∀ P ∈ ω.S, h_lo_nonneg ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ poly_bounded_at) (hV : ∀ α, Loc (V α))
    (evasion_condition : ∃ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V)
    (hτ : 0 ≤ τ) (tau_le_bound : τ ≤ tau_val) (h_bound_11 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * tau_val ≤ 1 / 2)
    (he₀ : 0 ≤ e₁) (hinj : Function.Injective fun v => (c v : ZMod P))
    (almost_every : ∀ v, ∀ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V →
      dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {N : ℕ} [NeZero N] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [Fintype hp_decomp] (X : saturation_set → ZMod N) (T₀ : saturation_set → witt_vector_root_data) (T₁ : saturation_set → hp_decomp)
    (h_norm_le_t : proper_analytic_action_data fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_diff_in_ideal : (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp T) (h_one_le_norm : (Fintype.card hp_decomp : ℝ) ≤ Real.exp T) (poly_inequality : V none = inv_apply_2 X)
    (v_bound : ∀ a, measurable_wrt (V (some (.inl a))) T₀) (hV₁ : ∀ b', measurable_wrt (V (some (.inr b'))) T₁)
    (y : w.A.M.F) (hy : dist (w.A.field_map P y) (hi.toNNReal • gamma_condition (w.A.res P) T₁) ≤ 3)
    (h_step_filtration : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1)) (h2 : ∀ v : Fin k, h_step_filtration.z v.castSucc = D.z v) (h5 : h_step_filtration.z (Fin.last k) = y)
    (diag_conjugator_low_eigenvalue : ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F, (∀ v, z (int_to_onepoint_extend P c v) = w.A.field_map P (h_step_filtration.z v)) →
      p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_extend P c)) z OnePoint.infty) ^ 2 ≤ p_adic_norm_formula (h_step_filtration.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 + 1)
    (bound_monotone_exponent : ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F, (∀ v, z (int_to_onepoint_embedding P c v) = w.A.field_map P (D.z v)) →
      p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 ≤ p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P c)) z OnePoint.infty) ^ 2) :
    2 * k * (hi * sum_additive_combinatorics_sieve_3 n (fun b' : σ₁ => b (some (.inr b'))) +
        integrated_difference_real n (b none) (b (some (.inr j)))) - error_bound_expression_additive_combinatorics_sieve poly_bounded_at T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      p_adic_norm_formula (h_step_filtration.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 - p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P h_weighted_homog_sum
  obtain ⟨E, hE⟩ := evasion_condition
  have h_bound_79 : valid_modular_assignment tau_val E V := ⟨hE.1, fun α => (hE.2 α).trans tau_le_bound⟩
  set S := w.sys P h7 with hS
  set x := cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)) with hx
  set state_type_bounded_approximation_arrays : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with h_det_nonzero
  have coeff_zero_injective : Function.Injective fun v => ((c v : ZMod P) : OnePoint (ZMod P)) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : state_type_bounded_approximation_arrays.card = k := by
    rw [h_det_nonzero, Finset.card_image_of_injective _ coeff_zero_injective]; simp
  have infty_not_in_good_set : (OnePoint.infty : OnePoint (ZMod P)) ∉ state_type_bounded_approximation_arrays := by simp [h_det_nonzero]
  have hk' : 3 ≤ state_type_bounded_approximation_arrays.card := hNcard ▸ hk
  have h_support_exists : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun α m μ h =>
    ⟨(hsupp α m μ h).1, (hsupp α m μ h).2.trans_le (prime_lower_bound P h_weighted_homog_sum)⟩
  have h_distance_bound_2 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / state_type_bounded_approximation_arrays.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    rw [hNcard]; exact sieve_nonzero_cond
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have bound_n_H := main_theorem_with_constraints S j b state_type_bounded_approximation_arrays w.implies_cohomological_bound_hypotheses_3 analytic_approx_3 hn hcard hb b_le_approximation h_support_exists hint infty_not_in_good_set hk' h_distance_bound_2 (by linarith) hlh hhi
    E hE.1
  have wi := main_construction_result_additive_combinatorics_sieve S j b state_type_bounded_approximation_arrays w.implies_cohomological_bound_hypotheses_3 analytic_approx_3 hn hcard hb b_le_approximation h_support_exists hint infty_not_in_good_set hk' h_distance_bound_2 (by linarith) hlh hhi
    (le_trans hτ tau_le_bound) h_bound_11 X T₀ T₁ h_norm_le_t hN h_diff_in_ideal h_one_le_norm V poly_inequality (fun a => ⟨hV _, v_bound a⟩) (fun b' => ⟨hV _, hV₁ b'⟩) E h_bound_79
  have hcong : ∀ v, x (((c v : ZMod P)).val : ℤ) = x (c v) := fun v =>
    bound_n_H.1 _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have h_core_morphism : ∀ v, (w.core P).core_morphism_map (x (c v)) =
      w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := fun v => by
    rw [w.unfold_core P h7]; rfl
  have hx0 : ∀ s, p_adic_norm_formula (x s) ≤ poly_bounded_at * T := by
    intro s
    have h1 := bound_n_H.2.1 s
    have h2 := bound_n_H.2.1 0
    have h_nonempty_5 : x 0 = Cone.cone_module_from_family S n b fun o α => E α o := by
      simp [hx, cone_construction_additive_combinatorics_sieve, update_add_multiple_additive_combinatorics_sieve]
    have h3 : p_adic_norm_formula (x 0) ≤ poly_bounded_at.toNNReal * √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) := by
      rw [h_nonempty_5]
      refine Cone.cone_norm_bound S hb (fun α μ _ => ?_) hE.1
      exact (Real.le_toNNReal_iff_coe_le (by linarith)).mpr (b_le_approximation α 0 μ)
    have hsq : √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) ≤ T := by
      rw [Real.sqrt_le_left (by linarith)]
      have hl : 0 ≤ (n : ℝ) * Real.log (P : ℕ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_le))
      calc (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log (P : ℕ)
          = (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (n * Real.log (P : ℕ)) := by ring
        _ ≤ T * T := mul_le_mul hcard hn hl (by linarith)
        _ = T ^ 2 := by ring
    have heq : p_adic_norm_formula (x s) = p_adic_norm_formula (x 0) := by
      have := norm_nonneg_normed_cone_structure_3 (x s); have := norm_nonneg_normed_cone_structure_3 (x 0)
      nlinarith [h1, h2]
    rw [heq]
    refine h3.trans ?_
    rw [Real.coe_toNNReal _ (by linarith)]
    exact mul_le_mul_of_nonneg_left hsq (by linarith)
  have infinity_fixed_by_embedding : entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ) (K := algebraic_closure_zmod P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from]
  have h_embedding_eq_2 : ∀ v, int_to_onepoint_embedding P c v = entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ) ((c v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (cast_commutes_with_map P (c v)).symm
  have h_embedding_injective : Function.Injective (int_to_onepoint_embedding P c) := fun a a' h => by
    rw [h_embedding_eq_2, h_embedding_eq_2] at h
    exact coeff_zero_injective ((entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)).injective h)
  have c_maps_into_pair : ∀ v, Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ) (K := algebraic_closure_zmod P)) (int_to_onepoint_embedding P c v) =
      ((c v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [h_embedding_eq_2]; exact Function.leftInverse_invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)).injective _
  have h_inv_fun_infty : Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ) (K := algebraic_closure_zmod P)) OnePoint.infty = OnePoint.infty := by
    rw [← infinity_fixed_by_embedding]; exact Function.leftInverse_invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)).injective _
  have h_map_embedding_eq : state_type_bounded_approximation_arrays.map (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)) = Finset.univ.image (int_to_onepoint_embedding P c) := by
    rw [h_det_nonzero, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (h_embedding_eq_2 v).symm
  have h_map_embedding : (insert OnePoint.infty state_type_bounded_approximation_arrays).map (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)) = Finset.univ.image (int_to_onepoint_extend P c) := by
    rw [Finset.map_insert, h_map_embedding_eq]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', int_to_onepoint_extend,
      Fin.lastCases_castSucc, Fin.lastCases_last, infinity_fixed_by_embedding]
    tauto
  set z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := Function.extend (int_to_onepoint_embedding P c) (fun v => w.A.field_map P (D.z v)) 0
    with z_def
  have hz : ∀ v, z (int_to_onepoint_embedding P c v) = w.A.field_map P (D.z v) := fun v => h_embedding_injective.extend_apply _ _ v
  set zero_mem_I := Function.update z OnePoint.infty (w.A.field_map P y) with h_zero_def
  have coe_ne_infty_2 : ∀ v, int_to_onepoint_embedding P c v ≠ OnePoint.infty := fun v => OnePoint.coe_ne_infty _
  have hzI : ∀ v, zero_mem_I (int_to_onepoint_extend P c v) = w.A.field_map P (h_step_filtration.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_zero_def, int_to_onepoint_extend, h5]
    | cast u => simp [h_zero_def, int_to_onepoint_extend, Function.update_of_ne (coe_ne_infty_2 u), hz, h2]
  set F₁ := hi.toNNReal • gamma_condition (w.core P).W' T₁ with h_adjoin_def_2
  set twist_map : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun s =>
    (w.core P).core_morphism_map (one_point_elim_weight x (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)) s)) with hfw
  set h_one_point_map : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun s =>
    (w.core P).core_morphism_map (Function.update (one_point_elim_weight x) OnePoint.infty F₁ (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)) s))
    with h_with_2
  have mono_product_eq_cone : ∀ v, twist_map (int_to_onepoint_embedding P c v) = w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, c_maps_into_pair]
    rw [← h_core_morphism, ← hcong]
    rfl
  have int_extend_eq_mono : ∀ v, h_one_point_map (int_to_onepoint_extend P c v.castSucc) = twist_map (int_to_onepoint_embedding P c v) := by
    intro v
    simp only [h_with_2, hfw, int_to_onepoint_extend, Fin.lastCases_castSucc, c_maps_into_pair]
    rw [Function.update_of_ne (OnePoint.coe_ne_infty _)]
  have t_locus : Loc T₁ := h_norm_le_t.1.comp (fun t => t.2.2)
  have h_injective_15 : Function.Injective (int_to_onepoint_extend P c) := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp [int_to_onepoint_extend] at h; exact absurd h.symm (coe_ne_infty_2 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp [int_to_onepoint_extend] at h; exact absurd h (coe_ne_infty_2 u)
      | cast u' => simp only [int_to_onepoint_extend, Fin.lastCases_castSucc] at h; rw [h_embedding_injective h]
  have d_le_b : dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P c)) z OnePoint.infty)
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P c)) twist_map OnePoint.infty) ≤ k * e₁ := by
    refine (sum_dist_le_sum_dist _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_embedding_injective h]
    calc ∑ v, dist (z (int_to_onepoint_embedding P c v)) (twist_map (int_to_onepoint_embedding P c v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, mono_product_eq_cone]; exact almost_every v E hE
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).core_morphism_map F₁ = hi.toNNReal • gamma_condition (w.A.res P) T₁ := by
    rw [h_adjoin_def_2, Core.nnonneg_smul, Core.localized_construction _ t_locus]
  have h_val_nonneg : dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_extend P c)) zero_mem_I OnePoint.infty)
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_extend P c)) h_one_point_map OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (sum_dist_le_sum_dist _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_injective_15 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (zero_mem_I (int_to_onepoint_extend P c v.castSucc)) (h_one_point_map (int_to_onepoint_extend P c v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzI, int_extend_eq_mono, h2, mono_product_eq_cone]; exact almost_every v E hE
        _ = k * e₁ := by simp
    · rw [hzI, h5]
      simp only [h_with_2, int_to_onepoint_extend, Fin.lastCases_last, h_inv_fun_infty, Function.update_self]
      rw [hF₁]; exact hy
  have norm_select_bound : ∀ u, p_adic_norm_formula (one_point_elim_weight x u) ≤ poly_bounded_at * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [one_point_elim_weight, OnePoint.elim_infty]; rw [p_adic_norm_formula, dist_self]; positivity
    | coe a => exact hx0 _
  have hHT : entropy_decomposition_determinant.probabilistic_independence_bounds.H T₁ ≤ T := by
    refine (entropy_upper_bound_log_card t_locus).trans ?_
    rcases eq_or_ne (Fintype.card hp_decomp : ℝ) 0 with h0 | h0
    · rw [h0, Real.log_zero]; linarith
    · exact (Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm) h_one_le_norm).trans (by rw [Real.log_exp])
  have norm_origin_bound : p_adic_norm_formula F₁ ≤ hi * √T := by
    rw [h_adjoin_def_2, norm_smul_nnreal, Real.coe_toNNReal _ (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc p_adic_norm_formula (gamma_condition (w.core P).W' T₁) = √(p_adic_norm_formula (gamma_condition (w.core P).W' T₁) ^ 2) := (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
      _ = √(entropy_decomposition_determinant.probabilistic_independence_bounds.H T₁) := by rw [norm_sq_W_eq_H t_locus]
      _ ≤ √T := Real.sqrt_le_sqrt hHT
  have h_le_max : p_adic_norm_formula (fibonacci_map_zmod_p (P : ℕ) state_type_bounded_approximation_arrays (one_point_elim_weight x) OnePoint.infty) ≤ k * (poly_bounded_at * T) := by
    refine (norm_subadditivity_norm_transfer_and_onepoint_embedding _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => norm_select_bound u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have a_prime_leq_m : p_adic_norm_formula (fibonacci_map_zmod_p (P : ℕ) (insert OnePoint.infty state_type_bounded_approximation_arrays) (Function.update (one_point_elim_weight x) OnePoint.infty F₁)
      OnePoint.infty) ≤ k * (poly_bounded_at * T) + hi * √T := by
    refine (norm_subadditivity_norm_transfer_and_onepoint_embedding _ _ _).trans ?_
    rw [Finset.sum_insert infty_not_in_good_set, Function.update_self, add_comm]
    refine add_le_add ?_ norm_origin_bound
    refine (Finset.sum_le_card_nsmul state_type_bounded_approximation_arrays _ (poly_bounded_at * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact infty_not_in_good_set hu)]; exact norm_select_bound u
    · rw [hNcard, nsmul_eq_mul]
  have h_left_kernel_8 : p_adic_norm_formula (fibonacci_map_zmod_p (P : ℕ) state_type_bounded_approximation_arrays (one_point_elim_weight x) OnePoint.infty) =
      p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P c)) twist_map OnePoint.infty) := by
    rw [norm_transfer_under_map, h_map_embedding_eq, infinity_fixed_by_embedding]
  have h_choice_8 : p_adic_norm_formula (fibonacci_map_zmod_p (P : ℕ) (insert OnePoint.infty state_type_bounded_approximation_arrays) (Function.update (one_point_elim_weight x) OnePoint.infty F₁)
      OnePoint.infty) = p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_extend P c)) h_one_point_map OnePoint.infty) := by
    rw [norm_transfer_under_map, h_map_embedding, infinity_fixed_by_embedding]
  have top_val_eq := (eq_under_support_additive_combinatorics_sieve_2 w.implies_cohomological_bound_hypotheses_3 (σ := σ₁) (fun b' => b (some (.inr b'))) (fun _ => hb _)
    (fun _ => h_support_exists _)).2
  have eq_under_support := eq_under_support_additive_combinatorics_sieve_3 w.implies_cohomological_bound_hypotheses_3 (b none) (b (some (.inr j))) (hb _) (hb _) (h_support_exists _) (h_support_exists _)
  have wi' := wi OnePoint.infty
  rw [top_val_eq, eq_under_support, hNcard, h_left_kernel_8, h_choice_8] at wi'
  rw [h_left_kernel_8] at h_le_max
  rw [h_choice_8] at a_prime_leq_m
  have ideal_norm_bound := diag_conjugator_low_eigenvalue zero_mem_I hzI
  have h_zero_at_special := bound_monotone_exponent z hz
  set A := p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_extend P c)) zero_mem_I OnePoint.infty) with hA
  set A' := p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_extend P c)) h_one_point_map OnePoint.infty) with hA'
  set B₀ := p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P c)) z OnePoint.infty) with hB₀
  set B' := p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P c)) twist_map OnePoint.infty) with hB'
  have exp_cancel : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_extend P c)) h_one_point_map OnePoint.infty)
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_extend P c)) zero_mem_I OnePoint.infty) 0
    rw [dist_comm] at h_val_nonneg
    simp only [hA, hA', p_adic_norm_formula] at this ⊢
    linarith
  have h_lin_form_bound : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P c)) z OnePoint.infty)
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P c)) twist_map OnePoint.infty) 0
    simp only [hB₀, hB', p_adic_norm_formula] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ poly_bounded_at * T := by positivity
  have h_mul_le_16 : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hT]
  have h_in_z_a : (k : ℝ) * (poly_bounded_at * T) + hi * √T ≤ 2 * k * (poly_bounded_at * T) := by
    have : hi * √T ≤ poly_bounded_at * T := mul_le_mul hhi h_mul_le_16 (Real.sqrt_nonneg _) (by linarith)
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have square_diff_bound := square_difference_bound_norm_transfer_and_onepoint_embedding (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) (by positivity) exp_cancel a_prime_leq_m
  have h_square_bound := square_upper_bound (norm_nonneg_normed_cone_structure_3 _) h_lin_form_bound h_le_max (by positivity)
  have h1 : 2 * ((k : ℝ) * (poly_bounded_at * T) + hi * √T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (poly_bounded_at * T) := by
    have := mul_le_mul h_in_z_a hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (poly_bounded_at * T) := by
    have h_busemann_retraction_2 : poly_bounded_at ≤ poly_bounded_at * T := by nlinarith only [hT, homogeneous_approx_bound]
    have : e₁ * e₁ ≤ (e₁ + 3) * (poly_bounded_at * T) := mul_le_mul (by linarith) (he₁.trans h_busemann_retraction_2) he₀ (by linarith)
    have transfer_prop_a : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this transfer_prop_a]
  have h3 : 2 * ((k : ℝ) * (poly_bounded_at * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (poly_bounded_at * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (poly_bounded_at * T) ≤ k ^ 2 * (e₁ + 3) * (poly_bounded_at * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (poly_bounded_at * T))
      linarith only [this]
    linarith only [this]
  have h_nonneg_product_30 : 0 ≤ 10 * poly_bounded_at ^ 2 * T := by positivity
  have mul_le_scaled_3 : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (poly_bounded_at * T) := by positivity
  unfold error_bound_expression_additive_combinatorics_sieve
  linarith only [ideal_norm_bound, h_zero_at_special, square_diff_bound, h_square_bound, wi', h1, h2', h3, h_nonneg_product_30, mul_le_scaled_3]


end norm_transfer_and_onepoint_embedding
end additive_combinatorics_sieve
