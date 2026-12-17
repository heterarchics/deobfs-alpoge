module
public import Proofs.ramification_kahler_derivations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} {Y : ramification_data_heights_valuations_kahler P}

private lemma subalgebra_closed_under_rational_scalar (S : Subalgebra P.L Y.E) (q : ℚ) {g : Y.E} (hg : g ∈ S) : q • g ∈ S := by
  have h : q • g = (q : P.L) • g := by
    rw [Rat.smul_def, Algebra.smul_def, map_ratCast]
  rw [h]
  exact S.smul_mem hg _

private lemma property_holds_for_iterated_element (l : ι) (n : ℕ) {p : Y.E → Prop} (hpd : ∀ g, p g → p (Y.pd (.inr l) g))
    (hq : ∀ (q : ℚ) g, p g → p (q • g))
    (h0 : p (Y.kernel (.inr l) - ∑ j, transition_coefficient_heights_valuations_kahler P l j • Y.kernel (.inl j))) : p (Y.derivative_element l n) := by
  unfold ramification_data_heights_valuations_kahler.derivative_element
  exact hq _ _ (Function.Iterate.rec p h0 hpd n)

private lemma in_O (S : Subalgebra P.L Y.E) (l : ι) (n : ℕ) (hst : ∀ f ∈ S, Y.pd (.inr l) f ∈ S)
    (hl : Y.kernel (.inr l) ∈ S) (hj : ∀ j, Y.kernel (.inl j) ∈ S) : Y.derivative_element l n ∈ S :=
  property_holds_for_iterated_element l n (p := (· ∈ S)) hst (fun q _ hg => subalgebra_closed_under_rational_scalar S q hg)
    (S.sub_mem hl (S.sum_mem fun j _ => S.smul_mem (hj j) _))

private lemma kernel_in_neighborhood_of_other_point (𝒪 : ramification_filtration Y) {p q : 𝓑.witt_polynomial_data_index_type ⊕ ι} (h : q ≠ p) : Y.kernel q ∈ 𝒪.O (𝒪.pt p) :=
  𝒪.kernel_in_filtration q _ (fun e => h (𝒪.pt.injective e).symm) (𝒪.composed_vector_nonzero p)

private lemma scaled_kernel_in_neighborhood (𝒪 : ramification_filtration Y) (p q : 𝓑.witt_polynomial_data_index_type ⊕ ι) :
    Y.uniformizer_x p * Y.kernel q ∈ 𝒪.O (𝒪.pt p) := by
  by_cases h : q = p
  · subst h
    have e : Y.uniformizer_x q * Y.kernel q = Y.uniformizer_x q * (Y.kernel q - (Y.uniformizer_x q)⁻¹) + 1 := by
      rw [mul_sub, mul_inv_cancel₀ (𝒪.uniformizer_nonzero q)]; ring
    rw [e]
    exact add_mem (mul_mem (𝒪.y_in_ring_derivation_localization_and_maximal_ideal q) (𝒪.kernel_minus_inv_uniformizer q)) (one_mem _)
  · exact mul_mem (𝒪.y_in_ring_derivation_localization_and_maximal_ideal p) (kernel_in_neighborhood_of_other_point 𝒪 h)

private lemma partial_derivative_of_diagonal_element (i : ι) : Y.pd (.inr i) (Y.uniformizer_x (.inr i)) = -1 := by
  simp [ramification_data_heights_valuations_kahler.uniformizer_x, Y.pd_vanishes, Y.pd_commutes_algebra_map, P.pd_diagonal, 𝓑.det_t_eq_one]

private lemma pd_inl_inl_formula (i : ι) (j : 𝓑.witt_polynomial_data_index_type) : Y.pd (.inr i) (Y.uniformizer_x (.inl j)) = 0 := by
  simp [ramification_data_heights_valuations_kahler.uniformizer_x, Y.pd_vanishes, Y.pd_commutes_algebra_map, P.pd_diagonal]

private lemma iterate_derivation_add (D : Derivation k Y.E Y.E) (n : ℕ) (a b : Y.E) :
    (⇑D)^[n] (a + b) = (⇑D)^[n] a + (⇑D)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private lemma iterate_partial_deriv_inverse (i : ι) (n : ℕ) :
    (Y.pd (.inr i))^[n] (Y.uniformizer_x (.inr i))⁻¹ = n.factorial • (Y.uniformizer_x (.inr i))⁻¹ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz_inv,
      partial_derivative_of_diagonal_element]
    simp only [Nat.factorial_succ, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.add_sub_cancel, Nat.cast_succ]
    ring

private lemma matrix_det_nonzero_nonarchimedean_height_estimates_2 [CharZero k] (hF : basis_properties_conjecture) (hG : prolongation_matrix_nonsingular) :
    (Matrix.of fun j b => one_point_coords P (.inl j) b).det ≠ 0 :=
  hG k K 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι) 𝓑.witt_polynomial_data_index_type P ⟨Sum.inl, Sum.inl_injective⟩ 𝓑.s (hF k K 𝓑).1

private lemma coeff_via_matrix_inverse (l : ι) (j : 𝓑.witt_polynomial_data_index_type) :
    transition_coefficient_heights_valuations_kahler P l j = Matrix.vecMul (one_point_coords P (.inr l)) (Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹ j := by
  simp only [transition_coefficient_heights_valuations_kahler, Matrix.vecMul, dotProduct]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  simp [derived_automorphism, P.pd_diagonal, 𝓑.det_t_eq_one]

private lemma expand_right_basis_element [CharZero k] (hF : basis_properties_conjecture) (hG : prolongation_matrix_nonsingular) (l : ι) :
    ∑ j, transition_coefficient_heights_valuations_kahler P l j • one_point_coords P (.inl j) = one_point_coords P (.inr l) := by
  have h : Matrix.vecMul (Matrix.vecMul (one_point_coords P (.inr l)) (Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹)
      (Matrix.of fun j b => one_point_coords P (.inl j) b) = one_point_coords P (.inr l) := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (matrix_det_nonzero_nonarchimedean_height_estimates_2 hF hG)),
      Matrix.vecMul_one]
  funext b
  rw [← congrFun h b]
  simp [Matrix.vecMul, dotProduct, coeff_via_matrix_inverse, Finset.sum_apply]

private lemma finsupp_sum_eq_linear_combination {M : Type} [AddCommGroup M] [Module P.L M] (v : 𝓑.witt_polynomial_data_index_type ⊕ ι → M)
    (r : 𝓑.witt_polynomial_data_index_type ⊕ ι →₀ P.L) : (r.sum fun p c => c • v p) = Finsupp.linearCombination P.L v r :=
  (Finsupp.linearCombination_apply _ _).symm

private lemma kernel_minus_finite_sum_in_ideal [CharZero k] (hF : basis_properties_conjecture) (hG : prolongation_matrix_nonsingular) (𝒪 : ramification_filtration Y) (l : ι) :
    Y.kernel (.inr l) - ∑ j, transition_coefficient_heights_valuations_kahler P l j • Y.kernel (.inl j) ∈ 𝒪.O 𝒪.inf := by
  have h := 𝒪.kernel_sum_mem_iff (Finsupp.single (.inr l) 1 - ∑ j, Finsupp.single (.inl j) (transition_coefficient_heights_valuations_kahler P l j))
  rw [finsupp_sum_eq_linear_combination, finsupp_sum_eq_linear_combination] at h
  simp only [map_sub, map_sum, Finsupp.linearCombination_single, one_smul] at h
  exact h.2 (sub_eq_zero.mpr (expand_right_basis_element hF hG l).symm)

private lemma in_ideal_power (𝒪 : ramification_filtration Y) (l : ι) (n : ℕ) (i : ι) :
    Y.corrected_derivative l n i ∈ 𝒪.O (𝒪.pt (.inr i)) := by
  have hj : ∀ j, Y.kernel (.inl j) ∈ 𝒪.O (𝒪.pt (.inr i)) := fun j => kernel_in_neighborhood_of_other_point 𝒪 Sum.inl_ne_inr
  by_cases hl : l = i
  · subst hl
    set A := Y.kernel (.inr l) - (Y.uniformizer_x (.inr l))⁻¹ - ∑ j, transition_coefficient_heights_valuations_kahler P l j • Y.kernel (.inl j)
    have hA : (Y.pd (.inr l))^[n] A ∈ 𝒪.O (𝒪.pt (.inr l)) :=
      Function.Iterate.rec (· ∈ 𝒪.O (𝒪.pt (.inr l)))
        (sub_mem (𝒪.kernel_minus_inv_uniformizer _) (sum_mem fun j _ => Subalgebra.smul_mem _ (hj j) _))
        (fun g hg => 𝒪.upper_range_set_is_closed _ _ g hg) n
    have key : Y.corrected_derivative l n l = ((n.factorial : ℚ)⁻¹) • (Y.pd (.inr l))^[n] A := by
      have hs : Y.kernel (.inr l) - ∑ j, transition_coefficient_heights_valuations_kahler P l j • Y.kernel (.inl j) = A + (Y.uniformizer_x (.inr l))⁻¹ := by
        simp only [A]; abel
      simp only [ramification_data_heights_valuations_kahler.corrected_derivative, ↓reduceIte]
      unfold ramification_data_heights_valuations_kahler.derivative_element
      rw [hs, iterate_derivation_add, iterate_partial_deriv_inverse, smul_add, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul, add_sub_cancel_right]
    rw [key]
    exact subalgebra_closed_under_rational_scalar _ _ hA
  · have e : Y.corrected_derivative l n i = Y.derivative_element l n := by simp [ramification_data_heights_valuations_kahler.corrected_derivative, hl]
    rw [e]
    exact in_O _ l n (fun f hf => 𝒪.upper_range_set_is_closed _ _ f hf) (kernel_in_neighborhood_of_other_point 𝒪 (by simpa using hl)) hj

private lemma in_ideal_power_generic [CharZero k] (hF : basis_properties_conjecture) (hG : prolongation_matrix_nonsingular) (𝒪 : ramification_filtration Y) (l : ι) (n : ℕ)
    (v : 𝒪.Λ) (boolean_component_weight : v ∉ Set.range 𝒪.pt) : Y.derivative_element l n ∈ 𝒪.O v := by
  by_cases hinf : v = 𝒪.inf
  · subst hinf
    exact property_holds_for_iterated_element l n (p := (· ∈ 𝒪.O 𝒪.inf)) (fun f hf => 𝒪.upper_range_set_is_closed _ _ f hf)
      (fun q _ hg => subalgebra_closed_under_rational_scalar _ q hg) (kernel_minus_finite_sum_in_ideal hF hG 𝒪 l)
  · have hk : ∀ p, Y.kernel p ∈ 𝒪.O v := fun p => 𝒪.kernel_in_filtration p v (fun e => boolean_component_weight ⟨p, e.symm⟩) hinf
    exact in_O _ l n (fun f hf => 𝒪.upper_range_set_is_closed _ _ f hf) (hk _) (fun j => hk _)

private lemma zero_plus_coeff_in_ideal (𝒪 : ramification_filtration Y) (l : ι) (j : 𝓑.witt_polynomial_data_index_type) :
    Y.derivative_element l 0 + transition_coefficient_heights_valuations_kahler P l j • (Y.uniformizer_x (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  have e : Y.derivative_element l 0 + transition_coefficient_heights_valuations_kahler P l j • (Y.uniformizer_x (.inl j))⁻¹ = Y.kernel (.inr l) -
      ∑ j' ∈ univ.erase j, transition_coefficient_heights_valuations_kahler P l j' • Y.kernel (.inl j') -
      transition_coefficient_heights_valuations_kahler P l j • (Y.kernel (.inl j) - (Y.uniformizer_x (.inl j))⁻¹) := by
    simp only [ramification_data_heights_valuations_kahler.derivative_element, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero, id]
    rw [← add_sum_erase _ _ (mem_univ j), smul_sub]
    abel
  rw [e]
  refine sub_mem (sub_mem (kernel_in_neighborhood_of_other_point 𝒪 Sum.inr_ne_inl) (sum_mem fun j' hj' => Subalgebra.smul_mem _ ?_ _))
    (Subalgebra.smul_mem _ (𝒪.kernel_minus_inv_uniformizer _) _)
  exact kernel_in_neighborhood_of_other_point 𝒪 (by simpa using ne_of_mem_erase hj')

private lemma x_left_times_in_ideal (𝒪 : ramification_filtration Y) (l : ι) (n : ℕ) (j : 𝓑.witt_polynomial_data_index_type) :
    Y.uniformizer_x (.inl j) * Y.derivative_element l n ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  refine property_holds_for_iterated_element l n (p := fun g => Y.uniformizer_x (.inl j) * g ∈ 𝒪.O (𝒪.pt (.inl j))) (fun g hg => ?_)
    (fun q g hg => ?_) ?_
  · have e : Y.uniformizer_x (.inl j) * Y.pd (.inr l) g = Y.pd (.inr l) (Y.uniformizer_x (.inl j) * g) := by
      rw [Derivation.leibniz, pd_inl_inl_formula, smul_zero, add_zero, smul_eq_mul]
    rw [e]
    exact 𝒪.upper_range_set_is_closed _ _ _ hg
  · rw [mul_smul_comm]
    exact subalgebra_closed_under_rational_scalar _ q hg
  · rw [mul_sub, mul_sum]
    refine sub_mem (scaled_kernel_in_neighborhood 𝒪 _ _) (sum_mem fun j' _ => ?_)
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (scaled_kernel_in_neighborhood 𝒪 _ _) _

private lemma taylor_remainder_in_ideal_heights_valuations_kahler (𝒪 : ramification_filtration Y) (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : ∀ (m : ℕ) (F : Y.E), F ∈ 𝒪.O (𝒪.pt p) →
    (F - ∑ k ∈ range m, 𝒪.coeff p k F • Y.uniformizer_x p ^ k) / Y.uniformizer_x p ^ m ∈ 𝒪.O (𝒪.pt p)
  | 0, F, hF => by simpa using hF
  | m + 1, F, hF => by
    have kernel_nonzero := 𝒪.uniformizer_nonzero p
    set c := 𝒪.coeff p 0 F
    have hc : algebraMap P.L Y.E c ∈ 𝒪.O (𝒪.pt p) := Subalgebra.algebraMap_mem _ c
    have hFc : F - algebraMap P.L Y.E c ∈ 𝒪.O (𝒪.pt p) := sub_mem hF hc
    have hsub : (⟨_, hFc⟩ : 𝒪.O (𝒪.pt p)) = ⟨F, hF⟩ - algebraMap P.L _ c := Subtype.ext rfl
    have h_const_coeff_zero : PowerSeries.constantCoeff (𝒪.eval_exponential_tensor p ⟨_, hFc⟩) = 0 := by
      rw [hsub, map_sub, AlgHom.commutes, PowerSeries.algebraMap_apply, map_sub, PowerSeries.constantCoeff_C]
      simp [c, ramification_filtration.coeff, hF]
    set G := (F - algebraMap P.L Y.E c) / Y.uniformizer_x p
    have hG : G ∈ 𝒪.O (𝒪.pt p) := 𝒪.div_mem p ⟨_, hFc⟩ h_const_coeff_zero
    have hmul : (⟨G, hG⟩ : 𝒪.O (𝒪.pt p)) * ⟨_, 𝒪.y_in_ring_derivation_localization_and_maximal_ideal p⟩ = ⟨F, hF⟩ - algebraMap P.L _ c :=
      Subtype.ext (by simp [G, div_mul_cancel₀ _ kernel_nonzero])
    have hcoeff : ∀ k, 𝒪.coeff p k G = 𝒪.coeff p (k + 1) F := by
      intro k
      have h := congrArg (fun φ => PowerSeries.coeff (k + 1) φ) (congrArg (𝒪.eval_exponential_tensor p) hmul)
      simp only [map_mul, 𝒪.eval_exp_tensor, PowerSeries.coeff_succ_mul_X, map_sub, AlgHom.commutes,
        PowerSeries.algebraMap_apply, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, sub_zero] at h
      simp only [ramification_filtration.coeff, hG, hF, ↓reduceDIte]
      simpa using h
    have ih := taylor_remainder_in_ideal_heights_valuations_kahler 𝒪 p m G hG
    simp only [hcoeff] at ih
    have e : (F - ∑ k ∈ range (m + 1), 𝒪.coeff p k F • Y.uniformizer_x p ^ k) / Y.uniformizer_x p ^ (m + 1) =
        (G - ∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.uniformizer_x p ^ k) / Y.uniformizer_x p ^ m := by
      have hnum : F - (∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.uniformizer_x p ^ (k + 1) + algebraMap P.L Y.E c) =
          Y.uniformizer_x p * (G - ∑ k ∈ range m, 𝒪.coeff p (k + 1) F • Y.uniformizer_x p ^ k) := by
        rw [mul_sub, mul_sum]
        simp only [mul_smul_comm, ← pow_succ', G, mul_div_cancel₀ _ kernel_nonzero]
        abel
      rw [sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one, hnum, pow_succ', mul_div_mul_left _ _ kernel_nonzero]
    rw [e]
    exact ih

private lemma inverse_variable_expansion_in_ideal (𝒪 : ramification_filtration Y) (i : ι) (m : ℕ) (f : Y.E)
    (hf : Y.uniformizer_x (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) :
    f - ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.uniformizer_x (.inr i) ^ m * f) • (Y.uniformizer_x (.inr i))⁻¹ ^ (n + 1)
      ∈ 𝒪.O (𝒪.pt (.inr i)) := by
  have kernel_nonzero := 𝒪.uniformizer_nonzero (.inr i)
  have h := taylor_remainder_in_ideal_heights_valuations_kahler 𝒪 (.inr i) m _ hf
  set a := fun k => 𝒪.coeff (.inr i) k (Y.uniformizer_x (.inr i) ^ m * f)
  have e : ∑ n ∈ range m, a (m - 1 - n) • (Y.uniformizer_x (.inr i))⁻¹ ^ (n + 1) =
      ∑ k ∈ range m, a k • Y.uniformizer_x (.inr i) ^ k / Y.uniformizer_x (.inr i) ^ m := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k < m := mem_range.mp hk
    have h1 : m - 1 - (m - 1 - k) = k := by omega
    have h2 : m - 1 - k + 1 = m - k := by omega
    rw [h1, h2, smul_div_assoc, inv_pow, pow_sub₀ _ kernel_nonzero hk'.le]
    field_simp
  rw [e, ← sum_div, ← mul_div_cancel_left₀ f (pow_ne_zero m kernel_nonzero), ← sub_div]
  simpa [a] using h

private lemma partial_fraction_decomposition_heights_valuations_kahler [CharZero k] (hF : basis_properties_conjecture) (hG : prolongation_matrix_nonsingular) (𝒪 : ramification_filtration Y) (I : Finset ι) (m : ℕ)
    (f : Y.E) (boolean_component_weight : ∀ v, v ∉ Set.range 𝒪.pt → f ∈ 𝒪.O v)
    (hq : ∀ j, Y.uniformizer_x (.inl j) * f ∈ 𝒪.O (𝒪.pt (.inl j))) (hout : ∀ i ∉ I, f ∈ 𝒪.O (𝒪.pt (.inr i)))
    (opaque_X_property_from_group_data : ∀ i ∈ I, Y.uniformizer_x (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) : ∃ c : P.L, f = algebraMap P.L Y.E c +
      ∑ i ∈ I, ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.uniformizer_x (.inr i) ^ m * f) • Y.derivative_element i n := by
  set a : ι → ℕ → P.L := fun i n => 𝒪.coeff (.inr i) (m - 1 - n) (Y.uniformizer_x (.inr i) ^ m * f)
  set g := f - ∑ i ∈ I, ∑ n ∈ range m, a i n • Y.derivative_element i n with hg
  have degree_bound_eq_2 : ∀ i i' n, i' ≠ i → Y.derivative_element i' n ∈ 𝒪.O (𝒪.pt (.inr i)) := fun i i' n h => by
    have e : Y.corrected_derivative i' n i = Y.derivative_element i' n := by simp [ramification_data_heights_valuations_kahler.corrected_derivative, h]
    exact e ▸ in_ideal_power 𝒪 i' n i
  have hgx : ∀ i, g ∈ 𝒪.O (𝒪.pt (.inr i)) := by
    intro i
    by_cases hi : i ∈ I
    · have e : g = (f - ∑ n ∈ range m, a i n • (Y.uniformizer_x (.inr i))⁻¹ ^ (n + 1)) -
          ∑ n ∈ range m, a i n • Y.corrected_derivative i n i - ∑ i' ∈ I.erase i, ∑ n ∈ range m, a i' n • Y.derivative_element i' n := by
        rw [hg, ← add_sum_erase _ _ hi]
        simp only [ramification_data_heights_valuations_kahler.corrected_derivative, ↓reduceIte, smul_sub, sum_sub_distrib]
        abel
      rw [e]
      refine sub_mem (sub_mem (inverse_variable_expansion_in_ideal 𝒪 i m f (opaque_X_property_from_group_data i hi))
        (sum_mem fun n _ => Subalgebra.smul_mem _ (in_ideal_power 𝒪 i n i) _))
        (sum_mem fun i' hi' => sum_mem fun n _ => Subalgebra.smul_mem _ (degree_bound_eq_2 i i' n (ne_of_mem_erase hi')) _)
    · exact sub_mem (hout i hi) (sum_mem fun i' hi' => sum_mem fun n _ =>
        Subalgebra.smul_mem _ (degree_bound_eq_2 i i' n (fun e => hi (e ▸ hi'))) _)
  have coeff_eval_eq : ∀ v, v ∉ Set.range 𝒪.pt → g ∈ 𝒪.O v := fun v h =>
    sub_mem (boolean_component_weight v h) (sum_mem fun i _ => sum_mem fun n _ =>
      Subalgebra.smul_mem _ (in_ideal_power_generic hF hG 𝒪 i n v h) _)
  have hgq : ∀ j, Y.uniformizer_x (.inl j) * g ∈ 𝒪.O (𝒪.pt (.inl j)) := by
    intro j
    rw [hg, mul_sub, mul_sum]
    refine sub_mem (hq j) (sum_mem fun i _ => ?_)
    rw [mul_sum]
    refine sum_mem fun n _ => ?_
    rw [mul_smul_comm]
    exact Subalgebra.smul_mem _ (x_left_times_in_ideal 𝒪 i n j) _
  set r : 𝓑.witt_polynomial_data_index_type → P.L := fun j => 𝒪.coeff (.inl j) 0 (Y.uniformizer_x (.inl j) * g)
  set h := g - ∑ j, r j • Y.kernel (.inl j) with hh
  have hfin : ∀ l, l ≠ 𝒪.inf → h ∈ 𝒪.O l := by
    intro l hl
    by_cases hr : l ∈ Set.range 𝒪.pt
    · obtain ⟨p, rfl⟩ := hr
      cases p with
      | inr i => exact sub_mem (hgx i) (sum_mem fun j _ => Subalgebra.smul_mem _ (kernel_in_neighborhood_of_other_point 𝒪 Sum.inl_ne_inr) _)
      | inl j =>
        have h1 := taylor_remainder_in_ideal_heights_valuations_kahler 𝒪 (.inl j) 1 _ (hgq j)
        have e : h = (Y.uniformizer_x (.inl j) * g - ∑ k ∈ range 1, 𝒪.coeff (.inl j) k (Y.uniformizer_x (.inl j) * g) •
            Y.uniformizer_x (.inl j) ^ k) / Y.uniformizer_x (.inl j) ^ 1 - r j • (Y.kernel (.inl j) - (Y.uniformizer_x (.inl j))⁻¹) -
            ∑ j' ∈ univ.erase j, r j' • Y.kernel (.inl j') := by
          have kernel_nonzero := 𝒪.uniformizer_nonzero (.inl j)
          rw [hh, ← add_sum_erase _ _ (mem_univ j)]
          simp only [sum_range_one, pow_zero, pow_one, sub_div, mul_div_cancel_left₀ _ kernel_nonzero, smul_sub, r]
          rw [smul_div_assoc, one_div]
          abel
        rw [e]
        refine sub_mem (sub_mem h1 (Subalgebra.smul_mem _ (𝒪.kernel_minus_inv_uniformizer _) _)) (sum_mem fun j' hj' => ?_)
        exact Subalgebra.smul_mem _ (kernel_in_neighborhood_of_other_point 𝒪 (by simpa using ne_of_mem_erase hj')) _
    · exact sub_mem (coeff_eval_eq l hr) (sum_mem fun j _ =>
        Subalgebra.smul_mem _ (𝒪.kernel_in_filtration _ l (fun e => hr ⟨_, e.symm⟩) hl) _)
  have hinf : 𝒪.inf ∉ Set.range 𝒪.pt := fun ⟨p, hp⟩ => 𝒪.composed_vector_nonzero p hp
  have hlc : Finsupp.linearCombination P.L Y.kernel (∑ j, Finsupp.single (.inl j) (r j)) =
      ∑ j, r j • Y.kernel (.inl j) := by
    simp only [map_sum, Finsupp.linearCombination_single]
  obtain ⟨c, hc⟩ := 𝒪.inf_split (∑ j, Finsupp.single (.inl j) (r j)) h hfin
    (by rw [finsupp_sum_eq_linear_combination, hlc, hh, add_sub_cancel]; exact coeff_eval_eq _ hinf)
  have discrete_gaussian_lattice := (𝒪.kernel_sum_mem_iff (∑ j, Finsupp.single (.inl j) (r j))).1 (by
    rw [finsupp_sum_eq_linear_combination, hlc]
    have e : ∑ j, r j • Y.kernel (.inl j) = g - algebraMap P.L Y.E c := by rw [hc, hh]; abel
    rw [e]
    exact sub_mem (coeff_eval_eq _ hinf) (Subalgebra.algebraMap_mem _ c))
  rw [finsupp_sum_eq_linear_combination] at discrete_gaussian_lattice
  simp only [map_sum, Finsupp.linearCombination_single] at discrete_gaussian_lattice
  have hr0 : r = 0 := by
    have hM : Matrix.vecMul r (Matrix.of fun j b => one_point_coords P (.inl j) b) = 0 := by
      funext b
      have := congrFun discrete_gaussian_lattice b
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
    have h2 := congrArg (fun w => Matrix.vecMul w (Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹) hM
    simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h2
    rwa [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (matrix_det_nonzero_nonarchimedean_height_estimates_2 hF hG)), Matrix.vecMul_one] at h2
  refine ⟨c, ?_⟩
  have alg_elem_in_bot_over_alg_closed : g = algebraMap P.L Y.E c := by
    rw [hc, hh, hr0]
    simp
  rw [← alg_elem_in_bot_over_alg_closed, hg]
  abel

theorem implication_chain_to_valuation_decomposition : implication_chain_to_heights_valuations_kahler_2 := by
  intro hF hG k K _ _ _ _ 𝓑 ι _ P Y 𝒪
  exact ⟨fun l n i => in_ideal_power 𝒪 l n i, fun l n v boolean_component_weight => in_ideal_power_generic hF hG 𝒪 l n v boolean_component_weight,
    fun l j => zero_plus_coeff_in_ideal 𝒪 l j, partial_fraction_decomposition_heights_valuations_kahler hF hG 𝒪⟩

end valuation_height_bounds_4.heights_valuations_kahler
