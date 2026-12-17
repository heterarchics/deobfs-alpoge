import Proofs.place_product_bounds
import Proofs.strengthened_approximation

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem mulHeight_eq_height_mulHeight {n : ℕ} (x : Fin n → F) (hx : x ≠ 0) :
    height_product_height_and_lattice_definitions x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem det_vanishing_height_bound {q N : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (hB : ∀ f, (B f).det ≠ 0) (y : Fin (N - 1) → Fin N → 𝓞 F)
    (hy : LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F))) (f : Fin q) (i : Fin N)
    (hfi : ∀ b, matrix_row_vector_product B f i (fun j => ((y b j : 𝓞 F) : F)) = 0) (ξ : Fin N → F) (hξ : ξ ≠ 0)
    (h_intro_21 : ∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) : degree_weight_finsupp ξ ≤ Real.log (max_house_of_matrix_entries B) := by
  classical
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have one_le_h := matrix_height_ge_one B
  let r : Fin N → F := fun j => ((B f i j : 𝓞 F) : F)
  have hr0 : r ≠ 0 := by
    intro h
    apply hB f
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    have h' := congrFun h j
    simpa [r] using h'
  let Y : Matrix (Fin (N - 1)) (Fin N) F := Matrix.of fun b j => ((y b j : 𝓞 F) : F)
  have h_deformation : Module.finrank F (Submodule.span F (Set.range fun b i => ((y b i : 𝓞 F) : F))) =
      N - 1 := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  have hrank : Module.finrank F (LinearMap.range Y.mulVecLin) = N - 1 := by
    show Y.rank = N - 1
    rw [Matrix.rank_eq_finrank_span_row]
    exact h_deformation
  have existence_of_differentiable_determinant_function : Module.finrank F (LinearMap.ker Y.mulVecLin) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
    rw [hrank, Module.finrank_fin_fun] at h1
    omega
  have hmem : ∀ z : Fin N → F, (∀ b, z ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
      z ∈ LinearMap.ker Y.mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker]
    funext b
    show (fun j => Y b j) ⬝ᵥ z = 0
    rw [dotProduct_comm]
    exact hz b
  have hrmem : r ∈ LinearMap.ker Y.mulVecLin := hmem r fun b => hfi b
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (⟨r, hrmem⟩ : LinearMap.ker Y.mulVecLin)
    (fun h => hr0 (by simpa using congrArg Subtype.val h))).1 existence_of_differentiable_determinant_function ⟨ξ, hmem ξ h_intro_21⟩
  have h_in_base_range : ξ = s • r := by simpa using (congrArg Subtype.val hs).symm
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hξ (by simpa using h_in_base_range)
  have moller_character_formula : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_sup_norm_bound : ∀ w : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w r ≤ max_house_of_matrix_entries B := fun w =>
    ciSup_le fun j => (infinite_place_le_house_height_and_lattice_definitions w _).trans (matrix_entry_place_bound B f i j)
  have h_sup_norm_nonneg : ∀ w : InfinitePlace F, 0 ≤ infinite_place_sup_norm_height_and_lattice_definitions w r := fun w =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (AbsoluteValue.nonneg w.1 _)
  have sup_norm_le_one : ∀ v : FinitePlace F, finite_place_sup_norm v r ≤ 1 := fun v =>
    ciSup_le fun j => finite_place_le_one_height_and_lattice_definitions v (B f i j)
  have h_sup_norm_nonneg_2 : ∀ v : FinitePlace F, 0 ≤ finite_place_sup_norm v r := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (apply_nonneg _ _)
  have hinf : ∏ w : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w r ^ w.mult ≤ max_house_of_matrix_entries B ^ Module.finrank ℚ F := by
    calc ∏ w : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w r ^ w.mult ≤ ∏ w : InfinitePlace F, max_house_of_matrix_entries B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (h_sup_norm_nonneg w) _)
            (fun w _ => pow_le_pow_left₀ (h_sup_norm_nonneg w) (h_sup_norm_bound w) _)
      _ = max_house_of_matrix_entries B ^ Module.finrank ℚ F := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hrel : height_product_height_and_lattice_definitions r ≤ max_house_of_matrix_entries B ^ Module.finrank ℚ F := by
    unfold height_product_height_and_lattice_definitions
    calc (∏ w : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w r ^ w.mult) * ∏ᶠ v : FinitePlace F, finite_place_sup_norm v r
        ≤ max_house_of_matrix_entries B ^ Module.finrank ℚ F * 1 :=
          mul_le_mul hinf (finprod_le_one_height_bounds_valuations h_sup_norm_nonneg_2 sup_norm_le_one)
            (finprod_nonneg fun v => h_sup_norm_nonneg_2 v) (pow_nonneg (by linarith) _)
      _ = max_house_of_matrix_entries B ^ Module.finrank ℚ F := mul_one _
  have hpos : 0 < height_product_height_and_lattice_definitions r := by
    rw [mulHeight_eq_height_mulHeight r hr0]
    exact Height.mulHeight_pos r
  rw [h_in_base_range]
  unfold degree_weight_finsupp
  rw [mulHeight_eq_height_mulHeight _ (smul_ne_zero hs0 hr0),
      Height.mulHeight_smul_eq_mulHeight _ hs0,
    ← mulHeight_eq_height_mulHeight r hr0, div_le_iff₀ moller_character_formula]
  calc Real.log (height_product_height_and_lattice_definitions r) ≤ Real.log (max_house_of_matrix_entries B ^ Module.finrank ℚ F) := Real.log_le_log hpos hrel
    _ = Real.log (max_house_of_matrix_entries B) * Module.finrank ℚ F := by rw [Real.log_pow]; ring

theorem finset_sum_update_swap {ι κ M : Type*} [DecidableEq ι] [Fintype κ] [AddCommMonoid M]
    (s : Finset ι) (G : ι → ℕ → M) (a : ι → κ → ℕ) {v : ι} (boolean_component_weight : v ∈ s) (r : κ → ℕ) :
    ∑ x ∈ s, G x (∑ j, Function.update a v r x j) + G v (∑ j, a v j) =
      ∑ x ∈ s, G x (∑ j, a x j) + G v (∑ j, r j) := by
  have h1 := Finset.add_sum_erase s (fun x => G x (∑ j, Function.update a v r x j)) boolean_component_weight
  have h2 := Finset.add_sum_erase s (fun x => G x (∑ j, a x j)) boolean_component_weight
  have h3 : ∑ x ∈ s.erase v, G x (∑ j, Function.update a v r x j) =
      ∑ x ∈ s.erase v, G x (∑ j, a x j) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [Function.update_self] at h1
  rw [← h1, h3, ← h2]
  abel

theorem update_decrement_sum_identity {κ : Type*} [DecidableEq κ] [Fintype κ] (e : κ → ℕ) {i : κ}
    (hi : e i ≠ 0) : ∑ j, Function.update e i (e i - 1) j + 1 = ∑ j, e j := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update e i (e i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
  have h3 : ∑ x ∈ Finset.univ.erase i, Function.update e i (e i - 1) x =
      ∑ x ∈ Finset.univ.erase i, e x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [Function.update_self] at h1
  omega

theorem strengthened_implies_base_approximation : strengthened_implies_base := by
  classical
  intro good_element_condition_valuation_integrality_spectral_2 hR N q d t u hN K _ _ hd B hB T h_infinite_place main_upper_bound_expression y hy c a J hc1 hw boolean_component_weight hvol left_kernel_of_one_minus_eps h_case ξ hξ h_intro_21
  replace h_case := PLift.up h_case
  have moller_column_decomposition : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have d_ge_one : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have h_n_ge_two : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have one_le_h := matrix_height_ge_one B
  have hℓ : 0 ≤ Real.log (max_house_of_matrix_entries B) := Real.log_nonneg one_le_h
  have hdisc : 0 ≤ Real.log |(discr K : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have height_bound_with_discriminant_height_and_lattice_definitions : 1 + Real.log (max_house_of_matrix_entries B) ≤ discriminant_log_bound_height_and_lattice_definitions_3 B := by unfold discriminant_log_bound_height_and_lattice_definitions_3; linarith
  have h_height_error_eq : ((good_element_condition_valuation_integrality_spectral_2 N q d t u : ℝ) + ((u : ℝ) + 1) + 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) * discriminant_log_bound_height_and_lattice_definitions_3
      B ≤ J := by
    have h := left_kernel_of_one_minus_eps
    simp only [shifted_bound_function_height_and_lattice_definitions] at h
    push_cast at h
    linarith
  have valuation_nonneg : (0 : ℝ) ≤ good_element_condition_valuation_integrality_spectral_2 N q d t u := Nat.cast_nonneg _
  have h_nonneg_3 : 0 ≤ discriminant_log_bound_height_and_lattice_definitions_3 B := by linarith
  have h_support_ne_univ : ((u : ℝ) + 1) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ J := by
    nlinarith [mul_nonneg valuation_nonneg h_nonneg_3, mul_nonneg
        (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) h_nonneg_3]
  have lattice_approx_bound : 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ J := by
    nlinarith [mul_nonneg valuation_nonneg h_nonneg_3, mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) h_nonneg_3]
  have h_disc_bound : (good_element_condition_valuation_integrality_spectral_2 N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ J := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) h_nonneg_3,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) h_nonneg_3]
  have hu1 : (1 : ℝ) ≤ (u : ℝ) + 1 := by linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  have h_pos_2 : 0 < J := by
    nlinarith [mul_le_mul hu1 (by linarith : (1 : ℝ) ≤ discriminant_log_bound_height_and_lattice_definitions_3 B) zero_le_one (by linarith)]
  by_cases total_coeff_degree : ∃ f i, ∀ b, matrix_row_vector_product B f i (fun j => ((y b j : 𝓞 K) : K)) = 0
  · obtain ⟨f, i, hfi⟩ := total_coeff_degree
    have key := det_vanishing_height_bound hN B hB y hy f i hfi ξ hξ h_intro_21
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1),
      mul_le_mul_of_nonneg_right (by linarith : Real.log (max_house_of_matrix_entries B) ≤ discriminant_log_bound_height_and_lattice_definitions_3 B)
        (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
  push_neg at total_coeff_degree
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = auxiliary_bound_N_H_d N d (max_house_of_matrix_entries B) := ⟨_, rfl⟩
  have h_q_plus_one_bound : 1 ≤ Q := hQ ▸ bounding_constant_at_least_one (by omega) d one_le_h
  have hq_exists : Q ^ d ≤ Real.exp J := by
    rw [hQ]
    refine (exponential_bound_on_counting_function hN moller_column_decomposition one_le_h).trans (Real.exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left height_bound_with_discriminant_height_and_lattice_definitions (by
        positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2)]
  have hconj : ∀ (w : InfinitePlace K) (g : Fin q) (i : Fin N) (b : Fin (N - 1)),
      w (matrix_row_vector_product B g i (fun j => ((y b j : 𝓞 K) : K))) ≤ Q * Real.exp J := by
    intro w g i b
    rw [hQ]
    exact linear_form_bound_via_invertible_matrix B (h_infinite_place w) (hB (h_infinite_place w)) hd w _ (Real.exp_pos J).le
      (fun i' => (hw w i' b).trans (Real.exp_le_exp.2 (mul_le_of_le_one_left h_pos_2.le (hc1 w i'))))
      g i
  have hR1 : 1 ≤ Q * Real.exp J := one_le_mul_of_one_le_of_one_le h_q_plus_one_bound (Real.one_le_exp h_pos_2.le)
  have h_has_fderiv : (Q * Real.exp J) ^ d ≤ Real.exp (((d : ℝ) + 1) * J) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc Q ^ d * Real.exp (d * J) ≤ Real.exp J * Real.exp (d * J) :=
          mul_le_mul_of_nonneg_right hq_exists (Real.exp_pos _).le
      _ = Real.exp (((d : ℝ) + 1) * J) := by rw [← Real.exp_add]; congr 1; ring
  have norm_inv_two_complex_le_one : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i := by
    intro w i
    by_contra hlt
    push_neg at hlt
    obtain ⟨b, hb⟩ := total_coeff_degree (h_infinite_place w) i
    obtain ⟨sig_pair_from_fin3, hxo⟩ := matrix_vector_image_in_ring_of_integers B (h_infinite_place w) i (y b)
    have x_ne_zero_x : sig_pair_from_fin3 ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hc0 : c w i ≤ 0 := by
      have : (0 : ℝ) ≤ 2 * d * N := by positivity
      linarith
    have h_extra_2 : c w i * J ≤ 0 := by nlinarith
    have hwx : w (sig_pair_from_fin3 : K) ≤ Real.exp (c w i * J) := by rw [hxo]; exact hw w i b
    have h_w_le_one : w (sig_pair_from_fin3 : K) ≤ 1 := hwx.trans (Real.exp_le_one_iff.2 h_extra_2)
    have h1 := infinite_place_bound_with_degree sig_pair_from_fin3 x_ne_zero_x hd hR1
        (fun w' => by rw [hxo]; exact hconj w' (h_infinite_place w) i b)
      w h_w_le_one
    have h2 : (1 : ℝ) ≤ Real.exp (c w i * J + ((d : ℝ) + 1) * J) := by
      rw [Real.exp_add]
      exact h1.trans (mul_le_mul hwx h_has_fderiv (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
    have h3 : 0 ≤ c w i * J + ((d : ℝ) + 1) * J := Real.one_le_exp_iff.1 h2
    have term_vblmqd : (d : ℝ) + 1 ≤ 2 * d * N := by
      nlinarith [mul_le_mul_of_nonneg_left h_n_ge_two (by linarith : (0 : ℝ) ≤ d)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -(2 * (d : ℝ) * N) - c w i) h_pos_2,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (d : ℝ) * N - ((d : ℝ) + 1)) h_pos_2.le]
  have hex : ∃ n, ∃ a' : FinitePlace K → Fin N → ℕ, (∀ v i, a' v i ≤ a v i) ∧
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finite_place_log_sum_minus_one T a' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) ∧ ∑ v ∈ T, ∑ i, a' v i = n :=
    ⟨_, a, fun _ _ => le_rfl, hvol, rfl⟩
  obtain ⟨a', h_spec, h_lub_eq_eval, h_sum_bound_5⟩ := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ a'' : FinitePlace K → Fin N → ℕ, (∀ v i, a'' v i ≤ a v i) →
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finite_place_log_sum_minus_one T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) → ∑ v ∈ T, ∑ i, a' v i ≤ ∑ v ∈ T, ∑ i, a'' v i := by
    intro a'' h1 h2
    rw [h_sum_bound_5]
    exact Nat.find_min' hex ⟨a'', h1, h2, rfl⟩
  have v_le_bound_expr : ∀ v ∈ T, 2 ≤ ∑ i, a' v i → finite_place_log_sum_minus_one T a' <
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J + (d : ℝ) * J / ((t : ℝ) + 1) +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro v h_intro_20 h2
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨r, hr⟩ : ∃ r : Fin N → ℕ, r = Function.update (a' v) i (a' v i - 1) := ⟨_, rfl⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : FinitePlace K → Fin N → ℕ, a'' = Function.update a' v r :=
      ⟨_, rfl⟩
    have height_bound_bilinear : ∑ j, r j + 1 = ∑ j, a' v j := by rw [hr]; exact update_decrement_sum_identity _ hi
    have h_erase_last_prop : ∀ x j, a'' x j ≤ a x j := by
      intro x j
      rw [ha'']
      by_cases hx : x = v
      · subst hx
        rw [Function.update_self, hr]
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact (Nat.sub_le _ _).trans (h_spec _ _)
        · rw [Function.update_of_ne hj]
          exact h_spec _ _
      · rw [Function.update_of_ne hx]
        exact h_spec x j
    have sum_shift_eq : ∑ x ∈ T, ∑ j, a'' x j + 1 = ∑ x ∈ T, ∑ j, a' x j := by
      have h := finset_sum_update_swap T (fun _ n => n) a' h_intro_20 r
      rw [← ha''] at h
      omega
    have h_extra_10 : finite_place_log_sum_minus_one T a'' + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
        finite_place_log_sum_minus_one T a' := by
      have h := finset_sum_update_swap T
        (fun x n => (((n - 1 : ℕ) : ℝ)) * Real.log (Ideal.absNorm x.maximalIdeal.asIdeal)) a' h_intro_20 r
      rw [← ha''] at h
      have hc : (∑ j, a' v j) - 1 = ((∑ j, r j) - 1) + 1 := by omega
      rw [hc] at h
      push_cast at h
      unfold finite_place_log_sum_minus_one
      linear_combination h
    have hnot : ¬ ((∑ w : InfinitePlace K, ∑ i : Fin N,
        (w.mult : ℝ) * c w i) * J - finite_place_log_sum_minus_one T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1))) := by
      intro hV
      have := exists_orthogonal_nilpotent_element a'' h_erase_last_prop hV
      omega
    push_neg at hnot
    linarith
  obtain ⟨T', hT'⟩ : ∃ T' : Finset (FinitePlace K), T' = T.filter (fun v => 2 ≤ ∑ i, a' v i) :=
    ⟨_, rfl⟩
  have exists_inr_ne_zero : ∀ v, v ∈ T' ↔ v ∈ T ∧ 2 ≤ ∑ i, a' v i := fun v => by rw [hT', Finset.mem_filter]
  have finite_place_log_sum_eq : finite_place_log_sum_minus_one T' a' = finite_place_log_sum_minus_one T a' := by
    rw [hT']
    unfold finite_place_log_sum_minus_one
    refine Finset.sum_filter_of_ne fun v _ boolean_component_weight => ?_
    by_contra h
    push_neg at h
    apply boolean_component_weight
    have h0 : (∑ i, a' v i) - 1 = 0 := by omega
    simp [h0]
  have norm_times_unit : ∀ v : FinitePlace K, (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have log_bound_2 : ∀ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J := by
    intro v hvm
    obtain ⟨h_intro_20, h2⟩ := (exists_inr_ne_zero v).1 hvm
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨b, hb⟩ := total_coeff_degree (main_upper_bound_expression v) i
    obtain ⟨sig_pair_from_fin3, hxo⟩ := matrix_vector_image_in_ring_of_integers B (main_upper_bound_expression v) i (y b)
    have x_ne_zero_x : sig_pair_from_fin3 ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have h_pos_n : (0 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by linarith [norm_times_unit v]
    have hai : a v i ≠ 0 := by have := h_spec v i; omega
    have hvx : v (sig_pair_from_fin3 : K) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ := by
      rw [hxo]
      exact (boolean_component_weight v h_intro_20 i b).trans (inv_anti₀ h_pos_n (le_self_pow₀ (norm_times_unit v) hai))
    have h1 := finite_place_bound_with_degree sig_pair_from_fin3 x_ne_zero_x hd (by linarith : (0 : ℝ) ≤ Q * Real.exp J)
      (fun w' => by rw [hxo]; exact hconj w' (main_upper_bound_expression v) i b) v
    have h3 : 1 ≤ Real.exp (((d : ℝ) + 1) * J) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ :=
      h1.trans (mul_le_mul h_has_fderiv hvx (apply_nonneg _ _) (Real.exp_pos _).le)
    have h4 : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ Real.exp (((d : ℝ) + 1) * J) := by
      have h5 := mul_le_mul_of_nonneg_right h3 h_pos_n.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ h_pos_n.ne', mul_one] at h5
    exact (Real.log_le_iff_le_exp h_pos_n).2 h4
  have height_sum_bound_4 : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) ≤ d * N := by
    calc (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i)
        ≤ ∑ w : InfinitePlace K, ∑ _i : Fin N, (w.mult : ℝ) * 1 :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hc1 w i) (Nat.cast_nonneg _)
      _ = ∑ w : InfinitePlace K, (N : ℝ) * (w.mult : ℝ) := Finset.sum_congr rfl fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = d * N := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
          ring
  have horder : finite_place_log_sum_height_and_lattice_definitions T' a' ≤ 6 * (d : ℝ) * N * J := by
    have h_log_sum_bound : finite_place_log_sum_height_and_lattice_definitions T' a' ≤ 2 * finite_place_log_sum_minus_one T' a' := by
      unfold finite_place_log_sum_height_and_lattice_definitions finite_place_log_sum_minus_one
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v boolean_component_weight => ?_
      have h2 := ((exists_inr_ne_zero v).1 boolean_component_weight).2
      have hL := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
      obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, a' v i := ⟨_, rfl⟩
      rw [← hs] at h2 ⊢
      have pfaffian_as_determinant_of_submatrix : (2 : ℝ) ≤ s := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      calc (s : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
          2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) -
            ((s : ℝ) - 2) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by ring
        _ ≤ 2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) :=
          sub_le_self _ (mul_nonneg (by linarith) hL)
    by_cases h_pair_data_map_eq : T'.Nonempty
    · obtain ⟨v, boolean_component_weight⟩ := h_pair_data_map_eq
      obtain ⟨h_intro_20, h2⟩ := (exists_inr_ne_zero v).1 boolean_component_weight
      have hk := v_le_bound_expr v h_intro_20 h2
      have h_fderiv_dot := log_bound_2 v boolean_component_weight
      have hdt : (d : ℝ) * J / ((t : ℝ) + 1) ≤ d * J :=
        div_le_self (mul_nonneg (Nat.cast_nonneg _) h_pos_2.le)
          (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
      have h_extra_2 := mul_le_mul_of_nonneg_right height_sum_bound_4 h_pos_2.le
      have e1 : 2 * (d : ℝ) * J ≤ d * N * J := by
        calc 2 * (d : ℝ) * J = (d * J) * 2 := by ring
          _ ≤ (d * J) * N := mul_le_mul_of_nonneg_left h_n_ge_two
              (mul_nonneg (Nat.cast_nonneg _) h_pos_2.le)
          _ = d * N * J := by ring
      have e2 : J ≤ (d : ℝ) * J := by
        calc J = 1 * J := by ring
          _ ≤ d * J := mul_le_mul_of_nonneg_right d_ge_one h_pos_2.le
      have eval_rename_sum_inr_eq_aeval_map : 0 ≤ (d : ℝ) * N * J := mul_nonneg (by positivity) h_pos_2.le
      rw [finite_place_log_sum_eq] at h_log_sum_bound
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at h_pair_data_map_eq
      rw [h_pair_data_map_eq]
      simp only [finite_place_log_sum_height_and_lattice_definitions, Finset.sum_empty]
      exact mul_nonneg (by positivity) h_pos_2.le
  have hv' : ∀ v ∈ T', ∀ i b, v (matrix_row_vector_product B (main_upper_bound_expression v) i fun j => ((y b j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v i)⁻¹ := by
    intro v hvm i b
    have h_intro_20 := ((exists_inr_ne_zero v).1 hvm).1
    exact (boolean_component_weight v h_intro_20 i b).trans
      (inv_anti₀ (pow_pos (by linarith [norm_times_unit v]) _) (pow_le_pow_right₀ (norm_times_unit v) (h_spec v i)))
  have h_sum_bound_7 : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finite_place_log_sum_minus_one T' a' ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) := by rw [finite_place_log_sum_eq]; exact h_lub_eq_eval
  have hsub : Real.log (product_abs_norms_finite_places T') ≤ Real.log (product_abs_norms_finite_places T) := by
    have e : ∀ S : Finset (FinitePlace K), Real.log (product_abs_norms_finite_places S) = _ := fun S =>
      Real.log_prod fun v _ => (one_pos.trans_le (norm_times_unit v)).ne'
    rw [e, e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v boolean_component_weight => ((exists_inr_ne_zero v).1 boolean_component_weight).1) fun v _ _ =>
        Real.log_nonneg (norm_times_unit v)
  exact hR N q d t u hN K hd B hB T' h_infinite_place main_upper_bound_expression y hy c a' J hc1 norm_inv_two_complex_le_one total_coeff_degree
    (fun v boolean_component_weight => ((exists_inr_ne_zero v).1 boolean_component_weight).2) log_bound_2 horder hw hv' h_sum_bound_7 h_disc_bound
    (le_trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)) h_case.down) ξ hξ h_intro_21

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
