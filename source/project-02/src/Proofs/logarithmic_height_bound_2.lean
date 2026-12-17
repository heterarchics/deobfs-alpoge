module
public import Proofs.minpoly_height_transfer
public import Proofs.determinant_log_bounds
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.weighted_family
open NumberField Module Matrix bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup.weighted_family bounded_height_framework.V.adelic_transcendence_setup.weighted_family.place_determinant_log_bounds

namespace factorial_height_estimate

theorem sum_log_terms_bounded {G G' : ℕ → ℕ} (hG : Lift G G') (n N M : ℕ) (hN : 0 < N) :
    Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Real.log N ≤ G' (n + N + M) := by
  have h := hG.1
  set b := n + N + M
  have h0 : ∀ x, x ≤ b → x ≤ G^[0] b := fun x hx => by simpa using hx
  have hn := h0 n (by omega)
  have hN' := h0 N (by omega)
  have hM := h0 M (by omega)
  have h1 := h0 1 (by omega)
  have hfac : n.factorial ≤ G^[3] b := h.up (h.factorial_leq_growth hn) (by norm_num)
  have hMN : (M + 1) * N ≤ G^[2] b := h.entropy_subadditive (h.c_plus_8_le_C hM h1) (h.up hN' (by norm_num))
  have h_entropy_subadditive : n * ((M + 1) * N) ≤ G^[3] b := h.entropy_subadditive (h.up hn (by norm_num)) hMN
  have hnN : n * N ≤ G^[3] b := h.up (h.entropy_subadditive hn hN') (by norm_num)
  have h4 : n.factorial + n * ((M + 1) * N) ≤ G^[4] b := h.c_plus_8_le_C hfac h_entropy_subadditive
  have h5 : n.factorial + n * ((M + 1) * N) + n * N ≤ G^[5] b := h.c_plus_8_le_C h4 (h.up hnN (by norm_num))
  have hsum : n.factorial + n * ((M + 1) * N) + n * N ≤ G' b := hG.le h5 (by norm_num)
  have l1 : Real.log n.factorial ≤ n.factorial := Real.log_le_self (Nat.cast_nonneg _)
  have q_times_H1_times_exp_le_H1_pi : Real.log ((M + 1) * N : ℕ) ≤ ((M + 1) * N : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
  have H1_pi_plus_terms_le_exp_T : Real.log N ≤ N := Real.log_le_self (Nat.cast_nonneg _)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hcast : (n.factorial : ℝ) + n * (((M + 1) * N : ℕ) : ℝ) + n * N ≤ G' b := by exact_mod_cast hsum
  linarith [mul_le_mul_of_nonneg_left q_times_H1_times_exp_le_H1_pi quadratic_form_real_part_nonnegativity, mul_le_mul_of_nonneg_left H1_pi_plus_terms_le_exp_T quadratic_form_real_part_nonnegativity]

open place_determinant_log_bounds Classical in
theorem height_inequality_under_product (nonempty_extension_existence_valuation_ideal_multiplicative_properties : finite_place_evaluation) (rankOne : nonarchimedean_bounds) (n N : ℕ) {F B Φ : Type} [Field F] [NumberField F]
    [Fintype B] [Fintype Φ] (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ)
    (m : Φ → Fin n → ℚ) (E : Finset Nat.Primes) (Λ : ℝ) (hN : 0 < N) (hc : c ≠ 0)
    (h_exp_nilpotent : ∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) (hf : ∀ φ, f φ ≠ 0)
    (h_nonneg_13 : ∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) (degree_bound_eq_2 : small_element_factorization E Λ f m)
    (exp_nilpotent_intertiner : ∀ β k, compatible_extension N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F))
    (a : InfinitePlace F → B) (b : FinitePlace F → B) :
    bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2 j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ +
      (Real.log n.factorial + n * Real.log ((Fintype.card Φ + 1) * N : ℕ) + n * Real.log N)) := by
  set M := Fintype.card Φ
  have hΦ : Fintype.card Φ ≤ M := le_rfl
  obtain ⟨h_perturbation, embed_torsion, hw, hD⟩ := nonempty_extension_existence_valuation_ideal_multiplicative_properties F
  obtain ⟨h_comp_decomp, h_second_component_4⟩ := degree_bound_eq_2
  simp only [compatible_extension] at exp_nilpotent_intertiner
  have det_bound_divisibility : ∀ β, (ℓ β).det = c * j β := fun β => ((h_exp_nilpotent β).2.2).symm
  have h_scalar_det_zero : ∀ β, (ℓ β).det ≠ 0 := fun β => by
    rw [det_bound_divisibility]
    exact mul_ne_zero hc (h_exp_nilpotent β).1
  have valuation_bound_submodule_2 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hfin : (Function.mulSupport (fun w : FinitePlace F => w c) ∪
      Function.mulSupport (fun w : FinitePlace F => w (N : F)) ∪
      ⋃ β, (Function.mulSupport (fun w : FinitePlace F => w (j β)) ∪
        ⋃ k, Function.mulSupport (fun w : FinitePlace F => w (u β k)))).Finite :=
    ((FinitePlace.hasFiniteMulSupport hc).union (FinitePlace.hasFiniteMulSupport valuation_bound_submodule_2)).union
      (Set.finite_iUnion fun β => (FinitePlace.hasFiniteMulSupport (h_exp_nilpotent β).1).union
        (Set.finite_iUnion fun k => FinitePlace.hasFiniteMulSupport ((h_exp_nilpotent β).2.1 k)))
  have hout : ∀ w, w ∉ hfin.toFinset → w c = 1 ∧ w (N : F) = 1 ∧ ∀ β, w (j β) = 1 ∧ ∀ k, w (u β k) = 1 := by
    intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or,
      not_exists, not_not] at hw
    exact ⟨hw.1.1, hw.1.2, fun β => ⟨(hw.2 β).1, (hw.2 β).2⟩⟩
  unfold bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?sub]
  case sub =>
    intro w hw
    by_contra w_in_s
    obtain ⟨_, _, hj⟩ := hout w w_in_s
    apply hw
    simp [(hj (b w)).1, (hj (b w)).2]
  have hinf : ∀ v : InfinitePlace F, Real.log (v (ℓ (a v)).det) ≤
      Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ := by
    intro v
    have h1 := infinite_place_det_bound n N M hΦ v (ℓ (a v)) m Λ h_comp_decomp fun k => (exp_nilpotent_intertiner (a v) k).1 v
    have hpos : 0 < v (ℓ (a v)).det := InfinitePlace.pos_iff.mpr (h_scalar_det_zero _)
    have hMN : (0 : ℝ) < ((M + 1) * N : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos M) hN
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_mul hfac.ne' (by positivity), Real.log_pow, Real.log_mul hMN.ne' (Real.exp_pos Λ).ne',
      Real.log_exp] at h2
    linarith
  refine le_trans (add_le_add (Finset.sum_le_sum (g := fun v : InfinitePlace F => (v.mult : ℝ) *
      (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c))) fun v _ => ?_)
    (Finset.sum_le_sum (g := fun w : FinitePlace F => -Real.log (w c) - n * Real.log (w (N : F)) +
      (if h_perturbation w ∉ E then embed_torsion w * Real.log (h_perturbation w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))
      fun w _ => ?_)) ?_
  · have frame_derivative_formula : Real.log (v (j (a v))) = Real.log (v (ℓ (a v)).det) - Real.log (v c) := by
      rw [det_bound_divisibility, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr hc).ne'
        (InfinitePlace.pos_iff.mpr (h_exp_nilpotent _).1).ne']
      ring
    rw [frame_derivative_formula]
    exact mul_le_mul_of_nonneg_left (by linarith [hinf v]) (Nat.cast_nonneg _)
  · obtain ⟨h_exp_pos, complex_sign_to_zmod2, hnorm, hlt⟩ := hw w
    obtain ⟨ρ, jacobian_criterion_eq_ghost, hρ, hm⟩ := h_second_component_4 (h_perturbation w)
    have hj : Real.log (w (j (b w))) = Real.log (w (ℓ (b w)).det) - Real.log (w c) := by
      rw [det_bound_divisibility, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr hc).ne'
        (FinitePlace.pos_iff.mpr (h_exp_nilpotent _).1).ne']
      ring
    have h_beta_nat_multiple : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
    rw [hj]
    split_ifs with hu h_q_exists_10 h_q_exists_10
    · have key := finite_place_det_log_bound_padic rankOne n N hN w (h_perturbation w) (embed_torsion w) h_exp_pos complex_sign_to_zmod2 hnorm hlt E (h_nonneg_13 _) f hf m ρ jacobian_criterion_eq_ghost hρ hm
        (ℓ (b w)) (u (b w)) (h_scalar_det_zero _) (fun k => (exp_nilpotent_intertiner (b w) k).2 w) _ h_beta_nat_multiple fun _ => rfl
      linarith [key.1 h_q_exists_10]
    · have key := finite_place_det_log_bound_padic rankOne n N hN w (h_perturbation w) (embed_torsion w) h_exp_pos complex_sign_to_zmod2 hnorm hlt E (h_nonneg_13 _) f hf m ρ jacobian_criterion_eq_ghost hρ hm
        (ℓ (b w)) (u (b w)) (h_scalar_det_zero _) (fun k => (exp_nilpotent_intertiner (b w) k).2 w) _ h_beta_nat_multiple fun _ => rfl
      linarith [key.2 h_q_exists_10]
    · have key := finite_place_det_log_bound_padic rankOne n N hN w (h_perturbation w) (embed_torsion w) h_exp_pos complex_sign_to_zmod2 hnorm hlt E (h_nonneg_13 _) f hf m ρ jacobian_criterion_eq_ghost hρ hm
        (ℓ (b w)) (u (b w)) (h_scalar_det_zero _) (fun k => (exp_nilpotent_intertiner (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.1 h_q_exists_10]
    · have key := finite_place_det_log_bound_padic rankOne n N hN w (h_perturbation w) (embed_torsion w) h_exp_pos complex_sign_to_zmod2 hnorm hlt E (h_nonneg_13 _) f hf m ρ jacobian_criterion_eq_ghost hρ hm
        (ℓ (b w)) (u (b w)) (h_scalar_det_zero _) (fun k => (exp_nilpotent_intertiner (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.2 h_q_exists_10]
  · set S := hfin.toFinset
    have hpc := product_formula_log_matrix_determinant_and_linear_system c hc S fun w hw => (hout w hw).1
    have h_prime_contains := product_formula_log_matrix_determinant_and_linear_system (N : F) valuation_bound_submodule_2 S fun w hw => (hout w hw).2.1
    have h_nonzero_conductor : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    simp only [InfinitePlace.map_natCast] at h_prime_contains
    rw [← Finset.sum_mul, h_nonzero_conductor] at h_prime_contains
    have hD' := hD (S.filter fun w => h_perturbation w ∉ E)
    rw [Finset.sum_filter] at hD'
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c)) =
        finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_nonzero_conductor]
    have h2 : ∑ w ∈ S, (-Real.log (w c) - n * Real.log (w (N : F)) +
        (if h_perturbation w ∉ E then embed_torsion w * Real.log (h_perturbation w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) =
        -∑ w ∈ S, Real.log (w c) - n * ∑ w ∈ S, Real.log (w (N : F)) +
          ∑ w ∈ S, (if h_perturbation w ∉ E then embed_torsion w * Real.log (h_perturbation w : ℕ) -
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
    have h3 : (n : ℝ) * ∑ w ∈ S, Real.log (w (N : F)) = -(n * (finrank ℚ F * Real.log N)) := by
      rw [show ∑ w ∈ S, Real.log (w (N : F)) = -(finrank ℚ F * Real.log N) by linarith]
      ring
    rw [h1, h2, h3]
    have h4 : (finrank ℚ F : ℝ) * (n * Λ + (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) +
        n * Real.log N)) = finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) +
          n * (finrank ℚ F * Real.log N) := by ring
    rw [h4]
    linarith

end factorial_height_estimate

open factorial_height_estimate in
theorem lift_implies_property_a_main : lift_implies_property_a_height_bounds_transfer := by
  intro nonempty_extension_existence_valuation_ideal_multiplicative_properties rankOne G G' hG n N F B Φ _ _ _ _ j u ℓ c f m E Λ hN hc h_exp_nilpotent hf h_nonneg_13 degree_bound_eq_2 exp_nilpotent_intertiner a b
  refine (height_inequality_under_product nonempty_extension_existence_valuation_ideal_multiplicative_properties rankOne n N j u ℓ c f m E Λ hN hc h_exp_nilpotent hf h_nonneg_13 degree_bound_eq_2 exp_nilpotent_intertiner a b).trans ?_
  have hC := sum_log_terms_bounded hG n N (Fintype.card Φ) hN
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  gcongr

end bounded_height_framework.V.height_bound_framework_2.weighted_family
