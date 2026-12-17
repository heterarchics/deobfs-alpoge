module
public import Proofs.convolution_shift_approx
public import Proofs.zmod_filter_bounds
public import Proofs.convex_sum_pairing_bounds
public import Proofs.pairwise_independence_sum
public import Proofs.cone_construction_properties
public import Proofs.cone_integral_sieve_approx

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.measure_box_edge_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.entropy_box_overflow_bounds

section h_section_4

theorem filter_measure_monotone_filter_measure_lattice {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact measureReal_mono (fun o ho => h o ho)

theorem outer_measure_subadditive_outer_measure_and_shift_bounds (A B : product_finite_type → Prop) : probability_x (fun o => A o ∨ B o) ≤ probability_x A + probability_x B := by
  unfold probability_x
  have : {o | A o ∨ B o} = {o | A o} ∪ {o | B o} := by ext; simp
  rw [this]
  exact measureReal_union_le _ _

theorem measure_le_sum_of_measures {ι : Type} (s : Finset ι) (A : ι → product_finite_type → Prop) :
    probability_x (fun o => ∃ i ∈ s, A i o) ≤ ∑ i ∈ s, probability_x (A i) := by
  unfold probability_x
  have : {o | ∃ i ∈ s, A i o} = ⋃ i ∈ s, {o | A i o} := by ext; simp
  rw [this]
  exact measureReal_biUnion_finset_le _ _

end h_section_4

section local_data_modular_frame_parameters

variable {Pl h_pl_type σ : Type} (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem zmod_val_cast_compat_measure_box_edge_bounds {n : ℕ} [NeZero n] (s : ℤ) (h0 : 0 ≤ s) (h1 : s < n) (q : ℕ) :
    ((((s : ZMod n)).val : ℕ) : ZMod q) = ((s : ℤ) : ZMod q) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hk : k < n := by exact_mod_cast h1
  rw [Int.cast_natCast, ZMod.val_natCast_of_lt hk, Int.cast_natCast]

theorem box_linear_combination_zmod {N : σ → ℕ} [∀ α, NeZero (N α)] (v : ℤ) (z : Box N) (π : Pl)
    (h : box_overflow_check e v z π = false) (q : ℕ) :
    ((((e.rel_update v z (e.up π)).val : ℕ) : ZMod q)) =
      (((((z (e.up π)).val : ℤ) + v * (z (e.lo π)).val : ℤ)) : ZMod q) := by
  rw [root_continuity_and_factorization.box_translation_upper_bound_shift]
  have hw : 0 ≤ ((z (e.up π)).val : ℤ) + v * ((z (e.lo π)).val : ℤ) ∧
      ((z (e.up π)).val : ℤ) + v * ((z (e.lo π)).val : ℤ) < (N (e.up π) : ℤ) := by
    simp only [box_overflow_check, decide_eq_false_iff_not, not_or, not_lt, not_le] at h
    exact h
  have hcast : z (e.up π) + (((v * ((z (e.lo π)).val : ℤ) : ℤ)) : ZMod (N (e.up π))) =
      (((((z (e.up π)).val : ℤ) + v * (z (e.lo π)).val : ℤ)) : ZMod (N (e.up π))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hcast, zmod_val_cast_compat_measure_box_edge_bounds _ hw.1 hw.2]

theorem embedding_up_injective : Function.Injective e.up := by
  intro a b h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact this.1

theorem up_ne_lo (π π' : Pl) : e.up π ≠ e.lo π' := by
  intro h
  have := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact absurd this.2 (by decide)

theorem edge_linear_map_surjective [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (m : ℕ) [NeZero m]
    (s : ZMod m) : uniform_fiber_cardinality (fun E : σ → ZMod m => fun π => E (e.up π) + s * E (e.lo π)) := by
  classical
  let f : (σ → ZMod m) →+ (Pl → ZMod m) :=
    { toFun := fun E π => E (e.up π) + s * E (e.lo π)
      map_zero' := by funext π; simp
      map_add' := by intro E E'; funext π; simp only [Pi.add_apply]; ring }
  have hsurj : Function.Surjective f := by
    intro t
    refine ⟨fun α => if h : ∃ π, e.up π = α then t h.choose else 0, ?_⟩
    funext π
    have hex : ∃ π', e.up π' = e.up π := ⟨π, rfl⟩
    have hch : hex.choose = π := embedding_up_injective e hex.choose_spec
    have hlo : ¬ ∃ π', e.up π' = e.lo π := fun ⟨π', h⟩ => up_ne_lo e π' π h
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [dif_pos hex, dif_neg hlo, mul_zero, add_zero, hch]
  exact surjective_add_hom_is_measurable f hsurj

end local_data_modular_frame_parameters


section valid_modular_assignment

variable {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)

open Classical in
theorem box_approximation_bound {Q : σ → ℕ} [∀ α, NeZero (Q α)] (B : product_finite_type → Box Q) (hB : uniform_random_variable B) (v : ℤ) {log_frame_det : ℝ}
    (j_eq_formula : 0 < log_frame_det) (sieve_nonzero_cond : h_j_n_bound_condition e Q (|v| * log_frame_det) 1) {m : ℕ} [NeZero m] (E : σ → product_finite_type → ZMod m) {τ : ℝ}
    (hE : valid_modular_assignment τ E (fun α => lift_vec_to_O fun o => B o α)) :
    probability_x (fun o => (fun π => ((((zmod_from_box_at_up e v B o π)).val : ℕ) : ZMod m)) ≠
                   fun π => E (e.up π) o + (v : ZMod m) * E (e.lo π) o) ≤ Fintype.card Pl * (1 / log_frame_det + 2 * τ) := by
  have hsub : ∀ o, (fun π => ((((zmod_from_box_at_up e v B o π)).val : ℕ) : ZMod m)) ≠
      (fun π => E (e.up π) o + (v : ZMod m) * E (e.lo π) o) →
      ∃ π ∈ Finset.univ, (box_overflow_check e v (B o) π = true ∨
        (E (e.up π) o ≠ slice_by_fixed_q m (lift_vec_to_O fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ slice_by_fixed_q m (lift_vec_to_O fun o => B o (e.lo π)) o)) := by
    intro o kernel_nonzero_2
    by_contra cubic_diophantine_bound_for_helper_fn
    push_neg at cubic_diophantine_bound_for_helper_fn
    apply kernel_nonzero_2
    funext π
    obtain ⟨hw, hu, hl⟩ := cubic_diophantine_bound_for_helper_fn π (Finset.mem_univ _)
    have hw' : box_overflow_check e v (B o) π = false := by simpa using hw
    show ((((e.rel_update v (B o) (e.up π))).val : ℕ) : ZMod m) = _
    rw [box_linear_combination_zmod e v (B o) π hw' m, hu, hl]
    simp only [slice_by_fixed_q, lift_vec_to_O]
    push_cast
    ring
  have hπ : ∀ π : Pl, probability_x (fun o => box_overflow_check e v (B o) π = true ∨
      (E (e.up π) o ≠ slice_by_fixed_q m (lift_vec_to_O fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ slice_by_fixed_q m (lift_vec_to_O fun o => B o (e.lo π)) o)) ≤
        1 / log_frame_det + 2 * τ := by
    intro π
    have h1 := measure_true_set_bound e v hB j_eq_formula sieve_nonzero_cond π
    have h2 := hE.2 (e.up π)
    have h3 := hE.2 (e.lo π)
    have h4 := outer_measure_subadditive_outer_measure_and_shift_bounds (fun o => E (e.up π) o ≠ slice_by_fixed_q m (lift_vec_to_O fun o => B o (e.up π)) o)
      (fun o => E (e.lo π) o ≠ slice_by_fixed_q m (lift_vec_to_O fun o => B o (e.lo π)) o)
    have h5 := outer_measure_subadditive_outer_measure_and_shift_bounds (fun o => box_overflow_check e v (B o) π = true)
      (fun o => E (e.up π) o ≠ slice_by_fixed_q m (lift_vec_to_O fun o => B o (e.up π)) o ∨ E (e.lo π) o ≠ slice_by_fixed_q m (lift_vec_to_O fun o => B o (e.lo π)) o)
    linarith
  calc _ ≤ _ := filter_measure_monotone_filter_measure_lattice hsub
    _ ≤ _ := measure_le_sum_of_measures _ _
    _ ≤ ∑ h_perm : Pl, (1 / log_frame_det + 2 * τ) := Finset.sum_le_sum fun π _ => hπ π
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end valid_modular_assignment

section Target

theorem core_eval_edge_linear_identity (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (h_card_bound_8 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime] (n : ℕ)
    (E₁ E₂ : product_finite_type → ZMod ((P : ℕ) ^ n)) (h₂ : uniform_random_variable E₂) (s : ZMod (P : ℕ))
    (hL : uniform_random_variable fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) :
    (w.core P).core_morphism_map (cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (truncate_at_j n fun _ => 1) 0 E₁ E₂ ((s : OnePoint (ZMod (P : ℕ))))) =
      kernel_quotient_path_construction (w.A.res P) fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o := by
  have almost_every : cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (truncate_at_j n fun _ => 1) 0 E₁ E₂ ((s : OnePoint (ZMod (P : ℕ)))) =
      mollifier_function_construction (w.sys P h_card_bound_8) n (truncate_at_j n 1) (fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) ⊞₂
        mollifier_function_construction (w.sys P h_card_bound_8) n 0 E₂ := rfl
  rw [almost_every, P_zero_eq_zero (w.sys P h_card_bound_8) h₂, op_zero_right, cone_constant_one_identity (w.sys P h_card_bound_8) w.rational_linear_map_integrality le_rfl hL]
  have h_main_bound_3 : (residual_map (P : ℕ) n ∘ fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o) =
      fun o => E₁ o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E₂ o := funext fun o => reduction_at_n_is_identity _
  rw [h_main_bound_3, (w.core P).localized_construction hL.1]

theorem core_eval_product_edge_linear_identity (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (h_card_bound_8 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime] (n : ℕ)
    {Pl h_pl_type σ : Type} [Fintype Pl] [DecidableEq Pl] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
    (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : uniform_random_variable fun o α => E α o) (s : ZMod (P : ℕ)) {Γ : Type} (R : product_finite_type → Γ)
    (hR : Loc R) :
    (w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (truncate_at_j n fun _ => 1) 0 (E (e.up π))
        (E (e.lo π)) ((s : OnePoint (ZMod (P : ℕ))))) ⊞₂ kernel_quotient_path_construction (w.core P).W' R) =
      kernel_quotient_path_construction (w.A.res P) (fun o π => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) ⊞₂
        kernel_quotient_path_construction (w.A.res P) R := by
  classical
  have hΛ : uniform_random_variable (fun o π => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    hE.comp (edge_linear_map_surjective e _ _)
  have h_cont_on_comp : ∀ π, uniform_random_variable (fun o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    fun π => fiberwise_independent (E := fun π o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) hΛ π
  rw [(w.core P).additive_probabilistic_independence_bounds, (w.core P).localized_construction hR, additive_combinatorics_sieve.Core.core_linear_map]
  congr 1
  have h_sum_elim_eq : (fun π => (w.core P).core_morphism_map (cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (truncate_at_j n fun _ => 1) 0 (E (e.up π))
      (E (e.lo π)) ((s : OnePoint (ZMod (P : ℕ)))))) =
      fun π => kernel_quotient_path_construction (w.A.res P) (fun o => E (e.up π) o + ((s.val : ℕ) : ZMod ((P : ℕ) ^ n)) * E (e.lo π) o) :=
    funext fun π => core_eval_edge_linear_identity w P h_card_bound_8 n _ _ (fiberwise_independent hE (e.lo π)) s (h_cont_on_comp π)
  rw [h_sum_elim_eq]
  have h1 := additive_combinatorics_sieve.scale_one_gives_second (w.A.res P) (independent_implies hΛ) (fun π => (h_cont_on_comp π).1)
  simpa [additive_combinatorics_sieve.matrix_patch] using h1

end Target


section h_section_5

variable {Pl h_pl_type σ : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : root_continuity_and_factorization Pl h_pl_type σ)

theorem box_extension_exists_measure_box_edge_bounds {q : σ → ℕ} [∀ α, NeZero (q α)] (t : ∀ π, ZMod (q (e.up π))) : ∃ b : Box q, ∀ π, b (e.up π) = t π := by
  classical
  refine ⟨fun α => if h : ∃ π, e.up π = α then ((t h.choose).val : ZMod (q α)) else 0, fun π => ?_⟩
  have hex : ∃ π', e.up π' = e.up π := ⟨π, rfl⟩
  have key : ∀ π' : Pl, π' = π → ((t π').val : ZMod (q (e.up π))) = t π := by
    rintro π' rfl
    exact ZMod.natCast_zmod_val _
  simp only
  rw [dif_pos hex]
  exact key _ (embedding_up_injective e hex.choose_spec)

theorem box_pair_surjective {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] :
    uniform_fiber_cardinality (fun p : Box Q × Box N => ((fun π => p.1 (e.up π) : ∀ π, ZMod (Q (e.up π))),
      (fun π => p.2 (e.up π) : ∀ π, ZMod (N (e.up π))))) := by
  classical
  let f : Box Q × Box N →+ (∀ π, ZMod (Q (e.up π))) × (∀ π, ZMod (N (e.up π))) :=
    { toFun := fun p => (fun π => p.1 (e.up π), fun π => p.2 (e.up π))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    rintro ⟨t₁, t₂⟩
    obtain ⟨b₁, h₁⟩ := box_extension_exists_measure_box_edge_bounds e t₁
    obtain ⟨b₂, h₂⟩ := box_extension_exists_measure_box_edge_bounds e t₂
    refine ⟨(b₁, b₂), ?_⟩
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact Prod.ext (funext h₁) (funext h₂)
  exact surjective_add_hom_is_measurable f hsurj

end h_section_5

section Num

theorem small_tau_bound {T : ℝ} (hT : 100 ≤ T) {c c₁ : ℕ} (hc : 8 * c₁ + 64 ≤ c) {τ₀ : ℝ} (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ 3 * T * (T ^ c)⁻¹) : τ₀ ≤ 1 / 2 ∧ entropy_growth_bound τ₀ (T ^ 2) ≤ 2 * (T ^ (c₁ + 4))⁻¹ := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have house_pow_le_pow_house : T ^ (4 * c₁ + 18) ≤ T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
  have hsplit : T ^ (4 * c₁ + 18) = T * T * T ^ (4 * c₁ + 16) := by ring
  have hA : 0 < T ^ (4 * c₁ + 16) := by positivity
  have hb : 3 * T * (T ^ c)⁻¹ ≤ (T ^ (4 * c₁ + 16))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hA]
    have h3 : 3 * T * T ^ (4 * c₁ + 16) ≤ T * T * T ^ (4 * c₁ + 16) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hA.le
    linarith
  have hA1 : (1 : ℝ) ≤ T ^ (4 * c₁ + 16) := one_le_pow₀ analytic_approx
  refine ⟨?_, ?_⟩
  · have : (T ^ (4 * c₁ + 16))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by nlinarith) (le_self_pow₀ analytic_approx (by omega)))
    linarith
  · have he : (0 : ℝ) < (T ^ (c₁ + 2))⁻¹ := by positivity
    have he1 : (T ^ (c₁ + 2))⁻¹ ≤ 1 / T ^ 2 := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega))
    have iterated_tower_bounds_2 : (100 : ℝ) ≤ T ^ 2 := by nlinarith
    have heq : ((T ^ (c₁ + 2))⁻¹ / T ^ 2) ^ 4 = (T ^ (4 * c₁ + 16))⁻¹ := by
      rw [div_pow, inv_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv, ← mul_inv, ← pow_add]
      congr 2
      ring
    have h := small_parameter_bound iterated_tower_bounds_2 he he1 h0 (by     rw [heq]; linarith)
    have heq2 : 2 * (T ^ (c₁ + 2))⁻¹ / T ^ 2 = 2 * (T ^ (c₁ + 4))⁻¹ := by
      rw [mul_div_assoc, div_eq_mul_inv, ← mul_inv, ← pow_add]
    rw [heq2] at h
    exact h

end Num


section Final

theorem dist_add_right_le_measure_box_edge_bounds {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (x x' y : W.M.F) {b : ℝ}
    (h : dist x x' ≤ b) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ b := by
  have h1 := op_lipschitz x y x' y
  rw [dist_self, add_zero] at h1
  exact h1.trans h

theorem log_q_lower_bound_measure_box_edge_bounds {T Θ q n : ℝ} (hT : 100 ≤ T) {c : ℕ} (hc : 64 ≤ c) (hn : 1 ≤ n) (hq : n * T ^ c ≤ q)
    (hΘ : Real.log q ≤ Θ) : 4 ≤ Θ := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_continuous_3 : 0 < T ^ c := pow_pos valuation_subring_integral c
  have hq' : T ^ c ≤ q := le_trans (le_mul_of_one_le_left h_continuous_3.le hn) hq
  have nonvanishing_log_representation : Real.log (T ^ c) ≤ Real.log q := Real.log_le_log h_continuous_3 hq'
  rw [Real.log_pow] at nonvanishing_log_representation
  have linear_le_tower : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have h_log_two_2 := Real.log_two_gt_d9
  have h_c_ge_64 : (64 : ℝ) ≤ c := by exact_mod_cast hc
  have h_u_exists : (0.69 : ℝ) ≤ Real.log T := by linarith
  have : (64 : ℝ) * 0.69 ≤ (c : ℝ) * Real.log T := mul_le_mul h_c_ge_64 h_u_exists (by norm_num) (by linarith)
  linarith

theorem mul_le_mul_of_four_le_theta {s Θ x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (h : s = 0 ∨ 4 ≤ Θ) : s * (4 * x) ≤ s * Θ * x := by
  rcases h with h | h
  · simp [h]
  · have := mul_le_mul_of_nonneg_left h (mul_nonneg hs hx)
    nlinarith

theorem nested_sqrt_bound {T s x Θ f₁ f₂ : ℝ} {c₁ : ℕ} (hT : 100 ≤ T) (hs0 : 0 ≤ s) (hs : s ≤ T)
    (hA : s * (4 * x) ≤ s * Θ * x) (hf₁ : f₁ ≤ 2 * (T ^ (c₁ + 4))⁻¹) (hf₂ : f₂ ≤ 2 * (T ^ (c₁ + 4))⁻¹) :
    s * (4 * x + 4 / T ^ (c₁ + 2)) + (4 * f₁ + 2 * f₂) ≤ s * Θ * x + (T ^ c₁)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have h_sum_bound_24 : s * (4 / T ^ (c₁ + 2)) ≤ T * (4 / T ^ (c₁ + 2)) :=
    mul_le_mul_of_nonneg_right hs (by positivity)
  have hu : 0 < (T ^ c₁)⁻¹ := by positivity
  have e2 : T * (4 / T ^ (c₁ + 2)) = 4 * ((T ^ c₁)⁻¹ * T⁻¹) := by
    rw [pow_add]; field_simp
  have bounded_rational_projection_from_linear_map : (T ^ (c₁ + 4))⁻¹ = (T ^ c₁)⁻¹ * (T ^ 4)⁻¹ := by rw [pow_add, mul_inv]
  have hTi : T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have h_inv_t_bound : (T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (le_trans hT (le_self_pow₀ analytic_approx (by norm_num)))
  have ceiling_quotient_formula : (T ^ c₁)⁻¹ * T⁻¹ ≤ (T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left hTi hu.le
  have degree_formula_local_embedding_approximation : (T ^ c₁)⁻¹ * (T ^ 4)⁻¹ ≤ (T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left h_inv_t_bound hu.le
  have exp_nilpotent_intertiner : s * (4 * x + 4 / T ^ (c₁ + 2)) = s * (4 * x) + s * (4 / T ^ (c₁ + 2)) := mul_add _ _ _
  rw [bounded_rational_projection_from_linear_map] at hf₁ hf₂
  linarith

end Final

end spectral_character_approximation.global_zeta_properties.measure_box_edge_bounds
