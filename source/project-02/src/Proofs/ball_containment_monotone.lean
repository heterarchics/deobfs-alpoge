import Proofs.germ_height_bound
import Proofs.auxiliary_growth_bounds
import Proofs.derivation_system_equations

namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial NumberField Module Height bounded_height_framework.V.algebraic_independence_bounding prop_alias_c
open Fintype (card)
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis)

namespace prop_alias_c

theorem height_rename_injective_number_field_approximation_and_witt_vectors {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure b P) : bounded_height_number_field_structure b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b') (hP : bounded_height_number_field_structure b P) :
    bounded_height_number_field_structure b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {b b' : ℕ} {t : σ → F} (h : b ≤ b')
    (ht : bounded_algebraic_dependence b t) : bounded_algebraic_dependence b' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

end prop_alias_c

theorem main_result_72 : prop_alias_c := by
  intro hreg group_morphism_eq_of_hom_eq h_covering_5 not_indep_x hdiag g σ ν _ _ _ _ ρ hcard hρ F _ _ total_coeff_degree x v htan
  by_cases hex : bounded_algebraic_dependence (error_schedule_g g) (x ∘ .inl)
  · exact .inl hex
  right
  have hσ : card σ ≤ g := (Nat.le_add_right _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  have hν : card ν ≤ g := (Nat.le_add_left _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  obtain ⟨h_full_equiv, hs₀, -⟩ := group_morphism_eq_of_hom_eq.2
  have : IsEmpty (Fin h_full_equiv.s) := by rw [hs₀]; infer_instance
  have h_j_bound_5 : ∀ i, MainHypothesis 2 (size (g + 1)) (equations (π := Empty) ρ i) := by
    rintro (t | l)
    · exact ⟨by simp [equations], by simp [equations, bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_polynomial_l1_norm_height]⟩
    · exact property_monotone_in_b (by norm_num) le_rfl ((Nat.le_succ g).trans (L_le_size_L _))
        (height_rename_injective_number_field_approximation_and_witt_vectors Sum.inr_injective (hρ l))
  obtain ⟨𝒢, ε, c, e, hc, -, hT, h_rho_lower_bound⟩ := h_covering_5 ℚ F h_full_equiv (g + 1) 2 (g + 1) Empty (σ ⊕ ν) Empty.elim
    (Finset.univ.image Sum.inl) (equations ρ) x (by omega) le_rfl le_rfl
    (by rw [Fintype.card_empty, zero_add]; exact hcard.trans (Nat.le_succ g |>.trans Nat.lt_two_pow_self.le))
    (fun k => k.elim) h_j_bound_5 (equations_satisfy_system htan _)
  let ψ : σ → Fin 𝒢.s := fun s => e (.inr ⟨.inl s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
  have hψ : Function.Bijective ψ := by
    refine ⟨fun s t h => ?_, fun b => ?_⟩
    · simpa using e.injective h
    · rcases hb : e.symm b with k | ⟨i, hi⟩
      · exact isEmptyElim k
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨s, by rw [← e.apply_symm_apply b, hb]⟩
  let φ : Fin 𝒢.s → σ := (Equiv.ofBijective ψ hψ).symm
  have hψφ : ∀ b, ψ (φ b) = b := (Equiv.ofBijective ψ hψ).apply_symm_apply
  have h_gal_t_eq : ∀ b, 𝒢.T b = c (.inl (φ b)) := fun b =>
    (congrArg 𝒢.T (hψφ b).symm).trans (hT _)
  have hφ : Function.Injective φ := (Equiv.ofBijective ψ hψ).symm.injective
  have hs : 𝒢.s ≤ g + 1 := by
    have := Fintype.card_congr (Equiv.ofBijective ψ hψ)
    rw [Fintype.card_fin] at this
    omega
  have hermitian_matrix_eq : ∀ l, c l ∈ 𝒢.z.A := fun l => (hc l).1.1
  have hx : x = 𝒢.z.val ∘ c := funext fun l => (hc l).2.symm
  have hxq : ∀ q, aeval x q = 𝒢.z.val (aeval c q) := fun q => by
    rw [hx, (valuation_commutes_with_aeval_algebraic_independence_derivations_2 𝒢.z c hermitian_matrix_eq q).2]
  have h_val_compat_4 : 𝒢.valuation_compatibility_state_machine_expansion (g + 1) 2 (g + 1 + threshold_power (g + 1) 1) 2 := by
    refine ⟨hs, by omega, le_rfl, fun H hH h_apply_27 house_zero_eq_zero_house_function_and_theta_polynomials => hex ⟨rename φ H, fun h0 => hH ?_, ?_, ?_⟩⟩
    · exact rename_injective φ hφ (h0.trans (map_zero _).symm)
    · exact poly_degree_monotone_algebraic_independence_bounding (size_bound_of_auxiliary_growth_function g) (height_rename_injective_number_field_approximation_and_witt_vectors hφ (b := size (auxiliary_growth_function_implicit_function_and_derivation_system g)) h_apply_27)
    · have h_sum_elim_eq_2 : (x ∘ Sum.inl) ∘ φ = 𝒢.z.val ∘ 𝒢.T := funext fun b => by simp [h_gal_t_eq, hx]
      rw [aeval_rename, h_sum_elim_eq_2]
      exact house_zero_eq_zero_house_function_and_theta_polynomials
  have hR := hreg F 𝒢 (g + 1) 2 (g + 1 + threshold_power (g + 1) 1)
  have h_generic := hR.2.1 le_rfl
  have hdc_2 : ∀ b l, 𝒢.D b (c l) ∈ 𝒢.z.A := fun b l =>
    (hR.2.2.2.2.2.1 (c l) (𝒢.D b) h_val_compat_4 (hc l).1 fun i => h_generic.1.2 b i).1
  have hrel : ∀ l : ν, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, MainHypothesis 2 (size (auxiliary_growth_function_implicit_function_and_derivation_system g)) P ∧
      aeval (fun o => o.elim (c (.inr l)) 𝒢.T) P = 0 ∧
      aeval (fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T)) (pderiv none P) ≠ 0 := fun l =>
    (not_indep_x F 𝒢 (Fin 𝒢.s) 𝒢.T).2 (g + 1) 2 (g + 1 + threshold_power (g + 1) 1) (c (.inr l)) h_val_compat_4 𝒢.basis.1
      h_generic.2 (hc _).1 fun d hd => by rw [hR.2.2.1 d]; simp [hd]
  choose P coeff_realizable_witness h_realizable h_coeff_realizable using hrel
  let R : ν → MvPolynomial (Option σ) ℤ := fun l => rename (Option.map φ) (P l)
  have is_unit_preserved_under_ring_map : Function.Injective (Option.map φ) := Option.map_injective hφ
  have hcR : ∀ l, aeval c (rename_option_to_sum R l) = 0 := fun l => by
    have hf : c ∘ ((fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ) =
        fun o => o.elim (c (.inr l)) 𝒢.T := by
      funext o
      cases o with
      | none => rfl
      | some b => simp [h_gal_t_eq]
    simp only [rename_option_to_sum, R, rename_rename, aeval_rename, hf]
    exact h_realizable l
  have hz : ∀ l, aeval x (rename_option_to_sum R l) = 0 := fun l => by rw [hxq, hcR, valuation_zero_at_zero_valuation_residue_field_approximation]
  have h_valuation_prop_3 : ∀ l, aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) ≠ 0 := by
    intro l
    have e1 : pderiv none (R l) = rename (Option.map φ) (pderiv none (P l)) := pderiv_rename is_unit_preserved_under_ring_map none (P l)
    have hf : (x ∘ fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ =
        fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T) := by
      funext o
      cases o with
      | none => simp [hx]
      | some b => simp [h_gal_t_eq, hx]
    rw [e1, aeval_rename, hf]
    exact h_coeff_realizable l
  have eval_eq_value : ∀ s l, ∑ k, v s k * aeval x (pderiv k (rename_option_to_sum R l)) = 0 := by
    intro s l
    have h_intro_var_30 : ∀ q : MvPolynomial (σ ⊕ ν) ℤ, aeval c q = 0 →
        ∑ k, 𝒢.z.val (𝒢.D (ψ s) (c k)) * aeval x (pderiv k q) = 0 := fun q hq => by
      have h := derivation_on_integral_closure_element 𝒢.z (𝒢.D (ψ s)) c hermitian_matrix_eq (fun k => hdc_2 _ k) q
      rw [hq, map_zero, valuation_zero_at_zero_valuation_residue_field_approximation, ← hx] at h
      exact h.symm
    have hw : (fun k => 𝒢.z.val (𝒢.D (ψ s) (c k))) = v s := by
      refine vanishing_weight_unique_solution htan s _ (fun t => ?_) (fun j => h_intro_var_30 _ ?_)
      · have h1 : c (.inl t) = 𝒢.T (ψ t) :=
          (hT ⟨.inl t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩).symm
        simp only [h1, 𝒢.dual, hψ.1.eq_iff]
        split_ifs <;> simp [ring_hom_preserves_one_discriminant_height_main, valuation_zero_at_zero_valuation_residue_field_approximation]
      · have h := h_rho_lower_bound (.inr j) (by simp)
        simpa [equations, aeval_rename] using h
    have h := h_intro_var_30 _ (hcR l)
    simpa only [congrFun hw] using h
  have h_trivial_square_zero : trivial_square_zero_spec (rename_option_to_sum R) x v := implicit_function_jacobian_condition_implicit_function_and_derivation_system R x v hz h_valuation_prop_3 htan.2.2.1 eval_eq_value
  have hRb : ∀ l, bounded_height_number_field_structure (2 ^ 2 ^ auxiliary_growth_function_implicit_function_and_derivation_system g) (R l) := fun l => height_rename_injective_number_field_approximation_and_witt_vectors is_unit_preserved_under_ring_map (coeff_realizable_witness l)
  have hν' : card ν ≤ 2 ^ 2 ^ auxiliary_growth_function_implicit_function_and_derivation_system g := hν.trans (size_gt_identity g).le
  rcases hdiag g (2 ^ auxiliary_growth_function_implicit_function_and_derivation_system g) σ ν R hσ hν' hRb F x v h_trivial_square_zero with h_extra_60 | hbound
  · exact absurd (eval_vanishes_monotone (exponential_bound_on_error_schedule total_coeff_degree) h_extra_60) hex
  intro a b ha hb
  have h := hbound a b ha hb
  dsimp only at h
  have hβ : (g : ℝ) + 1 ≤ 2 ^ 2 ^ auxiliary_growth_function_implicit_function_and_derivation_system g := by
    have h' : g + 1 ≤ 2 ^ 2 ^ auxiliary_growth_function_implicit_function_and_derivation_system g := size_gt_identity g
    exact_mod_cast h'
  have hinv : (1 / 2 ^ 2 ^ auxiliary_growth_function_implicit_function_and_derivation_system g : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (Nat.cast_add_one_pos g) hβ
  have h_sum_eq_13 : 0 ≤ ∑ i, logHeight₁ (x (.inl i)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h_sum_eq_16 : 0 ≤ ∑ j, logHeight₁ (x (.inr j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h1 : (1 / 2 ^ 2 ^ auxiliary_growth_function_implicit_function_and_derivation_system g : ℝ) * ∑ i, logHeight₁ (x (.inl i)) ≤
      1 / ((g : ℝ) + 1) * ∑ l, logHeight₁ (x l) := by
    rw [Fintype.sum_sum_type]
    calc (1 / 2 ^ 2 ^ auxiliary_growth_function_implicit_function_and_derivation_system g : ℝ) * ∑ i, logHeight₁ (x (.inl i))
        ≤ 1 / ((g : ℝ) + 1) * ∑ i, logHeight₁ (x (.inl i)) := mul_le_mul_of_nonneg_right hinv h_sum_eq_13
      _ ≤ 1 / ((g : ℝ) + 1) * (∑ i, logHeight₁ (x (.inl i)) + ∑ j, logHeight₁ (x (.inr j))) :=
        mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr (Nat.cast_add_one_pos g)).le
  have h2 : (error_schedule_ab (g + finrank ℚ F) (2 ^ auxiliary_growth_function_implicit_function_and_derivation_system g) : ℝ) ≤ error_schedule_g g := by
    exact_mod_cast exponential_bound_on_error_schedule total_coeff_degree
  linarith

end bounded_height_framework.V.height_bound_roth_theorem
