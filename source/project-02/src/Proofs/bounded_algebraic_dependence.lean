module
public import Proofs.transcendence_setup
public import Proofs.algebraic_independent_subfamily
public import Proofs.bounded_poly_cardinality
public import Proofs.schanuel_vanishing_polynomial
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms
public import Proofs.archimedean_height_bounds_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem iterate_bound_under_domination {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨h_bounded_4, hj⟩ := left_kernel_of_one_minus_eps
  obtain ⟨-, -, -, hmono, -, -, -, -, growth_hierarchy_witness, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.growth_hierarchy_axioms_holds G h_bounded_4
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ iterated_99_composition G b' := growth_hierarchy_witness 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

private theorem approx_bound_unit_implies {τ C : Type} [CommRing C] {e : ℕ} (u : τ → C) {t : C}
    (ht : bounded_algebraic_dependence e fun _ : Unit => t) : bounded_dependence_with_constant e u t := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_def_eq⟩ := ht
  have h_aeval_eq_20 := (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds Unit (Option τ) e 0 H H).2.2.2.2.2.2.2.2.2.1
  refine ⟨rename (fun _ => (none : Option τ)) H, ?_, h_aeval_eq_20 h_second_component_24 _, ?_⟩
  · exact fun h => h_alg_indep_apply (rename_injective _ (fun _ _ _ => rfl) (h.trans (map_zero _).symm))
  · rw [aeval_rename]; exact h_def_eq

private theorem evaluation_divisibility_monotone {τ C : Type} [CommRing C] {e e' : ℕ} (u : τ → C) {t : C} (he : e ≤ e')
    (ht : bounded_dependence_with_constant e u t) : bounded_dependence_with_constant e' u t := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_def_eq⟩ := ht
  exact ⟨H, h_alg_indep_apply, (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ τ e e' H H).1 he h_second_component_24, h_def_eq⟩

private theorem galois_invariance_of {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {e : ℕ} {t : A}
    (ht : bounded_algebraic_dependence e fun _ : Unit => t) : bounded_algebraic_dependence e fun _ : Unit => algebraMap A B t := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_def_eq⟩ := ht
  refine ⟨H, h_alg_indep_apply, h_second_component_24, ?_⟩
  have : (fun _ : Unit => algebraMap A B t) = algebraMap A B ∘ fun _ : Unit => t := rfl
  rw [this, MvPolynomial.aeval_algebraMap_apply, h_def_eq, map_zero]

theorem step_base_bound_holds : schanuel_main_existence_2 := by
  intro G G' left_kernel_of_one_minus_eps hT S g θ hS C _ _ _ _ _ a N p u n o y lam w hN hg hu h_y_le_u_sq is_homogeneous_2 hy h_threshold_2 W
  classical
  have h_bounded_4 := left_kernel_of_one_minus_eps.1
  obtain ⟨-, -, -, hmono, h_growth_4, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.growth_hierarchy_axioms_holds G h_bounded_4
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS'
  obtain ⟨-, ⟨μ, hμ0, mu_factor, poly_vanishing_at_theta⟩, -, hr, -, h_remainder_21, -⟩ := hD
  have h_sign_zmod2 : W = schanuel_main_existence_2.combined_field_map θ lam y := rfl
  have triple_sum_card_le : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) =
      p * S.ω.g + N * (S.r + 1) + 1 := by
    simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
  have h2 : g + 2 ≤ G^[1] g := by
    have := (h_bounded_4.2 g)
    have h' : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    simpa using h'.trans this
  have blocks_eq : (g + 2) * (g + 2) ≤ G^[2] g := (h_growth_4 1 g _ _ h2 h2).2.1
  have h_blocks_eq_diag : (g + 2) * (g + 2) * (g + 2) ≤ G^[3] g :=
    (h_growth_4 2 g _ _ blocks_eq ((hmono 1 2 g g (by norm_num) le_rfl).trans' h2)).2.1
  set m₀ := G^[3] g with hm₀
  have hgm₀ : g ≤ m₀ := (hmono 0 3 g g (by norm_num) le_rfl)
  have hcard : a + Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1 ≤ m₀ := by
    rw [triple_sum_card_le]
    refine le_trans ?_ h_blocks_eq_diag
    have hp : p ≤ g := by omega
    have hN' : N ≤ g := by omega
    have ha : a ≤ g := by omega
    have h1 : p * S.ω.g ≤ g * g := Nat.mul_le_mul hp h_remainder_21
    have h3 : N * (S.r + 1) ≤ g * g := Nat.mul_le_mul hN' hr
    nlinarith
  have hW : ∀ i, bounded_dependence_with_constant m₀ u (W i) := by
    intro i
    refine evaluation_divisibility_monotone u hgm₀ ?_
    rcases i with _ | i | j_invariant_like
    · exact approx_bound_unit_implies u (galois_invariance_of (B := C) ⟨μ, hμ0, mu_factor, poly_vanishing_at_theta⟩)
    · exact approx_bound_unit_implies u (galois_invariance_of (B := C) (is_homogeneous_2 i))
    · exact h_y_le_u_sq j_invariant_like
  obtain ⟨T₀, hind, log_height_upper_bound_height_bounds_and_monotonicity⟩ := schanuel_main_existence_2.exists_algebraic_independent_subfamily hT.1 u hu W m₀ hcard hW
  have hST : ∀ {F : Type} [Field F] [NumberField F] (T : Finset (FinitePlace F)),
      0 ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
    fun T => Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  have hdisc : ∀ (F : Type) [Field F] [NumberField F], 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    intro F _ _
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have := Int.one_le_abs (NumberField.discr_ne_zero F)
      exact_mod_cast this
    linarith [Real.log_nonneg h1]
  have h_bound_110 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ m₀ := by omega
  by_cases kernel_nonzero : T₀.Nonempty
  ·
    have h_antidiag_card_bound : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ G m₀ :=
      (by omega : _ ≤ m₀).trans (hmono 0 1 m₀ m₀ (by norm_num) le_rfl)
    have hgm : g ≤ G m₀ := hgm₀.trans (hmono 0 1 m₀ m₀ (by norm_num) le_rfl)
    obtain ⟨h, hb, height_bound_with_discriminant_height_and_lattice_definitions, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := schanuel_main_existence_2.height_bound_main_theorem_schanuel_main_existence h_bounded_4 hT S g θ hS C N p n o y lam w
      hN is_homogeneous_2 hy h_threshold_2 (G m₀) hgm h_antidiag_card_bound T₀ kernel_nonzero hind log_height_upper_bound_height_bounds_and_monotonicity
    have e1 : G^[90] (G m₀) = G^[94] g := by
      rw [hm₀, ← Function.iterate_succ_apply' G, ← Function.iterate_add_apply]
    have hA : G^[90] (G m₀) ≤ G' g := by rw [e1]; exact iterate_bound_under_domination left_kernel_of_one_minus_eps (by norm_num) le_rfl
    refine ⟨h, (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ ℤ _ _ h h).1 hA hb, height_bound_with_discriminant_height_and_lattice_definitions, ?_⟩
    intro F _ _ x hx hxh T hTi
    have hbd' := homogeneous_poly_eval_bound_galois_valuation_analytic_structure F x hx hxh T hTi
    have hB : G^[90] (G m₀ + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
      have h4 : G m₀ ≤ G^[4] (g + finrank ℚ F) := by
        rw [hm₀, ← Function.iterate_succ_apply' G]; exact hmono 4 4 _ _ le_rfl (by omega)
      have hd : finrank ℚ F ≤ G^[4] (g + finrank ℚ F) := hmono 0 4 _ _ (by norm_num) (Nat.le_add_left _ _)
      have h5 := (h_growth_4 4 _ _ _ h4 hd).1
      calc G^[90] (G m₀ + finrank ℚ F) ≤ G^[90] (G^[5] (g + finrank ℚ F)) := hmono 90 90 _ _ le_rfl h5
        _ = G^[95] (g + finrank ℚ F) := (Function.iterate_add_apply G 90 5 _).symm
        _ ≤ G' (g + finrank ℚ F) := iterate_bound_under_domination left_kernel_of_one_minus_eps (by norm_num) le_rfl
    have h1 : ((G^[90] (G m₀) : ℕ) : ℝ) * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
        (G' g : ℝ) * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (hST T)
    have h2 : ((G^[90] (G m₀ + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
        (G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by linarith [hdisc F])
    linarith
  ·
    rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero
    subst kernel_nonzero
    refine ⟨1, ?_, by simp, ?_⟩
    · have h1 := (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ (G' g) 0
        0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
      simpa using h1
    intro F _ _ x hx _ T _
    have hx1 : ∀ i, logHeight₁ (x i) ≤ 2 * ((G m₀ : ℝ) + 1) * finrank ℚ F := by
      intro i
      obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_def_eq⟩ := log_height_upper_bound_height_bounds_and_monotonicity i
      have hinj : Function.Injective fun _ : Option (↥(∅ : Finset (Option ((Fin p × Fin S.ω.g) ⊕
          (Fin N × Fin (S.r + 1)))))) => () := by
        intro a b _
        rcases a with _ | ⟨t, ht⟩
        · rcases b with _ | ⟨t', ht'⟩
          · rfl
          · simp at ht'
        · simp at ht
      set μ' : MvPolynomial Unit ℤ := rename (fun _ => ()) H
      have nonzero_poly_exists : μ' ≠ 0 := fun h0 => h_alg_indep_apply (rename_injective _ hinj (h0.trans (map_zero _).symm))
      have derivative_nonvanishing_2 : bounded_height_number_field_structure (G m₀) μ' := (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ Unit _ 0 H H).2.2.2.2.2.2.2.2.2.1 h_second_component_24 _
      have h_aeval_zero_22 : aeval (fun _ : Unit => W i) μ' = 0 := by
        rw [aeval_rename]
        have h_sum_elim_eq_2 : ((fun _ : Unit => W i) ∘ fun _ => ()) = fun o : Option (↥(∅ : Finset (Option
            ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))) => o.elim (W i) fun t => W t := by
          funext a
          rcases a with _ | ⟨t, ht⟩
          · rfl
          · simp at ht
        rw [h_sum_elim_eq_2]; exact h_def_eq
      have h_aeval_zero_18 : aeval (fun _ : Unit => x i) μ' = 0 := by
        have h := hx (rename (fun _ => i) μ') (by rw [aeval_rename]; exact h_aeval_zero_22)
        rwa [aeval_rename] at h
      exact valuation_height_bounds_3.derivations_and_power_series_independence.schmidt_bunnell_jacobian.algebraic_element_log_height_bound μ' nonzero_poly_exists derivative_nonvanishing_2 (x i) h_aeval_zero_18
    set b := g + finrank ℚ F
    set ι₀ := Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))
    have logHeight_nat_bound : Fintype.card ι₀ * (2 * (G m₀ + 1) * finrank ℚ F) ≤ G' b := by
      have hc : Fintype.card ι₀ ≤ G^[3] b := h_bound_110.trans (hmono 3 3 _ _ le_rfl (by omega))
      have hm : m₀ ≤ G^[3] b := hmono 3 3 _ _ le_rfl (by omega)
      have measurable_g : G m₀ ≤ G^[4] b := (h_growth_4 3 b _ _ hm hm).2.2.2.2.2
      have h1 : 1 ≤ G^[4] b := (hmono 0 4 _ _ (by norm_num) le_rfl).trans' (by simp [b]; omega)
      have hd : finrank ℚ F ≤ G^[6] b := hmono 0 6 _ _ (by norm_num) (Nat.le_add_left _ _)
      have s1 := (h_growth_4 4 b _ _ measurable_g h1).1
      have s2 := (h_growth_4 5 b _ _ s1 s1).1
      have s2' : 2 * (G m₀ + 1) ≤ G^[6] b := by rw [two_mul]; exact s2
      have main_theorem_chain_2_main_implication_chains := (h_growth_4 6 b _ _ s2' hd).2.1
      have h_cost_monotone_3 : Fintype.card ι₀ ≤ G^[7] b := hc.trans (hmono 3 7 _ _ (by norm_num) le_rfl)
      have main_theorem_chain_3_main_implication_chains := (h_growth_4 7 b _ _ h_cost_monotone_3 main_theorem_chain_2_main_implication_chains).2.1
      exact main_theorem_chain_3_main_implication_chains.trans (iterate_bound_under_domination left_kernel_of_one_minus_eps (by norm_num) le_rfl)
    calc _ ≤ ∑ _i : ι₀, 2 * ((G m₀ : ℝ) + 1) * finrank ℚ F := Finset.sum_le_sum fun i _ => hx1 i
      _ = ((Fintype.card ι₀ * (2 * (G m₀ + 1) * finrank ℚ F) : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; push_cast; ring
      _ ≤ (G' b : ℝ) := by exact_mod_cast logHeight_nat_bound
      _ ≤ G' b * (1 + Real.log |(discr F : ℝ)|) := le_mul_of_one_le_right (Nat.cast_nonneg _) (hdisc F)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hST T))

end valuation_height_bounds_3.derivation_height_main
