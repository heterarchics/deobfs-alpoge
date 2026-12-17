module
public import Proofs.diophantine_approximation_stability
public import Proofs.sieve_transcendence_existence
public import Proofs.pairing_congruence_lemmas
public import Proofs.zmod_gauss_sum

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.transference_approximation_error
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field
open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem transference_approximation_error_bound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (c₁ c₀ : bounded_measurable_function L) (c : ν → bounded_measurable_function L)
      (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
      (H : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ν → product_finite_type → vec_mod_q E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e →
      E.parameter_size_constraints_complexity_degree_bounds m c₁ (E.P ^ e * E.Υ ^ 2) → E.parameter_size_constraints_complexity_degree_bounds m c₀ (E.P ^ e) → E.parameter_size_constraints_complexity_degree_bounds m c₀ (E.P ^ e * E.Υ ^ 4) →
      (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (c z) (E.P ^ e)) →
      E.closeness_condition m r (E.Z ^ k')⁻¹ c₁ → E.closeness_condition m r (E.Z ^ k')⁻¹ c₀ → (∀ z, E.closeness_condition m r (E.Z ^ k')⁻¹ (c z)) →
      E.good_norm_condition m r (E.P ^ e) → E.good_norm_condition m r (E.P ^ e * E.Υ ^ 2) → E.good_norm_condition m r (E.P ^ e * E.Υ ^ 4) →
      uniform_random_variable (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      dist (E.S.residual_map (E.ℛ.sieve_map_definition c₁ _ X ⊞₂ E.ℛ.sieve_map_definition c₀ _ Y ⊞₂ E.product_construction_diophantine_approximation_main_10 c (fun _ => E.P ^ e) T))
        (E.S.residual_map (E.ℛ.sieve_map_definition c₁ _ X ⊞₂ E.ℛ.sieve_map_definition c₀ _ (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) ⊞₂
          E.product_construction_diophantine_approximation_main_10 c (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c', hM⟩ := stability_under_perturbation (L := L) (κ + 1) k
  refine ⟨k', c', fun E hE ν _ _ m r e c₁ c₀ cc X Y H T hν hr hasFDeriv_re_of_hasDerivAt hf1 rational_in_zmultiples_implies_zero h_extra_4 hfc hR1 r_nonneg h_transform_set hS0 hS2 alg_dep_matroid_closure hU => ?_⟩
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have moller_character_formula : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hasFDeriv_re_of_hasDerivAt
  have term_zasiob : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right moller_character_formula _
  have hres : E.lift_to_power r (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) = E.lift_to_power r Y := by
    funext o j
    rw [option_independence.cast_hom E r term_zasiob]
    simp only [main_structure_spectral_character_approximation.lift_mod_n, map_natCast]
    push_cast
    have hz : ((E.P : ZMod (E.P ^ r))) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [ZMod.natCast_zmod_val, hz, zero_mul, add_zero]
  let partial_sum_mul_element : vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ν → vec_mod_q E.w.D (E.P ^ e)) →+ vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ e) × (ν → vec_mod_q E.w.D (E.P ^ e)) :=
    AddMonoidHom.mk' (fun x => (x.1, x.2.1, x.2.2.2)) (fun _ _ => rfl)
  have hfp : Function.Surjective partial_sum_mul_element := by
    rintro ⟨x, y, t⟩
    exact ⟨(x, y, 0, t), rfl⟩
  have h_proper_action_15 : uniform_random_variable (fun o => (X o, Y o, fun z => T z o)) := uniform_random_variable.comp hU (surjective_add_hom_is_measurable partial_sum_mul_element hfp)
  have left_kernel_of_one_minus_eps : E.family_independence (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e) X Y T) := option_indexed_families.pairing_congruence_from_componentwise E X Y T h_proper_action_15
  let ne_pair_subtype : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × (ν → vec_mod_q E.w.D (E.P ^ e)) := fun ω => (X ω, fun z => T z ω)
  let e₁ : (vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ν → vec_mod_q E.w.D (E.P ^ e))) ≃ (vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × (ν → vec_mod_q E.w.D (E.P ^ e))) :=
    { toFun := fun x => ((x.2.1, x.2.2.1), (x.1, x.2.2.2)),
      invFun := fun x => (x.2.1, x.1.1, x.1.2, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h0 : uniform_random_variable (shifted_pair (shifted_pair Y H) ne_pair_subtype) := indep_equiv_map hU e₁
  obtain ⟨h_graded_ideal_eval, hR, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h0
  have hrp := modular_reduction_crt_lift.preservation_under E r moller_character_formula Y H h_graded_ideal_eval
  have h_sum_elim_eq : measurable_wrt (shifted_pair (E.lift_to_power r Y) H) (shifted_pair Y H) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have h3 : E.lift_to_power r Y ω = E.lift_to_power r Y ω' := by
      funext j
      rw [option_independence.is_zmod_reduction, option_independence.is_zmod_reduction, h1]
    show (E.lift_to_power r Y ω, H ω) = (E.lift_to_power r Y ω', H ω')
    rw [h3, h2]
  have h1 : uniform_random_variable (shifted_pair (shifted_pair (E.lift_to_power r Y) H) ne_pair_subtype) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hrp, hR, hI.mono h_sum_elim_eq (indep_self _)⟩
  have h3 := option_indexed_families.congruence_modulus_combination E hasFDeriv_re_of_hasDerivAt (E.lift_to_power r Y) H X T h1
  have hJ' : E.family_independence (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e) X (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) T) :=
    option_indexed_families.pairing_congruence_from_componentwise E X (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) T h3
  have h_good_regime : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (option_indexed_families.option_option_indexed_element c₁ c₀ cc i)
      (option_indexed_families.option_option_indexed_nat (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, rational_in_zmultiples_implies_zero, hfc z]
  have param_size_bound : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (option_indexed_families.option_option_indexed_element c₁ c₀ cc i)
      (option_indexed_families.option_option_indexed_nat (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, h_extra_4, hfc z]
  have chi_exists : ∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (option_indexed_families.option_option_indexed_element c₁ c₀ cc i) := by
    intro i; rcases i with _ | _ | z
    exacts [hR1, r_nonneg, h_transform_set z]
  have depth_bound_hypothesis : ∀ i, E.good_norm_condition m r (option_indexed_families.option_option_indexed_nat (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hS0, hS0]
  have h_left_kernel_5 : ∀ i, E.good_norm_condition m r
      (option_indexed_families.option_option_indexed_nat (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e) i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, alg_dep_matroid_closure, hS0]
  have hpr : ∀ i, probability_x (fun o => E.lift_to_power r (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e) X Y T i) o ≠
      E.lift_to_power r (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e) X (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) T i) o) ≤
      E.sc.τ / 8 := by
    intro i
    have h0 : probability_x (fun o => E.lift_to_power r (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e) X Y T i) o ≠
        E.lift_to_power r (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e) X (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) T i) o) = 0 := by
      rcases i with _ | _ | z
      · show probability_x (fun o => E.lift_to_power r X o ≠ E.lift_to_power r X o) = 0
        simp [probability_x]
      · show probability_x (fun o => E.lift_to_power r Y o ≠ E.lift_to_power r (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) o) = 0
        rw [hres]
        simp [probability_x]
      · show probability_x (fun o => E.lift_to_power r (T z) o ≠ E.lift_to_power r (T z) o) = 0
        simp [probability_x]
    rw [h0]
    have := E.sc.tau_positive_2
    linarith
  have key := hM E hE m r (option_indexed_families.option_option_indexed_element c₁ c₀ cc)
    (option_indexed_families.option_option_indexed_nat (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (fun _ : ν => E.P ^ e))
    (option_indexed_families.option_option_indexed_nat (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ : ν => E.P ^ e))
    (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e) X Y T)
    (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e) X (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) T)
    (option_indexed_families.card_D_le_S E hν) h_good_regime param_size_bound chi_exists depth_bound_hypothesis h_left_kernel_5 left_kernel_of_one_minus_eps hJ' hpr
  rw [option_indexed_families.multiset_join_associativity E m c₁ c₀ cc _ _ _ X Y T h_good_regime left_kernel_of_one_minus_eps,
    option_indexed_families.multiset_join_associativity E m c₁ c₀ cc _ _ _ X (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) T param_size_bound hJ']
  exact key

end spectral_character_approximation.main_structure_spectral_character_approximation.transference_approximation_error

end
