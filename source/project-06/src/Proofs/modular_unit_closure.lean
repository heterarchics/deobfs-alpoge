module
public import Proofs.teichmuller_ring_orbit_bijection

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Real Filter Topology Polynomial Asymptotics
open scoped MatrixGroups Classical

namespace modular_forms_core.A
noncomputable section
variable {O : ValuationSubring ℂ} {a b : ℂ} {θ c F G : dual_pair_separation → ℂ} {P Q : dual_pair_separation}

theorem index_shift_fn (ha : a ∈ O) (hb : b ∈ O.nonunits) : a * b ∈ O.nonunits := by
  rw [O.mem_nonunits_iff] at hb ⊢
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans_lt hb
theorem units_closed_under_mul (ha : a ∉ O.nonunits) (hb : b ∉ O.nonunits) : a * b ∉ O.nonunits := by
  rw [O.mem_nonunits_iff, not_lt] at ha hb ⊢
  rw [map_mul]; exact one_le_mul ha hb
theorem one_is_unit_modular_units_actions : (1 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff]
theorem membership_implies_cauchy (ha : a ∉ O.nonunits) : a ≠ 0 ∧ a⁻¹ ∈ O := by rwa [O.mem_nonunits_iff_or, not_or, not_not] at ha
theorem nonunit_shift_preserves_nonunit (ha : a ∉ O.nonunits) (hb : b - a ∈ O.nonunits) : b ∉ O.nonunits :=
  fun h => ha (by simpa using sub_mem h hb)
theorem unit_shift_by_nonunit_stays_in_O (ha : a ∈ O) (hb : b - a ∈ O.nonunits) : b ∈ O := by simpa using add_mem (O.nonunits_subset hb) ha

theorem lifted_polynomial {ι κ : Type} [Finite ι] [Fintype κ] (d : ι → κ → ℂ) (h1 : ∀ i a, d i a ∈ O)
    (h2 : ∀ i, ∃ a, d i a ∉ O.nonunits) : ∃ u : κ → ℂ, (∀ a, u a ∈ O) ∧ ∀ i, ∑ a, u a * d i a ∉ O.nonunits := by
  have derivation_int_unique : ∀ x : O, IsLocalRing.residue O x = 0 ↔ (x : ℂ) ∈ O.nonunits := fun x =>
    (IsLocalRing.residue_eq_zero_iff x).trans O.coe_mem_nonunits_iff.symm
  have : Infinite (IsLocalRing.ResidueField O) := ⟨fun fin => by
    have := Fintype.ofFinite (IsLocalRing.ResidueField O)
    have l : 1 < Fintype.card (IsLocalRing.ResidueField O) := Fintype.one_lt_card
    have e := FiniteField.pow_card (K := IsLocalRing.ResidueField O)
    generalize Fintype.card (IsLocalRing.ResidueField O) = n at l e
    have dg : (X + C 1 : ℂ[X]).degree < n := by rw [degree_X_add_C]; exact_mod_cast l
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ n - (X + C 1) : ℂ[X]) (by
      rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]; exact_mod_cast (by omega))
    have m := monic_poly_root_in_ring_of_integers (O := O) (monic_X_pow_sub dg) (fun i => by
      simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_C]
      refine sub_mem ?_ (add_mem ?_ ?_) <;> split_ifs <;> simp) hz
    have q : (⟨z, m⟩ : O) ^ n = ⟨z, m⟩ + 1 := Subtype.ext (by simpa [sub_eq_zero] using hz)
    have := congrArg (IsLocalRing.residue O) q
    rw [map_pow, e, map_add, map_one] at this
    simp at this⟩
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i => Fintype.linearCombination (IsLocalRing.ResidueField O) fun a => IsLocalRing.residue O ⟨_, h1 i a⟩)
    fun i => let ⟨a, h⟩ := h2 i; ⟨Pi.single a 1, by simpa using mt (derivation_int_unique ⟨_, h1 i a⟩).1 h⟩
  choose u hu using fun a => IsLocalRing.residue_surjective (x a)
  refine ⟨fun a => u a, fun a => (u a).2, fun i h => hx i ?_⟩
  have := (derivation_int_unique (∑ a, u a * ⟨_, h1 i a⟩)).2 (by simpa using h)
  simpa [hu, Fintype.linearCombination_apply] using this

theorem eval_in_ring_of_domain (h : F ∈ band_bounded_set O θ) (h4 : P.c₄ ∈ O) (ht : θ P ∈ O) : F P ∈ O := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [h, h4, root_of_power_in_ring_of_integers two_ne_zero (by rw [← j_invariant_shifted_equals_c6_sq, j_invariant_cubed_equals_c4]; exact sub_mem (pow_mem h4 3) (ofNat_mem O 1728)), ht]
  | zero => exact zero_mem _
  | one => exact one_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | neg _ _ a => exact neg_mem a
  | mul _ _ _ _ a b => exact mul_mem a b

variable (O θ c P Q) in
def divisibility_by_linear_factor (F : dual_pair_separation → ℂ) : Prop := ∃ G ∈ band_bounded_set O θ, ∃ F' ∈ band_bounded_set O θ, G P ∉ O.nonunits ∧ ∀ R, nonzero_c4_c6 R → G R * F R = (c R - c Q) * F' R
theorem divisibility_by_linear_factor.weighted_sum_of_generators {F₁ F₂ A₁ A₂ : dual_pair_separation → ℂ} (h₁ : divisibility_by_linear_factor O θ c P Q F₁) (h₂ : divisibility_by_linear_factor O θ c P Q F₂) (a₁ : A₁ ∈ band_bounded_set O θ)
    (a₂ : A₂ ∈ band_bounded_set O θ) (g : G ∈ band_bounded_set O θ) (u : G P ∉ O.nonunits)
    (e : ∀ R, nonzero_c4_c6 R → G R * F R = A₁ R * F₁ R + A₂ R * F₂ R) : divisibility_by_linear_factor O θ c P Q F := by
  obtain ⟨G₁, p1, H₁, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := h₁
  obtain ⟨G₂, q_bracket_bound, H₂, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := h₂
  refine ⟨G₁ * G₂ * G, mul_mem (mul_mem p1 q_bracket_bound) g, A₁ * G₂ * H₁ + A₂ * G₁ * H₂,
    add_mem (mul_mem (mul_mem a₁ q_bracket_bound) p2) (mul_mem (mul_mem a₂ p1) pm_identity), units_closed_under_mul (units_closed_under_mul two_pow_le_ack_three ev_negation_identity) u, fun R r => ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply]
  linear_combination G₁ R * G₂ R * e R r + A₁ R * G₂ R * pow_four_le_two_pow R r + A₂ R * G₁ R * four_arg_typed_product R r
theorem divisibility_linear_factor_zero (e : ∀ R, F R = 0) : divisibility_by_linear_factor O θ c P Q F := ⟨1, one_mem _, 0, zero_mem _, one_is_unit_modular_units_actions, by simp [e]⟩
theorem divisibility_linear_factor_difference {θ' : dual_pair_separation → ℂ} (l : band_bounded_set O θ' ≤ band_bounded_set O θ) (bound_g_by_beta_J : Q.c₄ ∈ O) (witt_vector_iterated_verschiebung : θ Q ∈ O)
    (h4 : divisibility_by_linear_factor O θ c P Q fun R => R.c₄ - Q.c₄) (reduction_coordinate_height_dichotomy : divisibility_by_linear_factor O θ c P Q fun R => R.c₆ - Q.c₆)
    (ht : divisibility_by_linear_factor O θ c P Q fun R => θ' R - θ' Q) (h : F ∈ band_bounded_set O θ') : divisibility_by_linear_factor O θ c P Q fun R => F R - F Q := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [divisibility_linear_factor_zero (by simp), h4, reduction_coordinate_height_dichotomy, ht]
  | zero => exact divisibility_linear_factor_zero (by simp)
  | one => exact divisibility_linear_factor_zero (by simp)
  | add _ _ _ _ a b => exact a.weighted_sum_of_generators b (one_mem _) (one_mem _) (one_mem _) one_is_unit_modular_units_actions fun R _ => by simp; ring
  | neg _ _ a => exact a.weighted_sum_of_generators a (neg_mem (one_mem _)) (zero_mem _) (one_mem _) one_is_unit_modular_units_actions fun R _ => by simp; ring
  | mul _ _ p q a b => exact a.weighted_sum_of_generators b (constant_function_in_subring_modular_units_actions (eval_in_ring_of_domain (l q) bound_g_by_beta_J witt_vector_iterated_verschiebung)) (l p) (one_mem _) one_is_unit_modular_units_actions fun R _ => by simp; ring

theorem valuation_coefficient_bounds (T : Finset dual_pair_separation) (l : dual_pair_separation → Filter dual_pair_separation) (ne : ∀ Q, (l Q).NeBot) (hc : c ∈ band_bounded_set O θ)
    (norm_ratio_bound_special : ∀ F ∈ band_bounded_set O θ, ∀ Q, Tendsto F (l Q) (𝓝 (F Q))) (ev : ∀ Q ∈ T, ∀ᶠ R in l Q, nonzero_c4_c6 R ∧ c R ≠ c Q)
    (inj : Set.InjOn c T) (eqn_to_divisor : ∀ Q ∈ T, ∀ F ∈ band_bounded_set O θ, divisibility_by_linear_factor O θ c P Q fun R => F R - F Q) (k : ℕ) :
    ∀ n : dual_pair_separation → ℕ, ∑ Q ∈ T, n Q = k → ∀ F ∈ band_bounded_set O θ, (∀ Q ∈ T, F =O[l Q] fun R => (c R - c Q) ^ n Q) →
      ∃ G ∈ band_bounded_set O θ, ∃ F' ∈ band_bounded_set O θ, G P ∉ O.nonunits ∧
        ∀ R, nonzero_c4_c6 R → G R * F R = (∏ Q ∈ T, (c R - c Q) ^ n Q) * F' R := by
  induction k with
  | zero =>
    refine fun n h F m _ => ⟨1, one_mem _, F, m, one_is_unit_modular_units_actions, fun R _ => ?_⟩
    rw [Finset.prod_eq_one fun Q q => by rw [Finset.sum_eq_zero_iff.1 h Q q, pow_zero]]; rfl
  | succ k ih =>
    intro n h F m o
    obtain ⟨Q, q, n0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne k.succ_ne_zero)
    obtain ⟨n, rfl⟩ : ∃ n' : dual_pair_separation → ℕ, n = fun R => n' R + if R = Q then 1 else 0 :=
      ⟨fun R => n R - if R = Q then 1 else 0, funext fun R => by beta_reduce; split_ifs with e <;> subst_vars <;> omega⟩
    have := ne Q
    have z : F Q = 0 := tendsto_nhds_unique (norm_ratio_bound_special F m Q) ((o Q q).trans_tendsto (by
      simpa using ((norm_ratio_bound_special c hc Q).sub_const (c Q)).pow (n Q + 1)))
    obtain ⟨G, g1, H, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := eqn_to_divisor Q q F m
    simp only [z, sub_zero] at analytic_zeta_polynomial_dependence_result
    obtain ⟨G', p1, H', p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := ih n (by simpa [Finset.sum_add_distrib, q] using h) H g2 fun Q' q' => by
      have b := (((norm_ratio_bound_special G g1 Q').isBigO_one ℂ).mul (o Q' q'))
      by_cases e : Q' = Q
      · subst e
        refine (b.mul (isBigO_refl (fun R => (c R - c Q')⁻¹) _)).congr' ?_ ?_ <;> filter_upwards [ev Q' q'] with R r <;>
          have := sub_ne_zero.2 r.2
        · rw [analytic_zeta_polynomial_dependence_result R r.1]; field_simp
        · rw [if_pos rfl]; field_simp; ring
      · have n1 : c Q' - c Q ≠ 0 := sub_ne_zero.2 fun k => e (inj q' q k)
        have t := (norm_ratio_bound_special c hc Q').sub_const (c Q)
        refine (b.mul ((t.inv₀ n1).isBigO_one ℂ)).congr' ?_ (.of_forall fun R => by simp [e])
        filter_upwards [ev Q' q', t.eventually_ne n1] with R r k
        rw [analytic_zeta_polynomial_dependence_result R r.1]; field_simp
    refine ⟨G' * G, mul_mem p1 g1, H', p2, units_closed_under_mul two_pow_le_ack_three eta2_over_eta3_cubed, fun R r => ?_⟩
    simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', if_pos q, Pi.mul_apply]
    linear_combination G' R * analytic_zeta_polynomial_dependence_result R r + (c R - c Q) * pow_four_le_two_pow R r

def adjoin_subalgebra (Q : dual_pair_separation) (τ : ℍ) : dual_pair_separation := ⟨τ, Q.u * (discriminant_j_invariant τ / discriminant_j_invariant Q.τ) ^ ((6 : ℕ) : ℂ)⁻¹, by
  rw [mul_pow, Complex.cpow_nat_inv_pow _ (by norm_num), Q.abbrev_polynomial_in_X, mul_div_cancel₀ _ (discriminant_nonzero_valuation_height_bounds_5_3 _)]⟩
theorem tendsto_modular_transform {N k : ℕ} [Fact (1 < N)] (h : Hom O N k F) (Q : dual_pair_separation) :
    Tendsto F (map (adjoin_subalgebra Q) (𝓝[≠] Q.τ)) (𝓝 (F Q)) := by
  obtain ⟨_, ⟨f, A, φ, a, b⟩, rfl⟩ := h
  have d : Continuous discriminant_j_invariant := by
    rw [funext equals_pi12_discriminant]; exact continuous_const.mul CuspForm.discriminant.holo'.continuous
  have e : Tendsto (fun τ => (adjoin_subalgebra Q τ).u) (𝓝 Q.τ) (𝓝 Q.u) := by
    have := (((d.tendsto Q.τ).div_const (discriminant_j_invariant Q.τ)).cpow (tendsto_const_nhds (x := ((6 : ℕ) : ℂ)⁻¹))
      (by simp [discriminant_nonzero_valuation_height_bounds_5_3])).const_mul Q.u
    rwa [div_self (discriminant_nonzero_valuation_height_bounds_5_3 _), Complex.one_cpow, mul_one] at this
  rw [tendsto_map'_iff]
  simp only [Function.comp_def, Pi.mul_apply, Pi.pow_apply, b, q_factor]
  exact (((a.mdiff_from (zero_lt_one.trans Fact.out)).continuous.tendsto _).mul
    ((tendsto_const_nhds.div e (denominator_nonzero_modular_units_actions Q)).pow k)).mono_left nhdsWithin_le_nhds
theorem tendsto_modular_transform_ring {N k : ℕ} [Fact (1 < N)] (t : Hom O N k θ) (h : F ∈ band_bounded_set O θ) (Q : dual_pair_separation) :
    Tendsto F (map (adjoin_subalgebra Q) (𝓝[≠] Q.τ)) (𝓝 (F Q)) := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [tendsto_const_nhds, tendsto_modular_transform (O := O) (N := N) c4_is_hom_weight_2 Q, tendsto_modular_transform (O := O) (N := N) c6_is_hom_weight_3 Q, tendsto_modular_transform t Q]
  | zero => exact tendsto_const_nhds
  | one => exact tendsto_const_nhds
  | add _ _ _ _ a b => exact a.add b
  | neg _ _ a => exact a.neg
  | mul _ _ _ _ a b => exact a.mul b

theorem regular_of_cuspidal (h : no_nontrivial_self_pairs Q.τ) : nonzero_c4_c6 Q := by
  have k : Nat.card {g : SL(2, ℤ) // g • Q.τ = Q.τ} ≤ Nat.card ({1, -1} : Set SL(2, ℤ)) := by
    refine Nat.card_mono (s := {g : SL(2, ℤ) | g • Q.τ = Q.τ}) (Set.toFinite _) fun g e => ?_
    obtain ⟨k, hk⟩ := h g.1 ⟨by simp, by
      have := congrArg UpperHalfPlane.coe (show g • Q.τ = Q.τ from e)
      have a := automorphy_factor_nonzero g Q
      rw [coe_specialLinearGroup_apply, div_eq_iff (by simpa [iterate_bound_arithmetic.sigma_denominator] using a)] at this
      simpa [mul_comm] using this⟩
    have d := g.2
    rw [hk, det_smul, det_one, mul_one, Fintype.card_fin, sq_eq_one_iff] at d
    rcases d with rfl | rfl
    exacts [.inl (Subtype.ext (by simpa using hk)), .inr (Subtype.ext (by simpa using hk))]
  rw [j_invariant_six_properties_conjunction.2.2.2.2.2, Nat.card_coe_set_eq] at k
  have := k.trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_singleton] at this
  split_ifs at this with a b
  · omega
  · omega
  exact ⟨fun e => a (by rw [j_invariant_cubed_equals_c4, e]; simp), fun e => b (sub_eq_zero.1 (by rw [j_invariant_shifted_equals_c6_sq, e]; simp))⟩

theorem mdifferentiable_bigO_j_invariant {f : ℍ → ℂ} (hf : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f) (g : nonzero_c4_c6 Q) :
    (∀ᶠ τ in 𝓝[≠] Q.τ, modular_j_invariant_ratio τ ≠ modular_j_invariant_ratio Q.τ) ∧
      ∀ m : ℕ, m ≤ analytic_order f Q.τ → f =O[𝓝[≠] Q.τ] fun τ => (modular_j_invariant_ratio τ - modular_j_invariant_ratio Q.τ) ^ m := by
  have and_of_pred : ∀ f : ℍ → ℂ, MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f →
      AnalyticAt ℂ (fun z => f (ofComplex z)) Q.τ := fun f h =>
    (UpperHalfPlane.mdifferentiable_iff.1 h).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds Q.τ.2)
  have t : Tendsto UpperHalfPlane.coe (𝓝[≠] Q.τ) (𝓝 Q.τ) :=
    (UpperHalfPlane.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds
  have o := j_invariant_six_properties_conjunction.2.1 Q.τ
  rw [if_neg (by rw [j_invariant_cubed_equals_c4]; exact pow_ne_zero _ g.1), if_neg fun e => pow_ne_zero 2 g.2 (by rw [← j_invariant_shifted_equals_c6_sq, e, sub_self])] at o
  obtain ⟨h, h1, h2, h3⟩ := (((and_of_pred _ j_invariant_six_properties_conjunction.2.2.2.2.1.choose_spec.2.1).sub analyticAt_const).analyticOrderAt_eq_natCast
    (n := 1)).1 o
  replace h3 := t.eventually h3
  simp only [Pi.sub_apply, ofComplex_apply, pow_one, smul_eq_mul] at h3
  have h4 := h1.continuousAt.tendsto.comp t
  refine ⟨?_, fun m l => ?_⟩
  · filter_upwards [h3, h4.eventually_ne h2, self_mem_nhdsWithin] with τ a b c
    exact sub_ne_zero.1 (a ▸ mul_ne_zero (sub_ne_zero.2 (mt UpperHalfPlane.ext c)) b)
  obtain ⟨k, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := (natCast_le_analyticOrderAt (and_of_pred f hf)).1 l
  replace degree_formula_local_embedding_approximation := t.eventually degree_formula_local_embedding_approximation
  simp only [ofComplex_apply, smul_eq_mul] at degree_formula_local_embedding_approximation
  refine ((isBigO_refl (fun τ => (modular_j_invariant_ratio τ - modular_j_invariant_ratio Q.τ) ^ m) _).mul
    (((ceiling_quotient_formula.continuousAt.tendsto.comp t).div (h4.pow m) (pow_ne_zero _ h2)).isBigO_one ℂ)).congr' ?_ (by simp)
  filter_upwards [h3, h4.eventually_ne h2, degree_formula_local_embedding_approximation] with τ a b c
  simp only [Function.comp, Pi.div_apply] at b ⊢
  rw [a, c, mul_pow]; field_simp
end
end modular_forms_core.A
