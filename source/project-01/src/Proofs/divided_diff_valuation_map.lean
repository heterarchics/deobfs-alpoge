module
public import Proofs.weight_graded_algebra_map

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

theorem divisibility_vanishes {I : spanning_communicator_condition dep} (hI : N ≤ degree_2 p 1 I) (Q : filtration_submodule_graded_ideal_witt_constructions p dep K N) : D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨b, hb, hab⟩ := hasse_derivative_support_weight_bound ha
  have h1 : degree_2 p 1 b = degree_2 p 1 (a + I) := by rw [weight_equals_digit_sum, weight_equals_digit_sum, hab, map_additive_on_ideal]
  have h2 := mem_open_sublevel_iff.1 Q.2 b hb
  have h3 := weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [total_degree_add] at h1
  linarith

theorem valuation_lower_bound_teichmuller_coefficient_annihilator {I : spanning_communicator_condition dep} {l : ι} (h : p ^ dep l ≤ iterated_power_tower_bounded_height_finiteness p I l) : (p : ℝ) ≤ degree_2 p 1 I := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [weight_one_eval_formula]
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => by simp only [Pi.one_apply]; positivity) (Finset.mem_univ l))
  have h' : (p : ℝ) ^ dep l ≤ iterated_power_tower_bounded_height_finiteness p I l := by exact_mod_cast h
  rw [Pi.one_apply, one_mul, le_div_iff₀ (pow_pos hp _), mul_comm]
  exact mul_le_mul_of_nonneg_right h' hp.le

section image
variable {A : Type} [CommRing A] [Algebra K A] {T : computable_with_exp_bound A dep} {ν : ι → ℕ → A}

theorem support_restriction_complementary_identity (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) (hν : ∀ l i, ν l i ∈ divided_power_coefficient_submodule p K T (Pi.single l (p ^ i)))
    (hT : filtration_data_structure_module_map_teichmuller p K ν T) (ε : A →ₗ[K] filtration_dual p dep K N) (hε : ∀ I, ε (T.coeff I) = eval_tuple p K N I) (S : (ι → ℕ) → Prop) :
    (restrictSupport K {a : spanning_communicator_condition dep | S (digit_sequence_via_map_domain p a)}).map (ε.comp (gen dep K ν).toLinearMap) =
      dual_annihilator_of_submodule p dep K N (restrictSupport K {a : spanning_communicator_condition dep | ¬ S (iterated_power_tower_bounded_height_finiteness p a)}) := by
  rw [annihilator_of_restrict_support]
  apply le_antisymm
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.map_span_le ε _ _).2 ?_ ⟨_, monomial_in_weight_piece h hν a, rfl⟩
    rintro _ ⟨I, hI, rfl⟩
    rw [hε]
    exact Submodule.subset_span ⟨I, fun h => h (hI ▸ ha), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, h_phi_prop_3⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a ha => ?_) hφ, ?_⟩
    · rw [Set.mem_ofPred_eq, show digit_sequence_via_map_domain p a = iterated_power_tower_bounded_height_finiteness p I from ha]
      exact not_not.1 hI
    · rw [LinearMap.comp_apply, h_phi_prop_3, hε]
end image

variable (p K N) in
def zero_map_to_module : Module.End K (filtration_submodule_graded_ideal_witt_constructions p dep K N) →ₗ[K] filtration_dual p dep K N := LinearMap.llcomp K _ _ _ (eval_tuple p K N 0)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem end_map_multiplicative (u u' : Module.End K (filtration_submodule_graded_ideal_witt_constructions p dep K N)) :
    zero_map_to_module p K N (u * u') = u'.dualMap (zero_map_to_module p K N u) := rfl

theorem bracketing_existence_bound [CharP K p] [Infinite K] {c : ℕ → ℕ} (hc : additive_polynomial_condition p c) (hN : N ≤ p) :
    ∃ π : computable_with_exp_bound K dep →ₗ[K] filtration_dual p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : spanning_communicator_condition dep | S (digit_sequence_via_map_domain p a)}).map π =
        dual_annihilator_of_submodule p dep K N (restrictSupport K {a : spanning_communicator_condition dep | ¬ S (iterated_power_tower_bounded_height_finiteness p a)})) ∧
      ∀ (z : ι → ℤ) (B M : Submodule K (computable_with_exp_bound K dep)), B.map π = dual_annihilator_of_submodule p dep K N M →
        (B.map (LinearMap.mulLeft K (product_expansion_from_integer_weights p dep c K z))).map π =
          dual_annihilator_of_submodule p dep K N (M.comap (sqrt_eight_lambda_eta dep K (int_to_witt_vector p K z)).toLinearMap) := by
  obtain ⟨t, ht, h_theta_zero, pred_trace⟩ := divided_power_module_end_realization (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, h_exists_28, complex_sign_to_zmod2⟩ := ht.divided_power_lift_existence
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ I l i, dep l ≤ i → p ^ i ≤ iterated_power_tower_bounded_height_finiteness p I l → T.coeff I = 0 := fun I l i hi h => by
    apply hf
    rw [h_exists_28, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [h_theta_zero]
    exact divisibility_vanishes (hN.trans (valuation_lower_bound_teichmuller_coefficient_annihilator ((Nat.pow_le_pow_right hp1 hi).trans h))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, H_product_rule⟩ := hT.gen_from_step_converse hc K (Finset.univ.sup dep) fun I l => house_zero_eq_zero_house_function_and_theta_polynomials I l _ (hM l)
  have h_nonneg_5 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact house_zero_eq_zero_house_function_and_theta_polynomials I l i hi (by rw [hI, Pi.single_eq_same])
  have hgr : filtration_data_structure_module_map_teichmuller p K ν T := H_product_rule ▸ witt_bound_product hp h_nonneg_5 _
  have hε : ∀ I, ((zero_map_to_module p K N).comp f.toLinearMap) (T.coeff I) = eval_tuple p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h_exists_28, dual_coefficient_eval_apply, ← constant_coeff_hasse_derivative (p := p), ← h_theta_zero]
    rfl
  refine ⟨_, support_restriction_complementary_identity hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he : f (gen dep K ν (product_expansion_from_integer_weights p dep c K z)) = val t (int_to_witt_vector p K z) := by
    rw [gen_eq_eval_prod_teichmuller hc.zero h_nonneg_5 hM, ← H_product_rule, ← complex_sign_to_zmod2, valuation_ring_structure.witt_map_teichmuller_graded_ideal_witt_constructions]
  have hinv : ∀ y y' : valuation_ring_structure p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' h Q => by
    apply Subtype.ext
    rw [pred_trace, pred_trace, ← trdeg_extension_additivity, h, one_zero_id, AlgHom.id_apply]
  rw [← dual_map_annihilator_comap (pred_trace (int_to_witt_vector p K z)) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, end_map_multiplicative]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
