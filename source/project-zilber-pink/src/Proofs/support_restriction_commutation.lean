module
public import Proofs.teichmuller_weight_filtration

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K] {N : ℝ}

theorem d_zero_for_large_index {I : spanning_communicator_condition dep} (hI : N ≤ degree_2 p 1 I) (Q : forall_D_t_T_o_m_x_R p dep K N) : D p K I Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  obtain ⟨b, hb, hab⟩ := derivation_support_bound ha
  refine (mem_open_sublevel_iff.1 Q.2 b hb).not_ge (hI.trans ?_)
  rw [weight_equals_digit_sum 1 b, hab, ← map_additivity_witt_vector_filtration_construction, ← weight_equals_digit_sum, total_degree_add]
  exact le_add_of_nonneg_left (weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) a)

theorem prime_le_norm_bound {I : spanning_communicator_condition dep} {l : ι} (h : p ^ dep l ≤ iterated_power_tower_bounded_height_finiteness p I l) : (p : ℝ) ≤ degree_2 p 1 I := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hh : (p : ℝ) ^ dep l ≤ iterated_power_tower_bounded_height_finiteness p I l := by exact_mod_cast h
  simp only [weight_one_eval_formula, Pi.one_apply, one_mul]
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => by positivity) (Finset.mem_univ l))
  rw [le_div_iff₀ (pow_pos hp _)]
  nlinarith [mul_le_mul_of_nonneg_right hh hp.le]

section image
variable {A : Type} [CommRing A] [Algebra K A] {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep} {ν : ι → ℕ → A}

theorem support_restriction_commutation (h : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) (hν : ∀ l i, ν l i ∈ coefficient_submodule p K T (Pi.single l (p ^ i)))
    (hT : growth_data_exponential_sum_lattice_energy p K ν T) (ε : A →ₗ[K] filtration_dual p dep K N) (hε : ∀ I, ε (T.coeff I) = compose_single p K N I)
    (S : (ι → ℕ) → Prop) :
    (restrictSupport K {a : spanning_communicator_condition dep | S (exists_val_separator p a)}).map (ε.comp (gen dep K ν).toLinearMap) =
      dual_annihilator_of_submodule p dep K N (restrictSupport K {a : spanning_communicator_condition dep | ¬ S (iterated_power_tower_bounded_height_finiteness p a)}) := by
  rw [restrict_support_eq_span_of_complement]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.span_le.2 ?_ : coefficient_submodule p K T (exists_val_separator p a) ≤
      (Submodule.span K (compose_single p K N '' {I : spanning_communicator_condition dep | ¬ S (iterated_power_tower_bounded_height_finiteness p I)}ᶜ)).comap ε)
      (gen_monomial_mem_weight h hν a)
    rintro _ ⟨I, hI, rfl⟩
    exact Submodule.mem_comap.2 (Submodule.subset_span ⟨I, fun hn => hn (hI ▸ ha), (hε I).symm⟩)
  · rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, h_phi_prop_3⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a (ha : exists_val_separator p a = iterated_power_tower_bounded_height_finiteness p I) => ?_) hφ, ?_⟩
    · show S (exists_val_separator p a)
      exact ha ▸ not_not.1 hI
    · rw [LinearMap.comp_apply, h_phi_prop_3, hε]
end image

variable (p K N) in
def zero_map_to_module : Module.End K (forall_D_t_T_o_m_x_R p dep K N) →ₗ[K] filtration_dual p dep K N := LinearMap.llcomp K _ _ _ (compose_single p K N 0)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem end_map_multiplicative (u u' : Module.End K (forall_D_t_T_o_m_x_R p dep K N)) :
    zero_map_to_module p K N (u * u') = u'.dualMap (zero_map_to_module p K N u) := rfl

theorem existence_approximate_bound [CharP K p] [Infinite K] {c : ℕ → ℕ} (hc : witt_vector_multiplicative_function p c) (hN : N ≤ p) :
    ∃ π : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →ₗ[K] filtration_dual p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : spanning_communicator_condition dep | S (exists_val_separator p a)}).map π =
        dual_annihilator_of_submodule p dep K N (restrictSupport K {a : spanning_communicator_condition dep | ¬ S (iterated_power_tower_bounded_height_finiteness p a)})) ∧
      ∀ (z : ι → ℤ) (B M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)), B.map π = dual_annihilator_of_submodule p dep K N M →
        (B.map (LinearMap.mulLeft K (product_expansion_from_integer_weights p dep c K z))).map π =
          dual_annihilator_of_submodule p dep K N (M.comap (transpose_2 dep K (int_to_witt_vector p K z)).toLinearMap) := by
  obtain ⟨t, ht, h_theta_zero, pred_trace⟩ := commuting_family_endomorphism_realization (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, h_exists_28, complex_sign_to_zmod2⟩ := ht.commuting_family_realization
  have h_37 : (p : A) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap K A) (CharP.cast_eq_zero K p)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ I l i, dep l ≤ i → p ^ i ≤ iterated_power_tower_bounded_height_finiteness p I l → T.coeff I = 0 := fun I l i hi hle => by
    have total_coeff_degree := hN.trans (prime_le_norm_bound ((Nat.pow_le_pow_right hp1 hi).trans hle))
    refine hf ((h_exists_28 I).trans ((LinearMap.ext fun Q => Subtype.ext ?_).trans (map_zero f).symm))
    exact (h_theta_zero I Q).trans (d_zero_for_large_index total_coeff_degree Q)
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, H_product_rule⟩ := hT.bounded_factorization hc K (Finset.univ.sup dep) fun I l => house_zero_eq_zero_house_function_and_theta_polynomials I l _ (hM l)
  have h_nonneg_5 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    have hbot : coefficient_submodule p K T (Pi.single l (p ^ i)) = ⊥ := Submodule.span_eq_bot.2
      fun _ ⟨I, hI, e⟩ => e.trans (house_zero_eq_zero_house_function_and_theta_polynomials I l i hi (by simp [hI]))
    simpa [hbot] using hν l i
  have hgr : growth_data_exponential_sum_lattice_energy p K ν T := H_product_rule ▸ is_witt_vector_prod h_37 h_nonneg_5 _
  have hε : ∀ I, ((zero_map_to_module p K N).comp f.toLinearMap) (T.coeff I) = compose_single p K N I := by
    intro I
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h_exists_28, dual_coefficient_eval_apply,
      ← constantCoeff_D_eq_coeff (p := p) I (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep), ← h_theta_zero]
    rfl
  refine ⟨_, support_restriction_commutation hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he : f (gen dep K ν (product_expansion_from_integer_weights p dep c K z)) = val t (int_to_witt_vector p K z) := by
    rw [gen_of_witt_construction hc.zero h_nonneg_5 hM, ← H_product_rule, ← complex_sign_to_zmod2, triplet_structure.map_teichmuller_2]
  have hinv : ∀ y y' : triplet_structure p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' hy Q =>
    Subtype.ext (by rw [pred_trace, pred_trace, ← ahs_additive, hy, one_zero_id]; rfl)
  rw [← restrict_support_map_dual_map (pred_trace (int_to_witt_vector p K z)) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
    mul_comm (product_expansion_from_integer_weights p dep c K z) φ, map_mul, he, end_map_multiplicative]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator
