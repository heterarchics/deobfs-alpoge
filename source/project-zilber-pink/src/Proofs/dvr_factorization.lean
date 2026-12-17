import Proofs.property_transfer_ring_hom
import Proofs.bezout_coprime_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {p : ℕ} {O K : Type} [CommRing O] [Field K]

theorem dvr_element_factorization_pade_approximation_main (pa : p_adic_complete_regular p O) (m : (project_onto_lie_g p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ (i : ℕ) (u : O), IsUnit u ∧ a = p ^ i * u := by
  have f : FiniteMultiplicity (p : O) a := by_contra fun h => n (krull_intersection_zero pa (FiniteMultiplicity.not_iff_forall.1 h))
  obtain ⟨c, h, k⟩ := f.exists_eq_pow_mul_and_not_dvd
  exact ⟨_, c, is_unit_of_not_dvd_maximal pa m k, h⟩
theorem dvr_is_domain_pade_approximation_main_2 (pa : p_adic_complete_regular p O) (m : (project_onto_lie_g p O).IsMaximal) : IsDomain O := by
  have : Nontrivial O := nontrivial_of_ne 1 0 fun h => m.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ zero_mem _))
  have : NoZeroDivisors O := ⟨fun {a b} h => or_iff_not_imp_left.2 fun n => by
    obtain ⟨i, u, v, rfl⟩ := dvr_element_factorization_pade_approximation_main pa m n
    exact ((pa.1.pow i).mul v.isRegular).1 (h.trans (mul_zero _).symm)⟩
  exact NoZeroDivisors.to_isDomain O
theorem dvr_divisibility_total (pa : p_adic_complete_regular p O) (m : (project_onto_lie_g p O).IsMaximal) (a b : O) : a ∣ b ∨ b ∣ a := by
  by_cases h : a = 0
  · exact .inr (h ▸ dvd_zero b)
  by_cases k : b = 0
  · exact .inl (k ▸ dvd_zero a)
  obtain ⟨i, u, v, rfl⟩ := dvr_element_factorization_pade_approximation_main pa m h
  obtain ⟨j, u', v', rfl⟩ := dvr_element_factorization_pade_approximation_main pa m k
  exact (le_total i j).imp (fun l => v.mul_right_dvd.2 ((pow_dvd_pow _ l).mul_right _))
    fun l => v'.mul_right_dvd.2 ((pow_dvd_pow _ l).mul_right _)
theorem dvr_valuation_subring_existence {ρ : O →+* LaurentSeries K} (pa : p_adic_complete_regular p O) (m : (project_onto_lie_g p O).IsMaximal) (ke : RingHom.ker ρ = project_onto_lie_g p O) :
    ∃ (F : Type) (_ : Field F) (ι : O →+* F) (𝒪 : ValuationSubring F), Function.Injective ι ∧
      ∀ x, x ∈ 𝒪 ↔ ∃ o, ρ o ∈ (embed_to_r_vector K).range ∧ ι o = x := by
  have := dvr_is_domain_pade_approximation_main_2 pa m
  have : ValuationRing O := { cond' := fun a b => (dvr_divisibility_total pa m a b).elim (fun ⟨c, h⟩ => ⟨c, .inl h.symm⟩) fun ⟨c, h⟩ => ⟨c, .inr h.symm⟩ }
  let S := ((embed_to_r_vector K).range.comap ρ).map (algebraMap O (FractionRing O))
  have k : ∀ o, algebraMap O _ o ∈ S ∨ (algebraMap O _ o)⁻¹ ∈ S := fun o => by
    by_cases z : ρ o = 0
    · exact .inl ⟨o, ⟨0, (map_zero _).trans z.symm⟩, rfl⟩
    obtain ⟨u, rfl⟩ := is_unit_of_not_dvd_maximal pa m fun h => z (ke.ge (mem_span_singleton.2 h))
    exact (ValuationRing.isInteger_or_isInteger (PowerSeries K) (ρ u)).imp (fun h => ⟨_, h, rfl⟩)
      fun ⟨s, h⟩ => ⟨u⁻¹.1, ⟨s, h.trans (map_units_inv ρ u).symm⟩, map_units_inv _ u⟩
  refine ⟨FractionRing O, inferInstance, algebraMap _ _, ⟨S, fun x => ?_⟩, IsFractionRing.injective _ _, fun _ => Iff.rfl⟩
  obtain ⟨o, rfl⟩ | ⟨o, h⟩ := ValuationRing.isInteger_or_isInteger O x
  · exact k o
  · have := k o
    rw [h, inv_inv] at this
    exact this.symm
theorem laurent_exponent_ordering {s : PowerSeries K} {a : LaurentSeries K} (h : embed_to_r_vector K s * a ≠ 0) : a.order ≤ (embed_to_r_vector K s * a).order := by
  rw [HahnSeries.order_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), le_add_iff_nonneg_left]
  exact not_lt.1 fun l => left_ne_zero_of_mul h (HahnSeries.coeff_order_eq_zero.1 ((PowerSeries.coeff_coe s _).trans (if_pos l)))

theorem epsilon_ratio_multiplicative (w : loc_global_hypotheses) (el : formal_etale_algebraic_uniqueness) (conditional_select : base_change_and_descent_property) (hc : hypothesis_valuation_algebraicity) (theta_specialization : adic_lifting_and_extension_condition) (etale_and_subring : over_implies_property) : def_pade_approximation_main_2 := Q_from_P_via_transfer conditional_select <| Q_from_P_via_transfer hc <| Q_from_P_via_transfer theta_specialization <| Q_from_P_via_transfer etale_and_subring <|
    Q_holds_for_large_primes fun D 𝒞 p _ e _ h3 _ etale_and_subring _ theta_specialization _ hc _ conditional_select N k M countable_mv_polynomial a m U φ I _ _ n a' κ V π x' g ⟨m', h_m_prime_bound, hm, component_x, F⟩ O K _ _ _ ρ z pa trace_zero_sl2_subalgebra ke fin_sum_inclusion => by
  have max_bound_bounded_arithmetic_instances_3_2 : (project_onto_lie_g p O).IsMaximal := ke ▸ RingHom.ker_isMaximal_of_surjective ρ trace_zero_sl2_subalgebra
  have p0 : (p : O) ∈ RingHom.ker ρ := ke.ge (Ideal.mem_span_singleton_self _)
  obtain ⟨Q, _, ι, 𝒪, nat_log_eval, h_dvr_data⟩ := dvr_valuation_subring_existence pa max_bound_bounded_arithmetic_instances_3_2 ke
  have index_map_apply := option_degree_weight w e.toLoc
  have : CharZero e.W := (e.w.V.subtype.comp e.ι).charZero
  have : CharZero Q := charZero_of_injective_ringHom (f := ι.comp (z.comp V.j))
    (nat_log_eval.comp (injective_of_p_regular (p_regular_of_maximal index_map_apply.2.2.1 max_bound_bounded_arithmetic_instances_3_2.ne_top _) index_map_apply.2.1 pa.1))
  have : CharP K p := (CharP.charP_iff_prime_eq_zero hasDerivAt_product_scaled).2 ((algebraMap K (LaurentSeries K)).injective (by
    rw [map_natCast, map_zero, ← map_natCast ρ]; exact p0))
  have P := theta_specialization M countable_mv_polynomial a m a' m' N κ V _ x' _ F
  have conditional_select := conditional_select _ N a m a' m' κ _ V.j (π.comp I.x) x' (g * n.map V.j * I.e.map π)
  have H := ((conditional_select.2 P.1).2.1 V.pad).1
  obtain ⟨i, f, o, -⟩ := e.full_system_cond.fn _ a' m'
  have f1 : x' (f i) = 1 := sub_eq_zero.1 (by
    simpa [val] using H (X (.inr (.inl (f i))) - 1) fun α y ξ index_map_2 Γ ⟨_, _, _, _, _, u, _⟩ => by simp [val, co_single_index_eq_pi o u])
  obtain ⟨T, hT, t⟩ := ((hc M countable_mv_polynomial a m a' m' N κ).2 Q _ _ _ _ ((conditional_select.1 Q (ι.comp z)).1 H)).2.2 i f 𝒪 o fun r => (h_dvr_data _).2 ⟨_, fin_sum_inclusion r, rfl⟩
  obtain ⟨b, graded_alg_hom_iterated, c, map_ofReal_formula, η, η', g₁, g₂, ξ, ζ, o₁, o₂, e₁, e₂⟩ := e.full_system_cond.perturbed_matrix _ a' m' i f o K (ρ.comp (z.comp x')) ⟨T, hT, fun l u => by
    have k : ∀ l', ∃ s, ρ (z (x' (f l'))) = embed_to_r_vector K s * ρ (z (x' (f l))) := fun l' => by
      obtain ⟨r, ⟨s, h⟩, v⟩ := (h_dvr_data _).1 ((t l u).2 l')
      refine ⟨s, ?_⟩
      rw [h, ← map_mul]
      exact congrArg ρ (nat_log_eval (((map_mul ι _ _).trans ((eq_div_iff (t l u).1).1 v)).symm))
    refine ⟨fun h => ?_, fun l' h => ?_⟩
    · obtain ⟨s, k⟩ := k i
      rw [f1, map_one, map_one, show ρ (z (x' (f l))) = 0 from h, mul_zero] at k
      exact one_ne_zero k
    · obtain ⟨s, k⟩ := k l'
      exact (laurent_exponent_ordering (k ▸ h)).trans_eq (congrArg _ k.symm)⟩
  let q := RingHom.quotientKerEquivOfSurjective trace_zero_sl2_subalgebra
  obtain ⟨ζ₁, ⟨integer_matrix_one, total_scale⟩, -⟩ := el p _ _ O η hasDerivAt_product_scaled ⟨c.list_to_fin_function, c.exists_compl_x⟩ (etale_and_subring M countable_mv_polynomial c map_ofReal_formula M countable_mv_polynomial a' m' η g₁ 1 ⟨1, Nat.coprime_one_left p, positive_d⟩ o₁)
    (RingHom.ker ρ) (ke ▸ pa.2) p0 (z.comp x') (q.symm.toRingHom.comp ξ)
    (RingHom.ext fun r => q.symm_apply_eq.2 (RingHom.congr_fun e₁ r))
  have one_le_I_one : matrix_degree_bounded.map_int_to_rat (1 : gl_int D.n).1 = 1 := norm_one_integral_extension_automorphism
  obtain ⟨V', π', ζ', z', h', v1, v2, -, F'⟩ := P.2.2.2.2.2.2 b graded_alg_hom_iterated c map_ofReal_formula 1 (one_mem _) η g₁ η' g₂ o₁ (one_le_I_one ▸ o₂) O z ζ₁ pa.2 total_scale
  rw [one_le_I_one, map_preserves_one_p_adic_valuation_galois_2, one_mul, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc, Matrix.map_map, ← RingHom.coe_comp, h'.1] at F'
  refine ⟨V', z', b, π', _, _, h', ⟨graded_alg_hom_iterated, h_m_prime_bound, hm.comp h', ?_, F'⟩, v1, fun r => ⟨ζ r, ?_⟩⟩
  · rw [Units.val_mul, coe_units_inv]
    exact (bounded_mul_F (map_weight_support_and_adic_conditions_3 (bounded_mul_F (property_z_monotone_in_R (over_structure_implies_unit_and_weight o₂).1) (action_inverse_id (property_z_monotone_in_R (over_structure_implies_unit_and_weight o₁).1))) _) (map_weight_support_and_adic_conditions_3 (property_z_monotone_in_R component_x) _)).1
  · rw [← RingHom.comp_assoc, v2]
    exact (RingHom.congr_fun e₂ r).symm.trans (q.symm_apply_eq.1 (RingHom.congr_fun integer_matrix_one (η' r)).symm)

end almost_complex_lattice_automorphic.pade_approximation_main
