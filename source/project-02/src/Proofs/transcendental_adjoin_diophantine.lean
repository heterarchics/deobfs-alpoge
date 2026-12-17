import Proofs.diophantine_tuple_repackage
import Proofs.bivariate_poly_transcendence

noncomputable section

open bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.valuation_bound_main_theorem.valuation_subring_approximation_3

namespace bounded_height_framework.height_valuation_transfer.diophantine_adjoin_transcendence

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : auxiliary_polynomial_system_height_bound_transcendence L K} {b : Fin (X.M + 1)}

theorem singleton_index_span_membership_characterization {R : Set K} {ι : Type} [Fintype ι] [Unique ι] (z : ι → K) (w : K) :
    w ∈ span_closed R z ↔ ∃ c ∈ R, w = c * z default :=
  ⟨fun ⟨c, hc, h⟩ => ⟨c default, hc _, by simpa using h⟩, fun ⟨c, hc, h⟩ => ⟨fun _ => c, fun _ => hc, by simpa using h⟩⟩

theorem localization_span_equals_integral_subgroup (q : PrimeSpectrum (X.local_deriv_bound b)) (g : X.local_deriv_bound b) (hg : g ∈ q.asIdeal)
    (h : ∀ a ∈ q.asIdeal, ∃ t ∉ q.asIdeal, ∃ c, t * a = c * g) : span_closed (X.stalk_image_subring b q) ![(g : K)] = localization_set X b q := by
  ext w
  rw [singleton_index_span_membership_characterization]
  constructor
  · rintro ⟨c, ⟨s, hs, hc⟩, rfl⟩
    exact ⟨s, ⟨_, hc⟩ * g, hs, q.asIdeal.mul_mem_left _ hg, by simp [mul_assoc]⟩
  · rintro ⟨s, a, hs, ha, hw⟩
    obtain ⟨t, ht, c, hc⟩ := h a ha
    have hc' : (t : K) * a = c * g := congrArg Subtype.val hc
    have h1 := not_in_span_implies_nonzero hs
    have h2 := not_in_span_implies_nonzero ht
    refine ⟨c * (s : K)⁻¹ * (t : K)⁻¹, (center_subring q).mul_mem ((center_subring q).mul_mem (element_in_localization_at_prime q c.2)
      (inverse_outside_prime_in_localization hs)) (inverse_outside_prime_in_localization ht), ?_⟩
    rw [← hw] at hc'
    simp only [Matrix.cons_val_fin_one]
    field_simp
    linear_combination hc'

theorem exists_generator_2 (Δ : delta_structure X) [Unique (Fin Δ.count)] [Unique (Fin Δ.size)]
    [IsPrincipalIdealRing (X.local_deriv_bound b)] (e : X.local_deriv_bound b) (he : Squarefree e) (hΔ : ∀ j l, eqn_poly Δ b j l = e)
    (q : PrimeSpectrum (X.local_deriv_bound b)) : ∃ (z : Fin 1 → K) (ι : _), local_solution_data_height_valuation_transfer Δ b q z ι := by
  obtain ⟨P, hP⟩ := (IsPrincipalIdealRing.principal q.asIdeal).principal
  have hmem : ∀ a, a ∈ q.asIdeal ↔ ∃ c, c * P = a := fun a => by rw [hP]; exact Ideal.mem_span_singleton'
  have h1 : (1 : X.local_deriv_bound b) ∉ q.asIdeal := fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  by_cases hq : e ∈ q.asIdeal
  · obtain ⟨h, hh⟩ := (hmem e).1 hq
    have h_choose_bound : h ∉ q.asIdeal := fun hn => by
      obtain ⟨c, hc⟩ := (hmem h).1 hn
      have hu : IsUnit P := he P ⟨c, by rw [← hh, ← hc]; ring⟩
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ((hmem P).2 ⟨1, one_mul _⟩) hu)
    refine ⟨![(e : K)], fun _ => some 0, localization_span_equals_integral_subgroup q e hq fun a ha => ?_,
      fun j j' _ _ _ => Subsingleton.elim j j', fun j => ?_⟩
    · obtain ⟨c, hc⟩ := (hmem a).1 ha
      exact ⟨h, h_choose_bound, c, by rw [← hh, ← hc]; ring⟩
    · ext w
      simp [singleton_index_span_membership_characterization, hΔ]
  · refine ⟨![(P : K)], fun _ => none, localization_span_equals_integral_subgroup q P ((hmem P).2 ⟨1, one_mul _⟩) fun a ha => ?_,
      fun j j' _ h _ => by simp at h, fun j => ?_⟩
    · obtain ⟨c, hc⟩ := (hmem a).1 ha
      exact ⟨1, h1, c, by rw [hc, one_mul]⟩
    · ext w
      rw [singleton_index_span_membership_characterization, singleton_index_span_membership_characterization, hΔ]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c * e, (center_subring q).mul_mem hc (element_in_localization_at_prime q e.2), by simp⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c * (e : K)⁻¹, (center_subring q).mul_mem hc (inverse_outside_prime_in_localization hq), by simp [not_in_span_implies_nonzero hq]⟩

theorem subring_eq_implies_iso {A : Subalgebra L K} {s : K} (hs : Transcendental L s) (hA : A = Algebra.adjoin L {s}) :
    ∃ φ : Polynomial L ≃ₐ[L] A, ∀ P, (φ P : K) = Polynomial.aeval s P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hA
  subst hA
  exact ⟨AlgEquiv.ofInjective _ (transcendental_iff_injective.1 hs), fun _ => rfl⟩

theorem adjoin_pair_restrict_scalars (s : K) (v : Fin 2 → K) (h : ∀ i, v i = 1 ∨ v i = s) (hs : ∃ i, v i = s) :
    Algebra.adjoin L (Set.range v) = Algebra.adjoin L {s} := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.singleton_subset_iff.2 hs))
  rintro _ ⟨i, rfl⟩
  rcases h i with h | h <;> rw [h]
  exacts [one_mem _, Algebra.subset_adjoin rfl]

def specific_diophantine_tuple_instance : delta_structure line_chart :=
  ⟨1, 1, fun _ _ => x1_pow6_minus_x0_pow6, fun _ => 6, 2, fun _ => 1, two_pos, test_equation.homogeneous, test_equation.proper⟩

theorem convolution_bound_for_pair (b : Fin 2) : ∃ (s : RatFunc ℚ) (ε : ℚ), Transcendental ℚ s ∧ line_chart.local_deriv_bound b = Algebra.adjoin ℚ {s} ∧
    ε ≠ 0 ∧ ∀ j l, eqn_poly specific_diophantine_tuple_instance b j l = Polynomial.aeval s (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C 1)) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have he : ∀ j l, eqn_poly specific_diophantine_tuple_instance b j l = x_pow_6_minus_1 / (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) b ^ 6 := fun j l => by
    rw [← aeval_maps_to_x_pow6_minus_1]; rfl
  have hc : line_chart.local_deriv_bound b = Algebra.adjoin ℚ (Set.range fun i : Fin 2 =>
    (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) i / (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) b) := rfl
  rw [hc]
  simp only [he]
  fin_cases b
  · refine ⟨RatFunc.X, 1, RatFunc.transcendental_X, adjoin_pair_restrict_scalars _ _ (fun i => ?_) ⟨1, by simp⟩, one_ne_zero,
      fun _ _ => by simp [x_pow_6_minus_1]⟩
    fin_cases i <;> simp
  · refine ⟨RatFunc.X⁻¹, -1, fun h => RatFunc.transcendental_X (K := ℚ) (IsAlgebraic.inv_iff.1 h),
      adjoin_pair_restrict_scalars _ _ (fun i => ?_) ⟨0, by simp⟩, by norm_num, fun _ _ => ?_⟩
    · fin_cases i <;> simp [hX]
    · simp [x_pow_6_minus_1]
      field_simp

theorem admissibility_of_specific_tuple_at_index_one : admissible_system specific_diophantine_tuple_instance 1 := by
  refine ⟨⟨lift_to_extended_index, ?_⟩, fun b => ?_, fun _ => one_le_two, fun b q _ => ?_⟩
  · have hind : AlgebraicIndependent ℚ lift_to_extended_index :=
      algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := ℚ))
    have hr : Set.range lift_to_extended_index = {RatFunc.X} := Set.range_const
    rw [hind.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top, hr,
      RatFunc.adjoin_X]
    infer_instance
  · obtain ⟨s, ε, hs, hA, -⟩ := convolution_bound_for_pair b
    obtain ⟨φ, -⟩ := subring_eq_implies_iso hs hA
    have : Algebra.Smooth ℚ (Polynomial ℚ) := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.of_equiv φ
  · obtain ⟨s, ε, hs, hA, hε, he⟩ := convolution_bound_for_pair b
    obtain ⟨φ, hφ⟩ := subring_eq_implies_iso hs hA
    have : IsPrincipalIdealRing (line_chart.local_deriv_bound b) := IsPrincipalIdealRing.of_surjective φ φ.surjective
    let _ : Unique (Fin specific_diophantine_tuple_instance.count) := inferInstanceAs (Unique (Fin 1))
    let _ : Unique (Fin specific_diophantine_tuple_instance.size) := inferInstanceAs (Unique (Fin 1))
    refine exists_generator_2 specific_diophantine_tuple_instance (φ (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C 1))) ?_
      (fun j l => by rw [he, hφ]) q
    have hsq : Squarefree (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C (1 : ℚ))) :=
      (associated_unit_mul_left _ _ (Polynomial.isUnit_C.2 hε.isUnit)).squarefree_iff.2
        (Polynomial.separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree
    intro a ⟨c, hc⟩
    have := hsq (φ.symm a) ⟨φ.symm c, by rw [← map_mul, ← map_mul, ← hc, φ.symm_apply_apply]⟩
    simpa using this.map φ

end bounded_height_framework.height_valuation_transfer.diophantine_adjoin_transcendence

namespace bounded_height_framework.height_valuation_transfer

theorem main_transfer_condition_result : simplified_transfer_condition := by
  intro h h₂
  obtain ⟨h₁, -⟩ := h ℚ (RatFunc ℚ) line_chart diophantine_adjoin_transcendence.specific_diophantine_tuple_instance 1 diophantine_adjoin_transcendence.admissibility_of_specific_tuple_at_index_one
  refine ⟨RatFunc ℚ, inferInstance, h_base_case, line_chart, diophantine_adjoin_transcendence.specific_diophantine_tuple_instance, rfl, fun _ => rfl, diophantine_adjoin_transcendence.admissibility_of_specific_tuple_at_index_one,
    fun hs => h₁.1 hs ⟨1, 2, lift_to_extended_index, coeff, (h₂ _ _ _ _ 1 1 2 lift_to_extended_index coeff diophantine_adjoin_transcendence.admissibility_of_specific_tuple_at_index_one).2 coeff_weight_property⟩,
    fun G e _ hG => ?_⟩
  have h0 : restrict_embedding_to_smaller_subalgebra G = 0 := Polynomial.funext fun t => by
    have := hG (![1, t] : Fin 2 → ℚ) (transcendence_predicate_at_point_one_t t)
    simpa using (aeval_eq_univariate_aeval G t).symm.trans this
  exact (aeval_eq_univariate_aeval G RatFunc.X).trans (by rw [h0, map_zero])

end bounded_height_framework.height_valuation_transfer
