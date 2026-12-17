import Proofs.bounded_integral_coefficients
import Proofs.valuation_integral_lift
set_option autoImplicit false

namespace derivation_frame_existence
open MvPolynomial NumberField IsDedekindDomain
namespace galois_stability_and_bound_framework
variable {n : ℕ}
theorem succ_mul_choose_eq {A : Type} [CommRing A] {u : A} (h : IsUnit u) {F : MvPolynomial (Fin n) A} (s : nondegenerate_polynomial F) : nondegenerate_polynomial (C u * F) :=
  fun k _ φ x a b => by
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, (h.map φ).mul_right_eq_zero] at a b
    exact s k φ x a b
theorem subst_scalar_mul {A : Type} [CommRing A] (g : Matrix (Fin n) (Fin n) A) (a : A) (F : MvPolynomial (Fin n) A) : subst g (C a * F) = C a * subst g F :=
  (map_mul _ _ _).trans (congrArg (· * subst g F) (aeval_C _ a))
variable (pointwise_subset_of_family_eq : subst_operational_identities) {K : Type} [Field K]
include pointwise_subset_of_family_eq
theorem subst_scalar_commute (F : MvPolynomial (Fin n) K) (a α : Kˣ) (g γ : GL (Fin n) K) :
    C (α : K) * subst γ.val F = C ((α * a⁻¹ : Kˣ) : K) * subst (g⁻¹ * γ).val (C (a : K) * subst g.val F) := by
  rw [subst_scalar_mul, (pointwise_subset_of_family_eq n K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel_right]
theorem move (O : ValuationSubring K) {a : K} {m : GL (Fin n) K} {G : MvPolynomial (Fin n) K} (v : O.valuation a = 1)
    (h : ∀ i j, m.val i j ∈ O ∧ (m⁻¹).val i j ∈ O) (g : ramification_condition_ramification_uniformization O G) : ramification_condition_ramification_uniformization O (C a * subst m.val G) := by
  obtain ⟨F, rfl, s⟩ := g
  obtain ⟨m₀, e⟩ := galois_stability_and_bound_framework.lift O m h
  obtain ⟨a₀, rfl⟩ : ∃ a₀ : O, O.subtype a₀ = a := ⟨⟨a, (O.valuation_le_one_iff a).1 v.le⟩, rfl⟩
  exact ⟨C a₀ * subst m₀.val F, by rw [map_mul, map_C, ((pointwise_subset_of_family_eq n O F).2.2.2.2.2.1 K O.subtype).1, e],
    succ_mul_choose_eq ((O.valuation_eq_one_iff a₀).2 v) ((pointwise_subset_of_family_eq n O F).2.2.2.2.1 m₀ s)⟩
end galois_stability_and_bound_framework

theorem diophantine_height_bound_chain : nullstellensatz_certificates_exist → subst_operational_identities → integral_model_coefficient_characterization → valuation_theoretic_facts → height_bound_properties_derivation_frame_existence → field_structure_main_convergence → filtered_submodule_main_theorem → height_bound_theorem := by
  classical
  intro el pointwise_subset_of_family_eq gi interleave_sequences_arithmetical_definability sh gl_integral_lift upper_half_digit n d r d3
  obtain ⟨e⟩ := el n d
  obtain ⟨c₁, g1⟩ := gl_integral_lift n r
  obtain ⟨c₂, g2⟩ := gl_integral_lift 1 r
  obtain ⟨c, hc⟩ := upper_half_digit n d r d3
  refine ⟨r * (c * (1 + c₁ + c₂)), fun K _ _ hr S F hF subring_of_pairs => ?_⟩
  obtain ⟨P0, D1, linear_poly_t⟩ := galois_stability_and_bound_framework.hermitian_norm S
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := interleave_sequences_arithmetical_definability.2 K
  have d0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨v₀, n0⟩ : ∃ v, v ∉ S := by_contra fun h => by
    obtain ⟨k, q⟩ := (interleave_sequences_arithmetical_definability.1 K _ ((∏ w ∈ S, Ideal.absNorm w.asIdeal + 1 : ℕ) : K)⁻¹ P0).1 fun O o => by
      obtain rfl | ⟨v, rfl⟩ := choice_I2_lower_bound O
      · exact ValuationSubring.mem_top _
      · exact (choice_alpha_exponential_bound S v (not_not.1 (not_exists.1 h v)) o).elim
    exact P0.ne' (galois_stability_and_bound_framework.integral_power_ratio_implies_zero q)
  have cross_identity_one : C ((1 : Kˣ) : K) * subst (1 : GL (Fin n) K).val F = F := by rw [Units.val_one, Units.val_one, C_1, one_mul, (pointwise_subset_of_family_eq n K F).1]
  have sum_is_type_fn : ∀ (α : Kˣ) (γ : GL (Fin n) K), nondegenerate_polynomial (C (α : K) * subst γ.val F) := fun α γ => by
    obtain ⟨a, g, G, q, s⟩ := subring_of_pairs v₀ n0
    rw [galois_stability_and_bound_framework.subst_scalar_commute pointwise_subset_of_family_eq F a α g γ, ← q]
    exact galois_stability_and_bound_framework.succ_mul_choose_eq (Units.isUnit _) ((pointwise_subset_of_family_eq n K _).2.2.2.2.1 _ (((pointwise_subset_of_family_eq n _ G).2.2.2.2.2.1 K _).2.2.2.2 s))
  obtain ⟨l, coordinate_cell⟩ := e.ne K F d0 hF (cross_identity_one ▸ sum_is_type_fn 1 1)
  obtain ⟨S₀, h₀⟩ := galois_stability_and_bound_framework.sqrt_2 (insert (val F (e.φ l)) (insert (val F (e.φ l))⁻¹ (insert (d : K)⁻¹ (insert 0 (F.support.image F.coeff)))))
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (a : Kˣ) (g : GL (Fin n) K), (v ∉ S₀ → a = 1 ∧ g = 1) ∧
      (v ∉ S → ramification_condition_ramification_uniformization (v.valuation K).valuationSubring (C (a : K) * subst g.val F)) := fun v => by
    by_cases m : v ∈ S₀
    · by_cases m' : v ∈ S
      · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
      · obtain ⟨a, g, h⟩ := subring_of_pairs v m'
        exact ⟨a, g, fun h => (h m).elim, fun _ => h⟩
    · have k := h₀ v m
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at k
      refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
      rw [cross_identity_one]
      exact (gi n d e K _ F hF (galois_stability_and_bound_framework.mem_and_inv_mem_implies_reduction_nonzero _ d0 (natCast_mem _ d) k.2.2.1)).2 ⟨fun α => (em (α ∈ F.support)).elim (fun h => k.2.2.2.2 h)
        fun h => (notMem_support_iff.1 h).symm ▸ k.2.2.2.1, l, galois_stability_and_bound_framework.mem_and_inv_mem_implies_reduction_nonzero _ coordinate_cell k.1 k.2.1⟩
  choose a g one_le_I1 one_le_two_pow_nat using ch
  obtain ⟨s, hs⟩ := galois_stability_and_bound_framework.gl_one_section_exists K
  obtain ⟨γ, b, index_three, trace_ball, hb⟩ := g1 K hr S₀ g fun v m => (one_le_I1 v m).2
  obtain ⟨γ', b', h_eq2, bl', hb'⟩ := g2 K hr S₀ (fun v => s (a v)) fun v m => (congrArg s (one_le_I1 v m).1).trans (map_one s)
  obtain ⟨α, hα⟩ := hs γ'
  have hG : (C (α : K) * subst γ.val F).IsHomogeneous d := ((pointwise_subset_of_family_eq n K F).2.2.1 _ d hF).C_mul _
  obtain ⟨h, hh⟩ := hc K hr (b * b' * ∏ w ∈ S, Ideal.absNorm w.asIdeal) _ (Nat.mul_pos (Nat.mul_pos index_three h_eq2) P0) hG fun O o => by
    obtain rfl | ⟨v, rfl⟩ := choice_I2_lower_bound O
    · have t : ∀ x : K, x ≠ 0 → (⊤ : ValuationSubring K).valuation x = 1 := fun x z =>
        galois_stability_and_bound_framework.mem_and_inv_mem_implies_reduction_nonzero _ z (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
      exact (gi n d e K _ _ hG (t _ d0)).2 ⟨fun _ => ValuationSubring.mem_top _, (e.ne K _ d0 hG (sum_is_type_fn α γ)).imp fun _ => t _⟩
    obtain ⟨u, witt_vector_generator_root_height_bounds_3_2⟩ := galois_stability_and_bound_framework.factorization_into_roots _ o
    obtain ⟨u1, primrec_snd_unpair⟩ := galois_stability_and_bound_framework.factorization_into_roots _ u
    have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
    have w := hb' v 0 0
    simp only [(hα (a v)).1, (hα (a v)).2] at w
    rw [galois_stability_and_bound_framework.subst_scalar_commute pointwise_subset_of_family_eq F (a v) α (g v) γ]
    refine galois_stability_and_bound_framework.move pointwise_subset_of_family_eq _ (galois_stability_and_bound_framework.mem_and_inv_mem_implies_reduction_nonzero _ (Units.ne_zero _) (mm _ w.1) (galois_stability_and_bound_framework.unit_mul_cancellation _ primrec_snd_unpair (mm _ w.2))) (fun i j => ⟨mm _ (hb v i j).1, ?_⟩) (one_le_two_pow_nat v fun m => choice_alpha_exponential_bound S v m witt_vector_generator_root_height_bounds_3_2)
    rw [mul_inv_rev, inv_inv]
    exact galois_stability_and_bound_framework.unit_mul_cancellation _ u1 (mm _ (hb v i j).2)
  obtain ⟨H, H1, H2, ideal_generation_bounds⟩ := galois_stability_and_bound_framework.le_of_le_default c D1 index_three h_eq2 P0 trace_ball bl'
  refine ⟨α, γ * h, fun β => ?_⟩
  have y := (sh K _).2.1 H H1 ⟨(hh β).1, fun ι => ((hh β).2 ι).trans H2⟩
  rw [galois_stability_and_bound_framework.subst_scalar_mul, (pointwise_subset_of_family_eq n K F).2.1, hr] at y
  rw [mul_assoc (r : ℝ), ← linear_poly_t]
  exact y.trans (mul_le_mul_of_nonneg_left ideal_generation_bounds r.cast_nonneg)

end derivation_frame_existence
