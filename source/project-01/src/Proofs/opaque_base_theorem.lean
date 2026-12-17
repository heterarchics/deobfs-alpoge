import Proofs.k_data_bundle_prop
import Proofs.pushforward_generator_prime

noncomputable section
open MvPolynomial
open IntermediateField (adjoin algebra_adjoin_le_adjoin mem_adjoin_range_iff)
namespace ideal_saturation_main_theorems.K
open matrix_determinant_diophantine_approximation

theorem opaque_base_theorem : D.extended_hypotheses_bundle → B.transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer → finite_set_valuation_frame_property → finite_bertini_kolmogorov.Base := by
  intro o fb fin_measurable N n d K _ _ A _ I fg sum_is_type_fn cut gt
  have := isNoetherianRing_of_fg fg
  obtain ⟨s, hs, rfl⟩ := coeff_invert_map cut
  obtain ⟨T, rfl⟩ := fg
  have top : adjoin ℚ (T : Set K) = ⊤ := top_le_iff.1 fun z _ => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Algebra.adjoin ℚ (T : Set K)) z
    exact div_mem (algebra_adjoin_le_adjoin _ _ a.2) (algebra_adjoin_le_adjoin _ _ b.2)
  have e : saturation_2 (gen (span_2 (algebraMap _ K) (Subtype.val : s → _))) = (saturation_2 (gen (Subtype.val : s → _))).map (map (algebraMap _ K)) := by
    rw [block_map]
    exact (support_le_map_algebra_map _).antisymm ((o.sat N _ _).2.2.2.2.2.2 K _).1
  have c : ∀ p : exponential_map_posdef N (Algebra.adjoin ℚ (T : Set K)), map (algebraMap K (AlgebraicClosure K)) (map (algebraMap _ K) p) = map (algebraMap _ _) p :=
    fun p => by rw [map_map, ← IsScalarTower.algebraMap_eq]
  have e' : saturation_2 (gen (span_2 (algebraMap K (AlgebraicClosure K)) (span_2 (algebraMap _ K) (Subtype.val : s → _)))) =
      (saturation_2 (gen (Subtype.val : s → _))).map (map (algebraMap _ (AlgebraicClosure K))) := by
    rw [block_map, (o.field N K _ _).2.1, e, Ideal.map_map]
    exact congrArg (Ideal.map · _) (RingHom.ext c)
  have b : span_2 (algebraMap K (AlgebraicClosure K)) (span_2 (algebraMap _ K) (Subtype.val : s → _)) = span_2 (algebraMap _ _) (Subtype.val : s → _) := _root_.funext fun j => c j
  have f₀ := fg_implies_finite_span o.sat o.gen sum_is_type_fn o.unit_ratio_nonvanishing _ e hs
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.good_point_exists N n d K _ _ f₀ (by rw [b] at e' ⊢; exact (from_2 o.sat sum_is_type_fn _ e').1)
  obtain ⟨pt, -, -, ex⟩ := o.valuation_divisibility_axioms N d K R _ _ x f₀.1 g₀
  obtain ⟨R₁, _, _, j, l⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  have g₁ := ((ex _ _).2 R₁ j ge l).1
  obtain ⟨p, m, τ, π, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2⟩ := fb N n d K R R₁ _ T Subtype.val _ x j (by rwa [Subtype.range_coe]) f₀ pt t₀ ge
    (gt R x ⟨fun f k h => e ▸ g₀.1.2 f k h, g₀.2⟩) l
  have sub : ∀ O : ValuationSubring K, derivation_frame_existence.Over ℚ O → (T : Set K) ⊆ O → ∀ a ∈ Algebra.adjoin ℚ (T : Set K), a ∈ O := fun O h t =>
    Algebra.adjoin_le (S := ⟨O.toSubring.toSubsemiring, h⟩) t
  obtain ⟨M, f, pair_zero_eq_eq, h⟩ := fin_measurable K p m {(T : Set K)} τ π ⟨T, top⟩ (Set.finite_singleton _) (forall_eq.2 ⟨T.finite_toSet, top⟩) choice_I2_lower_bound choice_alpha_exponential_bound fun O hO => by
    obtain ⟨q, z, t, a, r⟩ := choice_K_times_bound_choice_cardinality_bounds_2 O hO
    refine ⟨q, z, t, fun i => ⟨(a i).1, ?_⟩, r⟩
    rintro ⟨_, rfl, y⟩
    exact (a i).2 ⟨fun i => y i.2, span_2 ((algebraMap (Algebra.adjoin ℚ (T : Set K)) K).codRestrict O fun a => sub O hO y a a.2) Subtype.val, _root_.funext fun j => map_map _ _ _,
      fun k _ φ x w => (rank_in_subset o.sat o.gen sum_is_type_fn _ k φ x w).1⟩
  obtain ⟨t, χ, t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := o.exists_derivation_on_quotient_by_principal_ideal n p _ R₁ _ (l.2.2.trans t₀) choice_lower_bound
  have u : map (algebraMap K (AlgebraicClosure K)) (map (aeval τ : _ →ₐ[ℚ] K).toRingHom χ) = _ := (map_map _ _ χ).trans (congrArg (map · χ)
    (ringHom_ext' (Subsingleton.elim _ _) fun i => (congrArg _ (aeval_X τ i)).trans (aeval_X (algebraMap K (AlgebraicClosure K) ∘ τ) i).symm))
  refine ⟨p, M, τ, f, map (aeval τ : _ →ₐ[ℚ] K).toRingHom χ, choice_I2_lower_bound, pair_zero_eq_eq, fun z => t2 (u.symm.trans (by rw [z, map_zero])),
    fun α => (mem_adjoin_range_iff _ _ _).2 ⟨χ.coeff α, 1, by rw [coeff_map, map_one, div_one]; rfl⟩,
    ⟨R₁, _, _, j ∘ x, t, ⟨fun f k h => e' ▸ g₁.1.2 f k h, g₁.2⟩, t1, (congrArg _ u).trans bound_on_bind_one_pow_height_bound_parameters⟩, fun O hO => ?_⟩
  obtain ⟨ρ, ⟨q, z, t, a, r⟩, w⟩ := h O hO
  exact ⟨ρ, ⟨q, z, t, fun i => ⟨(a i).1, fun y => (a i).2 ⟨_, rfl, Algebra.subset_adjoin.trans y⟩⟩, r⟩, mul_one f ▸ w 0, fun a => w a.succ⟩

end ideal_saturation_main_theorems.K
