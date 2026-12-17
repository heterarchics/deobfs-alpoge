import Proofs.bounded_height_framework_2
import Proofs.valuation_subring_ratio_cover

set_option autoImplicit false
namespace ideal_saturation_main_theorems
open MvPolynomial

theorem implication_chain_derivation_frame_existence_2 : diophantine_full_statement_extends_hypotheses → invariance_properties → stable_form_properties → stable_form_bound → ideal_decomposition_ideal_saturation_main_theorems → property_equivalence_existence → main_frame_existence_theorem → derivation_frame_existence.is_regular_at_valuation_homogeneous_polynomials_3 →
    ∀ a b, 0 < a → height_bounds_and_homogenization a b → homogeneous_valuation_dichotomy a b := by
  intro full_closure_structure_instance gl_integral_lift fl fg block_map co fb m_theorem a b a0 hm N n d M s e k K _ _ _ _ x g I hx _ equiv_fin_to_finsupp ln subring_of_pairs
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  rcases block_map N n d a b K I a0 equiv_fin_to_finsupp ln with rfl | ⟨t, -, F, holds_commutation_under_algebra_map, rfl⟩
  · refine Or.inl ⟨1, ∅, fun _ h => h.elim, fun f => ?_⟩
    have s0 : saturation_2 (⊥ : Ideal (exponential_map_posdef N K)) = ⊥ := le_bot_iff.1 fun f h => (equiv_fin_to_finsupp.cut f).2 ((full_closure_structure_instance.sat N K ⊥).2.2.1 _ bot_le h)
    have s1 := (full_closure_structure_instance.field N K (AlgebraicClosure K) ⊥).2.1
    rw [s0, Ideal.map_bot] at s1
    rw [(full_closure_structure_instance.move N _ _ 1).1, Ideal.map_bot, Ideal.span_empty]
    exact ⟨fun h => s1.ge h, fun h => s1.le h⟩
  obtain ⟨c, θ, membership_predicate_from_set_family, tr⟩ := hm N n d (index_data_structure t N d)
  obtain ⟨𝒞, hC⟩ := co t N n d a b θ tr
  obtain ⟨q, q0, hq⟩ := fg t N d
  have h_convex_comb_2 := ((gl_integral_lift t N n d a b K F).2 _ (algebraMap K (AlgebraicClosure K))).2 holds_commutation_under_algebra_map
  have key := derivation_frame_existence.valuation_subring_ratio_cover.valuation_subring_membership_criterion_valuation_subring_ratio_cover e x (fun l => aeval x (g l)) hx
  obtain ⟨p, m, τ, f, h, h1, h2, h3, h4⟩ := fb t N n d a b c θ 𝒞 membership_predicate_from_set_family k K F _ ((hC K F).2 holds_commutation_under_algebra_map) (derivation_frame_existence.valuation_subring_ratio_cover.ratio_set_finite e x fun l => aeval x (g l))
    fun T hT O hO image_subset_2 => by
      obtain ⟨g₁, m₁⟩ := subring_of_pairs O hO ((key O).1 ⟨T, hT, image_subset_2⟩)
      obtain ⟨r₁, i₁⟩ := ((gl_integral_lift t N n d a b K F).1 holds_commutation_under_algebra_map).1 g₁
      obtain ⟨u, pu⟩ := ((fl t N n d a b K O _ r₁.additive_map_vanishes_on_closure).1 r₁.ne).1
      obtain ⟨r₂, i₂⟩ := ((gl_integral_lift t N n d a b K _).1 r₁).2.1 u
      have v : O.valuation (q : K) = 1 := by
        have z : (q : K) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
        have w := (derivation_frame_existence.valuation_subring_ratio_cover.valuation_subring_division_criterion_valuation_subring_ratio_cover O z one_ne_zero).2 (by simpa using hO (q : k)⁻¹)
        rw [div_one] at w
        exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O q)) w
      obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (Nat.mul_pos t.succ_pos holds_commutation_under_algebra_map.pos)
      have product_triple_homomorphism : ρ ≠ 0 := fun z => (_root_.map_ne_zero _).2 u.ne_zero (by rw [← hρ, z, zero_pow (Nat.mul_pos t.succ_pos holds_commutation_under_algebra_map.pos).ne'])
      refine ⟨_, Units.mk0 ρ product_triple_homomorphism • Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g₁,
        hq n a b K O _ a0 v r₂ ⟨pu, by rw [i₂, i₁]; exact m₁⟩, ?_⟩
      rw [map_mul, map_C, ((full_closure_structure_instance.matrix_substitution_polynomial t N K F).2.2.2.2.2.1 _ _).1, ← hρ]
      exact (((full_closure_structure_instance.matrix_substitution_polynomial t N _ _).2.2.2.1 d h_convex_comb_2.additive_map_vanishes_on_closure).2.1 ρ _).symm
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨j, -, hj⟩ := (full_closure_structure_instance.logHeight_sum_bound t N d).1
    refine Or.inl ⟨h, Set.range (logHeight_sum_bound d (matrix_substitution_polynomial h.val (map (algebraMap K (AlgebraicClosure K)) F))), ?_, fun f => ?_⟩
    · rintro _ ⟨β, rfl⟩ α
      rw [hj]
      exact derivation_frame_existence.valuation_subring_ratio_cover.empty_adjoin_is_algebraic _ _ (h3 _)
    · have e₁ : logHeight_sum_bound d (map (algebraMap K (AlgebraicClosure K)) F) = span_2 (algebraMap K _) (logHeight_sum_bound d F) :=
        _root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [hj, span_2, coeff_map, coeff_map, hj]
      have e₂ : (witt_ideal d F).map (map (algebraMap K (AlgebraicClosure K))) = witt_ideal d (map (algebraMap K (AlgebraicClosure K)) F) := by
        rw [witt_ideal, witt_ideal, e₁, ((full_closure_structure_instance.gen N K _ (logHeight_sum_bound d F)).2.2.2 _ _).1, (full_closure_structure_instance.field N K _ _).2.1]
      rw [e₂, ← (((gl_integral_lift t N n d a b _ _).1 h_convex_comb_2).1 h).2]
      exact Iff.rfl
  refine Or.inr ⟨p, m, τ, fun i => f * derivation_frame_existence.one_2 τ i, hp, (m_theorem k K p m τ f).1 h1 h2, fun i O hO => ?_⟩
  obtain ⟨ρ, h5, reduction_coordinate_height_dichotomy⟩ := h4 O hO
  obtain ⟨t, c, z, h7, z_sub_x_ne_zero, h_sub_ne_zero⟩ := (m_theorem k K p m τ (f * derivation_frame_existence.one_2 τ i)).2 O _ ρ hO h5 (reduction_coordinate_height_dichotomy i)
  exact ⟨t, c, z, h7, fun a e i => ⟨(z_sub_x_ne_zero a e i).1, fun hb => (z_sub_x_ne_zero a e i).2 ((key O).2 hb)⟩, h_sub_ne_zero⟩

end ideal_saturation_main_theorems
