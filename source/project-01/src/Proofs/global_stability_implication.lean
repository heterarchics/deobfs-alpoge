import Proofs.diophantine_axiom_framework
import Proofs.valuation_integral_lift

set_option autoImplicit false
namespace ideal_saturation_main_theorems
open MvPolynomial NumberField IsDedekindDomain derivation_frame_existence

theorem main_implication_chain_global_stability :
    diophantine_full_statement_extends_hypotheses → derivation_frame_existence.valuation_theoretic_facts → derivation_frame_existence.height_bound_properties_derivation_frame_existence → derivation_frame_existence.field_structure_main_convergence → invariance_properties → stable_form_properties → stable_form_unit_gl_preservation → chain_and_tails_property → coefficient_height_control → global_stability_from_local := by
  classical
  intro index_degree interleave_sequences_arithmetical_definability sh gl_integral_lift ge cross_product_pair_polynomial_degree_height_tower pointwise_eq_of_set_family ta sz s N n d a b r a0
  obtain ⟨c₁, g1⟩ := gl_integral_lift N r
  obtain ⟨c₂, g2⟩ := gl_integral_lift 1 r
  obtain ⟨c₃, h3⟩ := ta s N n d a b r
  obtain ⟨c₄, h4⟩ := sz.2 s N d
  refine ⟨c₁ * c₂ + (c₁ + c₂), fun K _ _ hr S F₀ hF₀ hM subring_of_pairs => ?_⟩
  obtain ⟨-, D1, -⟩ := galois_stability_and_bound_framework.hermitian_norm S
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := interleave_sequences_arithmetical_definability.2 K
  have comb : ∀ (F : approximate_eigen_valuation s N K) (u α : Kˣ) (g γ : GL (Fin N) K), C (α : K) * matrix_substitution_polynomial γ.val F =
      C ((α * u⁻¹ : Kˣ) : K) * matrix_substitution_polynomial (g⁻¹ * γ).val (C (u : K) * matrix_substitution_polynomial g.val F) := fun F u α g γ => by
    rw [(index_degree.matrix_substitution_polynomial s N K _).2.2.1, (index_degree.matrix_substitution_polynomial s N K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul,
      ← Units.val_mul, inv_mul_cancel_right]
  obtain ⟨u₀, D, norm_quotient_bound, hD⟩ : ∃ (u : Kˣ) (D : ℕ), 0 < D ∧ ∀ O : ValuationSubring K, O.valuation (D : K) = 1 →
      normalized_with_good_ideal n d a b O (C (u : K) * F₀) := by
    obtain ⟨H, hH⟩ := (insert 0 (F₀.support.image F₀.coeff)).finite_toSet.image
      (fun x => Real.exp (Height.logHeight₁ x)) |>.bddAbove
    obtain ⟨t, t0, -, ht⟩ := (h4 K F₀ (max 1 H) hF₀.additive_map_vanishes_on_closure (le_max_left _ _)).2 hF₀.pos fun α => by
      have h1 : Real.exp (Height.logHeight₁ (F₀.coeff α)) ≤ max 1 H := le_max_of_le_right (hH ⟨_, Finset.mem_coe.2
        (Finset.mem_insert.2 (or_iff_not_imp_left.2 fun h => Finset.mem_image_of_mem _ (mem_support_iff.2 h))), rfl⟩)
      obtain ⟨⟨e, e0, e1, e2⟩, phi_preserves_sum_condition⟩ := (sh K (F₀.coeff α)).1
      exact ⟨⟨e, e0, e1.trans h1, e2⟩, fun ι => (phi_preserves_sum_condition ι).trans h1⟩
    let u := Units.mk0 ((t : K) ^ ((s + 1) * d)) (pow_ne_zero _ (Nat.cast_ne_zero.2 t0.ne'))
    obtain ⟨D, norm_quotient_bound, -, hD⟩ := h3 K (C (u : K) * F₀) (max 1 _) hr.le (le_max_left _ _) (((ge s N n d a b K F₀).1 hF₀).2.1 u).1
      fun α => ⟨(ht α).1, fun ι => le_max_of_le_right ((ht α).2 ι)⟩
    exact ⟨u, D, norm_quotient_bound, hD⟩
  obtain ⟨hF, e0⟩ := ((ge s N n d a b K F₀).1 hF₀).2.1 u₀
  rw [← e0] at hM subring_of_pairs
  have e1 : ∀ (α : Kˣ) (γ : GL (Fin N) K), C ((α * u₀ : Kˣ) : K) * matrix_substitution_polynomial γ.val F₀ = C (α : K) * matrix_substitution_polynomial γ.val (C (u₀ : K) * F₀) :=
    fun α γ => by rw [(index_degree.matrix_substitution_polynomial s N K _).2.2.1, Units.val_mul, C_mul, mul_assoc]
  generalize C (u₀ : K) * F₀ = F at hD hF hM subring_of_pairs e1
  have cross_identity_one : C ((1 : Kˣ) : K) * matrix_substitution_polynomial (1 : GL (Fin N) K).val F = F := by
    rw [Units.val_one, Units.val_one, C_1, one_mul, (index_degree.matrix_substitution_polynomial s N K F).1]
  have block_map := fun g => (((ge s N n d a b K F).1 hF).1 g).1
  have holds_commutation_under_algebra_map := fun u g => (((ge s N n d a b K _).1 (block_map g)).2.1 u).1
  obtain ⟨S₀, h₀⟩ := galois_stability_and_bound_framework.sqrt_2 ({(D : K)⁻¹} : Finset K)
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (u : Kˣ) (g : GL (Fin N) K), (v ∉ S₀ → u = 1 ∧ g = 1) ∧
      (v ∉ S → normalized_and_determined n d a b (v.valuation K).valuationSubring (C (u : K) * matrix_substitution_polynomial g.val F)) := fun v => by
    by_cases m' : v ∈ S
    · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
    obtain ⟨g, h⟩ := subring_of_pairs v m'
    obtain ⟨u, hu⟩ := ((cross_product_pair_polynomial_degree_height_tower s N n d a b K (v.valuation K).valuationSubring _ (block_map g).additive_map_vanishes_on_closure).1 (block_map g).ne).1
    rw [← (cross_product_pair_polynomial_degree_height_tower s N n d a b K ⊤ F hF.additive_map_vanishes_on_closure).2.1 u g] at h
    by_cases m : v ∈ S₀
    · exact ⟨u, g, fun h => (h m).elim, fun _ => ⟨hu, h⟩⟩
    refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
    have := sz.1 K (v.valuation K).valuationSubring
    have w := hD _ (galois_stability_and_bound_framework.mem_and_inv_mem_implies_reduction_nonzero _ (Nat.cast_ne_zero.2 norm_quotient_bound.ne') (natCast_mem _ D) (h₀ v m _ (Finset.mem_singleton_self _)))
    rw [← cross_identity_one] at w
    rw [comb F u 1 g 1] at w ⊢
    exact (pointwise_eq_of_set_family s N n d a b K _ _ _ _ a0 hF.pos (holds_commutation_under_algebra_map u g).additive_map_vanishes_on_closure ⟨hu, h⟩ w).1
  choose u g one_le_I1 one_le_two_pow_nat using ch
  obtain ⟨σ, hσ⟩ := galois_stability_and_bound_framework.gl_one_section_exists K
  obtain ⟨γ, t, t0, drop_prefix_x, ht⟩ := g1 K hr S₀ g fun v m => (one_le_I1 v m).2
  obtain ⟨γ', t', h_t_nonneg, tl', ht'⟩ := g2 K hr S₀ (fun v => σ (u v)) fun v m => (congrArg σ (one_le_I1 v m).1).trans (map_one σ)
  obtain ⟨α, hα⟩ := hσ γ'
  refine ⟨α * u₀, γ, t * t', Nat.mul_pos t0 h_t_nonneg, ?_, fun O o => ?_⟩
  · rw [Nat.cast_mul]
    refine (mul_le_mul drop_prefix_x tl' (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add, ← Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 le_self_add) (pow_le_pow_right₀ D1 le_add_self) (by positivity) (Nat.cast_nonneg _)
  rw [e1]
  obtain rfl | ⟨v, rfl⟩ := choice_I2_lower_bound O
  · exact ((cross_product_pair_polynomial_degree_height_tower s N n d a b K ⊤ F hF.additive_map_vanishes_on_closure).2.2 (((cross_product_pair_polynomial_degree_height_tower s N n d a b K ⊤ F hF.additive_map_vanishes_on_closure).1 hF.ne).2 hM)).2.1 _ γ
      (galois_stability_and_bound_framework.mem_and_inv_mem_implies_reduction_nonzero _ α.ne_zero (ValuationSubring.mem_top _) (ValuationSubring.mem_top _))
      fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩
  obtain ⟨p, main_composite_result_height_bounds⟩ := galois_stability_and_bound_framework.factorization_into_roots _ o
  obtain ⟨p1, p2⟩ := galois_stability_and_bound_framework.factorization_into_roots _ p
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  have w := ht' v 0 0
  simp only [(hα (u v)).1, (hα (u v)).2] at w
  rw [comb F (u v) α (g v) γ]
  refine ((cross_product_pair_polynomial_degree_height_tower s N n d a b K _ _ (holds_commutation_under_algebra_map (u v) (g v)).additive_map_vanishes_on_closure).2.2 (one_le_two_pow_nat v fun m => choice_alpha_exponential_bound S v m main_composite_result_height_bounds)).2.1 _ _
    (galois_stability_and_bound_framework.mem_and_inv_mem_implies_reduction_nonzero _ (Units.ne_zero _) (mm _ w.1) (galois_stability_and_bound_framework.unit_mul_cancellation _ p2 (mm _ w.2))) fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact galois_stability_and_bound_framework.unit_mul_cancellation _ p1 (mm _ (ht v i j).2)

end ideal_saturation_main_theorems
