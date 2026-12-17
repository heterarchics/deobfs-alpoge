import Proofs.bounded_coeff_dependence
import Proofs.gl_scalar_valuation_lemmas
set_option autoImplicit false

namespace derivation_frame_existence.primcodable_structure
open MvPolynomial NumberField IsDedekindDomain

theorem computable_height_bound_2.le_of_le_default (trace_ball : tower_bound_properties_computable_height_bounds_4) (c : ℕ) {c₁ r b b' P : ℕ} {D : ℝ} (r1 : 1 ≤ r) (D1 : 1 ≤ D) (index_three : 0 < b) (h_eq2 : 0 < b') (P0 : 0 < P)
    (h : (b : ℝ) ≤ mollified_bound c₁ r D) (h' : (b' : ℝ) ≤ mollified_bound c₁ r D) : ∃ H : ℝ, 1 ≤ H ∧ mollified_bound c r ((b * b' * P : ℕ) * D) ≤ H ∧
      r * Real.log H ≤ (2 * r) ^ (c + c + (c₁ + c₁) + 4) * (1 + Real.log P + Real.log D) := by
  have poly_q : (1 : ℝ) ≤ P := Nat.one_le_cast.2 P0
  have torsion_bound_explicit : 1 ≤ P * D := one_le_mul_of_one_le_of_one_le poly_q D1
  have ge : ∀ k, P * D ≤ mollified_bound k r (P * D) := fun k => (trace_ball k 0 r r 0 _ 0 r1 torsion_bound_explicit).1
  have mu : ∀ k k', mollified_bound k r (P * D) * mollified_bound k' r (P * D) ≤ mollified_bound (k + k' + 1) r (P * D) := fun k k' => (trace_ball k k' r r 0 _ 0 r1 torsion_bound_explicit).2.2.2.1
  have m : mollified_bound c₁ r D ≤ mollified_bound c₁ r (P * D) := (trace_ball c₁ c₁ r r 0 D _ r1 D1).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (by linarith) poly_q)
  have a1 : (b : ℝ) * b' ≤ mollified_bound (c₁ + c₁ + 1) r (P * D) :=
    (mul_le_mul (h.trans m) (h'.trans m) b'.cast_nonneg (b.cast_nonneg.trans (h.trans m))).trans (mu _ _)
  have a2 : ((b * b' * P : ℕ) : ℝ) * D ≤ mollified_bound (c₁ + c₁ + 1 + 0 + 1) r (P * D) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact (mul_le_mul a1 (ge 0) (by linarith) (by linarith [ge (c₁ + c₁ + 1)])).trans (mu _ _)
  have height_bound_implications : 1 ≤ ((b * b' * P : ℕ) : ℝ) * D := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos index_three h_eq2) P0)) D1
  refine ⟨mollified_bound (c * (1 + 1) + (c₁ + c₁ + 1 + 0 + 1) + 1) r (P * D), torsion_bound_explicit.trans (ge _), ((trace_ball c c r r 0 _ _ r1 height_bound_implications).2.2.1 le_rfl le_rfl a2).trans
    ((trace_ball c _ r r 1 _ 0 r1 torsion_bound_explicit).2.2.2.2.2.2.1 (one_mul r).ge).1, (trace_ball _ 0 r r 0 _ 0 r1 torsion_bound_explicit).2.2.2.2.2.2.2.2.trans_eq ?_⟩
  rw [Real.log_mul (by linarith) (by linarith), ← add_assoc (1 : ℝ), show c * (1 + 1) + (c₁ + c₁ + 1 + 0 + 1) + 1 + 1 = c + c + (c₁ + c₁) + 4 by ring]

theorem ten_hypothesis_implication_chain_computable_height_bounds_4 : closure_under_arithmetic → tower_bound_properties_computable_height_bounds_4 → nullstellensatz_certificates_exist → subst_operational_identities → integral_model_coefficient_characterization → valuation_theoretic_facts → height_bound_properties_derivation_frame_existence → height_one_spectrum_approximation_property → e_parameterized_lattice_reduction → height_bound_theorem := by
  classical
  intro pair_eliminate h_pair_eliminate el pointwise_subset_of_family_eq gi interleave_sequences_arithmetical_definability sh ⟨cg, prime_ideal_axiom_properties_hold, gl_integral_lift⟩ ⟨cm, km, upper_half_digit⟩
  have ad := fun {f g : ℕ → ℕ} (h : Computable f) (h' : Computable g) => ((pair_eliminate f g).2 h h').1
  refine ⟨fun σ => cm σ + cm σ + (cg σ + cg σ) + 4, ad (ad (ad km km) (ad prime_ideal_axiom_properties_hold prime_ideal_axiom_properties_hold)) (.const 4), fun n d d3 K _ _ S F hF subring_of_pairs => ?_⟩
  obtain ⟨e⟩ := el n d
  have g1 := gl_integral_lift (n + d) n (Nat.le_add_right n d)
  have g2 := gl_integral_lift (n + d) 1 (by omega)
  have hc := upper_half_digit (n + d) n (Nat.le_add_right n d) d (Nat.le_add_left d n) d3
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
  obtain ⟨γ, b, index_three, trace_ball, hb⟩ := g1 K S₀ g fun v m => (one_le_I1 v m).2
  obtain ⟨γ', b', h_eq2, bl', hb'⟩ := g2 K S₀ (fun v => s (a v)) fun v m => (congrArg s (one_le_I1 v m).1).trans (map_one s)
  obtain ⟨α, hα⟩ := hs γ'
  have hG : (C (α : K) * subst γ.val F).IsHomogeneous d := ((pointwise_subset_of_family_eq n K F).2.2.1 _ d hF).C_mul _
  obtain ⟨h, hh⟩ := hc K (b * b' * ∏ w ∈ S, Ideal.absNorm w.asIdeal) _ (Nat.mul_pos (Nat.mul_pos index_three h_eq2) P0) hG fun O o => by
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
  obtain ⟨H, H1, H2, ideal_generation_bounds⟩ := computable_height_bound_2.le_of_le_default h_pair_eliminate (cm (n + d)) Module.finrank_pos D1 index_three h_eq2 P0 trace_ball bl'
  refine ⟨α, γ * h, fun β => ?_⟩
  have y := (sh K _).2.1 H H1 ⟨(hh β).1, fun ι => ((hh β).2 ι).trans H2⟩
  rw [galois_stability_and_bound_framework.subst_scalar_mul, (pointwise_subset_of_family_eq n K F).2.1] at y
  rw [computable_cond, ← linear_poly_t]
  exact y.trans ideal_generation_bounds

end derivation_frame_existence.primcodable_structure
