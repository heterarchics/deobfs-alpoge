module
public import Proofs.galois_separation_bounds
public import Proofs.reduction_element_construction
public import Proofs.galois_valuation_combining
public import Proofs.multidimensional_distance_bound

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace twist_and_house_properties

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem twist_at_identity_gives_original {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) (i : ν) : restrict_to_automorphism β a (i, β) = a i := by
  simp [restrict_to_automorphism]

theorem twist_at_other_automorphism_is_zero {ν : Type} {β τ' : L ≃ₐ[ℚ] L} (h : τ' ≠ β) (a : ν → ℕ → ℝ → ℝ≥0) (i : ν) :
    restrict_to_automorphism β a (i, τ') = 0 := by
  simp [restrict_to_automorphism, h]

theorem base_case_base_case_and_polynomial_bound (n : ℕ) : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_zero, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem zero_sequence_satisfies_twist_and_house_properties_3 (g : Parameters) : g.consistent_weighting (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem twist_preserves_three_properties {ν : Type} (n : ℕ) (g : Parameters) (β : L ≃ₐ[ℚ] L) {a : ν → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i, decreasing_truncated_sequence_prop n (a i) ∧ g.consistent_weighting (a i) ∧ ∀ m μ, a i m μ ≤ 1) (t : ν × (L ≃ₐ[ℚ] L)) :
    decreasing_truncated_sequence_prop n (restrict_to_automorphism β a t) ∧ g.consistent_weighting (restrict_to_automorphism β a t) ∧ ∀ m μ, restrict_to_automorphism β a t m μ ≤ 1 := by
  obtain ⟨i, τ'⟩ := t
  by_cases h : τ' = β
  · subst h
    rw [twist_at_identity_gives_original]
    exact ha i
  · rw [twist_at_other_automorphism_is_zero h]
    exact ⟨base_case_base_case_and_polynomial_bound n, zero_sequence_satisfies_twist_and_house_properties_3 g, fun _ _ => by simp⟩

theorem house_of_zero_is_zero : NumberField.house (0 : L) = 0 := by
  simp [NumberField.house]

theorem house_neg_eq_house_house_bound_infrastructure (x : L) : NumberField.house (-x) = NumberField.house x := by
  simp [NumberField.house]

theorem house_invariant_under_galois_action (σ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    NumberField.house ((σ • x : 𝓞 L) : L) ≤ NumberField.house (x : L) := by
  have hc : ((σ • x : 𝓞 L) : L) = σ (x : L) := by first | rfl | simp [AlgEquiv.smul_def]
  rw [hc]
  unfold NumberField.house
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun φ => ?_
  exact NumberField.norm_embedding_le_house (x : L) (φ.comp (σ : L →+* L))

end twist_and_house_properties

theorem main_galois_module_estimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : main_separation_property L) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g →
    ∀ (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L) (p : place_type_measure_minkowski_constructions L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T →
    ∀ (S : σ → CoefficientData g) (hi : σ → ℝ), (∀ α, (S α).morphism_structure (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (exponent_bound dehydrate_polynomial : σ → ℕ) [∀ α, NeZero (exponent_bound α)] [∀ α, NeZero (dehydrate_polynomial α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ dehydrate_polynomial α) → (∀ α, (dehydrate_polynomial α : ℝ) * sc.T ^ c ≤ exponent_bound α) →
      (∀ α, 4 * (Fintype.card w.D : ℝ) * w.supported_by_K_only ^ 3 * NumberField.house (π : L) * (dehydrate_polynomial α : ℝ) ≤ sc.τ * exponent_bound α) →
      ∑ α, ((Fintype.card w.D : ℝ) * Real.log (exponent_bound α) + (Fintype.card w.D : ℝ) * Real.log (dehydrate_polynomial α)) ≤ sc.T →
    ∀ (U : ∀ α, product_finite_type → vec_mod_q w.D (exponent_bound α)) (divisibility_witness : ∀ α, product_finite_type → vec_mod_q w.D (dehydrate_polynomial α)), uniform_random_variable (fun ω α => (U α ω, divisibility_witness α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → product_finite_type → 𝓞 L),
      (∀ A α, V A (.inl α) = if α ∈ A then w.twisted_module_map 1 (w.elementary_row_map approximation_step_frobenius_approximation_convergence (U α) fun o => -(π * w.twisted_module_map approximation_step_frobenius_approximation_convergence (divisibility_witness α) o))
        else w.twisted_module_map 1 (U α)) → (∀ A α, V A (.inr α) = w.twisted_module_map 1 (divisibility_witness α)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P' : ℕ) ^ sc.n),
        w.evasion_condition_field_sieve_construction_2 P' sc.n (sc.τ / 4) E (V A)) →
    ∀ x : Finset σ → w.W.M.F,
      (∀ A, w.good_reduction_element sc (restrict_to_automorphism approximation_step_frobenius_approximation_convergence fun k : σ ⊕ σ => k.elim
        (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
        (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.pair_equiv_fin_mul p).base_point ((g.β * sc.T).toNNReal • x ∅))
        ((w.pair_equiv_fin_mul p).base_point ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) := by
  refine ⟨Exists.choose hS, ?_⟩
  set c := Exists.choose hS
  intro w sc g hR approximation_step_frobenius_approximation_convergence p hP π hπ _ _ _ σ _ _ hσ S hi h_exists_bound_2 hf s hs exponent_bound dehydrate_polynomial _ _ h_root_exists_2 tail_in_u h_eq_num nonvanishing_log_representation U divisibility_witness hUY
    V hVl hVr hE x hx
  have hβ := g.beta_pos_x
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have beta_times_scale_pos : 0 < g.β * sc.T := by positivity
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have hn : (sc.n : ℝ) ≤ sc.T := sc.n_leq_T
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hs0 : ∀ β, 0 ≤ s β := by
    intro β
    rcases hs β with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have h_bound_50 : ∀ β, s β ≤ g.β * sc.T := by
    intro β
    rcases hs β with h | h
    · rw [h]; positivity
    · exact h.2
  set st : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := fun k => k.elim
    (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
    (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)
  have hb : ∀ k : σ ⊕ σ, decreasing_truncated_sequence_prop sc.n (st k) ∧ g.consistent_weighting (st k) ∧ ∀ m μ, st k m μ ≤ 1 := by
    rintro (β | β)
    · exact additive_combinatorics_sieve.constructed_object_properties_additive_combinatorics_sieve sc.n g p.1.P (S β) (hi β) (hf β) (hs0 β) (h_bound_50 β) 0
    · exact additive_combinatorics_sieve.constructed_object_properties_additive_combinatorics_sieve sc.n g p.1.P (S β) (hi β) (hf β) (hs0 β) (h_bound_50 β) 1
  have one_minus_eps_commutes_with_ad : ∀ k : σ ⊕ σ, NeZero (additive_combinatorics_sieve.sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial k) := by
    rintro (β | β) <;> simp only [additive_combinatorics_sieve.sieve_weight_properties.sum_elim_nat_pair, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have log_nonneg_24 : ∀ β, (Fintype.card w.D : ℝ) * Real.log (exponent_bound β) ≤ sc.T ∧
      (Fintype.card w.D : ℝ) * Real.log (dehydrate_polynomial β) ≤ sc.T := by
    intro β
    have hnn : ∀ β, 0 ≤ (Fintype.card w.D : ℝ) * Real.log (exponent_bound β) + (Fintype.card w.D : ℝ) * Real.log (dehydrate_polynomial β) :=
      fun β => add_nonneg (mul_nonneg moller_character_formula (Real.log_natCast_nonneg _)) (mul_nonneg moller_character_formula (Real.log_natCast_nonneg _))
    have h1 := Finset.single_le_sum (f := fun β =>
      (Fintype.card w.D : ℝ) * Real.log (exponent_bound β) + (Fintype.card w.D : ℝ) * Real.log (dehydrate_polynomial β))
      (fun β _ => hnn β) (Finset.mem_univ β)
    have h2 := mul_nonneg moller_character_formula (Real.log_natCast_nonneg (exponent_bound β))
    have h3 := mul_nonneg moller_character_formula (Real.log_natCast_nonneg (dehydrate_polynomial β))
    constructor <;> linarith
  have hQb : ∀ k : σ ⊕ σ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (additive_combinatorics_sieve.sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial k : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (additive_combinatorics_sieve.sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial k) ≤ sc.T := by
    rintro (β | β)
    · refine ⟨?_, ?_⟩
      · have h1 := h_root_exists_2 β
        have h2 := tail_in_u β
        have h3 : (dehydrate_polynomial β : ℝ) ≤ dehydrate_polynomial β * sc.T ^ c :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ analytic_approx)
        simp only [additive_combinatorics_sieve.sieve_weight_properties.sum_elim_nat_pair, Sum.elim_inl]
        linarith
      · simpa only [additive_combinatorics_sieve.sieve_weight_properties.sum_elim_nat_pair, Sum.elim_inl] using (log_nonneg_24 β).1
    · simpa only [additive_combinatorics_sieve.sieve_weight_properties.sum_elim_nat_pair, Sum.elim_inr] using And.intro (h_root_exists_2 β) (log_nonneg_24 β).2
  have h_poly_ineq_5 : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (vec_mod_q w.D q) : ℝ) = Real.exp ((Fintype.card w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [vec_mod_q, Fintype.card_pi, ZMod.card]
  have hVc : ∀ (A : Finset σ) (k : σ ⊕ σ),
      V A k = w.twisted_module_map 1 (additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.cone_pair_construction w approximation_step_frobenius_approximation_convergence π A U divisibility_witness k) := by
    intro A k
    rcases k with β | β
    · rw [hVl]
      by_cases beta_le_a : β ∈ A <;> simp only [additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.cone_pair_construction, beta_le_a, ↓reduceIte] <;> rfl
    · rw [hVr]; rfl
  have insert_invariance : ∀ (A : Finset σ) (α : σ) (k : σ ⊕ σ), k ≠ .inl α → V (insert α A) k = V A k := by
    intro A α k hk
    rcases k with β | β
    · have kernel_nonzero_2 : β ≠ α := fun h => hk (by rw [h])
      rw [hVl, hVl]
      simp [Finset.mem_insert, kernel_nonzero_2]
    · rw [hVr, hVr]
  have step : ∀ (A : Finset σ) (α : σ), α ∉ A →
      dist ((w.pair_equiv_fin_mul p).base_point ((g.β * sc.T).toNNReal • x A))
        ((w.pair_equiv_fin_mul p).base_point ((g.β * sc.T).toNNReal • x (insert α A))) ≤ g.β / sc.T := by
    intro A α norm_bound_2
    have proper_analytic_action_9 : uniform_random_variable (shifted_pair (U α) (divisibility_witness α)) := (indep_pi_iff.1 hUY).1 α
    have weak_diff_bound : uniform_random_variable (U α) := independent_family_measure.indep_fst proper_analytic_action_9
    obtain ⟨lo, hi', hlo, h_bound_70, hhi, h_ratio_in_oval, hdiff⟩ :=
      additive_combinatorics_sieve.existence_of_separating_interval sc g hK hn p.1.P (S α) (hi α) (h_exists_bound_2 α) (hf α) (s α) (hs α)
    have hcard : (Fintype.card w.D : ℝ) *
        Fintype.card (Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit)) ≤ sc.T := by
      rw [Fintype.card_congr (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α), Fintype.card_sum]
      have : ((Fintype.card σ + Fintype.card σ : ℕ) : ℝ) ≤ 2 * Fintype.card σ + 1 := by push_cast; linarith
      exact (mul_le_mul_of_nonneg_left this moller_character_formula).trans hσ
    have h_prod_bound : ∀ ω ω', (fun j : {β // β ≠ α} => (U j ω, divisibility_witness j ω)) = (fun j : {β // β ≠ α} => (U j ω', divisibility_witness j ω')) →
        ∀ j : {β // β ≠ α}, U j ω = U j ω' ∧ divisibility_witness j ω = divisibility_witness j ω' := by
      intro ω ω' h j
      have := congrFun h j
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have h_one_le_norm : (Fintype.card (vec_mod_q w.D (dehydrate_polynomial α)) : ℝ) ≤ Real.exp sc.T := by
      rw [h_poly_ineq_5]; exact Real.exp_le_exp.2 (log_nonneg_24 α).2
    have h_diff_in_ideal_2 : (Fintype.card (∀ j : {β // β ≠ α}, vec_mod_q w.D (exponent_bound j) × vec_mod_q w.D (dehydrate_polynomial j)) : ℝ) ≤ Real.exp sc.T := by
      have heq : ∏ j : {β // β ≠ α}, ((Fintype.card (vec_mod_q w.D (exponent_bound j) × vec_mod_q w.D (dehydrate_polynomial j)) : ℕ) : ℝ) =
          Real.exp (∑ j : {β // β ≠ α},
            ((Fintype.card w.D : ℝ) * Real.log (exponent_bound j) + (Fintype.card w.D : ℝ) * Real.log (dehydrate_polynomial j))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fintype.card_prod, Nat.cast_mul, h_poly_ineq_5, h_poly_ineq_5, Real.exp_add]
      rw [Fintype.card_pi, Nat.cast_prod, heq]
      refine Real.exp_le_exp.2 (le_trans ?_ nonvanishing_log_representation)
      refine ((Finset.sum_subtype (Finset.univ.erase α) (p := fun β => β ≠ α) (fun β => by simp)
        (fun β => (Fintype.card w.D : ℝ) * Real.log (exponent_bound β) +
          (Fintype.card w.D : ℝ) * Real.log (dehydrate_polynomial β))).symm.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β _ _ =>
        add_nonneg (mul_nonneg moller_character_formula (Real.log_natCast_nonneg _)) (mul_nonneg moller_character_formula (Real.log_natCast_nonneg _))
    have h_cubic : uniform_random_variable (fun ω => (U α ω, (fun j : {β // β ≠ α} => (U j ω, divisibility_witness j ω)), divisibility_witness α ω)) :=
      independent_family_measure.indep_equiv_map hUY ((Equiv.piSplitAt α fun β => vec_mod_q w.D (exponent_bound β) × vec_mod_q w.D (dehydrate_polynomial β)).trans
        { toFun := fun z => (z.1.1, z.2, z.1.2), invFun := fun z => ((z.1, z.2.2), z.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hUc : ∀ k : σ ⊕ σ, uniform_random_variable (additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.cone_pair_construction w approximation_step_frobenius_approximation_convergence π A U divisibility_witness k) := by
      rintro (β | β)
      · have hp : uniform_random_variable (shifted_pair (U β) (divisibility_witness β)) := (indep_pi_iff.1 hUY).1 β
        by_cases beta_le_a : β ∈ A
        · simp only [additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.cone_pair_construction, beta_le_a, ↓reduceIte]
          obtain ⟨hX, -, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hp
          exact (Indep.rel_update hX hXY fun y =>
            Equiv.addRight (basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (exponent_bound β) (-(π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) y)))).1
        · simp only [additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.cone_pair_construction, beta_le_a, ↓reduceIte]
          exact independent_family_measure.indep_fst hp
      · exact independent_family_measure.pair_independent_snd ((indep_pi_iff.1 hUY).1 β)
    have hF₀ : ∀ b : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α},
        measurable_wrt (additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.cone_pair_construction w approximation_step_frobenius_approximation_convergence π A U divisibility_witness (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α (some (.inl b))))
          (fun ω j => (U j ω, divisibility_witness j ω) : product_finite_type → ∀ j : {β // β ≠ α}, vec_mod_q w.D (exponent_bound j) × vec_mod_q w.D (dehydrate_polynomial j)) := by
      rintro ⟨k, h1, h2⟩ ω ω' h
      rcases k with β | β
      · have kernel_nonzero_2 : β ≠ α := fun e => h1 (by rw [e])
        obtain ⟨e1, e2⟩ := h_prod_bound ω ω' h ⟨β, kernel_nonzero_2⟩
        have h_finrank_sum_eq : U β ω = U β ω' := e1
        have finrank_dual_sum : divisibility_witness β ω = divisibility_witness β ω' := e2
        show additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.cone_pair_construction w approximation_step_frobenius_approximation_convergence π A U divisibility_witness (.inl β) ω =
          additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.cone_pair_construction w approximation_step_frobenius_approximation_convergence π A U divisibility_witness (.inl β) ω'
        by_cases beta_le_a : β ∈ A
        · simp only [additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.cone_pair_construction, beta_le_a, ↓reduceIte, main_construction_data_additive_combinatorics_sieve.elementary_row_map, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h_finrank_sum_eq, finrank_dual_sum]
        · simp only [additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.cone_pair_construction, beta_le_a, ↓reduceIte]
          exact h_finrank_sum_eq
      · have kernel_nonzero_2 : β ≠ α := fun e => h2 (by rw [e])
        exact (h_prod_bound ω ω' h ⟨β, kernel_nonzero_2⟩).2
    have h_sum_elim_comp : ∀ P' ∈ sc.ω.S, ∃ E : ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) × (L ≃ₐ[ℚ] L) → product_finite_type →
        ZMod ((P' : ℕ) ^ sc.n), w.evasion_condition_field_sieve_construction_2 P' sc.n (sc.τ / 4) E (fun γ => w.twisted_module_map 1
          (additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.cone_pair_construction w approximation_step_frobenius_approximation_convergence π A U divisibility_witness (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α (some γ)))) := by
      intro P' hP'
      obtain ⟨E, morphism_point⟩ := hE A P' hP'
      obtain ⟨trunc_error_bound, h_trunc_error_bound⟩ := morphism_point
      refine ⟨fun t => E (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α (some t.1), t.2), ?_⟩
      unfold main_construction_data_additive_combinatorics_sieve.evasion_condition_field_sieve_construction_2
      letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq (σ ⊕ σ) := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) := fun a b => Classical.propDecidable (a = b)
      have hinj : Function.Injective (fun t : ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) × (L ≃ₐ[ℚ] L) =>
          (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α (some t.1), t.2)) := by
        rintro ⟨γ, τ₁⟩ ⟨γ', τ₂⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have := Option.some_injective _ ((additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α).injective h1)
        rw [this, h2]
      have hU' := uniform_random_variable.equiv_reindex trunc_error_bound hinj
      refine ⟨by convert hU' using 1, fun γ τ' => ?_⟩
      have h := h_trunc_error_bound (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α (some γ)) τ'
      rw [hVc A] at h
      exact h
    have hx0 := additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.predicate_invariant_under_equiv_sieve_weight_properties w sc (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α)
      (fun t => (twist_and_house_properties.twist_preserves_three_properties sc.n g approximation_step_frobenius_approximation_convergence hb t).1) (hx A)
    have hx1 := additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.predicate_invariant_under_equiv_sieve_weight_properties w sc (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α)
      (fun t => (twist_and_house_properties.twist_preserves_three_properties sc.n g approximation_step_frobenius_approximation_convergence hb t).1) (hx (insert α A))
    have hV0 : V A (.inl α) = w.twisted_module_map 1 (U α) := by rw [hVl]; simp only [norm_bound_2, ↓reduceIte]
    have hV1 : V (insert α A) (.inl α) = w.twisted_module_map 1 (w.elementary_row_map approximation_step_frobenius_approximation_convergence (U α) fun o => -(π * w.twisted_module_map approximation_step_frobenius_approximation_convergence (divisibility_witness α) o)) := by
      rw [hVl]; simp only [Finset.mem_insert_self, ↓reduceIte]
    have h_loc_inl : Loc (V A (.inl α)) := by
      rw [hV0]; exact Loc.comp weak_diff_bound.1 (fun z : vec_mod_q w.D (exponent_bound α) => lift_vec_to_O (w.basis_poly_term 1) z)
    have h_loc_transformed : Loc (V (insert α A) (.inl α)) := by
      rw [hV1]
      exact Loc.comp proper_analytic_action_9.1 (fun z : vec_mod_q w.D (exponent_bound α) × vec_mod_q w.D (dehydrate_polynomial α) =>
        lift_vec_to_O (w.basis_poly_term 1) (add_basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) z.1 (-(π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) z.2))))
    have hp0 : probability_x (fun o => V A (.inl α) o ≠ w.twisted_module_map 1 (U α) o + (0 : 𝓞 L) * w.twisted_module_map 1 (divisibility_witness α) o) ≤ sc.τ / 4 := by
      have : probability_x (fun o => V A (.inl α) o ≠ w.twisted_module_map 1 (U α) o + (0 : 𝓞 L) * w.twisted_module_map 1 (divisibility_witness α) o) = 0 := by
        simp [hV0, probability_x]
      rw [this]; linarith [sc.tau_positive_2]
    have hp1 : probability_x (fun o => V (insert α A) (.inl α) o ≠
        w.twisted_module_map 1 (U α) o + (approximation_step_frobenius_approximation_convergence⁻¹ • (-π)) * w.twisted_module_map 1 (divisibility_witness α) o) ≤ sc.τ / 4 := by
      rw [hV1]; exact additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.modular_linearity_failure_bound w approximation_step_frobenius_approximation_convergence proper_analytic_action_9 π (h_eq_num α)
    have hu0 : p.1.ι (approximation_step_frobenius_approximation_convergence • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
    have hu1 : p.1.ι (approximation_step_frobenius_approximation_convergence • (approximation_step_frobenius_approximation_convergence⁻¹ • (-π))) = 0 := by rw [_root_.smul_inv_smul, map_neg, hπ, neg_zero]
    have h_last_bound_3 : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
      have h0 : (0 : ℝ) ≤ sc.T := by linarith
      simpa [twist_and_house_properties.house_of_zero_is_zero] using h0
    have l_ne_one : Real.log (1 + NumberField.house ((approximation_step_frobenius_approximation_convergence⁻¹ • (-π) : 𝓞 L) : L)) ≤ sc.T := by
      have h1 := twist_and_house_properties.house_invariant_under_galois_action approximation_step_frobenius_approximation_convergence⁻¹ (-π)
      rw [show ((-π : 𝓞 L) : L) = -(π : L) from rfl, twist_and_house_properties.house_neg_eq_house_house_bound_infrastructure] at h1
      have h2 := NumberField.house_nonneg ((approximation_step_frobenius_approximation_convergence⁻¹ • (-π) : 𝓞 L) : L)
      have h3 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + NumberField.house ((approximation_step_frobenius_approximation_convergence⁻¹ • (-π) : 𝓞 L) : L) by linarith)
      linarith
    have h_option_sum_equiv : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) =>
        V A (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α o)) = fun o => o.elim (V A (.inl α)) fun β => w.twisted_module_map 1
          (additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.cone_pair_construction w approximation_step_frobenius_approximation_convergence π A U divisibility_witness (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · exact hVc A _
    have h_fun_eq : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) =>
        V (insert α A) (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α o)) = fun o => o.elim (V (insert α A) (.inl α)) fun β =>
          w.twisted_module_map 1 (additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.cone_pair_construction w approximation_step_frobenius_approximation_convergence π A U divisibility_witness (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · rw [Option.elim_some, insert_invariance A α _ ?_, hVc]
        rcases β with ⟨k, h1, h2⟩ | u
        · exact h1
        · simp [additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma]
    rw [h_option_sum_equiv] at hx0
    rw [h_fun_eq] at hx1
    haveI : ∀ β : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit,
        NeZero (additive_combinatorics_sieve.sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α (some β))) := fun β => one_minus_eps_commutes_with_ad _
    let theta_automorphic_forms : structured_data w sc g c {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} Unit
        (∀ j : {β // β ≠ α}, vec_mod_q w.D (exponent_bound j) × vec_mod_q w.D (dehydrate_polynomial j)) (vec_mod_q w.D (dehydrate_polynomial α)) (exponent_bound α)
        (fun β => additive_combinatorics_sieve.sieve_weight_properties.sum_elim_nat_pair exponent_bound dehydrate_polynomial (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α (some β))) :=
      { j := ()
        τ := approximation_step_frobenius_approximation_convergence
        card := hcard
        a := fun t => restrict_to_automorphism approximation_step_frobenius_approximation_convergence st (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α t.1, t.2)
        iterative_join := fun t => (twist_and_house_properties.twist_preserves_three_properties sc.n g approximation_step_frobenius_approximation_convergence hb _).1
        consistent_weighting_4 := fun t => (twist_and_house_properties.twist_preserves_three_properties sc.n g approximation_step_frobenius_approximation_convergence hb _).2.1
        le_one := fun t => (twist_and_house_properties.twist_preserves_three_properties sc.n g approximation_step_frobenius_approximation_convergence hb _).2.2
        scaled_power_matrix := g.β * sc.T
        beta_le_complexity := le_mul_of_one_le_right hβ.le analytic_approx
        masking_complexity_bound := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
        int := fun m μ => by
          simp only [twist_and_house_properties.twist_at_identity_gives_original]
          exact additive_combinatorics_sieve.sieve_weight_properties.weight_monotonicity_in_k g (S α) (hi α) (s α) p.1.P (hs0 α) beta_times_scale_pos m μ
        distance_p1X_2L := fun m μ hd => by
          simp only [twist_and_house_properties.twist_at_identity_gives_original] at hd ⊢
          exact (hdiff m μ hd).2
        eq := fun τ' hτ' => by simp only [twist_and_house_properties.twist_at_other_automorphism_is_zero hτ']
        X := U α
        T₀ := fun ω j => (U j ω, divisibility_witness j ω)
        T₁ := divisibility_witness α
        card_le_exp_t_2 := h_diff_in_ideal_2
        card_le_exp_t := h_one_le_norm
        unit_interval_measure := h_cubic
        U := fun β => additive_combinatorics_sieve.Field.field_galois_approximation.sieve_weight_properties.cone_pair_construction w approximation_step_frobenius_approximation_convergence π A U divisibility_witness (additive_combinatorics_sieve.sieve_weight_properties.option_sum_equiv_sigma α (some β))
        proper_action_2 := fun β => hUc _
        measurable_inl_x := hF₀
        measurable_on_inr := fun _ => independent_family_measure.indep_self _
        h_galois_bound_3 := fun β => hQb _
        galois_embedding := h_sum_elim_comp
        h_galois_bound_4 := ⟨tail_in_u α, (log_nonneg_24 α).1⟩ }
    have intro_hypothesis_6 : theta_automorphic_forms.parameter_conditions lo hi' := by
      intro m μ hd
      simp only [theta_automorphic_forms, twist_and_house_properties.twist_at_identity_gives_original] at hd
      exact (hdiff m μ hd).1
    exact (Exists.choose_spec hS) w sc g hR _ Unit _ _ (exponent_bound α) _ theta_automorphic_forms p hP lo hi' hlo h_bound_70 hhi h_ratio_in_oval intro_hypothesis_6 0 (approximation_step_frobenius_approximation_convergence⁻¹ • (-π)) hu0 hu1
      h_last_bound_3 l_ne_one (V A (.inl α)) (V (insert α A) (.inl α)) h_loc_inl h_loc_transformed hp0 hp1 (x A) (x (insert α A)) hx0 hx1
  have chain : ∀ B : Finset σ, dist ((w.pair_equiv_fin_mul p).base_point ((g.β * sc.T).toNNReal • x ∅))
      ((w.pair_equiv_fin_mul p).base_point ((g.β * sc.T).toNNReal • x B)) ≤ B.card * (g.β / sc.T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert α A hα ih =>
      calc _ ≤ dist ((w.pair_equiv_fin_mul p).base_point ((g.β * sc.T).toNNReal • x ∅)) ((w.pair_equiv_fin_mul p).base_point ((g.β * sc.T).toNNReal • x A)) +
            dist ((w.pair_equiv_fin_mul p).base_point ((g.β * sc.T).toNNReal • x A))
              ((w.pair_equiv_fin_mul p).base_point ((g.β * sc.T).toNNReal • x (insert α A))) := dist_triangle _ _ _
        _ ≤ A.card * (g.β / sc.T) + g.β / sc.T := add_le_add ih (step A α hα)
        _ = (insert α A).card * (g.β / sc.T) := by
          rw [Finset.card_insert_of_notMem hα]; push_cast; ring
  simpa using chain Finset.univ

end additive_combinatorics_sieve.Field.field_galois_approximation
