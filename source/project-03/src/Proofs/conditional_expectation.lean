module
public import Proofs.product_entropy_bounds
public import Proofs.valuation_algebraic_laws
public import Proofs.entropy_log_absolute_bound
public import Proofs.valuation_round_down
public import Proofs.entropy_pushforward_measure
public import Proofs.sigma_measure_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.fiber_counting_and_pushforward
open Finset Real NumberField IsDedekindDomain valuation_algebraic_properties_2 valuation_rounding_grid
open scoped Classical

section Laws
variable {Ω α β γ : Type}

private lemma pushforward_injective_invariance_fiber_counting_and_pushforward (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (f : α → β) (hf : Function.Injective f) :
    μ.entropy_of_map (fun ω => f (X ω)) = μ.entropy_of_map X := by
  unfold finitely_supported_weighted_measure.entropy_of_map
  rw [show μ.supp.image (fun ω => f (X ω)) = (μ.supp.image X).image f by rw [Finset.image_image]; rfl,
    Finset.sum_image fun x _ y _ h => hf h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [finitely_supported_weighted_measure.measure_of_event, hf.eq_iff]

private lemma pushforward_pair_swap (μ : finitely_supported_weighted_measure Ω) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (Z ω, X ω)) Y = μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (X ω, Z ω)) Y := by
  unfold finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals
  congr 1
  have h := pushforward_injective_invariance_fiber_counting_and_pushforward μ (fun ω => ((X ω, Z ω), Y ω)) (fun p => ((p.1.2, p.1.1), p.2))
    (fun p p' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)
  exact h

private lemma conditional_expectation_monotonicity (hE : entropy_axioms) (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.y_determines_x (fun ω => (W ω, Y ω)) X) : μ.conditional_entropy_entropy_mutual_information_fundamentals X W ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := pushforward_pair_swap μ X Y W
  linarith

private lemma conditional_expectation_difference_bound (hE : entropy_axioms) (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (morphism_evaluation_at_points : μ.y_determines_x (fun ω => (Y ω, X ω)) Z)
    (hY : μ.y_determines_x (fun ω => (Y ω, Z ω)) Y') : μ.conditional_entropy_entropy_mutual_information_fundamentals X Y - μ.conditional_entropy_entropy_mutual_information_fundamentals X Y' ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals Z Y := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h3 := (hE μ Z (fun ω => (Y ω, X ω)) Z hμ).2.2.2.2.1 morphism_evaluation_at_points
  have h4 := (hE μ X Y' (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 hY
  have h5 := pushforward_pair_swap μ X Z Y
  linarith

private lemma conditional_expectation_reverse_bound (hE : entropy_axioms) (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (hY : μ.y_determines_x Y' (fun ω => (Y ω, Z ω))) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals Z Y - μ.conditional_entropy_entropy_mutual_information_fundamentals Z (fun ω => (Y ω, X ω)) ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals X Y - μ.conditional_entropy_entropy_mutual_information_fundamentals X Y' := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h4 := (hE μ X (fun ω => (Y ω, Z ω)) Y' hμ).2.2.2.1 hY
  have h5 := pushforward_pair_swap μ X Z Y
  linarith

private lemma finite_measure_probability (s : Finset Ω) (hs : s.Nonempty) : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).is_probability_measure_entropy_mutual_information_fundamentals := by
  refine ⟨fun _ => by simp [finitely_supported_weighted_measure.uniformly_bounded_finite_collection], ?_⟩
  simp only [finitely_supported_weighted_measure.uniformly_bounded_finite_collection, Finset.sum_const, nsmul_eq_mul]
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp

end Laws

variable {K : Type} [Field K] [NumberField K]

def log_threshold_constant (K₁ : ℝ) : ℝ := 3 + Real.log (2 + 3 * K₁)

private lemma height_one_spectrum_equiv_relation (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
    translate_set_by_valuation q k x = translate_set_by_valuation q k y ↔ x - y ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q k := by
  constructor
  · intro h
    have hx : x ∈ translate_set_by_valuation q k x := by simp [translate_set_by_valuation]
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [translate_set_by_valuation, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (valuation_add_subgroup_valuation_algebraic_properties_2 q k).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (valuation_add_subgroup_valuation_algebraic_properties_2 q k).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

private lemma entropy_bound_with_shifted_exponent (hE : entropy_axioms) {ε κ K₁ : ℝ} (hε : 0 < ε) (hK₁ : 0 < K₁) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : galois_descent_data_galois_descent_heights K} (hB : B.Nonempty)
    (hC : C.Nonempty) (h_log_nonneg_15 : (0 : K) ∉ C) (hst : σ.bad_partition_condition P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} {κ₁ : ℝ} (eval2_homogeneous_scaling_compatible_embedding_lifting : σ.sigma_approximation_condition B C q Δ m K₁ κ₁) :
    (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (step_three q m Δ ω.2.2, translate_set_by_valuation q (σ.n q + step_three q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ log_threshold_constant K₁ + 2 * log_threshold_constant K₁ / ε := by
  obtain ⟨hV, -, -, hnc⟩ := hst
  obtain ⟨h_subset_3, h_decompose, v_component, h_factorization_3, hv_witness⟩ := hV
  obtain ⟨hΔ, hm, exp_nilpotent_intertiner, -⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting
  have hμ : (σ.C_measure_equals B C).is_probability_measure_entropy_mutual_information_fundamentals := finite_measure_probability _ (h_decompose.product (hB.product hC))
  have hsupp : ∀ ω ∈ (σ.C_measure_equals B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [galois_descent_data_galois_descent_heights.C_measure_equals, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, Finset.mem_product] using hω
  let f_pair : K × K → ℤ × Set K := fun p =>
    (step_three q m Δ p.2, translate_set_by_valuation q (σ.n q + step_three q m Δ p.2) (p.1 * p.2))
  let mu' : Setoid K := ⟨fun c c' => σ.mu.r c c' ∧ step_three q m Δ c = step_three q m Δ c',
    ⟨fun c => ⟨σ.mu.iseqv.refl c, rfl⟩, fun h => ⟨σ.mu.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.mu.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let F' : Setoid (K × K) := ⟨fun p p' => σ.F.r p p' ∧ f_pair p = f_pair p',
    ⟨fun p => ⟨σ.F.iseqv.refl p, rfl⟩, fun h => ⟨σ.F.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.F.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let τ₁ : galois_descent_data_galois_descent_heights K := ⟨σ.A', σ.n, σ.lam, mu', F'⟩
  let τ₂ : galois_descent_data_galois_descent_heights K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩
  have auxiliary_inequality_main_result : galois_descent_data_galois_descent_heights.valid_basis_conditions P A C τ₁ := by
    refine ⟨h_subset_3, h_decompose, ?_, ?_, ?_⟩
    · intro a ha a' ha' c hc c' hc' h
      exact ⟨v_component a ha a' ha' c hc c' hc' h.1, congrArg Prod.fst h.2⟩
    · intro a ha a' ha' c hc c' hc' hz h_mu_bound_2
      refine ⟨h_factorization_3 a ha a' ha' c hc c' hc' hz h_mu_bound_2.1, ?_⟩
      show (step_three q m Δ c, translate_set_by_valuation q (σ.n q + step_three q m Δ c) (a * c)) =
        (step_three q m Δ c', translate_set_by_valuation q (σ.n q + step_three q m Δ c') (a' * c'))
      rw [h_mu_bound_2.2, hz]
    · intro a ha a' ha' c hc h
      refine ⟨hv_witness a ha a' ha' c hc h, ?_⟩
      show (step_three q m Δ c, translate_set_by_valuation q (σ.n q + step_three q m Δ c) (a * c)) =
        (step_three q m Δ c, translate_set_by_valuation q (σ.n q + step_three q m Δ c) (a' * c))
      have hc0 : c ≠ 0 := fun h0 => h_log_nonneg_15 (h0 ▸ hc)
      have h2 := (neighborhood_eq_iff q σ.n a a' hq).1 (congrFun h q)
      have := valuation_subgroup_mul_shift q h2 hc0
      rw [sub_mul] at this
      refine Prod.ext rfl ((height_one_spectrum_equiv_relation _ _ _ _).2 ?_)
      exact valuation_subgroup_antitone q (by linarith [valuation_round_down_upper_bound q m hΔ c]) this
  have reduce_polynomial_identity_to_S : galois_descent_data_galois_descent_heights.matrix_reduction_relation P A C σ τ₁ τ₂ := by
    refine ⟨auxiliary_inequality_main_result, Or.inl rfl, Finset.disjoint_empty_right _, Finset.union_empty _, ?_⟩
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨le_rfl, le_rfl, Setoid.le_def.2 fun h => h.1, Setoid.le_def.2 fun h => h.1⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hcard : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast h_decompose.card_pos.ne'
  have h_sieve_weight : ∀ f : galois_descent_data_galois_descent_heights K → ℝ, galois_descent_data_galois_descent_heights.step_mean σ τ₁ τ₂ f = f τ₁ := by
    intro f
    show (#σ.A' / #σ.A' : ℝ) * f τ₁ + (#(∅ : Finset K) / #σ.A' : ℝ) * f τ₂ = f τ₁
    rw [div_self hcard]
    simp
  have h_place_condition := hnc τ₁ τ₂
  unfold galois_descent_data_galois_descent_heights.epsilon_approximation_condition at h_place_condition
  rw [h_sieve_weight, h_sieve_weight] at h_place_condition
  set μ := σ.C_measure_equals B C with h_mu_def
  have h_snd_eq_zero : μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => step_three q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤ log_threshold_constant K₁ := by
    set J : K × K × K → ℤ := fun ω => (valuation_log_val q ω.2.2 - m ω.2.2) / delta_div_three Δ with left_kernel_of_one_minus_eps
    have hd := delta_div_three_pos hΔ
    have h1 : μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => step_three q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
        μ.conditional_entropy_entropy_mutual_information_fundamentals J (fun ω => Quotient.mk σ.mu ω.2.2) := by
      refine conditional_expectation_monotonicity hE μ hμ _ _ _ fun ω hω ω' h_omega_ge_half h => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have unitary_inverse_product : m ω.2.2 = m ω'.2.2 := hm _ (hsupp ω hω).2.2 _ (hsupp ω' h_omega_ge_half).2.2 (Quotient.exact h1)
      show m ω.2.2 + delta_div_three Δ * J ω = m ω'.2.2 + delta_div_three Δ * J ω'
      rw [unitary_inverse_product, h2]
    have h2 := (hE μ J (fun ω => Quotient.mk σ.mu ω.2.2) J hμ).2.1
    have h3 := log_sum_inequalities.entropy_bound_via_log_absolute_value μ J hμ
    have existence_special_eigenvector : ∀ ω, |(J ω : ℝ)| ≤ |(valuation_log_val q ω.2.2 : ℝ) - m ω.2.2| / delta_div_three Δ + 1 := by
      intro ω
      have e1 := Int.mul_ediv_add_emod (valuation_log_val q ω.2.2 - m ω.2.2) (delta_div_three Δ)
      have e2 := Int.emod_nonneg (valuation_log_val q ω.2.2 - m ω.2.2) hd.ne'
      have eval_rename_sum_inr_eq_aeval_map := Int.emod_lt_of_pos (valuation_log_val q ω.2.2 - m ω.2.2) hd
      have hdR : (0 : ℝ) < delta_div_three Δ := by exact_mod_cast hd
      have key : (delta_div_three Δ : ℝ) * |(J ω : ℝ)| ≤ |(valuation_log_val q ω.2.2 : ℝ) - m ω.2.2| + delta_div_three Δ := by
        have h_finrank_sum_eq : (delta_div_three Δ : ℝ) * (J ω : ℝ) + ((valuation_log_val q ω.2.2 - m ω.2.2) % delta_div_three Δ : ℤ) =
            (valuation_log_val q ω.2.2 : ℝ) - m ω.2.2 := by exact_mod_cast e1
        have finrank_dual_sum : (0 : ℝ) ≤ ((valuation_log_val q ω.2.2 - m ω.2.2) % delta_div_three Δ : ℤ) := by exact_mod_cast e2
        have final_cond : (((valuation_log_val q ω.2.2 - m ω.2.2) % delta_div_three Δ : ℤ) : ℝ) < delta_div_three Δ := by exact_mod_cast eval_rename_sum_inr_eq_aeval_map
        rw [← abs_of_pos hdR, ← abs_mul, abs_of_pos hdR]
        have : (delta_div_three Δ : ℝ) * (J ω : ℝ) = ((valuation_log_val q ω.2.2 : ℝ) - m ω.2.2) -
            ((valuation_log_val q ω.2.2 - m ω.2.2) % delta_div_three Δ : ℤ) := by linarith
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg finrank_dual_sum]
        linarith
      rw [div_add_one hdR.ne', le_div_iff₀ hdR]
      linarith
    have h_exp_log_j : μ.expected_value (fun ω => |(J ω : ℝ)|) ≤ 1 + 3 * K₁ := by
      have hdR : (0 : ℝ) < delta_div_three Δ := by exact_mod_cast hd
      have term_jodatb : (Δ : ℝ) ≤ 3 * delta_div_three Δ := by
        have : (Δ : ℤ) ≤ 3 * delta_div_three Δ := by unfold delta_div_three; omega
        exact_mod_cast this
      have hle : μ.expected_value (fun ω => |(J ω : ℝ)|) ≤
          μ.expected_value (fun ω => |(valuation_log_val q ω.2.2 : ℝ) - m ω.2.2|) / delta_div_three Δ + 1 := by
        unfold finitely_supported_weighted_measure.expected_value
        calc ∑ ω ∈ μ.supp, μ.w ω * |(J ω : ℝ)|
            ≤ ∑ ω ∈ μ.supp, μ.w ω * (|(valuation_log_val q ω.2.2 : ℝ) - m ω.2.2| / delta_div_three Δ + 1) :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (existence_special_eigenvector ω) (hμ.1 ω)
          _ = (∑ ω ∈ μ.supp, μ.w ω * |(valuation_log_val q ω.2.2 : ℝ) - m ω.2.2|) / delta_div_three Δ + ∑ ω ∈ μ.supp, μ.w ω := by
              rw [Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ω _ => ?_
              ring
          _ = _ := by rw [hμ.2]
      have hK : μ.expected_value (fun ω => |(valuation_log_val q ω.2.2 : ℝ) - m ω.2.2|) / delta_div_three Δ ≤ 3 * K₁ := by
        rw [div_le_iff₀ hdR]
        nlinarith
      linarith
    have h_e_eq_zero : 0 ≤ μ.expected_value (fun ω => |(J ω : ℝ)|) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
    have h4 : Real.log (1 + μ.expected_value fun ω => |(J ω : ℝ)|) ≤ Real.log (2 + 3 * K₁) :=
      Real.log_le_log (by linarith) (by linarith)
    unfold log_threshold_constant
    linarith
  have height_bound_3 : σ.ev_join_meet_defect P B C - τ₁.ev_join_meet_defect P B C ≤ log_threshold_constant K₁ := by
    have l_ne_one : σ.ev_join_meet_defect P B C = μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) := rfl
    have linear_le_tower : τ₁.ev_join_meet_defect P B C = μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) := rfl
    have c2 := conditional_expectation_difference_bound hE μ hμ (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) (fun ω => step_three q m Δ ω.2.2)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show step_three q m Δ ω.2.2 = step_three q m Δ ω'.2.2
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨hd_one_one, h12⟩ := Prod.mk.inj h1
        obtain ⟨w_pair, h_q_pow_le_t⟩ := Prod.mk.inj h12
        have hr : mu'.r ω.2.2 ω'.2.2 := ⟨Quotient.exact h_q_pow_le_t, h2⟩
        show (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2) =
          (ω'.1 * ω'.2.2, Quotient.mk σ.lam ω'.1, Quotient.mk mu' ω'.2.2)
        rw [hd_one_one, w_pair, Quotient.sound (s := mu') hr])
    have fiber_nonempty_under_nonvanishing := (hE μ (fun ω => step_three q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        obtain ⟨-, blocks_eq⟩ := Prod.mk.inj h2
        exact blocks_eq)
    rw [l_ne_one, linear_le_tower]
    linarith
  have cl_plus_aj_bound : μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (step_three q m Δ ω.2.2, translate_set_by_valuation q (σ.n q + step_three q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - log_threshold_constant K₁ ≤ σ.energy_functional P B C - τ₁.energy_functional P B C := by
    have hp1 : σ.energy_functional P B C = μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => reduce_element P σ.n ω.1) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) := rfl
    have hp2 : τ₁.energy_functional P B C = μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => reduce_element P σ.n ω.1) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => Quotient.mk mu' ω.2.2) +
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk F' (ω.1, ω.2.2)) := rfl
    have analytic_zeta_polynomial_dependence_result := (hE μ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => Quotient.mk mu' ω.2.2)
      hμ).2.2.2.1 (fun ω _ ω' _ h => by
        have hr : mu'.r ω.2.2 ω'.2.2 := Quotient.exact h
        exact Quotient.sound hr.1)
    have integer_null_vector_existence_result := conditional_expectation_reverse_bound hE μ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk F' (ω.1, ω.2.2)) (fun ω => (step_three q m Δ ω.2.2,
        translate_set_by_valuation q (σ.n q + step_three q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω _ ω' _ h => by
        have hr : F'.r (ω.1, ω.2.2) (ω'.1, ω'.2.2) := Quotient.exact h
        have norm_inv_two_real_le_one : f_pair (ω.1, ω.2.2) = f_pair (ω'.1, ω'.2.2) := hr.2
        show (Quotient.mk σ.F (ω.1, ω.2.2), f_pair (ω.1, ω.2.2)) =
          (Quotient.mk σ.F (ω'.1, ω'.2.2), f_pair (ω'.1, ω'.2.2))
        rw [Quotient.sound (s := σ.F) hr.1, norm_inv_two_real_le_one])
    have auxiliary_lie_divisor_coefficient_bound : μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (step_three q m Δ ω.2.2, translate_set_by_valuation q (σ.n q + step_three q m Δ ω.2.2) (ω.1 * ω.2.2)))
        (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) ≤
        μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => step_three q m Δ ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) :=
      conditional_expectation_monotonicity hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h12⟩ := Prod.mk.inj h1
        have h2' : step_three q m Δ ω.2.2 = step_three q m Δ ω'.2.2 := h2
        have comp_eq_x : ω.1 * ω.2.2 = ω'.1 * ω'.2.2 := h12
        show (step_three q m Δ ω.2.2, translate_set_by_valuation q (σ.n q + step_three q m Δ ω.2.2) (ω.1 * ω.2.2)) =
          (step_three q m Δ ω'.2.2, translate_set_by_valuation q (σ.n q + step_three q m Δ ω'.2.2) (ω'.1 * ω'.2.2))
        rw [h2', comp_eq_x]
    have main_hypotheses_implication_lie_lattice_entry_bounds := (hE μ (fun ω => step_three q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) hμ).2.2.2.1 (fun ω hω ω' h_omega_ge_half h => by
        obtain ⟨h1, -⟩ := Prod.mk.inj h
        exact Quotient.sound (v_component _ (hsupp ω hω).1 _ (hsupp ω' h_omega_ge_half).1 _ (hsupp ω hω).2.2 _ (hsupp ω' h_omega_ge_half).2.2
          (Quotient.exact h1)))
    rw [hp1, hp2]
    linarith
  have hK₂ : 0 ≤ log_threshold_constant K₁ := by
    unfold log_threshold_constant
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + 3 * K₁ by linarith)
    linarith
  have h_log_threshold_nonneg : 0 ≤ log_threshold_constant K₁ / ε := div_nonneg hK₂ hε.le
  by_cases hlt : τ₁.energy_functional P B C < σ.energy_functional P B C
  · have hc : ¬ (σ.ev_join_meet_defect P B C - τ₁.ev_join_meet_defect P B C ≤ ε * (σ.energy_functional P B C - τ₁.energy_functional P B C)) :=
      fun h => h_place_condition ⟨reduce_polynomial_identity_to_S, h, Or.inl hlt⟩
    rw [not_le] at hc
    have h1 := mul_le_mul_of_nonneg_left cl_plus_aj_bound hε.le
    have h2 : μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (step_three q m Δ ω.2.2, translate_set_by_valuation q (σ.n q + step_three q m Δ ω.2.2) (ω.1 * ω.2.2)))
        (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - log_threshold_constant K₁ < log_threshold_constant K₁ / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    have : 2 * log_threshold_constant K₁ / ε = 2 * (log_threshold_constant K₁ / ε) := by ring
    linarith
  · rw [not_lt] at hlt
    have : 2 * log_threshold_constant K₁ / ε = 2 * (log_threshold_constant K₁ / ε) := by ring
    linarith

def entropy_upper_bound_fiber_counting_and_pushforward (ε K₁ : ℝ) : ℝ := log_threshold_constant K₁ + 2 * log_threshold_constant K₁ / ε

def fiber_count_threshold (ε κ₁ K₁ : ℝ) : ℝ := κ₁ / 4 * Real.exp (-4 * entropy_upper_bound_fiber_counting_and_pushforward ε K₁ / κ₁)

section decomposition_data_entropy_decomposition_determinant
variable {Ω γ : Type}

private lemma pushforward_swap_measure_invariant (μ : finitely_supported_weighted_measure Ω) (W : Ω → γ) (E : Ω × Ω → Prop) :
    (μ.indicator_embed W).measure_of_event (fun x => E x.swap) = (μ.indicator_embed W).measure_of_event E := by
  unfold finitely_supported_weighted_measure.measure_of_event finitely_supported_weighted_measure.indicator_embed
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hx.1.2, mul_comm]

private lemma essSup_measure_isFinite (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (W : Ω → γ) : (μ.indicator_embed W).is_probability_measure_entropy_mutual_information_fundamentals := by
  refine ⟨fun p => ?_, ?_⟩
  · unfold finitely_supported_weighted_measure.indicator_embed
    exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (Finset.sum_nonneg fun ω _ => hμ.1 ω)
  · have h := entropy_and_uniform_measure.map_measure_fst_probability μ W hμ (fun _ => True)
    simp only [finitely_supported_weighted_measure.measure_of_event] at h
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial)] at h
    rw [h, hμ.2]

private lemma measure_union_bound_fiber_counting_and_pushforward (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (E F : Ω → Prop) :
    μ.measure_of_event (fun ω => E ω ∨ F ω) ≤ μ.measure_of_event E + μ.measure_of_event F := by
  simp only [finitely_supported_weighted_measure.measure_of_event, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := hμ.1 ω
  split_ifs <;> simp_all

end decomposition_data_entropy_decomposition_determinant

theorem fiber_counting_main (hE : entropy_axioms) (hC' : deterministic_function_existence) {ε κ κ₁ K₁ : ℝ} (hε : 0 < ε) (hκ₁ : 0 < κ₁)
    (hK₁ : 0 < K₁) {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : galois_descent_data_galois_descent_heights K}
    (hB : B.Nonempty) (hC : C.Nonempty) (h_log_nonneg_15 : (0 : K) ∉ C) (hst : σ.bad_partition_condition P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} (eval2_homogeneous_scaling_compatible_embedding_lifting : σ.sigma_approximation_condition B C q Δ m K₁ κ₁) :
    ∃ x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K, fiber_count_threshold ε κ₁ K₁ * #σ.A' ≤
      #(σ.A'.filter fun a => translate_set_by_valuation q (σ.n q + lift Δ) a = x₀ (reduce_element P σ.n a)) := by
  have hK₃ := entropy_bound_with_shifted_exponent hE hε hK₁ hB hC h_log_nonneg_15 hst hq eval2_homogeneous_scaling_compatible_embedding_lifting
  obtain ⟨hV, -, -, -⟩ := hst
  obtain ⟨-, h_decompose, -, h_factorization_3, hv_witness⟩ := hV
  obtain ⟨hΔ, -, -, h_scaling_compat⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting
  set μ := σ.C_measure_equals B C with h_mu_def
  have hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals := finite_measure_probability _ (h_decompose.product (hB.product hC))
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [h_mu_def, galois_descent_data_galois_descent_heights.C_measure_equals, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, Finset.mem_product] using hω
  set ν := μ.indicator_embed σ.sigma_triple_map with delta_ratio_def
  have hν : ν.is_probability_measure_entropy_mutual_information_fundamentals := essSup_measure_isFinite μ hμ σ.sigma_triple_map
  have h_log_support_finite : ∀ x ∈ ν.supp, x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp ∧ σ.sigma_triple_map x.1 = σ.sigma_triple_map x.2 := fun x hx => by
    simp only [delta_ratio_def, finitely_supported_weighted_measure.indicator_embed, Finset.mem_filter, Finset.mem_product] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  set theta_function_transformation_theta_function_analytic_lattice : K × K × K → ℤ × Set K := fun ω =>
    (step_three q m Δ ω.2.2, translate_set_by_valuation q (σ.n q + step_three q m Δ ω.2.2) (ω.1 * ω.2.2)) with h_support_finite_6
  set V : (K × K × K) × (K × K × K) → (HeightOneSpectrum (𝓞 K) → Set K) × K :=
    fun x => (reduce_element P σ.n x.1.1, x.1.2.2) with hV
  have h_p_divides : ν.conditional_entropy_entropy_mutual_information_fundamentals (fun x => theta_function_transformation_theta_function_analytic_lattice x.2) V ≤ entropy_upper_bound_fiber_counting_and_pushforward ε K₁ := by
    have h1 : ν.conditional_entropy_entropy_mutual_information_fundamentals (fun x => theta_function_transformation_theta_function_analytic_lattice x.2) V ≤ ν.conditional_entropy_entropy_mutual_information_fundamentals (fun x => theta_function_transformation_theta_function_analytic_lattice x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) :=
      (hE ν (fun x => theta_function_transformation_theta_function_analytic_lattice x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) V hν).2.2.2.1 (fun x hx y hy h => by
        obtain ⟨hx1, hx2, hxw⟩ := h_log_support_finite x hx
        obtain ⟨hy1, hy2, hyw⟩ := h_log_support_finite y hy
        obtain ⟨hr, hc⟩ := Prod.mk.inj h
        have fx : σ.F.r (x.1.1, x.1.2.2) (x.2.1, x.2.2.2) := by
          simp only [galois_descent_data_galois_descent_heights.sigma_triple_map, Prod.mk.injEq, Quotient.eq] at hxw
          exact h_factorization_3 _ (hsupp _ hx1).1 _ (hsupp _ hx2).1 _ (hsupp _ hx1).2.2 _ (hsupp _ hx2).2.2 hxw.1 hxw.2.2
        have successor_x : σ.F.r (y.1.1, y.1.2.2) (y.2.1, y.2.2.2) := by
          simp only [galois_descent_data_galois_descent_heights.sigma_triple_map, Prod.mk.injEq, Quotient.eq] at hyw
          exact h_factorization_3 _ (hsupp _ hy1).1 _ (hsupp _ hy2).1 _ (hsupp _ hy1).2.2 _ (hsupp _ hy2).2.2 hyw.1 hyw.2.2
        have hc' : x.1.2.2 = y.1.2.2 := hc
        have fxy : σ.F.r (x.1.1, x.1.2.2) (y.1.1, y.1.2.2) := by
          rw [← hc']
          exact hv_witness _ (hsupp _ hx1).1 _ (hsupp _ hy1).1 _ (hsupp _ hx1).2.2 hr
        exact Quotient.sound (σ.F.iseqv.trans (σ.F.iseqv.symm fx) (σ.F.iseqv.trans fxy successor_x)))
    have h2 : ν.conditional_entropy_entropy_mutual_information_fundamentals (fun x => theta_function_transformation_theta_function_analytic_lattice x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) =
        μ.conditional_entropy_entropy_mutual_information_fundamentals theta_function_transformation_theta_function_analytic_lattice (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
      entropy_and_uniform_measure.joint_entropy_congruence_of_pushforward ν μ _ _ _ _ fun E =>
        entropy_and_uniform_measure.map_fst_preserves_measure μ σ.sigma_triple_map hμ (fun ω => E (theta_function_transformation_theta_function_analytic_lattice ω, Quotient.mk σ.F (ω.1, ω.2.2)))
    rw [h2] at h1
    exact h1.trans hK₃
  set wronskian_valuation_bounds : (K × K × K) × (K × K × K) → Prop := fun x => (Δ : ℤ) ≤ valuation_log_val q x.2.2.2 - valuation_log_val q x.1.2.2 with wronskian_valuation_bounds_2
  have wronskian_valuation_bounds_2 : κ₁ / 2 ≤ ν.measure_of_event wronskian_valuation_bounds := by
    have h1 : ν.measure_of_event (fun p => (Δ : ℤ) ≤ |valuation_log_val q p.1.2.2 - valuation_log_val q p.2.2.2|) ≤
        ν.measure_of_event (fun x => wronskian_valuation_bounds x.swap) + ν.measure_of_event wronskian_valuation_bounds := by
      refine le_trans (sigma_measure_properties.measure_monotone_on_support ν hν.1 fun x _ hx => ?_) (measure_union_bound_fiber_counting_and_pushforward ν hν _ _)
      show (Δ : ℤ) ≤ valuation_log_val q x.1.2.2 - valuation_log_val q x.2.2.2 ∨ (Δ : ℤ) ≤ valuation_log_val q x.2.2.2 - valuation_log_val q x.1.2.2
      rcases le_abs'.1 hx with h | h
      · right; omega
      · left; omega
    rw [pushforward_swap_measure_invariant] at h1
    linarith
  obtain ⟨τ, hτ⟩ := hC' ν (fun x => theta_function_transformation_theta_function_analytic_lattice x.2) V wronskian_valuation_bounds (entropy_upper_bound_fiber_counting_and_pushforward ε K₁) (κ₁ / 2) hν (by positivity) h_p_divides wronskian_valuation_bounds_2
  let x₀' : (HeightOneSpectrum (𝓞 K) → Set K) × K → Set K := fun v =>
    translate_set_by_valuation q (σ.n q + lift Δ) (Classical.epsilon (fun s : K => s ∈ (τ v).2) / v.2)
  have h_frobenius_defect_eq : ∀ x ∈ ν.supp, wronskian_valuation_bounds x → theta_function_transformation_theta_function_analytic_lattice x.2 = τ (V x) →
      translate_set_by_valuation q (σ.n q + lift Δ) x.1.1 = x₀' (reduce_element P σ.n x.1.1, x.1.2.2) := by
    intro x hx hg ht
    obtain ⟨hx1, hx2, hxw⟩ := h_log_support_finite x hx
    have hc0 : x.1.2.2 ≠ 0 := fun h0 => h_log_nonneg_15 (h0 ▸ (hsupp _ hx1).2.2)
    have hz : x.1.1 * x.1.2.2 = x.2.1 * x.2.2.2 := by
      simp only [galois_descent_data_galois_descent_heights.sigma_triple_map, Prod.mk.injEq] at hxw
      exact hxw.1
    have h_val_eq_shift : (τ (V x)).2 = translate_set_by_valuation q (σ.n q + step_three q m Δ x.2.2.2) (x.2.1 * x.2.2.2) := by
      rw [← ht]
    have kernel_nonzero : ∃ s : K, s ∈ (τ (V x)).2 := ⟨x.2.1 * x.2.2.2, by rw [h_val_eq_shift]; simp [translate_set_by_valuation]⟩
    have hs := Classical.epsilon_spec kernel_nonzero
    set s := Classical.epsilon (fun s : K => s ∈ (τ (V x)).2) with h_sigma_over_sqrt_m
    rw [h_val_eq_shift] at hs
    have hs' : s - x.1.1 * x.1.2.2 ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (σ.n q + step_three q m Δ x.2.2.2) := by
      rw [hz]; exact hs
    have hm1 := valuation_subgroup_mul_shift q hs' (inv_ne_zero hc0)
    rw [valuation_inv_brunn_minkowski_lattice] at hm1
    have hlv := valuation_round_down_lower_bound q m hΔ x.2.2.2
    have hmem : s / x.1.2.2 - x.1.1 ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (σ.n q + lift Δ) := by
      have e : s / x.1.2.2 - x.1.1 = (s - x.1.1 * x.1.2.2) * (x.1.2.2)⁻¹ := by field_simp
      rw [e]
      refine valuation_subgroup_antitone q ?_ hm1
      have hg' : (Δ : ℤ) ≤ valuation_log_val q x.2.2.2 - valuation_log_val q x.1.2.2 := hg
      unfold lift
      omega
    show translate_set_by_valuation q (σ.n q + lift Δ) x.1.1 = translate_set_by_valuation q (σ.n q + lift Δ) (s / x.1.2.2)
    rw [height_one_spectrum_equiv_relation]
    have := neg_mem hmem
    rwa [neg_sub] at this
  have h_log_cubed_eq_2 : fiber_count_threshold ε κ₁ K₁ ≤
      μ.measure_of_event (fun ω => translate_set_by_valuation q (σ.n q + lift Δ) ω.1 = x₀' (reduce_element P σ.n ω.1, ω.2.2)) := by
    have e : κ₁ / 2 / 2 * Real.exp (-2 * entropy_upper_bound_fiber_counting_and_pushforward ε K₁ / (κ₁ / 2)) = fiber_count_threshold ε κ₁ K₁ := by
      unfold fiber_count_threshold
      rw [show -2 * entropy_upper_bound_fiber_counting_and_pushforward ε K₁ / (κ₁ / 2) = -4 * entropy_upper_bound_fiber_counting_and_pushforward ε K₁ / κ₁ by field_simp; ring]
      ring
    rw [← e, ← entropy_and_uniform_measure.map_measure_fst_probability μ σ.sigma_triple_map hμ]
    exact hτ.trans (sigma_measure_properties.measure_monotone_on_support ν hν.1 fun x hx h => h_frobenius_defect_eq x hx h.1 h.2)
  set g : K → ℕ := fun c => #(σ.A'.filter fun a => translate_set_by_valuation q (σ.n q + lift Δ) a = x₀' (reduce_element P σ.n a, c))
    with hg
  obtain ⟨c₀, hc₀, hmax⟩ := C.exists_max_image g hC
  refine ⟨fun r => x₀' (r, c₀), ?_⟩
  have h_factorization_10 : #((σ.A' ×ˢ B ×ˢ C).filter fun ω =>
      translate_set_by_valuation q (σ.n q + lift Δ) ω.1 = x₀' (reduce_element P σ.n ω.1, ω.2.2)) = #B * ∑ c ∈ C, g c := by
    simp only [hg, Finset.card_filter, Finset.sum_product]
    have hb : ∀ a, (∑ _b ∈ B, ∑ c ∈ C, if translate_set_by_valuation q (σ.n q + lift Δ) a = x₀' (reduce_element P σ.n a, c) then 1 else 0) =
        #B * ∑ c ∈ C, if translate_set_by_valuation q (σ.n q + lift Δ) a = x₀' (reduce_element P σ.n a, c) then 1 else 0 :=
      fun a => by rw [Finset.sum_const, smul_eq_mul]
    simp only [hb]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum : ∑ c ∈ C, g c ≤ #C * g c₀ := by
    calc ∑ c ∈ C, g c ≤ ∑ c ∈ C, g c₀ := Finset.sum_le_sum fun c hc => hmax c hc
      _ = #C * g c₀ := by rw [Finset.sum_const, smul_eq_mul]
  have h_norm_sq_bound : μ.measure_of_event (fun ω => translate_set_by_valuation q (σ.n q + lift Δ) ω.1 = x₀' (reduce_element P σ.n ω.1, ω.2.2)) =
      (#B * ∑ c ∈ C, g c : ℕ) / (#σ.A' * #B * #C : ℝ) := by
    rw [h_mu_def, galois_descent_data_galois_descent_heights.C_measure_equals, entropy_and_uniform_measure.uniform_measure_of_set, Finset.card_product, Finset.card_product]
    convert congrArg (fun k : ℕ => (k : ℝ) / (#σ.A' * (#B * #C) : ℕ)) h_factorization_10 using 2
    · ring_nf
    · push_cast; ring_nf
  have h_card_pos : (0 : ℝ) < #σ.A' := by exact_mod_cast h_decompose.card_pos
  have card_lt_bound : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have card_eq_n : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have h1 := h_log_cubed_eq_2.trans (le_of_eq h_norm_sq_bound)
  rw [le_div_iff₀ (by positivity)] at h1
  have h_sum_eq_10 : ((#B * ∑ c ∈ C, g c : ℕ) : ℝ) ≤ #B * (#C * g c₀) := by
    have := Nat.mul_le_mul_left #B hsum
    exact_mod_cast this
  show fiber_count_threshold ε κ₁ K₁ * #σ.A' ≤ (g c₀ : ℝ)
  have h2 : fiber_count_threshold ε κ₁ K₁ * #σ.A' * (#B * #C) ≤ g c₀ * (#B * #C) := by nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.fiber_counting_and_pushforward
