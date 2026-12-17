module
public import Proofs.product_entropy_bounds
public import Proofs.valuation_algebraic_laws
public import Proofs.entropy_pushforward_measure
public import Proofs.valuation_round_down
public import Proofs.conditional_expectation_decomp
public import Proofs.valuation_basis_partition
public import Proofs.epsilon_bound_inequality
public import Proofs.conditional_independence
public import Proofs.valuation_quotient_measure

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.adelic_mutual_information
open Finset Real NumberField IsDedekindDomain valuation_algebraic_properties_2 valuation_rounding_grid
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma valuation_update_equiv_adelic_mutual_information {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {g : ℤ} (hg : 0 ≤ g) (a a' : K) :
    reduce_element P (Function.update n q (n q + g)) a = reduce_element P (Function.update n q (n q + g)) a' ↔
      reduce_element P n a = reduce_element P n a' ∧ a - a' ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (n q + g) := by
  have hle : n ≤ Function.update n q (n q + g) := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hg]
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨valuation_basis_relations.valuation_order_comparison_valuation_basis_relations P hle h, ?_⟩
    have h' := congrFun h q
    rw [neighborhood_eq_iff q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, h'⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [neighborhood_eq_iff q' _ a a' hq']
      by_cases h_eq_q : q' = q
      · subst h_eq_q; simpa using h'
      · have := congrFun h q'
        rw [neighborhood_eq_iff q' _ a a' hq'] at this
        simpa [Function.update_of_ne h_eq_q] using this
    · simp [reduce_element, hq']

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

section Laws
variable {Ω α β : Type}

private lemma conditional_mutual_info_bound_adelic_mutual_information (hL : entropy_axioms) (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → Bool) :
    0 ≤ μ.conditional_entropy_entropy_mutual_information_fundamentals X Y - μ.conditional_entropy_entropy_mutual_information_fundamentals X (fun ω => (Y ω, Z ω)) ∧
      μ.conditional_entropy_entropy_mutual_information_fundamentals X Y - μ.conditional_entropy_entropy_mutual_information_fundamentals X (fun ω => (Y ω, Z ω)) ≤ Real.log 2 := by
  have det_bound_divisibility : μ.y_determines_x (fun ω => (Y ω, Z ω)) Y := fun _ _ _ _ h => (Prod.ext_iff.1 h).1
  have h0 := (hL μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 det_bound_divisibility
  refine ⟨by linarith, ?_⟩
  have c1 := (hL μ Z Y X hμ).2.2.2.2.2
  have c2 := (hL μ X Y Z hμ).2.2.2.2.2
  have theta_series_eq := conditional_independence_equality_2.pushforward_pair_swap μ X Z Y
  have hn := (hL μ Z (fun ω => (Y ω, X ω)) X hμ).1
  have morphism_evaluation_at_points := (hL μ Z Y Y hμ).2.1
  have nonvanishing_log_representation := (hL μ Z Y Y hμ).2.2.1
  have key : ∀ s : Finset Bool, Real.log (#s : ℝ) ≤ Real.log 2 := by
    intro s
    have hc : (#s : ℝ) ≤ 2 := by
      have : #s ≤ #(univ : Finset Bool) := card_le_card (subset_univ _)
      simp only [card_univ, Fintype.card_bool] at this
      exact_mod_cast this
    rcases (Nat.cast_nonneg (α := ℝ) #s).lt_or_eq with h | h
    · exact Real.log_le_log h hc
    · rw [← h, Real.log_zero]; exact Real.log_nonneg (by norm_num)
  have h_log_two_nonneg := nonvanishing_log_representation.trans (key _)
  have e : μ.conditional_entropy_entropy_mutual_information_fundamentals X Y - μ.conditional_entropy_entropy_mutual_information_fundamentals X (fun ω => (Y ω, Z ω)) =
      μ.conditional_entropy_entropy_mutual_information_fundamentals Z Y - μ.conditional_entropy_entropy_mutual_information_fundamentals Z (fun ω => (Y ω, X ω)) := by linarith
  rw [e]
  linarith

def finset_indicator_bool (t : Finset Ω) (ω : Ω) : Bool := decide (ω ∈ t)

private lemma mutual_info_partition_decomposition (s t u : Finset Ω) (height_one_spectrum_of_maximal : t ⊆ s) (hu : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t) (X : Ω → α)
    (Y : Ω → β) :
    (#t / #s : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection t).conditional_entropy_entropy_mutual_information_fundamentals X Y + (#u / #s : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection u).conditional_entropy_entropy_mutual_information_fundamentals X Y =
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals X (fun ω => (Y ω, finset_indicator_bool t ω)) := by
  have hu' : u = s \ t := by ext ω; simp [hu]
  subst hu'
  exact (expectation_decomposition_and_injectivity.joint_expectation_decomposition s t height_one_spectrum_of_maximal X Y).symm

end Laws

omit [Field K] [NumberField K] in
private lemma mutual_info_product_collapse {α β : Type} (A₁ B C : Finset K) (hA : A₁.Nonempty) (hC : C.Nonempty) (X : K → α)
    (Y : K → β) :
    (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A₁ ×ˢ B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => X ω.2.1) (fun ω => Y ω.2.1) =
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).conditional_entropy_entropy_mutual_information_fundamentals X Y := by
  refine entropy_and_uniform_measure.joint_entropy_congruence_of_pushforward _ _ _ _ _ _ fun E => ?_
  rw [entropy_and_uniform_measure.uniform_measure_of_set, entropy_and_uniform_measure.uniform_measure_of_set]
  have hA' : (#A₁ : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have hcard : #((A₁ ×ˢ B ×ˢ C).filter fun ω => E (X ω.2.1, Y ω.2.1)) =
      #A₁ * (#(B.filter fun b => E (X b, Y b)) * #C) := by
    rw [show (A₁ ×ˢ B ×ˢ C).filter (fun ω => E (X ω.2.1, Y ω.2.1)) =
      A₁ ×ˢ ((B.filter fun b => E (X b, Y b)) ×ˢ C) by ext ω; simp only [mem_filter, mem_product]; tauto]
    simp [card_product]
  rw [hcard, card_product, card_product]
  push_cast
  field_simp


theorem adelic_mutual_info_upper_bound (hE : entropy_axioms) {ε κ κ₂ : ℝ} (hε : 0 < ε) (hκ₂ : 0 < κ₂) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : galois_descent_data_galois_descent_heights K}
    (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.bad_partition_condition P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K)
    (hx₀ : κ₂ * #σ.A' ≤ #(σ.A'.filter fun a => translate_set_by_valuation q (σ.n q + lift Δ) a = x₀ (reduce_element P σ.n a))) :
    (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => translate_set_by_valuation q (σ.n q + lift Δ) ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) ≤
      2 * Real.log 2 / (ε * κ₂) := by
  have boolean_component_weight := hst.1
  have hA' : σ.A'.Nonempty := boolean_component_weight.2.1
  have hg : 0 ≤ lift Δ := by simp only [lift, delta_div_three]; omega
  set g := lift Δ with g_def
  set A₁ := σ.A'.filter fun a => translate_set_by_valuation q (σ.n q + g) a = x₀ (reduce_element P σ.n a) with hA₁
  set n' := Function.update σ.n q (σ.n q + g) with hn'
  have hnn : σ.n ≤ n' := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hn', hg]
    · simp [hn', Function.update_of_ne h]
  have h_card_pos : (0 : ℝ) < #σ.A' := by exact_mod_cast hA'.card_pos
  have a1_ne_zero : A₁.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #A₁ := lt_of_lt_of_le (mul_pos hκ₂ h_card_pos) hx₀
    exact_mod_cast this
  have reduce_polynomial_identity_to_S := valuation_basis_relations.sigma_partition_relation P A C σ boolean_component_weight (filter_subset _ _) a1_ne_zero hnn
  have hnc := hst.2.2.2 ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
  set s := σ.A' ×ˢ B ×ˢ C with hs
  set t := A₁ ×ˢ B ×ˢ C with ht
  have height_one_spectrum_of_maximal : t ⊆ s := product_subset_product (filter_subset _ _) subset_rfl
  set u := (σ.A' \ A₁) ×ˢ B ×ˢ C with hu
  have hu' : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t := by
    intro ω
    simp only [hs, ht, hu, mem_sdiff, mem_product]
    tauto
  have hB' : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have h_a_double_prime : (#σ.A' : ℝ) ≠ 0 := h_card_pos.ne'
  have cardinality_ratio : (#t / #s : ℝ) = #A₁ / #σ.A' := by
    rw [hs, ht, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have h_ratio_eq : (#u / #s : ℝ) = #(σ.A' \ A₁) / #σ.A' := by
    rw [hs, hu, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have hμ : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).is_probability_measure_entropy_mutual_information_fundamentals := valuation_quotient_product_measure.finite_measure_probability (hA'.product (hB.product hC))
  have hμt : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection t).is_probability_measure_entropy_mutual_information_fundamentals := valuation_quotient_product_measure.finite_measure_probability (a1_ne_zero.product (hB.product hC))
  have F_image_has_zero_mean : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β),
      (#A₁ / #σ.A' : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection t).conditional_entropy_entropy_mutual_information_fundamentals X Y +
        (#(σ.A' \ A₁) / #σ.A' : ℝ) * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection ((σ.A' \ A₁) ×ˢ B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals X Y =
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals X (fun ω => (Y ω, finset_indicator_bool t ω)) := by
    intro α β X Y
    rw [← mutual_info_partition_decomposition s t u height_one_spectrum_of_maximal hu' X Y, cardinality_ratio, h_ratio_eq]
  have hres : ∀ a ∈ A₁, ∀ a' ∈ A₁, reduce_element P σ.n a = reduce_element P σ.n a' → reduce_element P n' a = reduce_element P n' a' := by
    intro a ha a' ha' h
    rw [hn', valuation_update_equiv_adelic_mutual_information σ.n hq hg]
    refine ⟨h, ?_⟩
    have h1 := (mem_filter.1 ha).2
    have h2 := (mem_filter.1 ha').2
    rw [← height_one_spectrum_equiv_relation, h1, h2, h]
  have det_bound_divisibility : ∀ {γ : Type} (S : K × K × K → γ),
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection t).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (S ω, reduce_element P n' ω.1)) =
        (finitely_supported_weighted_measure.uniformly_bounded_finite_collection t).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (S ω, reduce_element P σ.n ω.1)) := by
    intro γ S
    refine conditional_independence_equality_2.conditional_independence_equality hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' h_omega_ge_half h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, valuation_basis_relations.valuation_order_comparison_valuation_basis_relations P hnn h.2⟩
    · intro ω hω ω' h_omega_ge_half h
      simp only [Prod.mk.injEq] at h ⊢
      have h1 : ω.1 ∈ A₁ := (mem_product.1 hω).1
      have h2 : ω'.1 ∈ A₁ := (mem_product.1 h_omega_ge_half).1
      exact ⟨h.1, hres _ h1 _ h2 h.2⟩
  have hdet' : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection t).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => reduce_element P n' ω.1) =
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection t).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => reduce_element P σ.n ω.1) := by
    refine conditional_independence_equality_2.conditional_independence_equality hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' h_omega_ge_half h
      exact valuation_basis_relations.valuation_order_comparison_valuation_basis_relations P hnn h
    · intro ω hω ω' h_omega_ge_half h
      exact hres _ (mem_product.1 hω).1 _ (mem_product.1 h_omega_ge_half).1 h
  have height_bound_3 : σ.ev_join_meet_defect P B C - galois_descent_data_galois_descent_heights.step_mean σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (galois_descent_data_galois_descent_heights.ev_join_meet_defect P B C) =
      ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) -
        (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1)
          (fun ω => ((ω.1 + ω.2.1, reduce_element P σ.n ω.1), finset_indicator_bool t ω))) +
      ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) -
        (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2)
          (fun ω => ((ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2), finset_indicator_bool t ω))) := by
    rw [← F_image_has_zero_mean, ← F_image_has_zero_mean]
    simp only [galois_descent_data_galois_descent_heights.step_mean, galois_descent_data_galois_descent_heights.ev_join_meet_defect, galois_descent_data_galois_descent_heights.C_measure_equals]
    rw [det_bound_divisibility (fun ω => ω.1 + ω.2.1)]
    ring
  have hb1 := conditional_mutual_info_bound_adelic_mutual_information hE _ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) (finset_indicator_bool t)
  have hb2 := conditional_mutual_info_bound_adelic_mutual_information hE _ hμ (fun ω => ω.2.2)
    (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (finset_indicator_bool t)
  have cl_plus_aj_bound := epsilon_increment_inequality.epsilon_bound_on_difference P A B C σ _ _ ε hε.le reduce_polynomial_identity_to_S hnc (by rw [height_bound_3]; linarith)
  rw [height_bound_3] at cl_plus_aj_bound
  set t₁ : ℝ := #A₁ / #σ.A' with ht₁
  set t₂ : ℝ := #(σ.A' \ A₁) / #σ.A' with ht₂
  have h_energy_eq : σ.energy_functional P B C - galois_descent_data_galois_descent_heights.step_mean σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (galois_descent_data_galois_descent_heights.energy_functional P B C) =
      ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => reduce_element P σ.n ω.1) -
        (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (reduce_element P σ.n ω.1, finset_indicator_bool t ω))) +
      ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) -
        (t₁ * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection t).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.1) (fun ω => reduce_element P n' ω.2.1) +
          t₂ * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection u).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.1) (fun ω => reduce_element P σ.n ω.2.1))) +
      ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) -
        (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (Quotient.mk σ.lam ω.1, finset_indicator_bool t ω))) +
      ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) -
        (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.2) (fun ω => (Quotient.mk σ.mu ω.2.2, finset_indicator_bool t ω))) +
      ((finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
        (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1 * ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), finset_indicator_bool t ω))) := by
    rw [← F_image_has_zero_mean, ← F_image_has_zero_mean, ← F_image_has_zero_mean, ← F_image_has_zero_mean]
    simp only [galois_descent_data_galois_descent_heights.step_mean, galois_descent_data_galois_descent_heights.energy_functional, galois_descent_data_galois_descent_heights.C_measure_equals]
    rw [hdet']
    ring
  have hc1 := conditional_mutual_info_bound_adelic_mutual_information hE _ hμ (fun ω => ω.1) (fun ω => reduce_element P σ.n ω.1) (finset_indicator_bool t)
  have hc3 := conditional_mutual_info_bound_adelic_mutual_information hE _ hμ (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) (finset_indicator_bool t)
  have h_c_sq_bound := conditional_mutual_info_bound_adelic_mutual_information hE _ hμ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (finset_indicator_bool t)
  have h_applied_6 := conditional_mutual_info_bound_adelic_mutual_information hE _ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) (finset_indicator_bool t)
  have e2_additive_on_eigenvector := mutual_info_product_collapse σ.A' B C hA' hC (fun b => b) (fun b => reduce_element P σ.n b)
  have mutual_info_collapse := mutual_info_product_collapse A₁ B C a1_ne_zero hC (fun b => b) (fun b => reduce_element P n' b)
  have d_n_times_sum_squared_plus_one := mutual_info_product_collapse σ.A' B C hA' hC (fun b => translate_set_by_valuation q (σ.n q + g) b) (fun b => reduce_element P σ.n b)
  have h_entropy_eq : t₂ * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection u).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) =
      t₂ * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).conditional_entropy_entropy_mutual_information_fundamentals (fun b => b) (fun b => reduce_element P σ.n b) := by
    rcases (σ.A' \ A₁).eq_empty_or_nonempty with he | kernel_nonzero
    · simp [ht₂, he]
    · rw [mutual_info_product_collapse (σ.A' \ A₁) B C kernel_nonzero hC (fun b => b) (fun b => reduce_element P σ.n b)]
  have hμB : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).is_probability_measure_entropy_mutual_information_fundamentals := valuation_quotient_product_measure.finite_measure_probability hB
  have entropy_bound_2 : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).conditional_entropy_entropy_mutual_information_fundamentals (fun b => b) (fun b => reduce_element P σ.n b) -
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).conditional_entropy_entropy_mutual_information_fundamentals (fun b => b) (fun b => reduce_element P n' b) =
      (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).conditional_entropy_entropy_mutual_information_fundamentals (fun b => translate_set_by_valuation q (σ.n q + g) b) (fun b => reduce_element P σ.n b) := by
    have c1 := (hE (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B) (fun b => b) (fun b => reduce_element P σ.n b) (fun b => translate_set_by_valuation q (σ.n q + g) b)
      hμB).2.2.2.2.2
    have c2 := (hE (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B) (fun b => translate_set_by_valuation q (σ.n q + g) b) (fun b => reduce_element P σ.n b) (fun b => b)
      hμB).2.2.2.2.2
    have z := (hE (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B) (fun b => translate_set_by_valuation q (σ.n q + g) b) (fun b => (reduce_element P σ.n b, b))
      (fun b => translate_set_by_valuation q (σ.n q + g) b) hμB).2.2.2.2.1 (fun _ _ _ _ h => by
        have h2 := (Prod.ext_iff.1 h).2
        simp only at h2 ⊢
        rw [h2])
    have swap_flag := conditional_independence_equality_2.pushforward_pair_swap (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B) (fun b => b) (fun b => translate_set_by_valuation q (σ.n q + g) b)
      (fun b => reduce_element P σ.n b)
    have cg : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).conditional_entropy_entropy_mutual_information_fundamentals (fun b => b) (fun b => (reduce_element P σ.n b, translate_set_by_valuation q (σ.n q + g) b)) =
        (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).conditional_entropy_entropy_mutual_information_fundamentals (fun b => b) (fun b => reduce_element P n' b) := by
      refine conditional_independence_equality_2.conditional_independence_equality hE hμB _ _ _ ?_ ?_
      · intro b _ b' _ h
        simp only [Prod.mk.injEq] at h
        rw [hn', valuation_update_equiv_adelic_mutual_information σ.n hq hg]
        exact ⟨h.1, (height_one_spectrum_equiv_relation q _ b b').1 h.2⟩
      · intro b _ b' _ h
        simp only at h
        rw [hn', valuation_update_equiv_adelic_mutual_information σ.n hq hg] at h
        simp only [Prod.mk.injEq]
        exact ⟨h.1, (height_one_spectrum_equiv_relation q _ b b').2 h.2⟩
    linarith
  have h_t_sum_one : t₁ + t₂ = 1 := by
    rw [ht₁, ht₂, ← add_div, div_eq_one_iff_eq h_a_double_prime]
    have := card_sdiff_add_card_eq_card (filter_subset (fun a => translate_set_by_valuation q (σ.n q + g) a = x₀ (reduce_element P σ.n a)) σ.A')
    rw [← hA₁] at this
    exact_mod_cast (by omega : #A₁ + #(σ.A' \ A₁) = #σ.A')
  have h_alg_indep_apply := (hE (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B) (fun b => translate_set_by_valuation q (σ.n q + g) b) (fun b => reduce_element P σ.n b)
    (fun b => b) hμB).1
  have height_eq_one_when_in_ring : κ₂ ≤ t₁ := by rw [ht₁, le_div_iff₀ h_card_pos]; exact hx₀
  show (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => translate_set_by_valuation q (σ.n q + g) ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) ≤ _
  rw [d_n_times_sum_squared_plus_one]
  rw [h_energy_eq, h_entropy_eq, mutual_info_collapse, e2_additive_on_eigenvector] at cl_plus_aj_bound
  rw [le_div_iff₀ (mul_pos hε hκ₂)]
  set H := (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).conditional_entropy_entropy_mutual_information_fundamentals (fun b => translate_set_by_valuation q (σ.n q + g) b) (fun b => reduce_element P σ.n b)
  have log_height_bound_2 : t₁ * H ≤ (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).conditional_entropy_entropy_mutual_information_fundamentals (fun b => b) (fun b => reduce_element P σ.n b) -
      (t₁ * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).conditional_entropy_entropy_mutual_information_fundamentals (fun b => b) (fun b => reduce_element P n' b) +
        t₂ * (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B).conditional_entropy_entropy_mutual_information_fundamentals (fun b => b) (fun b => reduce_element P σ.n b)) := by
    have : t₂ = 1 - t₁ := by linarith
    rw [this, ← entropy_bound_2]
    ring_nf
    linarith
  have kappa_two_h_le_t_one_h : κ₂ * H ≤ t₁ * H := mul_le_mul_of_nonneg_right height_eq_one_when_in_ring h_alg_indep_apply
  nlinarith [hc1.1, hc3.1, h_c_sq_bound.1, h_applied_6.1, hb1.2, hb2.2]

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.adelic_mutual_information
