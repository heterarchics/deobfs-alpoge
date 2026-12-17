module
public import Proofs.uniform_approximation_chain
public import Proofs.entropy_mutual_information_2
public import Proofs.entropy_measure_axioms
public import Proofs.valuation_algebraic_laws
public import Proofs.entropy_pushforward_measure
public import Proofs.valuation_round_down
public import Proofs.sigma_measure_bounds
public import Proofs.maximizing_measure_element
public import Proofs.measure_height_spectrum
public import Proofs.essential_sup_bounds
public import Proofs.entropy_congruence_quotient
public import Proofs.conditional_expectation
public import Proofs.adelic_mutual_info_bound
public import Proofs.conditional_expectation_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset NumberField IsDedekindDomain valuation_algebraic_properties_2 valuation_rounding_grid
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma essSup_measure_isFinite {Ω γ : Type} (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (W : Ω → γ) : (μ.indicator_embed W).is_probability_measure_entropy_mutual_information_fundamentals := by
  refine ⟨sigma_measure_properties.measure_nonneg_on_pair μ hμ W, ?_⟩
  have h := entropy_and_uniform_measure.map_measure_fst_probability μ W hμ fun _ => True
  simp only [finitely_supported_weighted_measure.measure_of_event, filter_true] at h
  rw [h]
  exact hμ.2

private lemma congruence_mod_ideal_entropy_axioms_and_sumset_bounds (q : HeightOneSpectrum (𝓞 K)) {k : ℤ} {x y : K}
    (h : x - y ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q k) : translate_set_by_valuation q k x = translate_set_by_valuation q k y := by
  ext z
  constructor
  · intro hz
    change z - y ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q k
    have := (valuation_add_subgroup_valuation_algebraic_properties_2 q k).add_mem (show z - x ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q k from hz) h
    rwa [sub_add_sub_cancel] at this
  · intro hz
    change z - x ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q k
    have := (valuation_add_subgroup_valuation_algebraic_properties_2 q k).sub_mem (show z - y ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q k from hz) h
    rwa [sub_sub_sub_cancel_right] at this

private lemma self_membership (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : x ∈ translate_set_by_valuation q k x := by
  change x - x ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q k
  rw [sub_self]
  exact (valuation_add_subgroup_valuation_algebraic_properties_2 q k).zero_mem

private def choose_element {X : Type} [Zero X] (s : Set X) : X := if h : s.Nonempty then h.some else 0

private lemma choose_element_mem_entropy_axioms_and_sumset_bounds_3 {X : Type} [Zero X] {s : Set X} (h : s.Nonempty) : choose_element s ∈ s := by
  simp only [choose_element, h, ↓reduceDIte]
  exact h.some_mem

private def spectrum_shift_map (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (v : ℤ × Set K × Set K × Set K × Set K) : ℤ × Set K :=
  (v.1, translate_set_by_valuation q (lift Δ + v.1) ((choose_element v.2.2.1 - choose_element v.2.1) / (choose_element v.2.2.2.1 - choose_element v.2.2.2.2)))

private lemma spectrum_shift_simplification {P : Finset (HeightOneSpectrum (𝓞 K))} {B C : Finset K} {σ : galois_descent_data_galois_descent_heights K}
    (h_log_nonneg_15 : (0 : K) ∉ C) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    {x : (K × K × K) × (K × K × K)}
    (hx : x ∈ ((σ.C_measure_equals B C).indicator_embed fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)).supp)
    (hG : x.1.1 - x.2.1 ∉ valuation_add_subgroup_valuation_algebraic_properties_2 q (σ.n q + 1)) :
    spectrum_shift_map q Δ (step_three q m Δ x.1.2.2, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        translate_set_by_valuation q (σ.n q + lift Δ) x.1.2.1, translate_set_by_valuation q (σ.n q + lift Δ) x.2.2.1) =
      (step_three q m Δ x.1.2.2, translate_set_by_valuation q (lift Δ + step_three q m Δ x.1.2.2) x.1.2.2) := by
  obtain ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ := x
  simp only [finitely_supported_weighted_measure.indicator_embed, galois_descent_data_galois_descent_heights.C_measure_equals, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, mem_filter, mem_product, Prod.mk.injEq] at hx
  obtain ⟨⟨⟨-, -, hc⟩, -⟩, hsum, hres⟩ := hx
  simp only at hG ⊢
  have hc0 : c ≠ 0 := fun h => h_log_nonneg_15 (h ▸ hc)
  have h_residue_eq : a - a' ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (σ.n q) := (neighborhood_eq_iff q σ.n a a' hq).1 (congrFun hres q)
  have ht : a' - a ≠ 0 := by
    intro h
    apply hG
    rw [sub_eq_zero.1 h, sub_self]
    exact (valuation_add_subgroup_valuation_algebraic_properties_2 q _).zero_mem
  have hn : valuation_log_val q (a' - a) = σ.n q := by
    rw [valuation_sub_symm]
    rcases h_residue_eq with h | h
    · exact absurd (by rw [h]; exact (valuation_add_subgroup_valuation_algebraic_properties_2 q _).zero_mem) hG
    · by_contra kernel_nonzero
      exact hG (Or.inr (by omega))
  have hlift : 1 ≤ lift Δ := by unfold lift delta_div_three; omega
  have he := valuation_round_down_upper_bound q m hΔ c
  set e := step_three q m Δ c
  set k := σ.n q + lift Δ
  have hY := choose_element_mem_entropy_axioms_and_sumset_bounds_3 ⟨b, self_membership q k b⟩
  have hY' := choose_element_mem_entropy_axioms_and_sumset_bounds_3 ⟨b', self_membership q k b'⟩
  have hX := choose_element_mem_entropy_axioms_and_sumset_bounds_3 ⟨a * c, self_membership q (k + e) (a * c)⟩
  have hX' := choose_element_mem_entropy_axioms_and_sumset_bounds_3 ⟨a' * c, self_membership q (k + e) (a' * c)⟩
  have ht₀ : (choose_element (translate_set_by_valuation q k b) - choose_element (translate_set_by_valuation q k b')) - (a' - a) ∈ valuation_add_subgroup_valuation_algebraic_properties_2 q (σ.n q + lift Δ) := by
    have h1 : (choose_element (translate_set_by_valuation q k b) - choose_element (translate_set_by_valuation q k b')) - (a' - a) =
        (choose_element (translate_set_by_valuation q k b) - b) - (choose_element (translate_set_by_valuation q k b') - b') + ((a + b) - (a' + b')) := by ring
    rw [h1, hsum, sub_self, add_zero]
    exact (valuation_add_subgroup_valuation_algebraic_properties_2 q k).sub_mem hY hY'
  have h_u0_le_u : (choose_element (translate_set_by_valuation q (k + e) (a' * c)) - choose_element (translate_set_by_valuation q (k + e) (a * c))) - (a' - a) * c ∈
      valuation_add_subgroup_valuation_algebraic_properties_2 q (σ.n q + lift Δ + e) := by
    have h1 : (choose_element (translate_set_by_valuation q (k + e) (a' * c)) - choose_element (translate_set_by_valuation q (k + e) (a * c))) - (a' - a) * c =
        (choose_element (translate_set_by_valuation q (k + e) (a' * c)) - a' * c) - (choose_element (translate_set_by_valuation q (k + e) (a * c)) - a * c) := by ring
    rw [h1]
    exact (valuation_add_subgroup_valuation_algebraic_properties_2 q (k + e)).sub_mem hX' hX
  have hmem := valuation_quotient_approximation_valuation_rounding_grid q ht hn hlift hc0 he ht₀ h_u0_le_u
  simp only [spectrum_shift_map, Prod.mk.injEq, true_and]
  refine congruence_mod_ideal_entropy_axioms_and_sumset_bounds q ?_
  have := (valuation_add_subgroup_valuation_algebraic_properties_2 q (lift Δ + e)).neg_mem hmem
  rwa [neg_sub] at this

private theorem height_one_spectrum_counting_bound (hE : entropy_axioms) (hC' : deterministic_function_existence) {ε κ field_data h_divisibility_lift : ℝ} (hκ : 0 < κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : galois_descent_data_galois_descent_heights K} (hB : B.Nonempty)
    (hC : C.Nonempty) (h_log_nonneg_15 : (0 : K) ∉ C) (hst : σ.bad_partition_condition P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    (h1 : κ < ((σ.C_measure_equals B C).indicator_embed fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)).measure_of_event
      fun p => p.1.1 - p.2.1 ∉ valuation_add_subgroup_valuation_algebraic_properties_2 q (σ.n q + 1))
    (hy : (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => translate_set_by_valuation q (σ.n q + lift Δ) ω.2.1) (fun ω => reduce_element P σ.n ω.2.1) ≤ field_data)
    (hξ : (σ.C_measure_equals B C).conditional_entropy_entropy_mutual_information_fundamentals
      (fun ω => (step_three q m Δ ω.2.2, translate_set_by_valuation q (σ.n q + lift Δ + step_three q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ h_divisibility_lift) :
    (κ / 8 * Real.exp (-8 * (2 * field_data + 2 * h_divisibility_lift) / κ)) ^ 2 ≤ σ.sigma_separation_measure B C q Δ R₀ := by
  have hμ := sigma_measure_properties.sigma_pair_has_property hst.1.2.1 hB hC
  have hν := essSup_measure_isFinite (σ.C_measure_equals B C) hμ fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)
  have weight_decomp_proximity := measure_subadditivity_height_spectrum.height_spectrum_bound_measure_subadditivity_height_spectrum hB hC hst q (σ.n q + 1) h1
  have h5 := essential_supremum_bounds.essential_sup_product_bound hE hB hC hst m hy hξ
  obtain ⟨τ, hτ⟩ := hC' _ _ _ (fun x => x.1.1 - x.2.1 ∉ valuation_add_subgroup_valuation_algebraic_properties_2 q (σ.n q + 1) ∧ R₀ ≤ σ.fiber_count_sigma_approximation_and_partition C x.1.1 x.1.2.2) _ _ hν
    (by positivity : (0 : ℝ) < κ / 4) h5 weight_decomp_proximity
  have h_nonvanishing_7 : κ / 4 / 2 * Real.exp (-2 * (2 * field_data + 2 * h_divisibility_lift) / (κ / 4)) =
      κ / 8 * Real.exp (-8 * (2 * field_data + 2 * h_divisibility_lift) / κ) := by
    congr 1
    · ring
    · congr 1; field_simp; ring
  rw [h_nonvanishing_7] at hτ
  have reduction_coordinate_height_dichotomy : κ / 8 * Real.exp (-8 * (2 * field_data + 2 * h_divisibility_lift) / κ) ≤ (σ.C_measure_equals B C).measure_of_event fun ω =>
      (step_three q m Δ ω.2.2, translate_set_by_valuation q (lift Δ + step_three q m Δ ω.2.2) ω.2.2) =
        spectrum_shift_map q Δ (τ (Quotient.mk σ.F (ω.1, ω.2.2), reduce_element P σ.n ω.2.1)) ∧ R₀ ≤ σ.fiber_count_sigma_approximation_and_partition C ω.1 ω.2.2 := by
    rw [← entropy_and_uniform_measure.map_measure_fst_probability (σ.C_measure_equals B C) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) hμ]
    refine hτ.trans (sigma_measure_properties.measure_monotone_on_support _ hν.1 fun x hx hx' => ?_)
    obtain ⟨⟨term_juztjx, hrx⟩, hT⟩ := hx'
    refine ⟨?_, hrx⟩
    rw [← hT]
    exact (spectrum_shift_simplification h_log_nonneg_15 hq hΔ m hx term_juztjx).symm
  obtain ⟨b₀, -, hb⟩ := maximizing_element_existence.exists_maximizing_element_in_B σ.A' B C hB fun a b c =>
    (step_three q m Δ c, translate_set_by_valuation q (lift Δ + step_three q m Δ c) c) =
      spectrum_shift_map q Δ (τ (Quotient.mk σ.F (a, c), reduce_element P σ.n b)) ∧ R₀ ≤ σ.fiber_count_sigma_approximation_and_partition C a c
  exact sigma_measure_properties.lower_bound_on_sigma_quantity hB hC h_log_nonneg_15 hst.1 q hΔ m R₀
    (fun f => spectrum_shift_map q Δ (τ (f, reduce_element P σ.n b₀))) (by positivity) (reduction_coordinate_height_dichotomy.trans hb)

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds

namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
open Finset NumberField IsDedekindDomain
open scoped Classical

theorem log_threshold_constant_nonneg_and_bounded (t : ℕ) (ht : (1 : ℝ) ≤ t) :
    0 ≤ pushforward_height_spectrum.log_threshold_constant t ∧ pushforward_height_spectrum.log_threshold_constant t ≤ 7 * t := by
  unfold pushforward_height_spectrum.log_threshold_constant
  have h1 : 0 ≤ Real.log (2 + 3 * (t : ℝ)) := Real.log_nonneg (by linarith)
  have h2 : Real.log (2 + 3 * (t : ℝ)) ≤ 2 + 3 * t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  constructor <;> linarith

theorem lower_bound_entropy_density_shifted_bounds (t : ℕ) (ε : ℝ) (epsilon_tendsto_zero : 1 ≤ ε * t) :
    1 / (4 * t) * Real.exp (-(84 * (t : ℝ) ^ 3)) ≤ fiber_counting_and_pushforward.fiber_count_threshold ε (1 / t) t := by
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have ht : (1 : ℝ) ≤ t := by
    have alternative_bound_from_bundle_holds : t ≠ 0 := by
      rintro rfl
      norm_num at epsilon_tendsto_zero
    exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr alternative_bound_from_bundle_holds)
  have hinv : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  obtain ⟨l_pos, intertwining_data⟩ := log_threshold_constant_nonneg_and_bounded t ht
  have h_comap_eq_2 : fiber_counting_and_pushforward.log_threshold_constant t = pushforward_height_spectrum.log_threshold_constant t := rfl
  have hbc : fiber_counting_and_pushforward.entropy_upper_bound_fiber_counting_and_pushforward ε t ≤ 21 * (t : ℝ) ^ 2 := by
    unfold fiber_counting_and_pushforward.entropy_upper_bound_fiber_counting_and_pushforward
    rw [h_comap_eq_2]
    have h1 : 2 * pushforward_height_spectrum.log_threshold_constant t / ε ≤ 2 * pushforward_height_spectrum.log_threshold_constant t * t := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by linarith)
    have h2 : pushforward_height_spectrum.log_threshold_constant t * t ≤ 7 * t * t := mul_le_mul_of_nonneg_right intertwining_data height_of_finite_family_nonneg
    nlinarith
  unfold fiber_counting_and_pushforward.fiber_count_threshold
  have e : -4 * fiber_counting_and_pushforward.entropy_upper_bound_fiber_counting_and_pushforward ε t / (1 / (t : ℝ)) = -(4 * t * fiber_counting_and_pushforward.entropy_upper_bound_fiber_counting_and_pushforward ε t) := by
    field_simp
  have e2 : 1 / (4 * (t : ℝ)) = 1 / t / 4 := by ring
  rw [e, e2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h3 := mul_le_mul_of_nonneg_left hbc (by positivity : (0 : ℝ) ≤ 4 * t)
  nlinarith

theorem tower_inequality_bound_entropy_density_shifted_bounds (t : ℕ) (ε κ : ℝ) (epsilon_tendsto_zero : 1 ≤ ε * t) (aeval_comp_eq : 1 ≤ κ * t) :
    1 / (2 : ℝ) ^ 2 ^ (200 * t ^ 3) ≤
      (κ / 8 * Real.exp (-8 * (2 * (2 * Real.log 2 / (ε * fiber_counting_and_pushforward.fiber_count_threshold ε (1 / t) t)) + 2 *
          (pushforward_height_spectrum.log_threshold_constant t +
        (pushforward_height_spectrum.log_threshold_constant t + 2 * Real.log 2 / (ε * fiber_counting_and_pushforward.fiber_count_threshold ε
            (1 / t) t)) / ε)) / κ)) ^ 2 := by
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have alternative_bound_from_bundle_holds : t ≠ 0 := by
    rintro rfl
    norm_num at epsilon_tendsto_zero
  have t_at_least_one : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr alternative_bound_from_bundle_holds
  have ht : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr t_at_least_one
  have h_inv_eps_le_t : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  have h_div_le_t : 1 / κ ≤ t := by rw [div_le_iff₀ hκ]; linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (84 * (t : ℝ) ^ 3) := ⟨_, rfl⟩
  have fourier_parity : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have hs := lower_bound_entropy_density_shifted_bounds t ε epsilon_tendsto_zero
  have exp_neg_eq_inv : Real.exp (-(84 * (t : ℝ) ^ 3)) = 1 / E := by rw [hE, Real.exp_neg, one_div]
  rw [exp_neg_eq_inv] at hs
  set sF := fiber_counting_and_pushforward.fiber_count_threshold ε (1 / t) t with hsF
  set L := pushforward_height_spectrum.log_threshold_constant t with hL
  obtain ⟨l_pos, intertwining_data⟩ := log_threshold_constant_nonneg_and_bounded t ht
  have hs0 : 0 < 1 / (4 * t) * (1 / E) := by positivity
  have h_max_ideal_fg : 0 < sF := lt_of_lt_of_le hs0 hs
  have linear_le_tower := Real.log_two_gt_d9
  have h_log_two := Real.log_two_lt_d9
  set field_data := 2 * Real.log 2 / (ε * sF) with h_def_8
  have quotient_nonneg : 0 ≤ field_data := div_nonneg (by linarith) (by positivity)
  have h_bound_le : field_data ≤ 8 * (t : ℝ) ^ 2 * E := by
    have hden : 1 / (4 * (t : ℝ) ^ 2 * E) ≤ ε * sF := by
      have h1 : 1 / (t : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (4 * (t : ℝ) ^ 2 * E) = 1 / t * (1 / (4 * t) * (1 / E)) := by field_simp
        _ ≤ ε * sF := mul_le_mul h1 hs hs0.le hε.le
    have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ 4 * (t : ℝ) ^ 2 * E * (ε * sF) := by
      rw [div_le_iff₀ (by positivity)] at hden
      linarith
    rw [h_def_8, div_le_iff₀ (by positivity)]
    nlinarith
  have h_l_over_eps : (L + field_data) / ε ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := by
    calc (L + field_data) / ε = (L + field_data) * (1 / ε) := by ring
      _ ≤ (L + field_data) * t := mul_le_mul_of_nonneg_left    h_inv_eps_le_t (by linarith)
      _ ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := mul_le_mul_of_nonneg_right (by linarith) height_of_finite_family_nonneg
  have h_div_nonneg : 0 ≤ (L + field_data) / ε := div_nonneg (by linarith) hε.le
  have height_of_pair_u_one : (t : ℝ) ≤ (t : ℝ) ^ 3 := le_self_pow₀ ht (by norm_num)
  have max_coefficient_norm : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := pow_le_pow_right₀ ht (by norm_num)
  have galois_descent_main_group_action_analytic_chart_data : (t : ℝ) ≤ (t : ℝ) ^ 4 := le_self_pow₀ ht (by norm_num)
  have coeff_map_2 : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 3 * E := le_mul_of_one_le_right (by positivity) fourier_parity
  have hA2 : (t : ℝ) ^ 2 * E ≤ (t : ℝ) ^ 3 * E := mul_le_mul_of_nonneg_right max_coefficient_norm (by linarith)
  set X := 2 * field_data + 2 * (L + (L + field_data) / ε) with hX
  have h_log_height_nonneg_4 : 0 ≤ X := by rw [hX]; linarith
  have h_max_bound_2 : X ≤ 60 * (t : ℝ) ^ 3 * E := by
    have h1 : (7 * t + 8 * (t : ℝ) ^ 2 * E) * t = 7 * (t : ℝ) ^ 2 + 8 * ((t : ℝ) ^ 3 * E) := by ring
    rw [hX]
    nlinarith
  have implies_euclidean_plane : E ≤ (2 : ℝ) ^ (122 * t ^ 3) := by
    have e : (2 : ℝ) ^ (122 * t ^ 3) = Real.exp (((122 * t ^ 3 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hE, e, Real.exp_le_exp]
    push_cast
    have : (0 : ℝ) ≤ (t : ℝ) ^ 3 := by positivity
    nlinarith
  have logHeight_nat_bound : 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ (200 * t ^ 3) := by
    have h4 : t ^ 4 ≤ 2 ^ (4 * t) := by
      rw [pow_mul', ]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
    have h3 : t ≤ t ^ 3 := Nat.le_self_pow (by norm_num) t
    have h31 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ t_at_least_one
    calc 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ 11 * 2 ^ (4 * t) * 2 ^ (122 * t ^ 3) := by
          gcongr
          norm_num
      _ = 2 ^ (11 + 4 * t + 122 * t ^ 3) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (200 * t ^ 3) := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have finrank_eq_3 : (2048 : ℝ) * (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by exact_mod_cast logHeight_nat_bound
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by positivity
  have key : 16 * (t : ℝ) + 16 * t * X ≤ (2 : ℝ) ^ (200 * t ^ 3) * Real.log 2 := by
    have hX' : 16 * (t : ℝ) * X ≤ 16 * t * (60 * (t : ℝ) ^ 3 * E) := mul_le_mul_of_nonneg_left h_max_bound_2 (by positivity)
    have hT : (t : ℝ) ≤ (t : ℝ) ^ 4 * E := galois_descent_main_group_action_analytic_chart_data.trans (le_mul_of_one_le_right (by positivity) fourier_parity)
    have hB : (t : ℝ) ^ 4 * E ≤ (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) := mul_le_mul_of_nonneg_left implies_euclidean_plane (by positivity)
    have e : 16 * (t : ℝ) * (60 * (t : ℝ) ^ 3 * E) = 960 * ((t : ℝ) ^ 4 * E) := by ring
    nlinarith
  have hy : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ κ / 8 * Real.exp (-8 * X / κ) := by
    have h1 : 1 / (8 * (t : ℝ)) ≤ κ / 8 := by
      have : 1 / (t : ℝ) ≤ κ := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (8 * (t : ℝ)) = 1 / t / 8 := by ring
        _ ≤ κ / 8 := by gcongr
    have h2 : -(8 * t * X) ≤ -8 * X / κ := by
      have : 8 * X * (1 / κ) ≤ 8 * X * t := mul_le_mul_of_nonneg_left h_div_le_t (by linarith)
      have e : -8 * X / κ = -(8 * X * (1 / κ)) := by ring
      rw [e]
      linarith
    have h3 : Real.exp (-(8 * (t : ℝ))) ≤ 1 / (8 * t) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have := Real.add_one_le_exp (8 * (t : ℝ))
      linarith
    calc Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ Real.exp (-(8 * (t : ℝ)) + -(8 * t * X)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(8 * (t : ℝ))) * Real.exp (-(8 * t * X)) := Real.exp_add _ _
      _ ≤ κ / 8 * Real.exp (-8 * X / κ) :=
          mul_le_mul (h3.trans h1) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
  have e1 : (1 : ℝ) / 2 ^ 2 ^ (200 * t ^ 3) = Real.exp (-(((2 ^ (200 * t ^ 3) : ℕ) : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
  have e2 : ((2 ^ (200 * t ^ 3) : ℕ) : ℝ) = (2 : ℝ) ^ (200 * t ^ 3) := by push_cast; ring
  have eval_rename_sum_inr_eq_aeval_map : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2)) =
      Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hy 2

theorem height_spectrum_lower_bound_holds : height_spectrum_lower_bound := by
  intro t ε κ epsilon_tendsto_zero aeval_comp_eq hA R₀ K _ _ P A B C σ hB hC h_log_nonneg_15 hst q hq Δ m eval2_homogeneous_scaling_compatible_embedding_lifting
  have hE : entropy_axioms := main_entropy_theorem
  have hC' : deterministic_function_existence := main_result_89 main_entropy_theorem
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have alternative_bound_from_bundle_holds : t ≠ 0 := by
    rintro rfl
    norm_num at epsilon_tendsto_zero
  have hK₁ : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero alternative_bound_from_bundle_holds
  have hκ₁ : (0 : ℝ) < 1 / t := by positivity
  set field_data := 2 * Real.log 2 / (ε * fiber_counting_and_pushforward.fiber_count_threshold ε (1 / t) t) with h_def_8
  set h_divisibility_lift := pushforward_height_spectrum.log_threshold_constant t + (pushforward_height_spectrum.log_threshold_constant t + field_data) / ε with h_l_over_eps
  have neg_j_tau_product : q ∈ P := (mem_filter.1 hq).1
  have h1 := entropy_quotient.entropy_congruence_quotient.sigma_pair_set_density_bound hA hB hC hst neg_j_tau_product
  obtain ⟨x₀, hx₀⟩ := fiber_counting_and_pushforward.fiber_counting_main hE hC' hε hκ₁ hK₁ hB hC h_log_nonneg_15 hst neg_j_tau_product eval2_homogeneous_scaling_compatible_embedding_lifting
  have hpos : 0 < fiber_counting_and_pushforward.fiber_count_threshold ε (1 / t) t := by
    unfold fiber_counting_and_pushforward.fiber_count_threshold; positivity
  have hy := adelic_mutual_information.adelic_mutual_info_upper_bound hE hε hpos hB hC hst neg_j_tau_product eval2_homogeneous_scaling_compatible_embedding_lifting.1 x₀ hx₀
  have hξ := pushforward_height_spectrum.height_one_spectrum_sum_bound_pushforward_height_spectrum hE hε hK₁ hB hC h_log_nonneg_15 hst neg_j_tau_product eval2_homogeneous_scaling_compatible_embedding_lifting hy
  exact (tower_inequality_bound_entropy_density_shifted_bounds t ε κ epsilon_tendsto_zero aeval_comp_eq).trans (height_one_spectrum_counting_bound hE hC' hκ hB hC h_log_nonneg_15 hst neg_j_tau_product eval2_homogeneous_scaling_compatible_embedding_lifting.1 m h1 hy hξ)


end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
