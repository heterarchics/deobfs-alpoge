module
public import Proofs.g_bounded_iterate_growth
public import Proofs.derivation_radical_ideals
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace conclusion_c_from_conditions

section Values
variable {K F : Type} [Field K] [Field F]

private lemma valuation_preserves_multiplication_algebraic_independence_derivations_2 (z : bounded_height_framework.V.pointed_stalk_hom K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [bounded_height_framework.V.pointed_stalk_hom.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma valuation_zero_maps_zero (z : bounded_height_framework.V.pointed_stalk_hom K F) : z.val 0 = 0 := by
  simp only [bounded_height_framework.V.pointed_stalk_hom.val, zero_mem, dite_true, ← map_zero z.φ]
  rfl

private lemma valuation_map_respects_division (z : bounded_height_framework.V.pointed_stalk_hom K F) {x y : K} (hxy : x / y ∈ z.A) (hy : y ∈ z.A) (h0 : y ≠ 0)
    (norm_nonneg_z : z.val y ≠ 0) : z.val (x / y) = z.val x / z.val y := by
  rw [eq_div_iff norm_nonneg_z, ← valuation_preserves_multiplication_algebraic_independence_derivations_2 z hxy hy, div_mul_cancel₀ x h0]

end Values

private lemma poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : MvPolynomial σ ℤ} (hq : bounded_height_number_field_structure g q) :
    bounded_height_number_field_structure g' q :=
  ⟨hq.1.trans h, hq.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.good_basis_structure_derivation_height_main o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private lemma relation_monotone_in_degree_degree_monotonicity_and_splitting {g' : ℕ} (hΦ : Φ.setup_satisfies_conditions g c U T) (h : g ≤ g') : Φ.setup_satisfies_conditions g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := hΦ
  refine ⟨h1, h2.trans h, fun a b l => ?_, h4, h5, fun j => special_inverse_set.evaluation_divisibility_monotone h (reduction_coordinate_height_dichotomy j),
    fun l => ⟨special_inverse_set.evaluation_divisibility_monotone h (h7 l).1, fun i => special_inverse_set.evaluation_divisibility_monotone h ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, e⟩ := h3 a b l
  exact ⟨q, poly_degree_monotone_algebraic_independence_bounding h hq, e⟩

private lemma lower_bound_on_n (hΦ : Φ.setup_satisfies_conditions g c U T) : Φ.n + 1 ≤ g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := fun i j hij => by
    by_contra kernel_nonzero
    have h1 := ha i i
    have h2 := ha i j
    rw [if_pos rfl] at h1
    rw [← hij, h1, if_neg kernel_nonzero] at h2
    exact one_ne_zero h2
  have := Fintype.card_le_of_injective a hinj
  simp only [Fintype.card_fin] at this
  have := hΦ.2.1
  omega

private lemma phi_card_sum_le_g (hΦ : Φ.setup_satisfies_conditions g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have := hΦ.2.1
  have h1 := Finset.card_le_univ U
  have h2 := Finset.card_le_univ T
  simp only [Fintype.card_fin] at h2
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

private lemma log_inequality_with_choice {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι₀ : Type} [Finite ι₀]
    (P : ι₀ → Prop) (cubic_polynomial_log_height_main_inequality : F) (hf : cubic_polynomial_log_height_main_inequality ≠ 0) (d : ι₀ → F) (hP : ∀ i, d i ≠ 0 → P i) (N : ℝ)
    (hN : 0 ≤ Real.log N) :
    ∃ c : Option {i // P i}, -Real.log (w cubic_polynomial_log_height_main_inequality) - Real.log N ≤
      -Real.log (⨆ j : Option ι₀, w (j.elim cubic_polynomial_log_height_main_inequality d)) +
        (Real.log (w (c.elim 1 fun β => d β.1 / cubic_polynomial_log_height_main_inequality)) -
          if ∃ _ : Unit, w (c.elim 1 fun _ => cubic_polynomial_log_height_main_inequality) ≠ 1 then Real.log N else 0) := by
  classical
  have hS : 0 < w cubic_polynomial_log_height_main_inequality := FinitePlace.pos_iff.2 hf
  have hbdd : BddAbove (Set.range fun j : Option ι₀ => w (j.elim cubic_polynomial_log_height_main_inequality d)) := (Set.finite_range _).bddAbove
  have hSM : w cubic_polynomial_log_height_main_inequality ≤ ⨆ j : Option ι₀, w (j.elim cubic_polynomial_log_height_main_inequality d) := le_ciSup hbdd none
  obtain ⟨j₀, sieve_bound⟩ := exists_eq_ciSup_of_finite (f := fun j : Option ι₀ => w (j.elim cubic_polynomial_log_height_main_inequality d))
  cases j₀ with
  | none =>
    change w cubic_polynomial_log_height_main_inequality = _ at sieve_bound
    refine ⟨none, ?_⟩
    simp only [Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const, if_false,
      sub_zero, add_zero]
    rw [← sieve_bound]
    linarith
  | some i =>
    change w (d i) = _ at sieve_bound
    have finrank_pos_3 : 0 < w (d i) := by rw [sieve_bound]; exact hS.trans_le hSM
    have moller_character_formula : d i ≠ 0 := fun h => by rw [h, map_zero] at finrank_pos_3; exact lt_irrefl _ finrank_pos_3
    refine ⟨some ⟨i, hP i moller_character_formula⟩, ?_⟩
    have hl : Real.log (w ((some ⟨i, hP i moller_character_formula⟩ : Option {i // P i}).elim 1 fun β => d β.1 / cubic_polynomial_log_height_main_inequality)) =
        Real.log (w (d i)) - Real.log (w cubic_polynomial_log_height_main_inequality) := by
      rw [Option.elim_some, map_div₀, Real.log_div finrank_pos_3.ne' hS.ne']
    rw [hl, ← sieve_bound]
    split <;> linarith

open Classical in
private lemma sum_over_finite_places_formula {F B ι₀ : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → ι₀ → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (c : FinitePlace F → Option B) (hc : ∀ w ∉ T, c w = none) :
    bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2 j u (fun _ => none) c =
      ∑ w ∈ T, (Real.log (w (j (c w))) -
        if ∃ i, w (u (c w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  classical
  rw [bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2]
  simp only [hj, map_one, Real.log_one, mul_zero, Finset.sum_const_zero, zero_add]
  refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
  by_contra h_w_mem_t
  apply hw
  simp [hc w h_w_mem_t, hj, hu]

private lemma weight_bound_monotone_in_parameters {F : Type} [Field F] [NumberField F] (ω : gluing_data_structure_derivation_height_main ρ) {G G' : ℕ → ℕ}
    {g₁ : ℕ} (h₁ : 2 * (g + 1) ≤ g₁ + 1) (h₂ : 2 * G g₁ ≤ G' g)
    (h₃ : 2 * G (g₁ + finrank ℚ F) ≤ G' (g + finrank ℚ F)) (c : γ → F) (x : Fin (r + 1) → F) :
    2 * ω.auxiliary_height_bound_derivation_height_main G g₁ c x ≤ ω.auxiliary_height_bound_derivation_height_main G' g c x := by
  have hh : 0 ≤ logHeight x := logHeight_nonneg x
  have hA : 0 ≤ ω.restricted_log_height_good_points_derivations x + ∑ j, logHeight₁ (c j) :=
    add_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
  have hB : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have e₁ : 2 * (1 / ((g₁ : ℝ) + 1)) ≤ 1 / ((g : ℝ) + 1) := by
    have h : (2 * ((g : ℝ) + 1)) ≤ (g₁ : ℝ) + 1 := by exact_mod_cast h₁
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have e₂ : (2 * G g₁ : ℝ) ≤ G' g := by exact_mod_cast h₂
  have e₃ : (2 * G (g₁ + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast h₃
  unfold gluing_data_structure_derivation_height_main.auxiliary_height_bound_derivation_height_main
  nlinarith [mul_le_mul_of_nonneg_right e₁ hh, mul_le_mul_of_nonneg_right e₂ hA, mul_le_mul_of_nonneg_right e₃ hB]

private lemma tower_growth_inequalities {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (d : ℕ) :
    G^[4] g ≤ G' g ∧ 2 * (g + 1) ≤ G^[3] g + 1 ∧ 2 * G (G^[3] g) ≤ G' g ∧
      2 * G (G^[3] g + d) ≤ G' (g + d) := by
  have hG := left_kernel_of_one_minus_eps.1
  have hj : ∀ b, iterated_99_composition G b ≤ G' b := fun b => by simpa using left_kernel_of_one_minus_eps.2 b
  have h_level_relation : ∀ b n, n ≤ 6 → G^[n] b ≤ G' b := fun b n hn =>
    (hG.iterate_le_bounded_iterate (le_trans (by linarith [hG.thousand_le_double_iterate b])
      (hG.lift_iterate_monotone (by norm_num : 2 ≤ 99) le_rfl))).trans (hj b)
  refine ⟨h_level_relation g 4 (by norm_num), ?_, ?_, ?_⟩
  · have h1 : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; exact hG.lower_tail_sup g
    have h2 : g + 1 + (g + 1) ≤ G^[2] g := hG.c_plus_8_le_C h1 h1
    have h3 : G^[2] g ≤ G^[3] g := hG.lift_iterate_monotone (by norm_num) le_rfl
    omega
  · show 2 * G^[4] g ≤ G' g
    have h2 : 2 ≤ G^[4] g := le_trans (by omega) (hG.iterate_growth_bound_growing_function_iteration_bounds 4 g)
    exact (hG.entropy_subadditive h2 le_rfl : 2 * G^[4] g ≤ G^[5] g).trans (h_level_relation g 5 (by norm_num))
  · have ha : G^[3] g ≤ G^[3] (g + d) := hG.lift_iterate_monotone le_rfl (Nat.le_add_right g d)
    have hb : d ≤ G^[3] (g + d) := le_trans (Nat.le_add_left d g) (hG.le_iterate_self 3 _)
    have hd : G (G^[3] g + d) ≤ G^[5] (g + d) := hG.iterate_bound_apply_g (hG.c_plus_8_le_C ha hb)
    have h2 : 2 ≤ G^[5] (g + d) := le_trans (by omega) (hG.iterate_growth_bound_growing_function_iteration_bounds 5 _)
    exact (hG.entropy_subadditive h2 hd : 2 * G (G^[3] g + d) ≤ G^[6] (g + d)).trans (h_level_relation _ 6 (by norm_num))

end conclusion_c_from_conditions

open conclusion_c_from_conditions in
theorem radical_ideal_sum_bound_from_conditions : conclusion_c_from_conditions := by
  classical
  intro G G' left_kernel_of_one_minus_eps hT log_ratio_nonneg h_height_bounds g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hb tail_in_ball s hs hs0 delta_bound_hypothesis F _ _ z hz V hV
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  obtain ⟨integrality_adjoint_kernel_2, hB1, etale_lifting_3, p_adic_instances⟩ := tower_growth_inequalities (g := g) left_kernel_of_one_minus_eps (finrank ℚ F)
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  set f : K := aeval x s
  set y := vars_avoiding_subgroup c U ξ T
  let E : alg_indep_data_algebraic_independence_bounding := special_inverse_set.phi_to_algebraic_indep_data hΦ
  have h_extra_34 : size_bound_class.inverse_and_integer_relation_preservation G := hT.1.1
  have h_theta_transform : size_bound_class.derivation_preserves_bound G := hT.1.2.2.2.2.2.2.2.1
  have hle : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => hG.lift_iterate_monotone h le_rfl
  have hf2 : bounded_dependence_with_constant (G^[2] g) y f := special_inverse_set.degree_bound_aeval_2 hT hG hΦ tail_in_ball hs
  have h0 : bounded_dependence_with_constant (G g) y 0 := by
    have h := (h_extra_34 E g (ξ b) (ξ b) (hΦ.2.2.2.2.2.2 b).1 (hΦ.2.2.2.2.2.2 b).1).2.2.2.2.2 0 (by simp)
    rw [Int.cast_zero] at h
    exact h
  have bounded_submodule_family : ∀ i, E.good_tuple_structure_truncated_gauge_approximation (G^[2] g) (fun j => ((Φ.D i).restrictScalars ℚ) (E.y j)) := fun i => by
    have hc := phi_card_sum_le_g hΦ
    have hg2 : g ≤ G^[2] g := hG.le_iterate_self 2 g
    refine ⟨hc.trans hg2, hc.trans hg2, fun j => ?_⟩
    rcases j with j | t
    · change bounded_dependence_with_constant _ y (Φ.D i (algebraMap k K (c j)))
      rw [Derivation.map_algebraMap]
      exact special_inverse_set.evaluation_divisibility_monotone (hle (i := 1) (by norm_num)) h0
    · exact special_inverse_set.evaluation_divisibility_monotone hg2 ((hΦ.2.2.2.2.2.2 t).2 i)
  have hDf : ∀ i, bounded_dependence_with_constant (G^[3] g) y (Φ.D i f) := fun i =>
    h_theta_transform E (G^[2] g) ((Φ.D i).restrictScalars ℚ) f (bounded_submodule_family i) hf2
  have hfi : bounded_dependence_with_constant (G^[3] g) y f⁻¹ := (h_extra_34 E (G^[2] g) f f hf2 hf2).2.2.2.1
  have hq : ∀ i, bounded_dependence_with_constant (G^[4] g) y (Φ.D i f / f) := fun i => by
    rw [div_eq_mul_inv]
    exact (h_extra_34 E (G^[3] g) _ _ (hDf i) hfi).2.1
  have h_ih_result_5 : ∀ {a}, bounded_dependence_with_constant (G^[4] g) y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := fun ha =>
    hz _ (special_inverse_set.evaluation_divisibility_monotone integrality_adjoint_kernel_2 ha)
  have hfA : f ∈ z.A := (h_ih_result_5 (special_inverse_set.evaluation_divisibility_monotone (hle (by norm_num)) hf2)).1
  have hfz : z.val f ≠ 0 := (h_ih_result_5 (special_inverse_set.evaluation_divisibility_monotone (hle (by norm_num)) hf2)).2 hs0
  have det_nonzero_2 : ∀ i, z.val (Φ.D i f / f) = z.val (Φ.D i f) / z.val f := fun i =>
    valuation_map_respects_division z (h_ih_result_5 (hq i)).1 hfA hs0 hfz
  obtain ⟨h, hh⟩ := polynomial_derivations_and_radical_ideals.ring_hom_factorization_derivation_valuation_restriction_tools_dup Φ hb
  let δ : Fin Φ.n → Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
    fun i => polynomial_derivations_and_radical_ideals.derivation_from_polynomials (h i)
  have hδ : ∀ i p, aeval x (δ i p) = Φ.D i (aeval x p) := fun i p =>
    polynomial_derivations_and_radical_ideals.aeval_commutes_with_derivation (Φ.D i) (hh i) p
  let τ : Option (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k := fun j => j.elim s fun i => δ i s
  have hcodim : ∀ (L : Type) [Field L] [Algebra k L] (x' : Fin (r + 1) → L), def_specialization k x x' →
      (∀ j, aeval x' (τ j) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x')) + 2 ≤ Φ.n :=
    fun L _ _ x' hx' h0 =>
      polynomial_derivations_and_radical_ideals.trdeg_lower_bound_with_specialization hρ Φ hb tail_in_ball hh hs0 delta_bound_hypothesis L x' hx' (h0 none) fun i => h0 (some i)
  have hτ : ∀ j, aeval x (τ j) = j.elim f fun i => Φ.D i f := by
    intro j
    cases j with
    | none => rfl
    | some i => exact hδ i s
  have h_tendsto_4 : ∀ j, bounded_dependence_with_constant (G^[3] g) y (aeval x (τ j)) := by
    intro j
    rw [hτ]
    cases j with
    | none => exact special_inverse_set.evaluation_divisibility_monotone (hle (by norm_num)) hf2
    | some i => exact hDf i
  have prop_2 : Φ.setup_satisfies_conditions (G^[3] g) c U T := relation_monotone_in_degree_degree_monotonicity_and_splitting hΦ (hG.le_iterate_self 3 g)
  have coordinate_satisfies_H : has_basis_decomposition (G (G^[3] g)) y z := fun a ha => hz a (special_inverse_set.evaluation_divisibility_monotone integrality_adjoint_kernel_2 ha)
  have hcard : Fintype.card (Option (Fin Φ.n)) ≤ G^[3] g := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact (lower_bound_on_n hΦ).trans (hG.le_iterate_self 3 g)
  have h₁ := h_height_bounds (G^[3] g) γ k c r ι ρ hρ ω K o ξ Φ U T prop_2 b hb tail_in_ball (Option (Fin Φ.n)) τ hcard h_tendsto_4 hcodim
    F z coordinate_satisfies_H V hV
  have h₂ := log_ratio_nonneg (G^[3] g) γ k c r ι ρ hρ ω K o ξ Φ U T prop_2 F z coordinate_satisfies_H
  have key : ∀ w ∈ V, ∃ option_indexed_sequence : Option {β : K × Fin Φ.n // bounded_dependence_with_constant (G^[3] g) y β.1 ∧ Φ.D β.2 β.1 ≠ 0},
      -Real.log (w (z.val f)) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        -Real.log (⨆ j, w (z.val (aeval x (τ j)))) +
          (Real.log (w (option_indexed_sequence.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1))) -
            if ∃ _ : Unit, w (option_indexed_sequence.elim 1 fun β => z.val β.1.1) ≠ 1 then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w _
    have hP : ∀ i, z.val (Φ.D i f) ≠ 0 → Φ.D i f ≠ 0 := fun i hi hD => hi (by rw [hD, valuation_zero_maps_zero])
    obtain ⟨c₀, hc₀⟩ := log_inequality_with_choice w (fun i => Φ.D i f ≠ 0) (z.val f) hfz (fun i => z.val (Φ.D i f)) hP
      (Ideal.absNorm w.maximalIdeal.asIdeal) (Real.log_natCast_nonneg _)
    refine ⟨c₀.map fun i => ⟨(f, i.1), special_inverse_set.evaluation_divisibility_monotone (hle (by norm_num)) hf2, i.2⟩, ?_⟩
    have e₁ : (fun j => w (z.val (aeval x (τ j)))) =
        fun j : Option (Fin Φ.n) => w (j.elim (z.val f) fun i => z.val (Φ.D i f)) := by
      funext j
      rw [hτ]
      cases j <;> rfl
    rw [e₁]
    cases c₀ with
    | none => simpa using hc₀
    | some i => simpa [det_nonzero_2] using hc₀
  choose! option_indexed_sequence h_aeval_eq_submodule using key
  refine le_trans ?_ ((add_le_add h₁ (h₂ (fun _ => none) fun w => if w ∈ V then option_indexed_sequence w else none)).trans ?_)
  · rw [sum_over_finite_places_formula _ _ rfl (fun _ => rfl) V _ fun w hw => by simp [hw], ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    simp only [hw, ↓reduceIte]
    convert h_aeval_eq_submodule w hw
  · have hE := weight_bound_monotone_in_parameters (g := g) ω hB1 etale_lifting_3 p_adic_instances (fun j => z.val (algebraMap k K (c j)))
      fun l => z.val (ξ l)
    linarith

end valuation_height_bounds_4.derivation_height_main
