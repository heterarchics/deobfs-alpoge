import Proofs.sieve_embedding_height_aliases
import Proofs.int_sieve_bilinear_axioms
import Proofs.axiom_conjunction_holds

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework approximation_data_structure_inner_product_convergence power_bound_approximation_framework existence_of_approximation_approximation_framework perturbation_bound_approximation_framework composition_of_relations_via_group_element)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

namespace field_update_discrepancy

variable {𝒜 : Type}

def update_field_def [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → integer_valued_function) (t : Finset 𝒜) : 𝒜 → integer_valued_function :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem update_empty_is_identity [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → integer_valued_function) : update_field_def f Z ∅ = Z := by
  funext α ω
  simp [update_field_def]

theorem update_univ_equals_shift [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → integer_valued_function) :
    update_field_def f Z Finset.univ = canonical_choice (fun v => v + f v) Z := by
  funext α ω
  simp [update_field_def, canonical_choice]

theorem update_preserves_outside_set [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (rational_in_zmultiples_implies_zero : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → integer_valued_function) (t : Finset 𝒜) (ω : product_finite_type) {β : 𝒜} (hβ : β ∉ s) : update_field_def f Z t β ω = Z β ω := by
  simp [update_field_def, rational_in_zmultiples_implies_zero _ β hβ]

theorem update_insert_step [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (bilinear_form_sub_left : ∀ α, DependsOn (fun v => f v α) sᶜ) (rational_in_zmultiples_implies_zero : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → integer_valued_function) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    update_field_def f Z (insert a t) = Function.update (update_field_def f Z t) a
      (fun ω => update_field_def f Z t a ω + f (fun β => update_field_def f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => update_field_def f Z t β ω) a = f (fun β => Z β ω) a :=
    bilinear_form_sub_left a fun β hβ => update_preserves_outside_set rational_in_zmultiples_implies_zero Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [update_field_def, ha]
  · simp [update_field_def, h]

theorem depends_on_complement {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (bilinear_form_sub_left : ∀ α, DependsOn (fun v => f v α) sᶜ) (rational_in_zmultiples_implies_zero : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (bilinear_form_sub_left a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [rational_in_zmultiples_implies_zero v a ha, rational_in_zmultiples_implies_zero w a ha]

theorem update_discrepancy_bound [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : perturbation_bound_approximation_framework) {Z : 𝒜 → integer_valued_function} {z : 𝒜 → ℝ} {x : ℝ}
    (morphism_evaluation_at_points : realizes_L Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (bilinear_form_sub_left : ∀ α, DependsOn (fun v => f v α) sᶜ) (rational_in_zmultiples_implies_zero : ∀ v, ∀ α ∉ s, f v α = 0)
    (height_product_bound_height_invariance_and_dependence : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : realizes_L (update_field_def f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [update_empty_is_identity] using morphism_evaluation_at_points
  | insert a t ha ih =>
    have h := hAdd (update_field_def f Z t) z _ ih a (fun v => f v a)
      (depends_on_complement bilinear_form_sub_left rational_in_zmultiples_implies_zero a) (Real.exp (z a - x)) fun v boolean_component_weight => height_product_bound_height_invariance_and_dependence v boolean_component_weight a
    rw [← update_insert_step bilinear_form_sub_left rational_in_zmultiples_implies_zero Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem pow_le_exp_mul {p : ℕ} (hp : 0 < p) {linear_poly_t : ℝ} (h : Real.log p ≤ linear_poly_t) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * linear_poly_t) := by
  have h1 : (p : ℝ) ≤ Real.exp linear_poly_t := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem sum_exp_bound [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end field_update_discrepancy

open field_update_discrepancy in
theorem is_sieve_bilinear_intersection_axioms : carry_property_alias := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, h_prop_2, obtain_destructured, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h_all_axioms_hold⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  intro 𝒜 _ _ Z z x morphism_evaluation_at_points
  refine ⟨fun {A} {n} S hx => ?_, fun s f bilinear_form_sub_left rational_in_zmultiples_implies_zero height_product_bound_height_invariance_and_dependence => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := h_prop_2 Z z 0 morphism_evaluation_at_points (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : approximation_data_structure_inner_product_convergence Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.linear_poly_t - x)) := by
      unfold approximation_data_structure_inner_product_convergence at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact sum_exp_bound hx (pow_le_exp_mul hp (S.hP P hP).2 n)
    exact obtain_destructured _ Z _ morphism_evaluation_at_points.1 hR'
  · obtain ⟨g, hg⟩ := h_all_axioms_hold Z _ z 0 _ morphism_evaluation_at_points (update_discrepancy_bound hAdd morphism_evaluation_at_points bilinear_form_sub_left rational_in_zmultiples_implies_zero height_product_bound_height_invariance_and_dependence Finset.univ)
    refine ⟨g, ?_⟩
    rw [update_univ_equals_shift] at hg
    unfold twisted_all_steps_in_complement at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (C_measure_equals)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

namespace shifted_summation_bound

private theorem exp_ratio_bound_measure_exponential_bounds {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem measure_large_integers_zero (z₁ : ℝ) :
    (eventually_height_and_prime_bounds_3 z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [eventually_height_and_prime_bounds_3, uniform_on_finite_set_real_measure_measure_minkowski_constructions_2 (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]

private theorem floor_div_bound_measure_exponential_bounds (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have poly_f := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have rho_preserves_integral_subring : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast poly_f
  have single_dot_prod : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg rho_preserves_integral_subring]; linarith

theorem convolved_measure_bound (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    total_variation_distance (((eventually_height_and_prime_bounds_3 z₁).prod (eventually_height_and_prime_bounds_3 (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (eventually_height_and_prime_bounds_3 z) ≤
      8 * Real.exp (-x) := by
  set p := eventually_height_and_prime_bounds_3 (z - Real.log u)
  set q := eventually_height_and_prime_bounds_3 z₁ with hq
  have hu1 : 1 ≤ u := hu
  have h_u_in_r : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := uniform_on_integer_interval_is_probability (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with h_approx_cond_2
  set reindex_multiset_element : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set tuple_x : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = tuple_x ∘ reindex_multiset_element ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, h_approx_cond_2]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (reindex_multiset_element ∘ sh)).map tuple_x := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log h_u_in_r]
    exact Real.exp_le_exp.2 (by linarith)
  have fourier_parity : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := exp_ratio_bound_measure_exponential_bounds h₂
  have implies_euclidean_plane : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log h_u_in_r]
    exact exp_ratio_bound_measure_exponential_bounds h₁
  have lie_adj_intertwining : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans fourier_parity
  have exp_nilpotent_intertiner : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log h_u_in_r]
  have hA : total_variation_distance ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := total_variation_prod_map_bound p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v boolean_component_weight => ?_
    · rw [hq, measure_large_integers_zero, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at boolean_component_weight
      refine (kl_shift_bound _ _).trans ?_
      rw [exp_nilpotent_intertiner, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := floor_div_bound_measure_exponential_bounds v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have h_prod_map : (p.prod q).map reindex_multiset_element = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      total_variation_distance ((p.prod q).map (reindex_multiset_element ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← h_prod_map]
    exact (total_variation_map_le _ _ reindex_multiset_element).trans hA
  have := product_measure_is_probability_measure_minkowski_constructions z hu1
  have hC : total_variation_distance (p.prod (q.map fun y => y % (u : ℤ))) (product_measure_def z u) ≤ 2 * Real.exp (-x) := by
    refine (total_variation_prod_le_add _ _ _ _).trans ?_
    rw [total_variation_self_zero, zero_add]
    refine (kl_remainder_projection_bound z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : total_variation_distance ((product_measure_def z u).map tuple_x) (eventually_height_and_prime_bounds_3 z) ≤ 2 * Real.exp (-x) := by
    refine (kl_recomposition_backward z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (total_variation_map_le _ _ tuple_x).trans ((total_variation_triangle _ _ _).trans (add_le_add hB hC))
  have := total_variation_triangle (((p.prod q).map (reindex_multiset_element ∘ sh)).map tuple_x) ((product_measure_def z u).map tuple_x) (eventually_height_and_prime_bounds_3 z)
  linarith

theorem pi_measure_map_product_decomposition {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => eventually_height_and_prime_bounds_3 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((eventually_height_and_prime_bounds_3 (z₁ α)).prod (eventually_height_and_prime_bounds_3 (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => eventually_height_and_prime_bounds_3 (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => eventually_height_and_prime_bounds_3 (z₁ α)).prod
        (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [pi_measure_box.pi_prod_sum_elim_eq_pi_sum_elim_pi_measure_box_2]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => eventually_height_and_prime_bounds_3 (z₁ α))
    (fun α => eventually_height_and_prime_bounds_3 (z α - Real.log u))).map_eq
  have eval_rename_sum_inr_eq_aeval_map := Measure.pi_map_pi (μ := fun α => (eventually_height_and_prime_bounds_3 (z₁ α)).prod (eventually_height_and_prime_bounds_3 (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← eval_rename_sum_inr_eq_aeval_map]
  rfl

end shifted_summation_bound

open shifted_summation_bound in
theorem prop_alias_f_holds : doubling_property_alias := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (C_measure_equals Z) := by
    unfold C_measure_equals
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).shifted_pair (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have analyticity_hyp : C_measure_equals (canonical_choice (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (C_measure_equals Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold C_measure_equals
    rw [Measure.map_map Measurable.of_discrete (measurable_locally_constant_family hc.1)]
    rfl
  have h0 := (total_variation_map_le _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (total_variation_pi_le_sum _ (fun α => eventually_height_and_prime_bounds_3 (z α))).trans
    (Finset.sum_le_sum fun α _ => convolved_measure_bound (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← pi_measure_map_product_decomposition] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [analyticity_hyp]
  have h2 := total_variation_triangle ((C_measure_equals Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => eventually_height_and_prime_bounds_3 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function good_polynomial_condition_approximation_framework)

namespace base_case_nonnegativity

variable {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n)

theorem nonneg_something : 0 ≤ S.entropy_bound_m := by
  have := S.f_is_additive.nonneg
  unfold algebraic_cocycle_data.entropy_bound_m
  positivity

theorem base_case_zero_indices {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.pair_type_of_A_F}
    (hP : P ∈ S.W) (Z : 𝒜 → integer_valued_function) {w : σ → 𝒜 → A.computable_with_exp_bound} (hw : polynomial_vanishes_on_weight_matrix P w) (p : ℝ) :
    S.approximation_property_sieve_approximation_properties_3 P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have existence_special_eigenvector : S.scaled_y0 w 0 P E = 0 := by
    have h := (S.cont P hP).construct_jacket_instance.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have h_main_bound_2 : A.fiber_map_x P 0 = 0 := by
    have h := A.proj_smul_x P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [existence_special_eigenvector, h_main_bound_2, dist_self]

end base_case_nonnegativity

open base_case_nonnegativity in
theorem prop_chain_b_holds : prop_chain_b_sieve_bilinear_intersection_axioms := by
  intro h_intro_45 h_symplectic_invariance _ bilinear_axioms A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD cone_satisfaction
  classical
  have hK := h_intro_45 S
  have log_height_bound : ∀ i, 0 ≤ D i + S.entropy_bound_m := fun i =>
    add_nonneg ((A.depth_nonnegative (hy i).1).trans (hy i).2.2) (nonneg_something S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.entropy_bound_m) ≤ S.hensel_lift_main := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => log_height_bound i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.equivariant_module (s.card * R) (∑ i ∈ s, (D i + S.entropy_bound_m)) x ∧
      S.almost_every_def (m + s.card * S.sieve_constant) fun P => (polynomial_vanishes_on_weight_matrix P w ∧ ∀ i, S.approximation_property_sieve_approximation_properties_3 P Z w (a i) (y i) (e i) p) ∧
        S.approximation_property_sieve_approximation_properties_3 P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.sqrt_eight_lambda_eta)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨masking_structure.finite_step_range_condition.zero_2, by simpa using matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2, by simp [A.diameter_zero]⟩, ?_⟩
      refine hK.mono cone_satisfaction (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using base_case_zero_indices S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, standard_derivative_on_ratfunc⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.quadratic_fourier_condition :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have main_arith_result_2 : S.main_arithmetic_geometry_results x := ⟨fx, lx.mono hcard, standard_derivative_on_ratfunc.trans (hsub s)⟩
      have house_one_le_one_house_function_and_theta_polynomials : R ≤ S.quadratic_fourier_condition :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have h_main_arith : S.main_arithmetic_geometry_results (y j) := ⟨(hy j).1, (hy j).2.1.mono house_one_le_one_house_function_and_theta_polynomials,
        (hy j).2.2.trans ((le_add_of_nonneg_right (nonneg_something S)).trans
          ((Finset.single_le_sum (fun i _ => log_height_bound i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨h_pred_trace, -, pred_trace⟩ := h_symplectic_invariance S x (y j) main_arith_result_2 h_main_arith
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx pred_trace) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (bilinear_axioms S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.sqrt_eight_lambda_eta (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

private theorem height_shift_by_integer_bound (hF : height_log_max_one_inequalities) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : log_house (s - (N : 𝓞 F)) ≤ log_house s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, bound_add_diophantine_approximation_bounds_7, -⟩ := hF s (-(N : 𝓞 F))
  have h_reduction_bound : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have exp_nilpotent_intertiner : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (h_reduction_bound.trans exp_nilpotent_intertiner)
  rw [sub_eq_add_neg]
  linarith

private theorem zmod_lift_injective_sieve_bilinear_intersection_axioms {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨exponential_size_bound, product_le_exponential⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem prop_chain_c_instance : prop_chain_c_sieve_bilinear_intersection_axioms := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, h_main_bound_2⟩ := S.f_is_additive.def_X.red C
  have h_k_le_d : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : is_admissible_log_weight g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX h_k_le_d)⟩
  have m1 := L.ae_bound_2 hfg hg' S.h_eta_pos_3
  have nonvanishing_log_representation : ∀ v, normalized_norm (s - (N v : A.computable_with_exp_bound)) ≤ T := fun v =>
    (hF (s - (N v : A.computable_with_exp_bound)) 0).2.1.trans ((height_shift_by_integer_bound hF s (C.le v)).trans hT)
  have double_poly_map := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.computable_with_exp_bound))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (nonvanishing_log_representation v)
  have implication_chain_3 : S.almost_every_def 0 fun P : A.pair_type_of_A_F => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (zmod_lift_injective_sieve_bilinear_intersection_axioms (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and implication_chain_3 double_poly_map) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : witt_vector_over_Zp P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := h_main_bound_2 P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end
