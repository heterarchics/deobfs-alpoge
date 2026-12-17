module
public import Proofs.ultrafilter_limit_independence_2
import Proofs.pi_measure_product_laws

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace entropy_decomposition_determinant.measure_minkowski_constructions.transport_measure_bounds

section valuation_linear_combination_transcendence
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]

omit [DiscreteMeasurableSpace β] in
private theorem map_preserves_probability_measure (p : Measure α) [IsProbabilityMeasure p] (f : α → β) :
    IsProbabilityMeasure (p.map f) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

theorem transport_inequality_triangle {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : trace_sequence (p.map f) q ≤ ε) (h' : trace_sequence (q.map g) r ≤ ε') : trace_sequence (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have := map_preserves_probability_measure p f
  have := map_preserves_probability_measure q g
  have := map_preserves_probability_measure (p.map f) g
  rw [show p.map (fun x => g (f x)) = (p.map f).map g from
    (Measure.map_map Measurable.of_discrete Measurable.of_discrete).symm]
  exact (total_variation_triangle_inequality _ (q.map g) _).trans (add_le_add ((total_variation_map_leq _ _ g).trans h) h')

theorem uniform_on_map_inj {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply Measurable.of_discrete hS, uniform_on_finite_set_real_measure_measure_minkowski_constructions_3 hA,
    uniform_on_finite_set_real_measure_measure_minkowski_constructions_3 (hA.image f), ← Set.image_inter_preimage,
    (hf.mono Set.inter_subset_left).ncard_image, hf.ncard_image]

variable [Countable α] [Countable β] [Countable γ]

omit [Countable γ] in
theorem kl_div_prod_map_fst_le (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    trace_sequence ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ trace_sequence (p.map f) p' := by
  have := map_preserves_probability_measure p f
  rw [← Measure.map_prod_map p q Measurable.of_discrete measurable_id, Measure.map_id]
  exact (total_variation_prod_leq_sum _ _ _ _).trans_eq (by rw [divergence_self_zero, add_zero])

theorem kl_div_prod_map_snd_le (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    trace_sequence ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ trace_sequence (q.map f) q' := by
  have := map_preserves_probability_measure q f
  rw [← Measure.map_prod_map p q measurable_id Measurable.of_discrete, Measure.map_id]
  exact (total_variation_prod_leq_sum _ _ _ _).trans_eq (by rw [divergence_self_zero, zero_add])

theorem prod_assoc_reorder (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] :
    (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun ⟨⟨a, c⟩, b⟩ => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {((a, c), b)} = {a} ×ˢ ({b} ×ˢ {c}) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.mk.injEq]
    tauto
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), e, Measure.prod_prod,
    Measure.prod_prod, ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
    Measure.prod_prod, Measure.prod_prod]
  ring
end valuation_linear_combination_transcendence

private theorem abs_int_div_exp_bound {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (boolean_component_weight : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (((a * v / c : ℤ)) : ℝ) * c ≤ a * v := by exact_mod_cast Int.ediv_mul_le _ (by omega)
  have h₂ : (a * v : ℝ) < (((a * v / c : ℤ)) + 1) * c := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self _ (by omega)
  have h₃ := abs_le.mp boolean_component_weight
  have h₄ : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h₅ := mul_le_mul_of_nonneg_left h₃.1 h₄
  have h₆ := mul_le_mul_of_nonneg_left h₃.2 h₄
  have key : |((a * v / c : ℤ) : ℝ) * c| ≤ a * Real.exp y + c := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [div_add_one hc'.ne', le_div_iff₀ hc']
  rwa [abs_mul, abs_of_pos hc'] at key

theorem affine_mod_q_preserves_uniform {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (uniform_on_integer_interval Q).map (fun r => (a * r + m) % Q) = uniform_on_integer_interval Q := by
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := by
    intro r hr s hs h
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd (h : Int.ModEq Q (a * r + m) (a * s + m))
      rwa [show a * s + m - (a * r + m) = a * (s - r) by ring] at this
    have h₂ : r % Q = s % Q := Int.modEq_iff_dvd.mpr (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) :=
    fun r _ => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  show (uniformOn (Set.Ico 0 Q)).map _ = uniformOn (Set.Ico 0 Q)
  rw [uniform_on_map_inj (Set.finite_Ico 0 Q) hinj,
    (((Set.finite_Ico 0 Q).injOn_iff_bijOn_of_mapsTo hmaps).mp hinj).image_eq]

theorem kl_div_negation_mod_le (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    trace_sequence (p.map fun x => (m - x) % Q) (uniform_on_integer_interval Q) ≤ trace_sequence (p.map fun x => x % Q) (uniform_on_integer_interval Q) := by
  have := uniform_mod_is_probability hQ
  have := map_preserves_probability_measure p fun x => x % Q
  have e : p.map (fun x => (m - x) % Q) = (p.map fun x => x % Q).map fun r => (-1 * r + m) % Q := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1
    funext x
    rw [Function.comp_apply, show -1 * (x % Q) + m = m - x + Q * (x / Q) by
      linarith [Int.mul_ediv_add_emod x Q], Int.add_mul_emod_self_left]
  rw [e]
  conv_lhs => rw [← affine_mod_q_preserves_uniform hQ isCoprime_one_right.neg_right m]
  exact total_variation_map_leq _ _ _

theorem kl_div_prod_modular_bound (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) :
    trace_sequence ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((uniform_on_integer_interval Q).prod (uniform_on_integer_interval Q')) ≤
      trace_sequence (p.map fun x => x % Q) (uniform_on_integer_interval Q) + trace_sequence (q.map fun x => x % Q') (uniform_on_integer_interval Q') := by
  have := uniform_mod_is_probability hQ
  have := uniform_mod_is_probability hQ'
  set H : ℤ × ℤ → ℤ × ℤ := fun w => (w.2 % Q, w.1)
  have := map_preserves_probability_measure (q.prod p) fun c => ((g c.2 - c.1) % Q', c.2)
  have := map_preserves_probability_measure ((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)) H
  have := map_preserves_probability_measure ((uniform_on_integer_interval Q').prod p) H
  have hS := prod_map_swap_bound q (uniform_on_integer_interval Q') p (fun L t => (g L - t) % Q') ∅ (divergence_nonneg_measure_minkowski_constructions _ _)
    fun L _ => kl_div_negation_mod_le q hQ' (g L)
  rw [measureReal_empty, add_zero] at hS
  have e₁ : (p.prod q).map (fun v => (v.1 % Q, (g v.1 - v.2) % Q')) =
      ((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)).map H := by
    rw [← Measure.prod_swap (μ := p) (ν := q), Measure.map_map Measurable.of_discrete
      Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have e₂ : ((uniform_on_integer_interval Q').prod p).map H = (p.prod (uniform_on_integer_interval Q')).map (Prod.map (· % Q) id) := by
    rw [← Measure.prod_swap (μ := p) (ν := uniform_on_integer_interval Q'), Measure.map_map Measurable.of_discrete
      Measurable.of_discrete]
    rfl
  have h₁ := (total_variation_map_leq _ _ H).trans hS
  have h₂ := kl_div_prod_map_fst_le p (uniform_on_integer_interval Q) (uniform_on_integer_interval Q') (· % Q)
  rw [← e₂] at h₂
  rw [e₁]
  linarith [total_variation_triangle_inequality (((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)).map H)
    (((uniform_on_integer_interval Q').prod p).map H) ((uniform_on_integer_interval Q).prod (uniform_on_integer_interval Q'))]

theorem kl_div_gauss_product_coprime_bound (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    trace_sequence (((uniform_measure_on_symmetric_interval x).prod (uniform_measure_on_symmetric_interval y)).map fun v => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((uniform_measure_on_symmetric_interval (x + Real.log c)).prod (uniform_measure_on_symmetric_interval (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc₀ : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := uniform_mod_is_probability hc₀
  have := quotient_mod_is_probability y hc
  set P := (uniform_measure_on_symmetric_interval x).prod (uniform_measure_on_symmetric_interval y)
  set s : ℤ × ℤ → ℤ × ℤ := fun v => (v.1 + a * v.2 / c, v.2) with hs
  have h₁ : trace_sequence (P.map s) P ≤ 2 * (a * Real.exp y / c + 1) / Real.exp x := by
    have := prod_map_swap_bound (uniform_measure_on_symmetric_interval x) (uniform_measure_on_symmetric_interval x) (uniform_measure_on_symmetric_interval y) (fun v t => t + a * v / c)
      {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity)
      fun v boolean_component_weight => (transport_shift_bound_measure_minkowski_constructions x _).trans (by gcongr; exact abs_int_div_exp_bound hc (not_lt.mp boolean_component_weight))
    rwa [measureReal_def, pi_measure_box.uniform_on_box_large_values_zero, ENNReal.toReal_zero, add_zero] at this
  set G : ℤ × ℤ → ℤ × ℤ := fun w => (c * w.1 + a * w.2 % c, w.2 / c) with hG
  have h_q_2 : (fun v : ℤ × ℤ => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ))) = G ∘ s := by
    funext v
    have := Int.mul_ediv_add_emod ((a : ℤ) * v.2) c
    simp only [hG, hs, Function.comp, Prod.mk.injEq, and_true]
    linarith
  set H : ℤ × (ℤ × ℤ) → ℤ × ℤ := fun w => (c * w.1 + a * w.2.2 % c, w.2.1) with hH
  have hGH :
      P.map G = ((uniform_measure_on_symmetric_interval x).prod ((uniform_measure_on_symmetric_interval y).map fun t => (t / (c : ℤ), t % (c : ℤ)))).map H := by
    conv_rhs => rw [← Measure.map_id (μ := uniform_measure_on_symmetric_interval x)]
    rw [Measure.map_prod_map _ _ measurable_id Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1
    funext w
    simp only [hG, hH, Function.comp, Prod.map, id, Prod.mk.injEq, and_true]
    rw [Int.mul_emod, Int.mul_emod (a : ℤ) (w.2 % c), Int.emod_emod]
  set M := (uniform_measure_on_symmetric_interval x).prod (product_measure_def y c)
  have h₂ : trace_sequence (P.map G) (M.map H) ≤ 2 * c / Real.exp y := by
    rw [hGH]
    refine ((total_variation_map_leq _ _ _).trans (total_variation_prod_leq_sum _ _ _ _)).trans ?_
    rw [divergence_self_zero, zero_add]
    exact transport_quotient_mod_bound y hc
  have h_impl_prop : M.map H = (((uniform_measure_on_symmetric_interval x).prod (uniform_on_integer_interval c)).map fun w => (c : ℤ) * w.1 + w.2).prod
      (uniform_measure_on_symmetric_interval (y - Real.log c)) := by
    have dg_deg_bot_eq : ((uniform_measure_on_symmetric_interval x).prod (uniform_on_integer_interval c)).map (fun w => (c : ℤ) * w.1 + a * w.2 % c) =
        ((uniform_measure_on_symmetric_interval x).prod (uniform_on_integer_interval c)).map fun w => (c : ℤ) * w.1 + w.2 := by
      conv_rhs => rw [← affine_mod_q_preserves_uniform hc₀ (Nat.isCoprime_iff_coprime.mpr hac.symm) 0,
        ← Measure.map_id (μ := uniform_measure_on_symmetric_interval x)]
      rw [Measure.map_prod_map _ _ measurable_id Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      funext w
      simp
    rw [← dg_deg_bot_eq, ← Measure.map_id (μ := uniform_measure_on_symmetric_interval (y - Real.log c)),
      Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, ← prod_assoc_reorder,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have h₃ : trace_sequence (M.map H) ((uniform_measure_on_symmetric_interval (x + Real.log c)).prod (uniform_measure_on_symmetric_interval (y - Real.log c))) ≤
      2 * c / Real.exp (x + Real.log c) := by
    rw [h_impl_prop]
    refine (total_variation_prod_leq_sum _ _ _ _).trans ?_
    rw [divergence_self_zero, add_zero]
    have := transport_mod_quotient_inverse_bound (x + Real.log c) hc
    rwa [show product_measure_def (x + Real.log c) c = (uniform_measure_on_symmetric_interval (x + Real.log c - Real.log c)).prod (uniform_on_integer_interval c)
      from rfl, add_sub_cancel_right] at this
  rw [h_q_2, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  set T := (uniform_measure_on_symmetric_interval (x + Real.log c)).prod (uniform_measure_on_symmetric_interval (y - Real.log c))
  linarith [total_variation_triangle_inequality ((P.map s).map G) (P.map G) T, total_variation_triangle_inequality (P.map G) (M.map H) T,
    (total_variation_map_leq _ _ G).trans h₁]

theorem kl_div_gauss_fst_coprime_bound (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    trace_sequence (((uniform_measure_on_symmetric_interval x).prod (uniform_measure_on_symmetric_interval y)).map fun v => (c : ℤ) * v.1 + a * v.2) (uniform_measure_on_symmetric_interval (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  refine le_trans (le_of_eq ?_) ((total_variation_map_leq _ _ Prod.fst).trans (kl_div_gauss_product_coprime_bound x y hc hac))
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_fst_prod,
    measure_univ, one_smul]
  rfl

theorem kl_div_gauss_modular_bound (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    trace_sequence (((uniform_measure_on_symmetric_interval x).prod (uniform_measure_on_symmetric_interval y)).map fun v => ((u * v.1 + v.2) % Q, v.1 % Q')) ((uniform_on_integer_interval Q).prod (uniform_on_integer_interval Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (trace_sequence ((uniform_measure_on_symmetric_interval (x + Real.log u)).map fun t => t % Q) (uniform_on_integer_interval Q) +
          trace_sequence ((uniform_measure_on_symmetric_interval (y - Real.log u)).map fun t => t % Q') (uniform_on_integer_interval Q')) := by
  have := uniform_mod_is_probability hQ
  have := uniform_mod_is_probability hQ'
  have h_u0_le_u : (u : ℤ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  set F : ℤ × ℤ → ℤ × ℤ := fun v => ((u : ℤ) * v.1 + ((1 : ℕ) : ℤ) * v.2, v.2 / (u : ℤ))
  set R : ℤ × ℤ → ℤ × ℤ := fun w => (w.1 % Q, (w.1 / (u : ℤ) - w.2) % Q')
  have h_intro_111 : (fun v : ℤ × ℤ => ((u * v.1 + v.2) % Q, v.1 % Q')) = R ∘ F := by
    funext v
    simp only [R, F, Function.comp, Nat.cast_one, one_mul, Prod.mk.injEq, true_and]
    rw [add_comm, Int.add_mul_ediv_left _ _ h_u0_le_u]
    ring_nf
  rw [h_intro_111, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  exact (total_variation_triangle_inequality _ (((uniform_measure_on_symmetric_interval (x + Real.log u)).prod (uniform_measure_on_symmetric_interval (y - Real.log u))).map R) _).trans
    (add_le_add ((total_variation_map_leq _ _ _).trans (kl_div_gauss_product_coprime_bound x y hu (Nat.coprime_one_left u)))
      (kl_div_prod_modular_bound _ _ hQ hQ' fun L => L / (u : ℤ)))

section field_structure_main_convergence
variable {κ τ : Type} [Fintype κ] [Fintype τ]

def lift_concat (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)

theorem pi_sum_coprime_reorder (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      lift_concat = Measure.pi μ := by
  refine (Measure.pi_eq fun s _ => ?_).symm
  have hpre : lift_concat ⁻¹' Set.univ.pi s = (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ
      Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [lift_concat, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]

theorem kl_div_pi_sum_componentwise_bound (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) :
    trace_sequence ((Measure.pi μ).map fun v =>
                    lift_concat (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, trace_sequence (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, trace_sequence ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have e : (Measure.pi μ).map (fun v =>
        lift_concat (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) =
      ((Measure.pi fun k => ((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)).prod
        (Measure.pi fun β => (μ (.inr (.inr β))).map (ψ β))).map lift_concat := by
    rw [← Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
      ← Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
      Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete, ← pi_sum_coprime_reorder μ,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [e, ← pi_sum_coprime_reorder ν]
  exact (total_variation_map_leq _ _ _).trans ((total_variation_prod_leq_sum _ _ _ _).trans
    (add_le_add (total_variation_pi_leq_sum _ _) (total_variation_pi_leq_sum _ _)))
end field_structure_main_convergence

end entropy_decomposition_determinant.measure_minkowski_constructions.transport_measure_bounds
