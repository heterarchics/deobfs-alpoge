module

public import Proofs.perturbation_independence
import Proofs.pi_measure_box_reindex

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace entropy_decomposition_determinant.measure_minkowski_constructions.transport_measure_bounds

section not_algebraically_independent_wrt_bound
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]

theorem transported_kappa_triangle_inequality {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : total_variation_distance (p.map f) q ≤ ε) (h' : total_variation_distance (q.map g) r ≤ ε') : total_variation_distance (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have h₁ := total_variation_map_le (p.map f) q g
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h₁
  exact (total_variation_triangle _ (q.map g) _).trans (add_le_add (h₁.trans h) h')

theorem uniformOn_map_eq_image {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (Measurable.of_discrete) hS, uniform_on_finite_set_real_measure_measure_minkowski_constructions_2 hA,
    uniform_on_finite_set_real_measure_measure_minkowski_constructions_2 (hA.image f), ← Set.image_inter_preimage, (hf.mono Set.inter_subset_left).ncard_image,
    hf.ncard_image]

variable [Countable α] [Countable β] [Countable γ]

omit [Countable γ] in
theorem prod_map_fst_le_fst (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    total_variation_distance ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ total_variation_distance (p.map f) p' := by
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using total_variation_prod_le_add (p.map f) p' q q

theorem prod_map_snd_le_snd (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    total_variation_distance ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ total_variation_distance (q.map f) q' := by
  rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id]
  simpa using total_variation_prod_le_add p p (q.map f) q'

theorem prod_swap_assoc (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] :
    (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun c => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {c} = {c.1.1} ×ˢ {c.2} ×ˢ {c.1.2} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.ext_iff]
    tauto
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, ← Set.singleton_prod_singleton,
    ← Set.singleton_prod_singleton]
  simp only [Measure.prod_prod]
  ring
end not_algebraically_independent_wrt_bound

theorem affine_mod_Q_preserves_uniform {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (uniform_on_integer_interval Q).map (fun r => (a * r + m) % Q) = uniform_on_integer_interval Q := by
  have h_log_height_nonneg_2 : 0 < Q := hQ
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := fun r hr s hs h => by
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd h
      rwa [add_sub_add_right_eq_sub, ← mul_sub] at this
    have h₂ : r ≡ s [ZMOD Q] := Int.modEq_iff_dvd.2 (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.ModEq, Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) := fun r _ =>
    ⟨Int.emod_nonneg _ h_log_height_nonneg_2.ne', Int.emod_lt_of_pos _ h_log_height_nonneg_2⟩
  rw [uniform_on_integer_interval, uniformOn_map_eq_image (Set.finite_Ico _ _) hinj,
    (((Set.finite_Ico _ _).injOn_iff_bijOn_of_mapsTo hmaps).1 hinj).image_eq]

theorem negation_mod_le_identity_mod (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    total_variation_distance (p.map fun x => (m - x) % Q) (uniform_on_integer_interval Q) ≤ total_variation_distance (p.map fun x => x % Q) (uniform_on_integer_interval Q) := by
  have := uniform_on_integer_interval_is_probability hQ
  have h := transported_kappa_triangle_inequality (p := p) (f := fun x => x % Q) le_rfl
    ((congrArg (total_variation_distance · _) (affine_mod_Q_preserves_uniform hQ (a := -1) isCoprime_one_right.neg_right m)).trans (total_variation_self_zero _)).le
  rw [add_zero] at h
  convert h using 3
  funext x
  rw [neg_one_mul, neg_add_eq_sub, Int.sub_emod_emod]

theorem joint_mod_transport_bound (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) :
    total_variation_distance ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((uniform_on_integer_interval Q).prod (uniform_on_integer_interval Q')) ≤
      total_variation_distance (p.map fun x => x % Q) (uniform_on_integer_interval Q) + total_variation_distance (q.map fun x => x % Q') (uniform_on_integer_interval Q') := by
  have := uniform_on_integer_interval_is_probability hQ
  have := uniform_on_integer_interval_is_probability hQ'
  have h₀ : total_variation_distance ((p.prod q).map Prod.swap) (q.prod p) ≤ 0 := by rw [Measure.prod_swap, total_variation_self_zero]
  have h₁ := total_variation_prod_map_bound q (uniform_on_integer_interval Q') p (fun v x => (g v - x) % Q') ∅ (total_variation_nonneg _ _)
    fun v _ => negation_mod_le_identity_mod q hQ' (g v)
  have h₂ : total_variation_distance (((uniform_on_integer_interval Q').prod p).map Prod.swap) (p.prod (uniform_on_integer_interval Q')) ≤ 0 := by rw [Measure.prod_swap, total_variation_self_zero]
  have h := transported_kappa_triangle_inequality (transported_kappa_triangle_inequality (transported_kappa_triangle_inequality h₀ h₁) h₂) (prod_map_fst_le_fst p (uniform_on_integer_interval Q) (uniform_on_integer_interval Q') fun x => x % Q)
  rw [measureReal_empty, zero_add, add_zero, add_zero, add_comm] at h
  exact h

private theorem integer_div_exp_bound {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (frame_derivative_formula : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (c : ℝ) * (a * v / c : ℤ) + (a * v % c : ℤ) = a * v := by exact_mod_cast Int.mul_ediv_add_emod (a * v) c
  have h₂ : (0 : ℝ) ≤ (a * v % c : ℤ) := by exact_mod_cast Int.emod_nonneg _ hc0.ne'
  have h₃ : ((a * v % c : ℤ) : ℝ) ≤ c := by exact_mod_cast (Int.emod_lt_of_pos _ hc0).le
  have h₄ : |(a : ℝ) * v| ≤ a * Real.exp y := by
    rw [abs_mul, Nat.abs_cast]
    gcongr
  obtain ⟨h₅, h₆⟩ := abs_le.1 h₄
  rw [div_add_one hc'.ne', le_div_iff₀ hc', ← abs_of_pos hc', ← abs_mul, abs_of_pos hc', abs_le]
  constructor <;> linarith

theorem joint_linear_mod_transport_bound (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    total_variation_distance (((eventually_height_and_prime_bounds_3 x).prod (eventually_height_and_prime_bounds_3 y)).map fun v => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((eventually_height_and_prime_bounds_3 (x + Real.log c)).prod (eventually_height_and_prime_bounds_3 (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := uniform_on_integer_interval_is_probability hc1
  have h₁ := total_variation_prod_map_bound (eventually_height_and_prime_bounds_3 x) (eventually_height_and_prime_bounds_3 x) (eventually_height_and_prime_bounds_3 y) (fun v t => t + a * v / (c : ℤ))
    {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity) fun v frame_derivative_formula =>
      (kl_shift_bound x _).trans (by gcongr; exact integer_div_exp_bound hc (not_lt.1 frame_derivative_formula))
  rw [measureReal_def, pi_measure_box.uniform_on_box_complement_zero, ENNReal.toReal_zero, add_zero] at h₁
  have h₂ := (prod_map_snd_le_snd (eventually_height_and_prime_bounds_3 x) (eventually_height_and_prime_bounds_3 y) (product_measure_def y c) _).trans (kl_quotient_remainder_forward y hc)
  have h₃ : total_variation_distance (((eventually_height_and_prime_bounds_3 x).prod (product_measure_def y c)).map (Prod.map id (Prod.map id fun r => (a * r + 0) % (c : ℤ))))
      ((eventually_height_and_prime_bounds_3 x).prod (product_measure_def y c)) ≤ 0 := by
    refine (prod_map_snd_le_snd _ _ _ _).trans ((prod_map_snd_le_snd _ _ _ _).trans ?_)
    rw [affine_mod_Q_preserves_uniform hc1 (Nat.isCoprime_iff_coprime.2 hac.symm), total_variation_self_zero]
  have h₄ : total_variation_distance (((eventually_height_and_prime_bounds_3 x).prod (product_measure_def y c)).map fun v => ((v.1, v.2.2), v.2.1))
      ((product_measure_def (x + Real.log c) c).prod (eventually_height_and_prime_bounds_3 (y - Real.log c))) ≤ 0 := by
    rw [prod_swap_assoc, product_measure_def, add_sub_cancel_right, total_variation_self_zero]
  have h₅ := (prod_map_fst_le_fst _ _ (eventually_height_and_prime_bounds_3 (y - Real.log c)) _).trans (kl_recomposition_backward (x + Real.log c) hc)
  have h := transported_kappa_triangle_inequality (transported_kappa_triangle_inequality (transported_kappa_triangle_inequality (transported_kappa_triangle_inequality h₁ h₂) h₃) h₄) h₅
  rw [add_zero, add_zero] at h
  convert h using 3
  funext v
  have e := Int.mul_ediv_add_emod (a * v.2) c
  have e' : a * (v.2 % c) % (c : ℤ) = a * v.2 % c := (Int.mod_modEq v.2 c).mul_left a
  simp only [Prod.map, id, add_zero, e', Prod.mk.injEq, and_true]
  linarith

theorem linear_map_transport_bound (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    total_variation_distance (((eventually_height_and_prime_bounds_3 x).prod (eventually_height_and_prime_bounds_3 y)).map fun v => (c : ℤ) * v.1 + a * v.2) (eventually_height_and_prime_bounds_3 (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have h₁ : total_variation_distance (((eventually_height_and_prime_bounds_3 (x + Real.log c)).prod (eventually_height_and_prime_bounds_3 (y - Real.log c))).map Prod.fst)
      (eventually_height_and_prime_bounds_3 (x + Real.log c)) ≤ 0 := by rw [Measure.map_fst_prod, measure_univ, one_smul, total_variation_self_zero]
  simpa only [add_zero] using transported_kappa_triangle_inequality (joint_linear_mod_transport_bound x y hc hac) h₁

theorem joint_mod_linear_transport_bound (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    total_variation_distance (((eventually_height_and_prime_bounds_3 x).prod (eventually_height_and_prime_bounds_3 y)).map fun v => ((u * v.1 + v.2) % Q, v.1 % Q')) ((uniform_on_integer_interval Q).prod (uniform_on_integer_interval Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (total_variation_distance ((eventually_height_and_prime_bounds_3 (x + Real.log u)).map fun t => t % Q) (uniform_on_integer_interval Q) +
          total_variation_distance ((eventually_height_and_prime_bounds_3 (y - Real.log u)).map fun t => t % Q') (uniform_on_integer_interval Q')) := by
  have := uniform_on_integer_interval_is_probability hQ
  have := uniform_on_integer_interval_is_probability hQ'
  have h := transported_kappa_triangle_inequality (joint_linear_mod_transport_bound x y hu (Nat.coprime_one_left u)) (joint_mod_transport_bound _ _ hQ hQ' fun t => t / (u : ℤ))
  convert h using 3
  funext v
  have hu0 : (u : ℤ) ≠ 0 := by omega
  simp only [Nat.cast_one, one_mul]
  rw [add_comm (u * v.1), Int.add_mul_ediv_left _ _ hu0, add_sub_cancel_left]

section approximation_data_dual_basis_matrix_structure
variable {κ τ : Type} [Fintype κ] [Fintype τ]

def piSum_of_families (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)

theorem pi_map_sum_elim_eq_pi (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      piSum_of_families = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : piSum_of_families ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [piSum_of_families, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]

theorem pi_transport_decompose (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) :
    total_variation_distance ((Measure.pi μ).map fun v =>
                              piSum_of_families (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, total_variation_distance (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, total_variation_distance ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have h := total_variation_map_le
    (((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      (Prod.map (fun p k => φ k (p k)) fun w β => ψ β (w β)))
    ((Measure.pi fun k => (ν (.inl k)).prod (ν (.inr (.inl k)))).prod (Measure.pi fun β => ν (.inr (.inr β)))) piSum_of_families
  rw [pi_map_sum_elim_eq_pi, Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  rw [← pi_map_sum_elim_eq_pi μ, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  refine le_trans h ?_
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable]
  exact (total_variation_prod_le_add _ _ _ _).trans (add_le_add (total_variation_pi_le_sum _ _) (total_variation_pi_le_sum _ _))
end approximation_data_dual_basis_matrix_structure

end entropy_decomposition_determinant.measure_minkowski_constructions.transport_measure_bounds
