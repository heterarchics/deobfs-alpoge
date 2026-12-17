module
public import Proofs.finite_probability_entropy

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace entropy_decomposition_determinant.approximation_probability_convergence
open gl_index_type

variable {Ω Ω' α β ι : Type*} [Fintype Ω] [Fintype Ω']

theorem prob_eq_filter_card_div_total (p : Ω → Prop) [DecidablePred p] : probability_x p = #(univ.filter p) / Fintype.card Ω := by
  unfold probability_x; congr

theorem probability_congr {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : probability_x p = probability_x q :=
  congrArg probability_x (funext fun ω => propext (h ω))

theorem entropy_monotone_in_event {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : probability_x p ≤ probability_x q := by
  classical
  simp only [prob_eq_filter_card_div_total]; gcongr; exact h _

theorem outer_measure_subadditivity_2 (s : Finset ι) (p : ι → Ω → Prop) :
    probability_x (fun ω => ∃ i ∈ s, p i ω) ≤ ∑ i ∈ s, probability_x (p i) := by
  classical
  simp only [prob_eq_filter_card_div_total, ← sum_div, ← Nat.cast_sum]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ((card_le_card fun ω hω => ?_).trans card_biUnion_le))
    (Nat.cast_nonneg _)
  simpa [mem_biUnion] using hω

theorem outer_measure_equiv_invariant (e : Ω ≃ Ω') (p : Ω' → Prop) : probability_x (fun ω => p (e ω)) = probability_x p := by
  classical
  simp only [prob_eq_filter_card_div_total, ← Fintype.card_subtype]
  rw [Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl), Fintype.card_congr e]

theorem outer_measure_finite_decomposition [Fintype β] (A : Ω → β) (p : β → Prop) [DecidablePred p] :
    probability_x (fun ω => p (A ω)) = ∑ b with p b, probability_x fun ω => A ω = b := by
  classical
  simp only [prob_eq_filter_card_div_total, ← sum_div, ← Nat.cast_sum]
  rw [card_eq_sum_card_fiberwise (f := A) (t := univ.filter p) fun ω hω => by simpa using hω]
  congr 2
  refine sum_congr rfl fun b hb => congrArg card ?_
  ext ω
  simp only [mem_filter, mem_univ, true_and] at hb ⊢
  exact ⟨And.right, fun h => ⟨h ▸ hb, h⟩⟩

theorem outer_measure_singleton (omega_singleton : Ω) : probability_x (fun ω => ω = omega_singleton) = 1 / Fintype.card Ω := by
  classical
  rw [prob_eq_filter_card_div_total, card_eq_one.2 ⟨omega_singleton, by ext; simp⟩, Nat.cast_one]

theorem outer_measure_surjective_group_hom_invariant {G G' : Type*} [AddGroup G] [AddGroup G'] [Fintype G] [Fintype G'] (f : G →+ G')
    (hf : Function.Surjective f) (p : G' → Prop) : probability_x (fun a => p (f a)) = probability_x p := by
  classical
  have hc : ∀ b, probability_x (fun a => f a = b) = probability_x (fun a => f a = 0) := fun b => by
    obtain ⟨a₀, rfl⟩ := hf b
    exact (outer_measure_equiv_invariant (Equiv.addRight a₀) _).symm.trans (probability_congr fun a => by simp)
  have h1 : (Fintype.card G' : ℝ) * probability_x (fun a => f a = 0) = 1 := by
    have h := outer_measure_finite_decomposition f (fun _ => True)
    rw [prob_eq_filter_card_div_total, filter_true_of_mem fun _ _ => trivial, card_univ, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      filter_true_of_mem fun _ _ => trivial, sum_congr rfl fun b _ => hc b, sum_const, card_univ, nsmul_eq_mul] at h
    exact h.symm
  rw [outer_measure_finite_decomposition f p, sum_congr rfl fun b _ => hc b, sum_const, nsmul_eq_mul, prob_eq_filter_card_div_total p,
    eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_assoc, mul_comm (probability_x _), h1, mul_one]

theorem outer_measure_independent_product [Fintype ι] [DecidableEq ι] [Fintype α] (p : ι → α → Prop) :
    probability_x (fun a : ι → α => ∀ i, p i (a i)) = ∏ i, probability_x (p i) := by
  classical
  rw [prob_eq_filter_card_div_total, show (univ.filter fun a : ι → α => ∀ i, p i (a i)) = Fintype.piFinset fun i => univ.filter (p i) by
    ext; simp]
  simp [prob_eq_filter_card_div_total, prod_div_distrib]

theorem entropy_finite_support_formula (Y : Ω → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    H Y = ∑ a ∈ s, Real.negMulLog (probability_x fun ω => Y ω = a) := by
  classical
  rw [H]
  refine sum_subset (fun a ha => ?_) fun a _ ha => ?_
  · obtain ⟨ω, -, rfl⟩ := mem_image.1 ha; exact hs ω
  · rw [prob_eq_filter_card_div_total, filter_false_of_mem fun ω _ (h : Y ω = a) => ha (h ▸ mem_image_of_mem Y (mem_univ ω))]
    simp

theorem entropy_continuity_under_uniform_convergence [Fintype β] {Θ : ℕ → Type*} [∀ k, Fintype (Θ k)] (A : ∀ k, Θ k → β)
    (h : ∀ b, Tendsto (fun k => probability_x fun ω => A k ω = b) atTop (𝓝 (1 / Fintype.card β))) (φ : β → α) :
    Tendsto (fun k => H fun ω => φ (A k ω)) atTop (𝓝 (H φ)) := by
  classical
  have hs : ∀ b, φ b ∈ univ.image φ := fun b => mem_image_of_mem φ (mem_univ b)
  rw [funext fun k => entropy_finite_support_formula (fun ω => φ (A k ω)) _ fun ω => hs _, entropy_finite_support_formula φ _ hs]
  refine tendsto_finsetSum _ fun a _ => (Real.continuous_negMulLog.tendsto _).comp ?_
  have hk : ∀ k, (probability_x fun ω => φ (A k ω) = a) = ∑ b with φ b = a, probability_x fun ω => A k ω = b :=
    fun k => outer_measure_finite_decomposition (A k) fun b => φ b = a
  rw [funext hk, show (probability_x fun b => φ b = a) = ∑ b with φ b = a, probability_x fun b' : β => b' = b from
    outer_measure_finite_decomposition id fun b => φ b = a]
  exact tendsto_finsetSum _ fun b _ => by rw [outer_measure_singleton]; exact h b

theorem exists_permutation_bounding_disagreement [Fintype β] (f f' : Ω → β) : ∃ e : Equiv.Perm Ω,
    probability_x (fun ω => f' (e ω) ≠ f ω) ≤ ∑ b, |probability_x (fun ω => f ω = b) - probability_x fun ω => f' ω = b| := by
  classical
  set c : (Ω → β) → β → ℕ := fun g b => #(univ.filter fun ω => g ω = b) with hc
  set m : β → ℕ := fun b => min (c f b) (c f' b) with hm
  have hψ : ∀ g : Ω → β, (∀ b, m b ≤ c g b) →
      ∃ u : (Σ b, Fin (m b)) → Ω, Function.Injective u ∧ ∀ p, g (u p) = p.1 := by
    intro g hg
    have ψ := fun b => (Function.Embedding.nonempty_of_card_le (α := Fin (m b)) (β := {ω // g ω = b})
      (by simpa [Fintype.card_subtype] using hg b)).some
    refine ⟨fun p => (ψ p.1 p.2).1, ?_, fun p => (ψ p.1 p.2).2⟩
    rintro ⟨b, i⟩ ⟨b', i'⟩ h_place_height
    have h_place_height : ((ψ b i) : Ω) = ψ b' i' := h_place_height
    obtain rfl : b = b' := (ψ b i).2.symm.trans (by rw [h_place_height]; exact (ψ b' i').2)
    exact congrArg (Sigma.mk b) ((ψ b).injective (Subtype.ext h_place_height))
  obtain ⟨u, hu, hfu⟩ := hψ f fun b => min_le_left _ _
  obtain ⟨u', hu', h_deriv_eval_eq_one⟩ := hψ f' fun b => min_le_right _ _
  obtain ⟨g, hg⟩ := (show (Set.range u).MapsTo (Function.extend u u' id) ↑(univ : Finset Ω) from
    fun _ _ => mem_coe.2 (mem_univ _)).exists_equiv_extend_of_card_eq card_univ.symm (by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
      rw [hu.extend_apply, hu.extend_apply] at h
      rw [hu' h])
  refine ⟨g.trans (Equiv.subtypeUnivEquiv mem_univ), ?_⟩
  have he : ∀ p, f' (g (u p)) = f (u p) := fun p => by rw [hg _ ⟨p, rfl⟩, hu.extend_apply, h_deriv_eval_eq_one, hfu]
  have hM : (#(univ.filter fun ω => f' (g ω) ≠ f ω) : ℝ) + ∑ b, (m b : ℝ) ≤ Fintype.card Ω := by
    have hR : #(univ.image u) = ∑ b, m b := by
      rw [card_image_of_injective _ hu, card_univ, Fintype.card_sigma]; simp
    rw [← Nat.cast_sum, ← hR, ← Nat.cast_add, Nat.cast_le, ← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_left]; rintro ω hω hR
      obtain ⟨p, -, rfl⟩ := mem_image.1 hR; exact (mem_filter.1 hω).2 (he p)
  have hN : (Fintype.card Ω : ℝ) = ∑ b, (c f b : ℝ) := by
    rw [← Nat.cast_sum, ← card_univ, card_eq_sum_card_fiberwise fun _ _ => mem_univ (f _)]
  have log_height_bound := sum_le_sum fun b (_ : b ∈ univ) =>
    show (c f b : ℝ) - m b ≤ |(c f b : ℝ) - c f' b| by
      rw [hm, Nat.cast_min]; rcases le_total (c f b : ℝ) (c f' b) with h | h <;> simp [h, le_abs_self]
  rw [sum_sub_distrib] at log_height_bound
  simp only [prob_eq_filter_card_div_total, ← sub_div, abs_div, Nat.abs_cast, ← sum_div]
  exact div_le_div_of_nonneg_right (by simpa using (by linarith : _ ≤ ∑ b, |(c f b : ℝ) - c f' b|))
    (Nat.cast_nonneg _)

theorem entropy_continuity_epsilon_delta (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Ω α : Type} [Fintype Ω] (Y Z : Ω → α) (s : Finset α), #s ≤ n → (∀ ω, Y ω ∈ s) →
      probability_x (fun ω => Y ω ≠ Z ω) ≤ δ → conditional_entropy_finite_probability_entropy Y Z ≤ ε := by
  have hc : ContinuousAt (fun x : ℝ => Real.binEntropy x + x * Real.log n) 0 :=
    (Real.binEntropy_continuous.add (continuous_id.mul continuous_const)).continuousAt
  obtain ⟨η, hη, eta_bound⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨η / 2, half_pos hη, fun {Ω α} _ Y Z s hs hY hpr => ?_⟩
  have hq := nonneg_modular_update_probability fun ω => Y ω ≠ Z ω
  have hf := eta_bound (x := probability_x fun ω => Y ω ≠ Z ω) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hq]; linarith)
  simp only [Real.binEntropy_zero, zero_mul, add_zero, Real.dist_eq, sub_zero] at hf
  have nonvanishing_log_representation : Real.log #s ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos #s with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg n
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 hs)
  have h := fano_inequality Y Z id s hY
  simp only [id] at h
  nlinarith [le_abs_self (Real.binEntropy (probability_x fun ω => Y ω ≠ Z ω) + (probability_x fun ω => Y ω ≠ Z ω) * Real.log n),
    mul_le_mul_of_nonneg_left nonvanishing_log_representation hq]

end entropy_decomposition_determinant.approximation_probability_convergence
