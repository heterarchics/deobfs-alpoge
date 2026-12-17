module
public import Proofs.product_entropy_bounds

@[expose] public section

namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical

variable {K : Type} [Field K] [NumberField K]

namespace galois_descent_data_galois_descent_heights
variable (σ : galois_descent_data_galois_descent_heights K) (C : Finset K)

private noncomputable def mk_word (y : K × K) : Finset (K × K) :=
  (σ.A' ×ˢ C).filter fun p => p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2

private noncomputable def fiber_snd_image (y : K × K) : Finset K := (σ.mk_word C y).image Prod.snd


private lemma fiber_product_set_mem_iff {y p : K × K} :
    p ∈ σ.mk_word C y ↔ p ∈ σ.A' ×ˢ C ∧ p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2 :=
  mem_filter

private lemma mem_fiber_product_set_self {y : K × K} (hy : y ∈ σ.A' ×ˢ C) : y ∈ σ.mk_word C y :=
  (σ.fiber_product_set_mem_iff C).2 ⟨hy, rfl, σ.lam.iseqv.refl _, σ.mu.iseqv.refl _⟩

private lemma fiber_product_set_eq_of_mem {y p : K × K} (hp : p ∈ σ.mk_word C y) : σ.mk_word C p = σ.mk_word C y := by
  obtain ⟨-, h1, h2, h3⟩ := (σ.fiber_product_set_mem_iff C).1 hp
  ext z
  rw [σ.fiber_product_set_mem_iff C, σ.fiber_product_set_mem_iff C]
  constructor
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1, σ.lam.iseqv.trans h2 l, σ.mu.iseqv.trans h3 m⟩
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1.symm, σ.lam.iseqv.trans (σ.lam.iseqv.symm h2) l,
      σ.mu.iseqv.trans (σ.mu.iseqv.symm h3) m⟩

private lemma mem_fiber_product_set_symm {y p : K × K} (hy : y ∈ σ.A' ×ˢ C) (hp : p ∈ σ.mk_word C y) : y ∈ σ.mk_word C p := by
  rw [σ.fiber_product_set_eq_of_mem C hp]; exact σ.mem_fiber_product_set_self C hy

private lemma fiber_product_set_subset (y : K × K) : σ.mk_word C y ⊆ σ.A' ×ˢ C := filter_subset _ _

private lemma snd_injOn_fiber_product_set (h0 : (0 : K) ∉ C) (y : K × K) : Set.InjOn Prod.snd (σ.mk_word C y : Set (K × K)) := by
  intro p hp p' hp' e
  obtain ⟨h_map_algebra, h1, -⟩ := (σ.fiber_product_set_mem_iff C).1 hp
  obtain ⟨-, h_coeff_eq_9, -⟩ := (σ.fiber_product_set_mem_iff C).1 hp'
  have hc : p.2 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 h_map_algebra).2)
  have : p.1 = p'.1 := by
    rw [← e] at h_coeff_eq_9
    exact mul_right_cancel₀ hc (h1.trans h_coeff_eq_9.symm)
  exact Prod.ext this e

private lemma card_fiber_snd_eq_fiber (h0 : (0 : K) ∉ C) (y : K × K) : #(σ.fiber_snd_image C y) = #(σ.mk_word C y) :=
  card_image_of_injOn (σ.snd_injOn_fiber_product_set C h0 y)

private lemma sum_fiber_snd_image_eq_fiber (h0 : (0 : K) ∉ C) (y : K × K) (g : K → ℝ) :
    ∑ c ∈ σ.fiber_snd_image C y, g c = ∑ p ∈ σ.mk_word C y, g p.2 :=
  sum_image (σ.snd_injOn_fiber_product_set C h0 y)

private lemma fiber_snd_image_eq_of_mem {y p : K × K} (hp : p ∈ σ.mk_word C y) : σ.fiber_snd_image C p = σ.fiber_snd_image C y := by
  rw [fiber_snd_image, fiber_snd_image, σ.fiber_product_set_eq_of_mem C hp]

private lemma mem_fiber_snd_image_imp {y : K × K} {c : K} (hc : c ∈ σ.fiber_snd_image C y) : c ∈ C ∧ σ.mu.r y.2 c := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
  obtain ⟨h_map_algebra, -, -, h⟩ := (σ.fiber_product_set_mem_iff C).1 hp
  exact ⟨(mem_product.1 h_map_algebra).2, h⟩

private lemma avg_fiber_product_set_eq_sum (h : K × K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.mk_word C y, h p) / #(σ.mk_word C y) = ∑ y ∈ σ.A' ×ˢ C, h y := by
  calc ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.mk_word C y, h p) / #(σ.mk_word C y)
      = ∑ y ∈ σ.A' ×ˢ C, ∑ p ∈ σ.A' ×ˢ C, if p ∈ σ.mk_word C y then h p / #(σ.mk_word C p) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_div, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (σ.fiber_product_set_subset C y)]
        exact sum_congr rfl fun p hp => by rw [σ.fiber_product_set_eq_of_mem C hp]
    _ = ∑ p ∈ σ.A' ×ˢ C, ∑ y ∈ σ.A' ×ˢ C, if y ∈ σ.mk_word C p then h p / #(σ.mk_word C p) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun p hp => sum_congr rfl fun y hy => ?_
        by_cases hpy : p ∈ σ.mk_word C y
        · simp only [hpy, σ.mem_fiber_product_set_symm C hy hpy, ↓reduceIte]
        · have hyp : y ∉ σ.mk_word C p := fun h => hpy (σ.mem_fiber_product_set_symm C hp h)
          simp only [hpy, hyp, ↓reduceIte]
    _ = ∑ p ∈ σ.A' ×ˢ C, h p := by
        refine sum_congr rfl fun p hp => ?_
        rw [← sum_filter, sum_const, filter_mem_eq_inter, inter_eq_right.2 (σ.fiber_product_set_subset C p), nsmul_eq_mul]
        have : (0 : ℝ) < #(σ.mk_word C p) := by exact_mod_cast card_pos.2 ⟨p, σ.mem_fiber_product_set_self C hp⟩
        field_simp

private lemma avg_fiber_snd_image_eq_sum (h0 : (0 : K) ∉ C) (G : Finset K → K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ c ∈ σ.fiber_snd_image C y, G (σ.fiber_snd_image C y) c) / #(σ.fiber_snd_image C y) =
      ∑ y ∈ σ.A' ×ˢ C, G (σ.fiber_snd_image C y) y.2 := by
  rw [← σ.avg_fiber_product_set_eq_sum C (fun p => G (σ.fiber_snd_image C p) p.2)]
  refine sum_congr rfl fun y _ => ?_
  rw [σ.sum_fiber_snd_image_eq_fiber C h0, σ.card_fiber_snd_eq_fiber C h0]
  congr 1
  exact sum_congr rfl fun p hp => by rw [σ.fiber_snd_image_eq_of_mem C hp]

private lemma sum_triple_product_factor (B : Finset K) (F : K → K → ℝ) :
    ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, F ω.1 ω.2.2 = #B * ∑ y ∈ σ.A' ×ˢ C, F y.1 y.2 := by
  rw [sum_product, sum_product, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  simp only [sum_const, nsmul_eq_mul]

private lemma triple_product_fiber_iff {B : Finset K} {ω omega_singleton : K × K × K} (hω : ω ∈ σ.A' ×ˢ B ×ˢ C) :
    σ.sigma_triple_map ω = σ.sigma_triple_map omega_singleton ↔ (ω.1, ω.2.2) ∈ σ.mk_word C (omega_singleton.1, omega_singleton.2.2) := by
  rw [σ.fiber_product_set_mem_iff C]
  obtain ⟨ha, hbc⟩ := mem_product.1 hω
  have hc := (mem_product.1 hbc).2
  simp only [galois_descent_data_galois_descent_heights.sigma_triple_map, Prod.mk.injEq, Quotient.eq]
  constructor
  · rintro ⟨e, l, m⟩
    exact ⟨mem_product.2 ⟨ha, hc⟩, e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩
  · rintro ⟨-, e, l, m⟩
    exact ⟨e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩

private lemma average_over_product_equals_mean {B : Finset K} (hB : B.Nonempty) (f : K → K → ℝ) :
    (σ.C_measure_equals B C).expected_value (fun ω => f ω.1 ω.2.2) = (∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / #(σ.A' ×ˢ C) := by
  have hb : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  show ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, 1 / (#(σ.A' ×ˢ B ×ˢ C) : ℝ) * f ω.1 ω.2.2 = _
  rw [← mul_sum, σ.sum_triple_product_factor C B f, card_product, card_product, card_product]
  push_cast
  calc 1 / ((#σ.A' : ℝ) * (#B * #C)) * (#B * ∑ y ∈ σ.A' ×ˢ C, f y.1 y.2)
      = #B * (((#B : ℕ) : ℝ)⁻¹ * ((∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / (#σ.A' * #C))) := by ring
    _ = _ := by rw [mul_inv_cancel_left₀ hb]

private lemma average_of_filtered_count_ratio {B : Finset K} (hB : B.Nonempty) (h0 : (0 : K) ∉ C) (E : K → K → K → Prop) :
    ((σ.C_measure_equals B C).indicator_embed σ.sigma_triple_map).measure_of_event (fun p => E p.1.1 p.1.2.2 p.2.2.2) =
      (∑ y ∈ σ.A' ×ˢ C, (#((σ.fiber_snd_image C y).filter (E y.1 y.2)) : ℝ) / #(σ.fiber_snd_image C y)) / #(σ.A' ×ˢ C) := by
  set X := σ.A' ×ˢ B ×ˢ C with hX
  set Y := σ.A' ×ˢ C with hY
  have hb : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hXY : (#X : ℝ) = #B * #Y := by simp only [hX, hY, card_product]; push_cast; ring
  have hpr : ∀ omega_singleton ∈ X, (σ.C_measure_equals B C).measure_of_event (fun ω => σ.sigma_triple_map ω = σ.sigma_triple_map omega_singleton) =
      #B * #(σ.mk_word C (omega_singleton.1, omega_singleton.2.2)) / #X := by
    intro omega_singleton _
    rw [finitely_supported_weighted_measure.measure_of_event, sum_filter]
    refine Eq.trans (b := ∑ ω ∈ X, if (ω.1, ω.2.2) ∈ σ.mk_word C (omega_singleton.1, omega_singleton.2.2) then 1 / (#X : ℝ) else 0)
      (sum_congr rfl fun ω hω => ?_) ?_
    · by_cases h : (ω.1, ω.2.2) ∈ σ.mk_word C (omega_singleton.1, omega_singleton.2.2) <;> simp [h, σ.triple_product_fiber_iff C hω, galois_descent_data_galois_descent_heights.C_measure_equals, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, hX]
    rw [σ.sum_triple_product_factor C B (fun a c => if (a, c) ∈ σ.mk_word C (omega_singleton.1, omega_singleton.2.2) then 1 / (#X : ℝ) else 0)]
    rw [sum_ite_mem, inter_eq_right.2 (σ.fiber_product_set_subset C _), sum_const, nsmul_eq_mul]
    ring
  rw [finitely_supported_weighted_measure.measure_of_event, sum_filter]
  have hsupp : ((σ.C_measure_equals B C).indicator_embed σ.sigma_triple_map).supp = (X ×ˢ X).filter (fun p => σ.sigma_triple_map p.1 = σ.sigma_triple_map p.2) := by
    ext p; simp [finitely_supported_weighted_measure.indicator_embed, galois_descent_data_galois_descent_heights.C_measure_equals, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, hX]
  rw [hsupp, sum_filter, sum_product]
  refine Eq.trans (b := ∑ ω ∈ X, (#((σ.fiber_snd_image C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) : ℝ) /
    #(σ.fiber_snd_image C (ω.1, ω.2.2)) / #Y / #B) (sum_congr rfl fun ω hω => ?_) ?_
  · set v : ℝ := 1 / (#X : ℝ) * (1 / #X) / (#B * #(σ.mk_word C (ω.1, ω.2.2)) / #X) with boolean_component_weight
    have hy : (ω.1, ω.2.2) ∈ Y :=
      mem_product.2 ⟨(mem_product.1 hω).1, (mem_product.1 (mem_product.1 hω).2).2⟩
    have hcpos : (0 : ℝ) < #(σ.mk_word C (ω.1, ω.2.2)) := by
      exact_mod_cast (card_pos.2 ⟨_, σ.mem_fiber_product_set_self C hy⟩)
    refine Eq.trans (b := ∑ ω' ∈ X, if (ω'.1, ω'.2.2) ∈ σ.mk_word C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 ω'.2.2 then v else 0)
      (sum_congr rfl fun ω' h_omega_ge_half => ?_) ?_
    · have hw : ((σ.C_measure_equals B C).indicator_embed σ.sigma_triple_map).w (ω, ω') = v := by
        show (σ.C_measure_equals B C).w ω * (σ.C_measure_equals B C).w ω' / (σ.C_measure_equals B C).measure_of_event (fun x => σ.sigma_triple_map x = σ.sigma_triple_map ω) = v
        rw [hpr ω hω]; rfl
      have e1 : σ.sigma_triple_map ω = σ.sigma_triple_map ω' ↔ (ω'.1, ω'.2.2) ∈ σ.mk_word C (ω.1, ω.2.2) := eq_comm.trans (σ.triple_product_fiber_iff C h_omega_ge_half)
      by_cases h1 : (ω'.1, ω'.2.2) ∈ σ.mk_word C (ω.1, ω.2.2) <;> by_cases h2 : E ω.1 ω.2.2 ω'.2.2 <;>
        simp [h1, h2, hw, e1]
    rw [σ.sum_triple_product_factor C B (fun a c => if (a, c) ∈ σ.mk_word C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 c then v else 0)]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hf : Y.filter (fun y => y ∈ σ.mk_word C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 y.2) =
        (σ.mk_word C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2) := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨σ.fiber_product_set_subset C _ h.1, h.1, h.2⟩⟩
    have hvf : #((σ.fiber_snd_image C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) =
        #((σ.mk_word C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2)) := by
      rw [galois_descent_data_galois_descent_heights.fiber_snd_image, filter_image]
      exact card_image_of_injOn ((σ.snd_injOn_fiber_product_set C h0 _).mono (by intro p hp; exact (mem_filter.1 hp).1))
    rw [hf, hvf, σ.card_fiber_snd_eq_fiber C h0, boolean_component_weight, hXY]
    field_simp
  rw [σ.sum_triple_product_factor C B (fun a c => (#((σ.fiber_snd_image C (a, c)).filter (E a c)) : ℝ) / #(σ.fiber_snd_image C (a, c)) / #Y / #B)]
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  field_simp

private lemma product_cardinality_bound {B : Finset K} (hB : B.Nonempty) {κ : ℝ} (hκ : κ ≤ 1 / 2) {R₀ : ℕ}
    (ht_result : (#(σ.option_condition B C R₀) : ℝ) < κ / 2 * #σ.A') :
    (#(σ.A' ×ˢ C) : ℝ) ≤ 4 * #((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.mk_word C y)) := by
  have b_pos_x : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have key : ∀ a ∈ σ.A', (#(C.filter fun c => #(σ.mk_word C (a, c)) < R₀) : ℝ) ≤
      #C / 2 + (if a ∈ σ.option_condition B C R₀ then (#C : ℝ) / 2 else 0) := by
    intro a ha
    by_cases hb : a ∈ σ.option_condition B C R₀
    · simp only [hb, ↓reduceIte]
      have : (#(C.filter fun c => #(σ.mk_word C (a, c)) < R₀) : ℝ) ≤ #C := by
        exact_mod_cast card_filter_le _ _
      linarith
    · simp only [hb, ↓reduceIte]
      have hnb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.fiber_count_sigma_approximation_and_partition C a p.2 < R₀)) :=
        fun h => hb (mem_filter.2 ⟨ha, h⟩)
      have e2 : #((B ×ˢ C).filter fun p => σ.fiber_count_sigma_approximation_and_partition C a p.2 < R₀) =
          #B * #(C.filter fun c => σ.fiber_count_sigma_approximation_and_partition C a c < R₀) := by
        rw [card_filter, sum_product, card_filter]; simp
      rw [e2] at hnb
      have h2 : (2 * (#B * #(C.filter fun c => σ.fiber_count_sigma_approximation_and_partition C a c < R₀)) : ℝ) < #B * #C := by
        exact_mod_cast not_le.1 hnb
      have e : #(C.filter fun c => #(σ.mk_word C (a, c)) < R₀) = #(C.filter fun c => σ.fiber_count_sigma_approximation_and_partition C a c < R₀) := rfl
      rw [e]
      nlinarith
  have pow_le_house_pow : #((σ.A' ×ˢ C).filter fun y => #(σ.mk_word C y) < R₀) =
      ∑ a ∈ σ.A', #(C.filter fun c => #(σ.mk_word C (a, c)) < R₀) := by
    simp only [card_filter]
    rw [sum_product]
  have hsum : (#((σ.A' ×ˢ C).filter fun y => #(σ.mk_word C y) < R₀) : ℝ) ≤
      #σ.A' * #C / 2 + #(σ.option_condition B C R₀) * #C / 2 := by
    rw [pow_le_house_pow, Nat.cast_sum]
    refine (sum_le_sum key).trans (le_of_eq ?_)
    have hsub : σ.option_condition B C R₀ ⊆ σ.A' := filter_subset _ _
    rw [sum_add_distrib, sum_ite_mem, inter_eq_right.2 hsub]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have h_sum_bound_11 := card_filter_add_card_filter_not (s := σ.A' ×ˢ C) (fun y => R₀ ≤ #(σ.mk_word C y))
  simp_rw [not_le] at h_sum_bound_11
  have h_weighted_bound_2 : (#((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.mk_word C y)) : ℝ) +
      #((σ.A' ×ˢ C).filter fun y => #(σ.mk_word C y) < R₀) = #σ.A' * #C := by
    rw [← Nat.cast_mul, ← card_product]; exact_mod_cast h_sum_bound_11
  rw [card_product, Nat.cast_mul]
  have hC : (0 : ℝ) ≤ #C := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ #σ.A' := Nat.cast_nonneg _
  nlinarith

end galois_descent_data_galois_descent_heights

private noncomputable def choose_element (Γ : Finset K) : K := if h : Γ.Nonempty then h.choose else 0

omit [NumberField K] in
private lemma choose_element_mem_entropy_axioms_and_sumset_bounds_3 {Γ : Finset K} (h : Γ.Nonempty) : choose_element Γ ∈ Γ := by
  simp only [choose_element, h, ↓reduceDIte]
  exact h.choose_spec

omit [Field K] [NumberField K] in
private lemma product_filter_cardinality_sum (Γ : Finset K) (r : K → K → Prop) :
    (#((Γ ×ˢ Γ).filter fun p => r p.1 p.2) : ℝ) = ∑ c ∈ Γ, (#(Γ.filter (r c)) : ℝ) := by
  rw [card_filter, sum_product]
  push_cast
  simp only [card_filter]
  push_cast
  rfl

omit [NumberField K] in
private lemma related_elements_valuation_bound {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : (log_height_setoid K).r c c')
    (w : InfinitePlace K) : w c < 2 * w c' := by
  have e : ⌊Real.logb 2 (w c)⌋ = ⌊Real.logb 2 (w c')⌋ := congrFun h w
  have p : 0 < w c := w.pos_iff.2 hc
  have p' : 0 < w c' := w.pos_iff.2 hc'
  have h1 : Real.logb 2 (w c) < (⌊Real.logb 2 (w c')⌋ : ℝ) + 1 := e ▸ Int.lt_floor_add_one _
  have h2 : (⌊Real.logb 2 (w c')⌋ : ℝ) ≤ Real.logb 2 (w c') := Int.floor_le _
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) p] at h1
  rw [Real.le_logb_iff_rpow_le (by norm_num) p'] at h2
  rw [Real.rpow_add (by norm_num), Real.rpow_one] at h1
  linarith

theorem height_one_spectrum_weighted_condition_result : implies_entropy_axioms_and_sumset_bounds := by
  intro ε κ κ₁ K₁ κ₃ R₀ K _ _ P A B C σ hκ h_softplus_cont_diff hR₀ hB hC h_bound_37 h_log_nonneg_15 hP h_mu_bound_2 hst eval2_homogeneous_scaling_compatible_embedding_lifting
  obtain ⟨complex_sign_to_zmod2, -, ht_result, -⟩ := hst
  choose! Δ m eval2_homogeneous_scaling_compatible_embedding_lifting using eval2_homogeneous_scaling_compatible_embedding_lifting
  have h_second_11 : (σ.A' ×ˢ C).Nonempty := complex_sign_to_zmod2.2.1.product hC
  have h_dot_product_pos : (0 : ℝ) < #(σ.A' ×ˢ C) := by exact_mod_cast h_second_11.card_pos
  have key : ∀ F : Finset K → ℝ, ∑ Γ ∈ (σ.A' ×ˢ C).image (σ.fiber_snd_image C),
      (#((σ.A' ×ˢ C).filter fun y => σ.fiber_snd_image C y = Γ) : ℝ) / #(σ.A' ×ˢ C) * F Γ =
      (∑ y ∈ σ.A' ×ˢ C, F (σ.fiber_snd_image C y)) / #(σ.A' ×ˢ C) := by
    intro F
    rw [sum_comp F (σ.fiber_snd_image C), sum_div]
    refine sum_congr rfl fun Γ _ => ?_
    rw [nsmul_eq_mul]
    ring
  have kernel_nonzero : ∀ y ∈ σ.A' ×ˢ C, (σ.fiber_snd_image C y).Nonempty := fun y hy =>
    ⟨y.2, mem_image_of_mem _ (σ.mem_fiber_product_set_self C hy)⟩
  refine ⟨(σ.A' ×ˢ C).image (σ.fiber_snd_image C), fun Γ => #((σ.A' ×ˢ C).filter fun y => σ.fiber_snd_image C y = Γ) / #(σ.A' ×ˢ C),
    σ.sigma_bad_spectrum_filter P C, Δ, fun q Γ => m q (choose_element Γ), ?_, fun Γ => by positivity, ?_, ?_, ?_, ?_⟩
  · intro Γ hΓ
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    exact ⟨kernel_nonzero y hy, fun h => h_log_nonneg_15 (σ.mem_fiber_snd_image_imp C h).1⟩
  · have e := key fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at e
    rw [e]
    field_simp
  · intro Γ hΓ c hc c' hc'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    obtain ⟨h_witness_71, h1⟩ := σ.mem_fiber_snd_image_imp C hc
    obtain ⟨fiber_snd_image_2, h2⟩ := σ.mem_fiber_snd_image_imp C hc'
    have hr : σ.mu.r c c' := σ.mu.iseqv.trans (σ.mu.iseqv.symm h1) h2
    refine ⟨fun q hq => ?_, related_elements_valuation_bound (ne_of_mem_of_not_mem h_witness_71 h_log_nonneg_15) (ne_of_mem_of_not_mem fiber_snd_image_2 h_log_nonneg_15)
      (h_mu_bound_2 hr)⟩
    by_cases neg_j_tau_product : q ∈ P
    · simp only [galois_descent_data_galois_descent_heights.sigma_bad_spectrum_filter, mem_filter, not_and, not_or, not_not] at hq
      exact (hq neg_j_tau_product).2 c h_witness_71 c' fiber_snd_image_2 hr
    · rw [hP q neg_j_tau_product c (mem_union_right _ h_witness_71), hP q neg_j_tau_product c' (mem_union_right _ fiber_snd_image_2)]
  · rw [sum_filter]
    have e := key fun Γ => if R₀ ≤ #Γ then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at e
    rw [e, sum_boole, le_div_iff₀ h_dot_product_pos]
    have h4 := σ.product_cardinality_bound C hB h_softplus_cont_diff ht_result
    have : ((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.fiber_snd_image C y)) =
        (σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.mk_word C y) :=
      filter_congr fun y _ => by rw [σ.card_fiber_snd_eq_fiber C h_log_nonneg_15]
    rw [this]
    linarith
  · intro q hq
    obtain ⟨⟨hΔ, hm, exp_nilpotent_intertiner, -⟩, h_indexed_bound⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting q hq
    refine ⟨hΔ, ?_, ?_⟩
    · have e := key fun Γ => (∑ c ∈ Γ, |(valuation_log_val q c : ℝ) - m q (choose_element Γ)|) / #Γ
      simp only [mul_div_assoc]
      rw [e, σ.avg_fiber_snd_image_eq_sum C h_log_nonneg_15 fun Γ c => |(valuation_log_val q c : ℝ) - m q (choose_element Γ)|]
      rw [σ.average_over_product_equals_mean C hB fun _ c => |(valuation_log_val q c : ℝ) - m q c|] at exp_nilpotent_intertiner
      refine le_trans (le_of_eq ?_) exp_nilpotent_intertiner
      congr 1
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨h_map_algebra, h1⟩ := σ.mem_fiber_snd_image_imp C (choose_element_mem_entropy_axioms_and_sumset_bounds_3 (kernel_nonzero y hy))
      rw [← hm _ (mem_product.1 hy).2 _ h_map_algebra h1]
    · rw [sum_filter]
      have e := key fun Γ => if R₀ ≤ #Γ then
        (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuation_log_val q (p.2 / p.1 - 1)) : ℝ) / (#Γ : ℝ) ^ 2 else 0
      simp only [mul_ite, mul_zero, ← mul_div_assoc] at e
      rw [e]
      refine h_indexed_bound.trans (le_of_eq ?_)
      rw [galois_descent_data_galois_descent_heights.sigma_separation_measure, σ.average_of_filtered_count_ratio C hB h_log_nonneg_15 fun a c c' =>
        R₀ ≤ σ.fiber_count_sigma_approximation_and_partition C a c ∧ (c = c' ∨ (Δ q : ℤ) ≤ 3 * valuation_log_val q (c' / c - 1))]
      congr 1
      let G : Finset K → K → ℝ := fun Γ c =>
        if R₀ ≤ #Γ then (#(Γ.filter fun c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * valuation_log_val q (c' / c - 1)) : ℝ) / #Γ else 0
      refine Eq.trans (b := ∑ y ∈ σ.A' ×ˢ C, G (σ.fiber_snd_image C y) y.2) (sum_congr rfl fun y _ => ?_)
        (Eq.trans (σ.avg_fiber_snd_image_eq_sum C h_log_nonneg_15 G).symm (sum_congr rfl fun y _ => ?_))
      · have hrx : σ.fiber_count_sigma_approximation_and_partition C y.1 y.2 = #(σ.fiber_snd_image C y) := (σ.card_fiber_snd_eq_fiber C h_log_nonneg_15 y).symm
        simp only [G, hrx]
        split_ifs with h
        · simp only [h, true_and]
        · simp [h]
      · simp only [G]
        split_ifs with h
        · have hc := product_filter_cardinality_sum (σ.fiber_snd_image C y) fun c c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * valuation_log_val q (c' / c - 1)
          beta_reduce at hc
          rw [← sum_div, div_div, ← sq]
          congr 1
          convert hc.symm
        · simp

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
