import Proofs.noether_normalization_weight

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support

section section_bounds

variable {φ B : Type} [CommRing B] (u : φ → ℕ)

private def is_strictly_dominant_monomial (P : MvPolynomial φ B) (t : φ →₀ ℕ) : Prop :=
  ∀ γ ∈ (P - monomial t 1).support, weight u γ < weight u t

private lemma weight_product_bound_weighted_degree_support {P Q : MvPolynomial φ B} {m n : ℕ}
    (hP : ∀ γ ∈ P.support, weight u γ ≤ m) (hQ : ∀ γ ∈ Q.support, weight u γ < n) :
    ∀ γ ∈ (P * Q).support, weight u γ < m + n := by
  classical
  intro γ hγ
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hγ)
  rw [map_add]
  exact Nat.add_lt_add_of_le_of_lt (hP x hx) (hQ y hy)

private lemma dominant_monomial_weight_leq {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : is_strictly_dominant_monomial u P t) :
    ∀ γ ∈ P.support, weight u γ ≤ weight u t := by
  classical
  intro γ hγ
  have hγ' : γ ∈ (monomial t (1 : B) + (P - monomial t 1)).support := by simpa using hγ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ') with h1 | h1
  · rw [Finset.mem_singleton.mp (support_monomial_subset h1)]
  · exact (h γ h1).le

private lemma monomial_is_dominant (t : φ →₀ ℕ) : is_strictly_dominant_monomial u (monomial t (1 : B)) t := by
  intro γ hγ
  simp at hγ

private lemma product_of_weighted_polynomials {P Q : MvPolynomial φ B} {t s : φ →₀ ℕ} (hP : is_strictly_dominant_monomial u P t)
    (hQ : is_strictly_dominant_monomial u Q s) :
    is_strictly_dominant_monomial u (P * Q) (t + s) := by
  classical
  have hm : monomial (t + s) (1 : B) = monomial t 1 * monomial s 1 := by
    rw [monomial_mul_monomial, one_mul]
  have e : P * Q - monomial (t + s) 1 = monomial t 1 * (Q - monomial s 1) + Q *
      (P - monomial t 1) := by
    rw [hm]; ring
  intro γ hγ
  rw [e] at hγ
  rw [map_add]
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
  · exact weight_product_bound_weighted_degree_support u
      (fun δ hδ => by rw [Finset.mem_singleton.mp (support_monomial_subset hδ)]) hQ γ h
  · rw [add_comm]
    exact weight_product_bound_weighted_degree_support u (dominant_monomial_weight_leq u hQ) hP γ h

private lemma power_of_dominant_monomial {P : MvPolynomial φ B} {t : φ →₀ ℕ} (h : is_strictly_dominant_monomial u P t) (k : ℕ) :
    is_strictly_dominant_monomial u (P ^ k) (k • t) := by
  induction k with
  | zero => intro γ hγ; simp at hγ
  | succ k ih => rw [pow_succ, succ_nsmul]; exact product_of_weighted_polynomials u ih h

private lemma weight_product_of_weights (G : φ → MvPolynomial φ B) (t : φ → φ →₀ ℕ) (e : φ → ℕ) (s : Finset φ)
    (h : ∀ v, is_strictly_dominant_monomial u (G v) (t v)) : is_strictly_dominant_monomial u (∏ v ∈ s, G v ^ e v) (∑ v ∈ s, e v • t v) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro γ hγ; simp at hγ
  | insert v s boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact product_of_weighted_polynomials u (power_of_dominant_monomial u (h v) (e v)) ih

private lemma mem_submodule_of_monomial_support {S : Submodule B (MvPolynomial φ B)} {F : MvPolynomial φ B}
    (h : ∀ γ ∈ F.support, monomial γ (1 : B) ∈ S) : F ∈ S := by
  rw [F.as_sum]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  have hγ' : monomial γ (F.coeff γ) = F.coeff γ • monomial γ (1 : B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hγ']
  exact Submodule.smul_mem _ _ (h γ hγ)

end section_bounds

section Box

variable {φ B : Type} [Fintype φ] [CommRing B]

private def monomial_product_times_monomial (G : φ → MvPolynomial φ B) (e β : φ →₀ ℕ) : MvPolynomial φ B :=
  (∏ v, G v ^ e v) * monomial β 1

private def weighted_degree_shift_weighted_degree_support (a : φ → ℕ) (e β : φ →₀ ℕ) : φ →₀ ℕ :=
  ∑ v, e v • Finsupp.single v (a v) + β

private abbrev bounded_degree_pair (a : φ → ℕ) := {p : (φ →₀ ℕ) × (φ →₀ ℕ) // ∀ v, p.2 v < a v}

private lemma weighted_degree_shift_apply (a : φ → ℕ) (e β : φ →₀ ℕ) (w : φ) :
    weighted_degree_shift_weighted_degree_support a e β w = e w * a w + β w := by
  classical
  simp [weighted_degree_shift_weighted_degree_support, Finsupp.single_apply]

private lemma weighted_degree_shift_injective {a : φ → ℕ} {e β e' β' : φ →₀ ℕ} (hβ : ∀ v, β v < a v)
    (hβ' : ∀ v, β' v < a v) (h : weighted_degree_shift_weighted_degree_support a e β = weighted_degree_shift_weighted_degree_support a e' β') : e = e' ∧ β = β' := by
  have key : ∀ w, e w = e' w ∧ β w = β' w := by
    intro w
    have hw := DFunLike.congr_fun h w
    simp only [weighted_degree_shift_apply] at hw
    have h1 := hβ w
    have h2 := hβ' w
    have e_x_times_x_minus_one : e w = e' w := by
      rcases lt_trichotomy (e w) (e' w) with hl | hl | hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
      · exact hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
    refine ⟨e_x_times_x_minus_one, ?_⟩
    rw [e_x_times_x_minus_one] at hw
    omega
  exact ⟨Finsupp.ext fun w => (key w).1, Finsupp.ext fun w => (key w).2⟩

variable (u : φ → ℕ) {a : φ → ℕ} {g : ℕ} {G : φ → MvPolynomial φ B}

private lemma monomial_product_weight (hG : regular_sequence_weight_condition u a g G) (e β : φ →₀ ℕ) :
    is_strictly_dominant_monomial u (monomial_product_times_monomial G e β) (weighted_degree_shift_weighted_degree_support a e β) := by
  refine product_of_weighted_polynomials u (weight_product_of_weights u G (fun v => Finsupp.single v (a v)) e Finset.univ fun v => ?_)
    (monomial_is_dominant u β)
  intro γ hγ
  rw [← X_pow_eq_monomial] at hγ
  rw [weight_single, smul_eq_mul, (hG.2 v).1]
  exact (hG.2 v).2 γ hγ

private lemma monomial_product_succ (e β : φ →₀ ℕ) (v : φ) :
    monomial_product_times_monomial G (e + Finsupp.single v 1) β = monomial_product_times_monomial G e β * G v := by
  classical
  have boolean_component_weight : ∏ w, G w ^ (Finsupp.single v 1 : φ →₀ ℕ) w = G v := by
    rw [Finset.prod_eq_single v (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp
  simp only [monomial_product_times_monomial, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, boolean_component_weight]
  ring

private lemma monomial_product_in_span {e : φ →₀ ℕ} (he : e ≠ 0) (β : φ →₀ ℕ) :
    monomial_product_times_monomial G e β ∈ Ideal.span (Set.range G) := by
  obtain ⟨v, boolean_component_weight⟩ := DFunLike.ne_iff.mp he
  obtain ⟨c, hc⟩ : G v ∣ ∏ w, G w ^ e w :=
    (dvd_pow_self (G v) boolean_component_weight).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
  rw [monomial_product_times_monomial, hc, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨v, rfl⟩)

private lemma span_membership_from_grading (hG : regular_sequence_weight_condition u a g G) (F : MvPolynomial φ B) :
    F ∈ Submodule.span B (Set.range fun p : bounded_degree_pair a => monomial_product_times_monomial G p.1.1 p.1.2) := by
  suffices hm : ∀ n, ∀ γ : φ →₀ ℕ, weight u γ = n →
      monomial γ (1 : B) ∈ Submodule.span B
          (Set.range fun p : bounded_degree_pair a => monomial_product_times_monomial G p.1.1 p.1.2) from
    mem_submodule_of_monomial_support fun γ _ => hm _ γ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro γ w_embedding
  have ha : ∀ v, 0 < a v := fun v => Nat.pos_of_ne_zero fun h0 => by
    have := (hG.2 v).1
    rw [h0, zero_mul] at this
    exact hG.1.ne this
  let e : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v / a v
  let β : φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v % a v
  have hβ : ∀ v, β v < a v := fun v => by simpa [β] using Nat.mod_lt (γ v) (ha v)
  have htop : weighted_degree_shift_weighted_degree_support a e β = γ :=
    Finsupp.ext fun v => by simp [weighted_degree_shift_apply, e, β, Nat.div_add_mod']
  have hmem : monomial_product_times_monomial G e β ∈ Submodule.span B
      (Set.range fun p : bounded_degree_pair a => monomial_product_times_monomial G p.1.1 p.1.2) :=
    Submodule.subset_span ⟨⟨(e, β), hβ⟩, rfl⟩
  have ideal_restriction_norm_bound : monomial_product_times_monomial G e β - monomial γ 1 ∈
      Submodule.span B (Set.range fun p : bounded_degree_pair a => monomial_product_times_monomial G p.1.1 p.1.2) := by
    refine mem_submodule_of_monomial_support fun δ hδ => ?_
    have h_delta_prime_bound := monomial_product_weight u hG e β δ (by rwa [htop])
    rw [htop, w_embedding] at h_delta_prime_bound
    exact ih _ h_delta_prime_bound δ rfl
  simpa using Submodule.sub_mem _ hmem ideal_restriction_norm_bound

private lemma linear_independence_of_graded_components (hG : regular_sequence_weight_condition u a g G) :
    LinearIndependent B fun p : bounded_degree_pair a => monomial_product_times_monomial G p.1.1 p.1.2 := by
  classical
  rw [linearIndependent_iff']
  intro s c hs
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  obtain ⟨i, his, hci⟩ := kernel_nonzero
  obtain ⟨j, hj, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_max_image
    (fun i : bounded_degree_pair a => weight u (weighted_degree_shift_weighted_degree_support a i.1.1 i.1.2))
        ⟨i, Finset.mem_filter.mpr ⟨his, hci⟩⟩
  obtain ⟨hjs, hcj⟩ := Finset.mem_filter.mp hj
  have hcoeff : ∀ i : bounded_degree_pair a,
      weight u (weighted_degree_shift_weighted_degree_support a i.1.1 i.1.2) ≤ weight u (weighted_degree_shift_weighted_degree_support a j.1.1 j.1.2) →
      (monomial_product_times_monomial G i.1.1 i.1.2).coeff (weighted_degree_shift_weighted_degree_support a j.1.1 j.1.2) = if i = j then 1 else 0 := by
    intro i hi
    have ideal_restriction_norm_bound : (monomial_product_times_monomial G i.1.1 i.1.2 - monomial (weighted_degree_shift_weighted_degree_support a i.1.1 i.1.2) 1).coeff
        (weighted_degree_shift_weighted_degree_support a j.1.1 j.1.2) = 0 := by
      by_contra h0
      exact absurd hi (not_le.mpr (monomial_product_weight u hG _ _ _
          (MvPolynomial.mem_support_iff.mpr h0)))
    rw [MvPolynomial.coeff_sub, sub_eq_zero, MvPolynomial.coeff_monomial] at ideal_restriction_norm_bound
    rw [ideal_restriction_norm_bound]
    by_cases hij : i = j
    · subst hij
      simp
    · have kernel_nonzero : weighted_degree_shift_weighted_degree_support a i.1.1 i.1.2 ≠ weighted_degree_shift_weighted_degree_support a j.1.1 j.1.2 := fun heq => by
        have := weighted_degree_shift_injective i.2 j.2 heq
        exact hij (Subtype.ext (Prod.ext this.1 this.2))
      simp [hij, kernel_nonzero]
  have hc : (∑ i ∈ s, c i • monomial_product_times_monomial G i.1.1 i.1.2).coeff (weighted_degree_shift_weighted_degree_support a j.1.1 j.1.2) =
      (0 : MvPolynomial φ B).coeff (weighted_degree_shift_weighted_degree_support a j.1.1 j.1.2) := by rw [hs]
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j] at hc
  · rw [MvPolynomial.coeff_smul, hcoeff j le_rfl] at hc
    simp at hc
    exact hcj hc
  · intro i hi hij
    by_cases hci : c i = 0
    · simp [hci]
    · rw [MvPolynomial.coeff_smul, hcoeff i (hmax i (Finset.mem_filter.mpr ⟨hi, hci⟩))]
      simp [hij]
  · intro h
    exact absurd hjs h

end Box

theorem unique_reduced_form_mod_ideal_weighted_degree_support_2 : unique_reduced_form_mod_ideal_weighted_degree_support_3 := by
  intro φ B _ _ u a g G hG F
  classical
  let b : bounded_degree_pair a → MvPolynomial φ B := fun p => monomial_product_times_monomial G p.1.1 p.1.2
  let s₀ : Set (bounded_degree_pair a) := {p | p.1.1 ≠ 0}
  let I : Ideal (MvPolynomial φ B) := Ideal.span (Set.range G)
  have hdis : Disjoint (Submodule.span B (b '' s₀)) (Submodule.span B (b '' s₀ᶜ)) :=
    (linear_independence_of_graded_components u hG).disjoint_span_image disjoint_compl_right
  have hsup : ∀ F, F ∈ Submodule.span B (b '' s₀) ⊔ Submodule.span B (b '' s₀ᶜ) := by
    intro F
    have := span_membership_from_grading u hG F
    rwa [← Set.image_univ, ← Set.union_compl_self s₀, Set.image_union, Submodule.span_union] at this
  have height_product_bound_height_invariance_and_dependence : Submodule.span B (b '' s₀ᶜ) ≤ restrictSupport B {β | ∀ v, β v < a v} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    have h0 : p.1.1 = 0 := not_not.mp hp
    show monomial_product_times_monomial G p.1.1 p.1.2 ∈ _
    rw [h0]
    simp only [monomial_product_times_monomial, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one,
        one_mul]
    rw [SetLike.mem_coe, mem_restrictSupport_iff]
    intro x hx
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact p.2
  have h_span_membership_2 : ∀ R : MvPolynomial φ B, (∀ β ∈ R.support, ∀ v, β v < a v) →
      R ∈ Submodule.span B (b '' s₀ᶜ) :=
    fun R hR => mem_submodule_of_monomial_support fun γ hγ =>
      Submodule.subset_span ⟨⟨(0, γ), hR γ hγ⟩, not_not.mpr rfl, by simp [b, monomial_product_times_monomial]⟩
  have hle : ∀ x ∈ Submodule.span B (b '' s₀), x ∈ I := by
    intro x hx
    refine (Submodule.span_le (p := I.restrictScalars B)).mpr ?_ hx
    rintro _ ⟨p, hp, rfl⟩
    exact monomial_product_in_span (G := G) hp p.1.2
  have independent_on_Z : ∀ x ∈ I, x ∈ Submodule.span B (b '' s₀) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    refine Submodule.sum_mem _ fun v _ => ?_
    suffices key : ∀ y ∈ Submodule.span B (Set.range b), y * G v ∈ Submodule.span B (b '' s₀) from
      key _ (span_membership_from_grading u hG (c v))
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      refine Submodule.subset_span ⟨⟨(p.1.1 + Finsupp.single v 1, p.1.2), p.2⟩, ?_, ?_⟩
      · intro h
        have := DFunLike.congr_fun h v
        simp at this
      · exact monomial_product_succ _ _ v
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hsup F)
  refine ⟨z, ⟨fun β hβ => height_product_bound_height_invariance_and_dependence hz (Finset.mem_coe.mpr hβ), ?_⟩, ?_⟩
  · rw [← hyz, add_sub_cancel_right]
    exact hle y hy
  · rintro R ⟨hR, h_ring⟩
    have h_normalized_ratio : F - z ∈ I := by rw [← hyz, add_sub_cancel_right]; exact hle y hy
    have h₀ : R - z ∈ Submodule.span B (b '' s₀) := independent_on_Z _ (by
      have := I.sub_mem h_normalized_ratio h_ring
      rwa [sub_sub_sub_cancel_left] at this)
    have h₁ : R - z ∈ Submodule.span B (b '' s₀ᶜ) := Submodule.sub_mem _ (h_span_membership_2 R hR) hz
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdis _ h₀ h₁)

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

private lemma coeff_support_decomposition_weighted_degree_support_3 {c d : Polynomial (MvPolynomial σ K)} {i : ℕ}
    {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

private lemma weight_bound_additive_weighted_degree_support {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : nested_poly_weight_bounded w u F y) (hF' : nested_poly_weight_bounded w u F' y) : nested_poly_weight_bounded w u (F + F') y := by
  classical
  intro β i m hm
  have bound_add_diophantine_approximation_bounds_7 : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [bound_add_diophantine_approximation_bounds_7] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

private lemma weight_bound_negation {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : nested_poly_weight_bounded w u F y) : nested_poly_weight_bounded w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

private lemma weight_bound_monomial {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    nested_poly_weight_bounded w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

private def bounded_reduction_property_weighted_degree_support (w : σ → ℕ) (u a : φ → ℕ)
    (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ nested_poly_weight_bounded w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

private lemma zero_has_bounded_remainder : bounded_reduction_property_weighted_degree_support w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

private lemma bounded_reduction_property_weighted_degree_support.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : bounded_reduction_property_weighted_degree_support w u a G y F) (hF' : bounded_reduction_property_weighted_degree_support w u a G y F') :
        bounded_reduction_property_weighted_degree_support w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, h_ring, r_eq_aeval_ratio⟩ := hF
  obtain ⟨R', hR', h_prime_ring_exists, h_r'_prop⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, weight_bound_additive_weighted_degree_support r_eq_aeval_ratio h_r'_prop⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · rw [add_sub_add_comm]
    exact add_mem h_ring h_prime_ring_exists

private lemma bounded_reduction_property_weighted_degree_support.tag_negate {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : bounded_reduction_property_weighted_degree_support w u a G y F) : bounded_reduction_property_weighted_degree_support w u a G y (-F) := by
  obtain ⟨R, hR, h_ring, r_eq_aeval_ratio⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, weight_bound_negation r_eq_aeval_ratio⟩
  rw [neg_sub_neg, ← neg_sub]
  exact neg_mem h_ring

private lemma bounded_reduction_property_weighted_degree_support.bounded_reduction_property_ideal_congruence {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : bounded_reduction_property_weighted_degree_support w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) :
        bounded_reduction_property_weighted_degree_support w u a G y F := by
  obtain ⟨R, hR, h_ring, r_eq_aeval_ratio⟩ := hF'
  refine ⟨R, hR, ?_, r_eq_aeval_ratio⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h h_ring

private lemma bounded_reduction_property_finset_sum {ι : Type} (s : Finset ι)
    (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, bounded_reduction_property_weighted_degree_support w u a G y (F i)) : bounded_reduction_property_weighted_degree_support w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => bounded_reduction_property_weighted_degree_support.add) zero_has_bounded_remainder hF

private lemma bounded_reduction_property_monomial {g : ℕ} (hG : regular_sequence_weight_condition u a g G)
    (h_thousand_le : ∀ v, nested_poly_weight_bounded w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) →
          bounded_reduction_property_weighted_degree_support w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c beta_prime_bound hc
  by_cases height_product_bound_height_invariance_and_dependence : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, weight_bound_monomial hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact height_product_bound_height_invariance_and_dependence
  push Not at height_product_bound_height_invariance_and_dependence
  obtain ⟨v, boolean_component_weight⟩ := height_product_bound_height_invariance_and_dependence
  obtain ⟨hav, ideal_restriction_norm_bound⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr boolean_component_weight)).symm
  have weight_diff_eq_g : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support,
      monomial (β' + γ) (c * H.coeff γ) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum, H, mul_sub, X_pow_eq_monomial,
        monomial_mul_monomial, mul_one,
      ← hβ, sub_sub_cancel]
  have hsum : bounded_reduction_property_weighted_degree_support w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine bounded_reduction_property_finset_sum _ _ fun γ hγ => ?_
    have h_n := ideal_restriction_norm_bound γ hγ
    have kernel_nonzero : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at h_n
      exact lt_irrefl _ h_n
    have coeff_equality : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, kernel_nonzero]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← beta_prime_bound, map_add, weight_diff_eq_g]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := coeff_support_decomposition_weighted_degree_support_3 hm
    have h₁ := hc j m₁ hm₁
    have h₂ := h_thousand_le v γ k m₂ (coeff_equality ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.tag_negate.bounded_reduction_property_ideal_congruence ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

theorem multivariate_weyl_mod_p_weighted_degree_support_2 : multivariate_weyl_mod_p_weighted_degree_support_3 := by
  intro σ φ K _ _ w u a g y G F hG h_thousand_le hF
  classical
  rw [as_sum F]
  exact bounded_reduction_property_finset_sum _ _ fun β _ => bounded_reduction_property_monomial hG h_thousand_le _ β _ rfl fun i m hm =>
      hF β i m hm

end bounded_height_framework.weighted_degree_support

end

end
