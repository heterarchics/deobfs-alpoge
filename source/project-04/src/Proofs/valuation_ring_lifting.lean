import Proofs.ball_containment_height_bounds

noncomputable section

namespace bounded_height_framework.transcendence_height_bounds

open MvPolynomial V.algebraic_independence_bounding height_bound_conjectures_2 height_bound_conjectures_2.Cone height_bound_conjectures_2.reduction_axioms

namespace valuation_ring_intermediate_field

variable {M : ℕ} (X : transcendence_data_transcendence_height_bounds_2 M)

abbrev over_of_apply : transcendence_cone_data X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := X.dual
  fg := X.top ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range _)

abbrev invert_coordinate {r : ℕ} (t : Fin r → X.K) (a : X.K) : noether_normalization_data (over_of_apply X) := ⟨over_of_apply X, RingHom.id _, rfl, r, t, a⟩

theorem discriminant_eq (u : Fin X.n → X.K) : multiplicity_limsup X.D u = X.max_det_abs u := (Matrix.det_transpose _).symm

theorem subtype_mem_iff_exists_witness {K : Type} [Field K] (O : ValuationSubring K) {c v f : K} (m : ℕ) (fatou_component : v ^ m ≠ 0) :
    f / (c * v ^ m) ∈ O ↔ O.valuation (f / c) ≤ O.valuation v ^ m := by
  rw [← O.valuation_le_one_iff, ← div_div, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 fatou_component)), map_pow]

theorem aeval_t_in_adjoin_t {K σ : Type} [Field K] (O : ValuationSubring K) {t : σ → K} (ht : ∀ i, t i ∈ O)
    (P : MvPolynomial σ ℤ) : aeval t P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (ht i)

theorem inverse_in_valuation_ring_iff_unit {K : Type} [Field K] (O : ValuationSubring K) {a : K} (h₀ : a ≠ 0) (h : a ∈ O) :
    a⁻¹ ∈ O ↔ O.valuation a = 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h₀))]
  exact ⟨le_antisymm ((O.valuation_le_one_iff a).2 h), Eq.ge⟩

end valuation_ring_intermediate_field

open valuation_ring_intermediate_field in
theorem lifting_implies_power_lifting_transcendence_height_bounds_2_2 : valuation_ring_intermediate_field := by
  intro G G' hL f_is_additive small g M r N m k B e p X q hd hX hm ne hq sec
  have hG := hL.1
  have two : g + 2 ≤ G^[1] g := hG.grows_at_least_b_plus_two g
  have hM := hd.1
  have hn := X.pair_size_bound
  have zero : ∀ i m' k' L (q' : X.K), 0 < L → aeval X.x (p i) = 0 → X.bounded_degree_polynomial_family B m' k' (aeval X.x (p i) ^ L * q') :=
    fun i m' k' L q' L₀ h O b a c d => (sec i O b a c d).imp fun u hu =>
      ⟨hu.1, by rw [h, zero_pow L₀.ne', zero_mul, zero_div]; exact zero_mem _, hu.2.2⟩
  by_cases all : ∀ i, aeval X.x (p i) = 0
  · exact ⟨1, 1, one_pos, hL.le (le_trans (by omega) two) (by norm_num), one_ne_zero,
      X.one ▸ evaluation_divisibility_monotone (hL.le (i := 0) le_rfl (by norm_num)) (hX 0), fun i => zero i _ _ 1 1 one_pos (all i)⟩
  obtain ⟨i₀, hi₀⟩ := not_forall.1 all
  have one : X.x 0 ≠ 0 := X.one ▸ one_ne_zero
  let t : Fin (M + 1) → Fin (M + 1) → X.K := fun b i => X.x i / X.x b
  let a : Fin (M + 1) → Fin N → X.K := fun b i => aeval X.x (p i) / X.x b ^ (k + 1)
  let t' : Fin (M + 1) → Fin r → Fin (M + 2) → X.K := fun b l => Fin.cons (aeval (t b) (B l))⁻¹ (t b)
  let reg : Set (noether_normalization_data (over_of_apply X)) :=
    {C | ∃ b i l, X.x b ≠ 0 ∧ aeval X.x (p i) ≠ 0 ∧ aeval (t b) (B l) ≠ 0 ∧ C = invert_coordinate X (t' b l) (a b i)}
  let regular_add_scalar : Set (noether_normalization_data (over_of_apply X)) := {C | ∃ b i, X.x b ≠ 0 ∧ aeval X.x (p i) ≠ 0 ∧ C = invert_coordinate X (t b) (a b i)}
  let P : cone_cover_data X.n :=
    { B := over_of_apply X, N := M + 1, y := X.x, m := m, log := reg ∪ regular_add_scalar, reg := reg, one := ⟨0, X.one⟩
      basis := fun l => ⟨X.T l, rfl⟩, sub := Set.subset_union_left
      nonempty := by
        obtain ⟨l, hl⟩ := ne
        exact ⟨_, 0, i₀, l, one, hi₀, by simpa [t, X.one] using hl, rfl⟩
      ne := by
        rintro _ (⟨b, i, l, hb, hi, -, rfl⟩ | ⟨b, i, hb, hi, rfl⟩) <;> exact div_ne_zero hi (pow_ne_zero _ hb)
      cover := fun O hO => by
        obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (X.x b)
        have pos : 0 < O.valuation (X.x b) := (zero_lt_iff.2 ((map_ne_zero _).2 one)).trans_le (hb 0)
        refine ⟨_, .inr ⟨b, i₀, (map_ne_zero _).1 pos.ne', hi₀, rfl⟩, O, ⟨hO, fun i => ?_⟩, rfl⟩
        rw [← O.valuation_le_one_iff]
        exact (map_div₀ _ _ _).trans_le ((div_le_one₀ pos).2 (hb i)) }
  have x₁ : ∀ b, bounded_dependence_with_constant (G^[1] g) X.cone_mk.y (X.x b) := hX.mono (by omega)
  have step : ∀ i, G (G^[i] g) ≤ G^[i + 1] g := fun i => hG.iterate_bound_apply_g le_rfl
  have sigma_tendsto_at_top : g + 2 ≤ G^[4] g := hG.up two (by norm_num)
  have st : ∀ b, X.x b ≠ 0 → ∀ i, bounded_dependence_with_constant (G^[2] g) X.cone_mk.y (t b i) := fun b hb i => evaluation_divisibility_monotone (step 1)
    ((f_is_additive.2.1 X.cone_mk _ _).1 X.x _ x₁ ⟨MvPolynomial.X i, MvPolynomial.X b, poly_degree_monotone_algebraic_independence_bounding (by omega) (poly_variable_degree_bound _),
      poly_degree_monotone_algebraic_independence_bounding (by omega) (poly_variable_degree_bound _), by simpa using hb, by simp [t, mul_div_cancel₀, hb]⟩)
  have sum_derivations_apply_distributes : ∀ b, X.x b ≠ 0 → ∀ i, bounded_dependence_with_constant (G^[4] g) X.cone_mk.y (a b i) := fun b hb i =>
    evaluation_divisibility_monotone (hG.up (step 1) (by norm_num)) ((f_is_additive.2.1 X.cone_mk _ _).1 X.x _ x₁ ⟨p i, MvPolynomial.X b ^ (k + 1),
      poly_degree_monotone_algebraic_independence_bounding (by omega) (hd.2.2 i), poly_degree_monotone_algebraic_independence_bounding (by omega) (height_pow_algebraic_independence_bounding (poly_variable_degree_bound _) _), by simpa using hb,
      by simp [a, mul_div_cancel₀, hb]⟩)
  have st' : ∀ b, X.x b ≠ 0 → ∀ l i, bounded_dependence_with_constant (G^[4] g) X.cone_mk.y (t' b l i) := fun b hb l => by
    have h := evaluation_divisibility_monotone (step 2) ((f_is_additive.2.1 X.cone_mk _ _).1 (t b) (aeval (t b) (B l)) (st b hb)
      ⟨B l, 1, poly_degree_monotone_algebraic_independence_bounding (hG.le_iterate_self 2 g) (hd.2.1 l).2, constant_one_genericity, by simp, by simp⟩)
    exact Fin.cases (evaluation_divisibility_monotone (step 3) (f_is_additive.1 X.cone_mk _ _ _ h h).2.2.2.1)
      fun i => evaluation_divisibility_monotone (hG.up le_rfl (by norm_num)) (st b hb i)
  have y_bound_implies_integral : has_rational_expansion (G^[4] g) (X.x ∘ X.T) := ⟨X.basis.1, by omega, M + 1, by omega, X.x, hX.mono (by omega), X.top⟩
  have size : P.size_bound_class (G^[4] g) := by
    refine ⟨y_bound_implies_integral, ⟨show M + 1 ≤ _ by omega, hX.mono (by omega)⟩, show m ≤ _ by omega, ?_⟩
    rintro _ (⟨b, i, l, hb, -, -, rfl⟩ | ⟨b, i, hb, -, rfl⟩)
    · exact ⟨y_bound_implies_integral, ⟨show M + 2 ≤ _ by omega, st' b hb l⟩, sum_derivations_apply_distributes b hb i⟩
    · exact ⟨y_bound_implies_integral, ⟨show M + 1 ≤ _ by omega, fun c => evaluation_divisibility_monotone (hG.up le_rfl (by norm_num)) (st b hb c)⟩,
        sum_derivations_apply_distributes b hb i⟩
  have le : ∀ c b i (O : ValuationSubring X.K) u, X.x b ≠ 0 → t b c ∈ O → X.max_det_abs u ≠ 0 →
      aeval X.x (p i) * q / (X.x b ^ k * X.max_det_abs u ^ m) ∈ O → (over_of_apply X).Le O (m * 1) (a b i ^ 1 * (X.x c * q)) u := by
    intro c b i O u hb hc hu h
    have e : a b i ^ 1 * (X.x c * q) = t b c * (aeval X.x (p i) * q / X.x b ^ k) := by
      simp only [a, t]
      field_simp
      ring
    rw [transcendence_cone_data.Le, e, map_mul, mul_one, discriminant_eq]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)).trans ((subtype_mem_iff_exists_witness O m (pow_ne_zero _ hu)).1 h)
  obtain ⟨L, q', L₀, L₁, hq', hs, log, regular⟩ := small _ _ P q size hq fun c => by
    constructor
    · rintro _ (⟨b, i, l, hb, -, -, rfl⟩ | ⟨b, i, hb, -, rfl⟩) O hO ht
      · exact (sec i O b hO hb fun j => ht.2 j.succ).imp fun u hu => le c b i O u hb (ht.2 c.succ) hu.1 hu.2.1
      · exact (sec i O b hO hb ht.2).imp fun u hu => le c b i O u hb (ht.2 c) hu.1 hu.2.1
    · rintro _ ⟨b, i, l, hb, -, hl, rfl⟩ O hO ht
      have mem : ∀ j, t b j ∈ O := fun j => ht.2 j.succ
      have inv : (aeval (t b) (B l))⁻¹ ∈ O := ht.2 0
      exact (sec i O b hO hb mem).imp fun u hu =>
        ⟨hu.2.2 ⟨l, (inverse_in_valuation_ring_iff_unit O hl (aeval_t_in_adjoin_t O mem (B l))).1 inv⟩, le c b i O u hb (mem c) hu.1 hu.2.1⟩
  have ack5_lower_bound : G (G^[4] g) ≤ G' g := hL.le (step 4) (by norm_num)
  refine ⟨L, q', L₀, L₁.trans ack5_lower_bound, hq', evaluation_divisibility_monotone ack5_lower_bound hs, fun i => ?_⟩
  by_cases hi : aeval X.x (p i) = 0
  · exact zero i _ _ L q' L₀ hi
  intro O b hO hb ht
  obtain ⟨u, units, hu⟩ : ∃ u : Fin X.n → X.K, ((∃ j, O.valuation (aeval (t b) (B j)) = 1) → ∀ l, O.valuation (u l) = 1) ∧
      O.valuation (a b i ^ L * q') ≤ O.valuation (multiplicity_limsup X.D u) ^ (m * L) := by
    by_cases h : ∃ j, O.valuation (aeval (t b) (B j)) = 1
    · obtain ⟨l, hl⟩ := h
      have l₀ : aeval (t b) (B l) ≠ 0 := fun h => by simp [h] at hl
      exact (regular _ ⟨b, i, l, hb, hi, l₀, rfl⟩ O hO
        ⟨hO.1, Fin.cases ((inverse_in_valuation_ring_iff_unit O l₀ (aeval_t_in_adjoin_t O (t := t b) ht (B l))).2 hl) ht⟩).imp fun u hu => ⟨fun _ => hu.1, hu.2⟩
    · exact (log _ (.inr ⟨b, i, hb, hi, rfl⟩) O hO ⟨hO.1, ht⟩).imp fun u hu => ⟨fun h' => absurd h' h, hu⟩
  have e : a b i ^ L * q' = aeval X.x (p i) ^ L * q' / X.x b ^ ((k + 1) * L) := by
    simp only [a]
    rw [div_pow, pow_mul, div_mul_eq_mul_div]
  rw [e, discriminant_eq] at hu
  rcases Nat.eq_zero_or_pos (m * L) with h₀ | h₀
  · refine (sec i O b hO hb ht).imp fun w hw => ⟨hw.1, (subtype_mem_iff_exists_witness O _ (pow_ne_zero _ hw.1)).2 ?_, hw.2.2⟩
    simpa only [h₀, pow_zero] using hu
  · have v₀ : X.max_det_abs u ≠ 0 := fun h => by
      rw [h, map_zero, zero_pow h₀.ne', le_zero_iff, map_eq_zero] at hu
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hi) hq') (pow_ne_zero _ hb) hu
    exact ⟨u, v₀, (subtype_mem_iff_exists_witness O _ (pow_ne_zero _ v₀)).2 hu, units⟩

end bounded_height_framework.transcendence_height_bounds
