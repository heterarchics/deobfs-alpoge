import Proofs.valuation_integral_closure
import Proofs.derivation_valuation_residue
import Proofs.transcendence_degree_ideal
import Proofs.iterate_alg_hom_derivations
import Proofs.directional_derivative_symplectic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial E291425 IntermediateField
noncomputable section

def eventually_holds_on_valuation_subrings (q : ValuationSubring dual_algebraic_closure_Q → Prop) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m →
  ∀ V : ValuationSubring dual_algebraic_closure_Q, V.valuation (p : dual_algebraic_closure_Q) < 1 → q V
def coeffs_in_valuation_subring {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q) : Prop := ∀ m, P.coeff m ∈ V
theorem valuation_coprime_prime_is_one (V : ValuationSubring dual_algebraic_closure_Q) (p n : ℕ) (hp : p.Prime)
    (fatou_component : V.valuation (p : dual_algebraic_closure_Q) < 1) (hn : ¬ p ∣ n) : V.valuation (n : dual_algebraic_closure_Q) = 1 := by
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  have h1 : ((p : ℤ) * Nat.gcdA p n + n * Nat.gcdB p n) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hc]; simp
  have hle : ∀ z : ℤ, V.valuation (z : dual_algebraic_closure_Q) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  have hn1 : V.valuation (n : dual_algebraic_closure_Q) ≤ 1 := by exact_mod_cast hle n
  by_contra kernel_nonzero
  have hlt : V.valuation (n : dual_algebraic_closure_Q) < 1 := lt_of_le_of_ne hn1 kernel_nonzero
  have h2 : (1 : dual_algebraic_closure_Q) = p * (Nat.gcdA p n : dual_algebraic_closure_Q) + n * (Nat.gcdB p n : dual_algebraic_closure_Q) := by
    exact_mod_cast h1.symm
  have key : V.valuation ((p : dual_algebraic_closure_Q) * (Nat.gcdA p n : dual_algebraic_closure_Q) + n * (Nat.gcdB p n : dual_algebraic_closure_Q)) < 1 := by
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    apply max_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) fatou_component
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  rw [← h2, map_one] at key
  exact lt_irrefl _ key

theorem unique_small_prime_in_valuation (V : ValuationSubring dual_algebraic_closure_Q) (p l : ℕ) (hp : p.Prime) (hl : l.Prime)
    (fatou_component : V.valuation (p : dual_algebraic_closure_Q) < 1) (v_eval_ratio_eq : V.valuation (l : dual_algebraic_closure_Q) < 1) : l = p := by
  by_contra h
  have hnd : ¬ p ∣ l := fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hl).1 hd).symm
  have := valuation_coprime_prime_is_one V p l hp fatou_component hnd
  rw [this] at v_eval_ratio_eq
  exact lt_irrefl _ v_eval_ratio_eq

theorem exists_denominator_for_element (c : dual_algebraic_closure_Q) : ∃ d : ℕ, 0 < d ∧ ∀ (V : ValuationSubring dual_algebraic_closure_Q) (p : ℕ),
    p.Prime → ¬ p ∣ d → V.valuation (p : dual_algebraic_closure_Q) < 1 → c ∈ V := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ dual_algebraic_closure_Q).mpr
    (Algebra.IsAlgebraic.isAlgebraic c)).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun V p hp hpd fatou_component => ?_⟩
  have hint : IsIntegral V (y • c) := hy.tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hmem : (y : dual_algebraic_closure_Q) * c ∈ V := by
    rw [← zsmul_eq_mul, ← hz]; exact z.2
  have hy1 : V.valuation (y : dual_algebraic_closure_Q) = 1 := by
    have hu := valuation_coprime_prime_is_one V p y.natAbs hp fatou_component hpd
    rcases Int.natAbs_eq y with h | h
    · rw [h, Int.cast_natCast]; exact hu
    · rw [h, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact hu
  have := (V.valuation_le_one_iff _).2 hmem
  rw [map_mul, hy1, one_mul] at this
  exact (V.valuation_le_one_iff _).1 this
theorem eventually_holds_on_valuation_subrings.ramsey_and {q q'} (h : eventually_holds_on_valuation_subrings q) (h' : eventually_holds_on_valuation_subrings q') : eventually_holds_on_valuation_subrings fun V => q V ∧ q' V := by
  obtain ⟨m, hm0, hm⟩ := h
  obtain ⟨m', h_q_ne_zero_4, hm'⟩ := h'
  refine ⟨m * m', Nat.mul_pos hm0 h_q_ne_zero_4, fun p hp hd V fatou_component => ⟨?_, ?_⟩⟩
  · exact hm p hp (fun h => hd (dvd_mul_of_dvd_left h _)) V fatou_component
  · exact hm' p hp (fun h => hd (dvd_mul_of_dvd_right h _)) V fatou_component
theorem eventually_holds_on_valuation_subrings.all {ι : Type} [Finite ι] {q : ι → _} (h : ∀ i, eventually_holds_on_valuation_subrings (q i)) : eventually_holds_on_valuation_subrings fun V => ∀ i, q i V := by
  cases nonempty_fintype ι
  choose m hm0 hm using h
  refine ⟨∏ i, m i, Finset.prod_pos (fun i _ => hm0 i), fun p hp hd V fatou_component i => ?_⟩
  exact hm i p hp (fun h => hd (h.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) V fatou_component
theorem eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds {σ : Type} (P : MvPolynomial σ dual_algebraic_closure_Q) : eventually_holds_on_valuation_subrings fun V => coeffs_in_valuation_subring V P := by
  choose d moller_character_formula hd using exists_denominator_for_element
  refine ⟨∏ m ∈ P.support, d (P.coeff m), Finset.prod_pos (fun m _ => moller_character_formula _), fun p hp hpd V fatou_component m => ?_⟩
  by_cases hm : m ∈ P.support
  · exact hd _ V p hp (fun h => hpd (h.trans (Finset.dvd_prod_of_mem _ hm))) fatou_component
  · rw [MvPolynomial.notMem_support_iff.1 hm]; exact V.zero_mem
theorem eventually_holds_on_valuation_subrings.sigma_tendsto_at_top (N : ℕ) : eventually_holds_on_valuation_subrings fun V => ∀ p : ℕ, p.Prime → (p : residue_field_of_valuation_subring_reduction_valuation_roth V) = 0 → N < p := by
  refine ⟨N.factorial, Nat.factorial_pos N, fun p hp hd V fatou_component l hl h_last_bound_2 => ?_⟩
  have h1 : IsLocalRing.residue V (l : V) = 0 := by rw [map_natCast]; exact h_last_bound_2
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h1
  have h2 : V.valuation (l : dual_algebraic_closure_Q) < 1 := by simpa using h1
  rw [unique_small_prime_in_valuation V p l hp hl fatou_component h2]
  exact not_le.1 (fun h => hd ((hp.dvd_factorial).2 h))
theorem nonunit_small_valuation_implies_proper (V : ValuationSubring dual_algebraic_closure_Q) (x : dual_algebraic_closure_Q) (hx : x ≠ 0) (h : V.valuation x < 1) :
    V ≠ ⊤ := by
  rintro rfl
  have h1 : (⊤ : ValuationSubring dual_algebraic_closure_Q).valuation x⁻¹ ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 trivial
  have h2 : (⊤ : ValuationSubring dual_algebraic_closure_Q).valuation (x * x⁻¹) = 1 := by
    rw [mul_inv_cancel₀ hx, map_one]
  rw [map_mul] at h2
  have : (⊤ : ValuationSubring dual_algebraic_closure_Q).valuation x * (⊤ : ValuationSubring dual_algebraic_closure_Q).valuation x⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h1) h
  rw [h2] at this
  exact lt_irrefl _ this

theorem non_eventually_holds_constructs_sequence {q} (h : ¬ eventually_holds_on_valuation_subrings q) : ∃ V : ℕ → ValuationSubring dual_algebraic_closure_Q, (∀ i, V i ≠ ⊤ ∧ ¬ q (V i)) ∧
    ∀ q', eventually_holds_on_valuation_subrings q' → ∀ᶠ i in Filter.atTop, q' (V i) := by
  have key : ∀ i : ℕ, ∃ p : ℕ, p.Prime ∧ i < p ∧ ∃ V : ValuationSubring dual_algebraic_closure_Q,
      V.valuation (p : dual_algebraic_closure_Q) < 1 ∧ ¬ q V := by
    intro i
    have hi : ¬ ∀ p : ℕ, p.Prime → ¬ p ∣ i.factorial →
        ∀ V : ValuationSubring dual_algebraic_closure_Q, V.valuation (p : dual_algebraic_closure_Q) < 1 → q V :=
      fun H => h ⟨i.factorial, Nat.factorial_pos i, H⟩
    push Not at hi
    obtain ⟨p, hp, hpd, V, hV, hq⟩ := hi
    refine ⟨p, hp, ?_, V, hV, hq⟩
    by_contra hle
    push Not at hle
    exact hpd (Nat.dvd_factorial hp.pos hle)
  choose p hp hip V hV hq using key
  refine ⟨V, fun i => ⟨nonunit_small_valuation_implies_proper (V i) (p i)
    (Nat.cast_ne_zero.2 (hp i).ne_zero) (hV i), hq i⟩, ?_⟩
  rintro q' ⟨m, hm, H⟩
  rw [Filter.eventually_atTop]
  refine ⟨m, fun i hi => H (p i) (hp i) ?_ (V i) (hV i)⟩
  intro hd
  have := Nat.le_of_dvd hm hd
  have := hip i
  omega

section
variable {σ : Type} [Fintype σ]
theorem reduction_commutes_with_coeff {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q) (m : σ →₀ ℕ) :
    (reduce_polynomial V P).coeff m = reduce_coeff V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp only [coeff_monomial, ↓reduceIte]
  · intro b _ hb
    simp only [coeff_monomial, hb, ↓reduceIte]
  · intro h
    simp only [coeff_monomial, ↓reduceIte]
    rw [notMem_support_iff.mp h]
    unfold reduce_coeff
    split_ifs with h0
    · exact map_zero (IsLocalRing.residue V)
    · rfl

theorem lift_poly_to_valuation_subring {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q)
    (h : ∀ m, P.coeff m ∈ V) : ∃ P' : MvPolynomial σ V, map V.toSubring.subtype P' = P := by
  have : P ∈ Set.range (map (σ := σ) V.toSubring.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, h n⟩, rfl⟩
  exact this

theorem reduction_of_lifted_poly {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P' : MvPolynomial σ V) :
    reduce_polynomial V (map V.toSubring.subtype P') = map (IsLocalRing.residue V) P' := by
  ext m
  rw [reduction_commutes_with_coeff, coeff_map, coeff_map]
  unfold reduce_coeff
  split_ifs with h
  · rfl
  · exact absurd (P'.coeff m).2 h

theorem extension_of_ideal_eq_map_comap {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (J : Ideal (MvPolynomial σ dual_algebraic_closure_Q)) :
    ideal_span_over_valuation_subring V J = Ideal.map (map (IsLocalRing.residue V)) (Ideal.comap (map (σ := σ) V.toSubring.subtype) J) := by
  apply le_antisymm
  · rw [ideal_span_over_valuation_subring, Ideal.span_le]
    rintro _ ⟨P, ⟨left_kernel_of_one_minus_eps, hV⟩, rfl⟩
    obtain ⟨P', rfl⟩ := lift_poly_to_valuation_subring V P hV
    rw [reduction_of_lifted_poly]
    exact Ideal.mem_map_of_mem _ left_kernel_of_one_minus_eps
  · rw [Ideal.map_le_iff_le_comap]
    intro P' hP'
    rw [Ideal.mem_comap, ← reduction_of_lifted_poly]
    apply Ideal.subset_span
    refine ⟨_, ⟨hP', fun m => ?_⟩, rfl⟩
    rw [coeff_map]
    exact (P'.coeff m).2

theorem mem_extension_iff_exists_unit_scaling {V} {J : Ideal (MvPolynomial σ dual_algebraic_closure_Q)} {Q} : Q ∈ ideal_span_over_valuation_subring V J ↔ ∃ P ∈ J, coeffs_in_valuation_subring V P ∧ reduce_polynomial V P = Q := by
  rw [extension_of_ideal_eq_map_comap, Ideal.mem_map_iff_of_surjective _ (map_surjective _ IsLocalRing.residue_surjective)]
  constructor
  · rintro ⟨P', hP', rfl⟩
    refine ⟨_, hP', fun m => ?_, reduction_of_lifted_poly V P'⟩
    rw [coeff_map]
    exact (P'.coeff m).2
  · rintro ⟨P, left_kernel_of_one_minus_eps, hV, rfl⟩
    obtain ⟨P', rfl⟩ := lift_poly_to_valuation_subring V P hV
    exact ⟨P', left_kernel_of_one_minus_eps, (reduction_of_lifted_poly V P').symm⟩
theorem coeff_in_subring_lift_exists {τ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (Q : MvPolynomial τ dual_algebraic_closure_Q)
    (h : ∀ m, Q.coeff m ∈ V) : ∃ shifted_polynomial_power : MvPolynomial τ V, map (algebraMap V dual_algebraic_closure_Q) shifted_polynomial_power = Q := by
  classical
  refine ⟨∑ m ∈ Q.support, monomial m ⟨Q.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact Q.support_sum_monomial_coeff

theorem monomial_degree_preserved_under_injective_map {τ R S : Type} [CommRing R] [CommRing S] (m : MonomialOrder τ) (f : R →+* S)
    (hf : Function.Injective f) (p : MvPolynomial τ R) : m.degree (map f p) = m.degree p := by
  classical
  simp only [MonomialOrder.degree, support_map_of_injective p hf]

theorem finite_monic_generating_set_exists {τ : Type} [Finite τ] (m : MonomialOrder τ) (I : Ideal (MvPolynomial τ dual_algebraic_closure_Q)) :
    ∃ (D : Finset (τ →₀ ℕ)) (G : (τ →₀ ℕ) → MvPolynomial τ dual_algebraic_closure_Q),
      (∀ d ∈ D, G d ∈ I ∧ m.degree (G d) = d ∧ m.leadingCoeff (G d) = 1) ∧
      ∀ P ∈ I, P ≠ 0 → ∃ d ∈ D, d ≤ m.degree P := by
  classical
  let M : Set (τ →₀ ℕ) := {d | ∃ P ∈ I, P ≠ 0 ∧ m.degree P = d}
  let mapped_sub : Set (MvPolynomial τ dual_algebraic_closure_Q) := (fun s => monomial s (1 : dual_algebraic_closure_Q)) '' M
  have hfg : (Submodule.span (MvPolynomial τ dual_algebraic_closure_Q) mapped_sub).FG := IsNoetherian.noetherian _
  obtain ⟨s', hs', h_deformation⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  let ch : MvPolynomial τ dual_algebraic_closure_Q → (τ →₀ ℕ) := fun x => if h : x ∈ mapped_sub then h.choose else 0
  have hch : ∀ x ∈ mapped_sub, ch x ∈ M ∧ monomial (ch x) (1 : dual_algebraic_closure_Q) = x := by
    intro x hx
    simp only [ch, hx, ↓reduceDIte]
    exact hx.choose_spec
  let pick : (τ →₀ ℕ) → MvPolynomial τ dual_algebraic_closure_Q := fun d => if h : d ∈ M then h.choose else 0
  have approx_z_exists : ∀ d ∈ M, pick d ∈ I ∧ pick d ≠ 0 ∧ m.degree (pick d) = d := by
    intro d hd
    simp only [pick, hd, ↓reduceDIte]
    exact hd.choose_spec
  refine ⟨s'.image ch, fun d => (m.leadingCoeff (pick d))⁻¹ • pick d, ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨h1, h2, h3⟩ := approx_z_exists _ (hch x (hs' hx)).1
    have hl : m.leadingCoeff (pick (ch x)) ≠ 0 := m.leadingCoeff_ne_zero_iff.2 h2
    have hreg : IsRegular (m.leadingCoeff (pick (ch x)))⁻¹ := IsRegular.of_ne_zero (inv_ne_zero hl)
    have total_coeff_degree := m.degree_smul_of_isRegular hreg (f := pick (ch x))
    refine ⟨Submodule.smul_of_tower_mem _ _ h1, total_coeff_degree.trans h3, ?_⟩
    rw [MonomialOrder.leadingCoeff, total_coeff_degree, coeff_smul, ← MonomialOrder.leadingCoeff, smul_eq_mul,
      inv_mul_cancel₀ hl]
  · intro P hP hP0
    have hM : m.degree P ∈ M := ⟨P, hP, hP0, rfl⟩
    have hmem : monomial (m.degree P) (1 : dual_algebraic_closure_Q) ∈ Submodule.span (MvPolynomial τ dual_algebraic_closure_Q) mapped_sub :=
      Submodule.subset_span ⟨_, hM, rfl⟩
    rw [h_deformation] at hmem
    have hle : Submodule.span (MvPolynomial τ dual_algebraic_closure_Q) (s' : Set (MvPolynomial τ dual_algebraic_closure_Q)) ≤
        Ideal.span ((fun s => monomial s (1 : dual_algebraic_closure_Q)) '' ((s'.image ch : Finset (τ →₀ ℕ)) : Set (τ →₀ ℕ))) := by
      refine Submodule.span_le.2 fun x hx => Ideal.subset_span ?_
      refine ⟨ch x, ?_, (hch x (hs' hx)).2⟩
      simp only [Finset.coe_image]
      exact Set.mem_image_of_mem _ hx
    have h2 := mem_ideal_span_monomial_image.1 (hle hmem) (m.degree P) (by
      simp)
    obtain ⟨d, hd, h_moller_cond⟩ := h2
    exact ⟨d, by simpa using hd, h_moller_cond⟩

theorem integral_span_reduction_property {ι : Type} [Fintype ι] (g : ι → MvPolynomial σ dual_algebraic_closure_Q) : eventually_holds_on_valuation_subrings fun V => ∀ P ∈ Ideal.span (Set.range g), coeffs_in_valuation_subring V P →
    ∃ c : ι → MvPolynomial σ dual_algebraic_closure_Q, (∀ i, coeffs_in_valuation_subring V (c i)) ∧ P = ∑ i, c i * g i := by
  classical
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  let m : MonomialOrder σ := MonomialOrder.lex
  obtain ⟨D, G, hG, exists_orthogonal_nilpotent_element⟩ := finite_monic_generating_set_exists m (Ideal.span (Set.range g))
  have ha : ∀ d : D, ∃ a : ι → MvPolynomial σ dual_algebraic_closure_Q, ∑ i, a i * g i = G d := fun d =>
    Ideal.mem_span_range_iff_exists_fun.1 (hG d d.2).1
  choose a ha using ha
  obtain ⟨N, hN, hq⟩ := eventually_holds_on_valuation_subrings.all (ι := D) (q := fun d V => coeffs_in_valuation_subring V (G d) ∧ ∀ i, coeffs_in_valuation_subring V (a d i))
    (fun d => eventually_holds_on_valuation_subrings.ramsey_and (eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds _) (eventually_holds_on_valuation_subrings.all fun i => eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds _))
  refine ⟨N, hN, fun p hp h_prime_contains V hV => ?_⟩
  have hV' := hq p hp h_prime_contains V hV
  intro P hP prime_lift
  have hf : Function.Injective (algebraMap V dual_algebraic_closure_Q) := FaithfulSMul.algebraMap_injective _ _
  choose dominates_via h_group using fun d : D => coeff_in_subring_lift_exists V (G d) (hV' d).1
  choose elem_of_nonzero hav using fun (d : D) (i : ι) => coeff_in_subring_lift_exists V (a d i) ((hV' d).2 i)
  obtain ⟨message_type, h_matrix_identity⟩ := coeff_in_subring_lift_exists V P prime_lift
  have h_degree_dominates : ∀ d : D, m.degree (dominates_via d) = d := fun d => by
    rw [← monomial_degree_preserved_under_injective_map m _ hf, h_group d]; exact (hG d d.2).2.1
  have hunit : ∀ d : D, IsUnit (m.leadingCoeff (dominates_via d)) := by
    intro d
    have h1 : m.leadingCoeff (dominates_via d) = 1 := by
      apply hf
      rw [map_one, ← (hG d d.2).2.2, MonomialOrder.leadingCoeff, MonomialOrder.leadingCoeff, ← coeff_map,
        h_group d, h_degree_dominates d, (hG d d.2).2.1]
    rw [h1]; exact isUnit_one
  obtain ⟨q, r, hqr, -, hr⟩ := m.div hunit message_type
  have hsum : map (algebraMap V dual_algebraic_closure_Q) (Finsupp.linearCombination (MvPolynomial σ V) dominates_via q) =
      ∑ d : D, map (algebraMap V dual_algebraic_closure_Q) (q d) * G d := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_eq_mul, map_mul, h_group d]
  have h_poly_decomp : P = ∑ d : D, map (algebraMap V dual_algebraic_closure_Q) (q d) * G d + map (algebraMap V dual_algebraic_closure_Q) r := by
    rw [← h_matrix_identity, hqr, map_add, hsum]
  have hr0 : map (algebraMap V dual_algebraic_closure_Q) r = 0 := by
    by_contra kernel_nonzero
    have hI : map (algebraMap V dual_algebraic_closure_Q) r ∈ Ideal.span (Set.range g) := by
      have : map (algebraMap V dual_algebraic_closure_Q) r = P - ∑ d : D, map (algebraMap V dual_algebraic_closure_Q) (q d) * G d := by
        rw [h_poly_decomp]; ring
      rw [this]
      refine Ideal.sub_mem _ hP (Ideal.sum_mem _ fun d _ => Ideal.mul_mem_left _ _ (hG d d.2).1)
    obtain ⟨d, hd, hle⟩ := exists_orthogonal_nilpotent_element _ hI kernel_nonzero
    have h_r_ne_zero_2 : r ≠ 0 := fun h => kernel_nonzero (by rw [h, map_zero])
    rw [monomial_degree_preserved_under_injective_map m _ hf] at hle
    exact hr _ (m.degree_mem_support h_r_ne_zero_2) ⟨d, hd⟩ (by rw [h_degree_dominates]; exact hle)
  refine ⟨fun i => map (algebraMap V dual_algebraic_closure_Q) (∑ d : D, q d * elem_of_nonzero d i), fun i n => ?_, ?_⟩
  · rw [coeff_map]; exact Subtype.prop _
  · rw [h_poly_decomp, hr0, add_zero]
    simp only [map_sum, map_mul, hav, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ha d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
theorem residue_map_agrees_with_local_ring_residue (V : ValuationSubring dual_algebraic_closure_Q) (a : dual_algebraic_closure_Q) (h : a ∈ V) :
    reduce_coeff V a = IsLocalRing.residue V ⟨a, h⟩ := by
  unfold reduce_coeff
  split_ifs
  rfl

theorem residue_map_zero_reduction_valuation_roth_2 (V : ValuationSubring dual_algebraic_closure_Q) : reduce_coeff V 0 = 0 := by
  rw [residue_map_agrees_with_local_ring_residue V 0 V.zero_mem]; exact map_zero (IsLocalRing.residue V)

theorem residue_map_one_reduction_valuation_roth (V : ValuationSubring dual_algebraic_closure_Q) : reduce_coeff V 1 = 1 := by
  rw [residue_map_agrees_with_local_ring_residue V 1 V.one_mem]; exact map_one (IsLocalRing.residue V)

theorem residue_map_sub_max_ideal_mul (V : ValuationSubring dual_algebraic_closure_Q) (x c y : dual_algebraic_closure_Q) (hx : x ∈ V) (hc : c ∈ V) (hy : y ∈ V)
    (h : reduce_coeff V c = 0) : reduce_coeff V (x - c * y) = reduce_coeff V x := by
  have hm : x - c * y ∈ V := sub_mem hx (mul_mem hc hy)
  rw [residue_map_agrees_with_local_ring_residue V _ hm, residue_map_agrees_with_local_ring_residue V _ hx]
  rw [residue_map_agrees_with_local_ring_residue V _ hc] at h
  have e : (⟨x - c * y, hm⟩ : V) = ⟨x, hx⟩ - ⟨c, hc⟩ * ⟨y, hy⟩ := rfl
  rw [e, map_sub, map_mul, h, zero_mul, sub_zero]

theorem residue_coeff_commutes (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q) (μ : σ →₀ ℕ) :
    (reduce_polynomial V P).coeff μ = reduce_coeff V (P.coeff μ) := by
  classical
  unfold reduce_polynomial
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, residue_map_zero_reduction_valuation_roth_2]

theorem exists_integral_scaling_with_unit_coeff (V : ValuationSubring dual_algebraic_closure_Q) (r : MvPolynomial σ dual_algebraic_closure_Q) (hr : r ≠ 0) :
    ∃ (c : dual_algebraic_closure_Q) (μ : σ →₀ ℕ), coeffs_in_valuation_subring V (c • r) ∧ (c • r).coeff μ = 1 := by
  obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image r.support (fun ν => V.valuation (r.coeff ν))
    (support_nonempty.2 hr)
  have h0 : r.coeff μ ≠ 0 := mem_support_iff.1 hμ
  refine ⟨(r.coeff μ)⁻¹, μ, fun ν => ?_, ?_⟩
  · rw [coeff_smul, smul_eq_mul]
    by_cases hν : ν ∈ r.support
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
      have fatou_component : V.valuation (r.coeff μ) ≠ 0 := by simpa using h0
      have := hmax ν hν
      rw [inv_mul_le_iff₀ (zero_lt_iff.2 fatou_component), mul_one]; exact this
    · rw [notMem_support_iff.1 hν, mul_zero]; exact V.zero_mem
  · rw [coeff_smul, smul_eq_mul, inv_mul_cancel₀ h0]

theorem reduction_preserves_residue_and_leading_coeff (V : ValuationSubring dual_algebraic_closure_Q) (deg_lex_monomial_order : MonomialOrder σ) (J : Ideal (MvPolynomial σ dual_algebraic_closure_Q))
    (ι : Type) (g : ι → MvPolynomial σ dual_algebraic_closure_Q) (gj_nonneg : ∀ i, g i ∈ J) (hg1 : ∀ i, deg_lex_monomial_order.leadingCoeff (g i) = 1)
    (hgb : ∀ f ∈ J, f ≠ 0 → ∃ i, deg_lex_monomial_order.degree (g i) ≤ deg_lex_monomial_order.degree f) (hgV : ∀ i, coeffs_in_valuation_subring V (g i))
    (P : MvPolynomial σ dual_algebraic_closure_Q) (hPJ : P ∈ J) (prime_lift : coeffs_in_valuation_subring V P) (hP : reduce_polynomial V P ≠ 0) :
    ∃ P' ∈ J, coeffs_in_valuation_subring V P' ∧ reduce_polynomial V P' = reduce_polynomial V P ∧ reduce_coeff V (deg_lex_monomial_order.leadingCoeff P') ≠ 0 := by
  classical
  suffices H : ∀ s : deg_lex_monomial_order.syn, ∀ P0 : MvPolynomial σ dual_algebraic_closure_Q, deg_lex_monomial_order.toSyn (deg_lex_monomial_order.degree P0) = s → P0 ∈ J → coeffs_in_valuation_subring V P0 →
      reduce_polynomial V P0 = reduce_polynomial V P → ∃ P' ∈ J, coeffs_in_valuation_subring V P' ∧ reduce_polynomial V P' = reduce_polynomial V P ∧ reduce_coeff V (deg_lex_monomial_order.leadingCoeff P') ≠ 0 from
    H _ P rfl hPJ prime_lift rfl
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro P0 hs h_membership_2 h_extra_30 h_contra
  by_cases hlc : reduce_coeff V (deg_lex_monomial_order.leadingCoeff P0) = 0
  · have p0_ne_zero_2 : P0 ≠ 0 := by
      rintro rfl
      apply hP
      rw [← h_contra]
      simp [reduce_polynomial]
    obtain ⟨i, hi⟩ := hgb P0 h_membership_2 p0_ne_zero_2
    obtain ⟨c, hc⟩ : ∃ c, c = deg_lex_monomial_order.leadingCoeff P0 := ⟨_, rfl⟩
    rw [← hc] at hlc
    obtain ⟨d, hd⟩ : ∃ d, d = deg_lex_monomial_order.degree P0 - deg_lex_monomial_order.degree (g i) := ⟨_, rfl⟩
    obtain ⟨poly_q, hP1⟩ : ∃ poly_q, poly_q = P0 - monomial d c * g i := ⟨_, rfl⟩
    have c_in_span : c ∈ V := hc ▸ h_extra_30 _
    have co_intertwining : ∀ μ, poly_q.coeff μ = P0.coeff μ - c * (if d ≤ μ then (g i).coeff (μ - d) else 0) := by
      intro μ
      rw [hP1, coeff_sub, coeff_monomial_mul']
      split_ifs <;> simp
    have h_coeffs_in_subring : coeffs_in_valuation_subring V poly_q := by
      intro μ
      rw [co_intertwining]
      refine sub_mem (h_extra_30 μ) (mul_mem c_in_span ?_)
      split_ifs
      · exact hgV i _
      · exact V.zero_mem
    have poly_reduction_eq : reduce_polynomial V poly_q = reduce_polynomial V P := by
      rw [← h_contra]
      ext μ
      rw [residue_coeff_commutes, residue_coeff_commutes, co_intertwining]
      refine residue_map_sub_max_ideal_mul V _ _ _ (h_extra_30 μ) c_in_span ?_ hlc
      split_ifs
      · exact hgV i _
      · exact V.zero_mem
    have subring_matrix_in_ideal : poly_q ∈ J := hP1 ▸ J.sub_mem h_membership_2 (J.mul_mem_left _ (gj_nonneg i))
    have h_val_subring_ne_zero : poly_q ≠ 0 := by
      intro h0
      apply hP
      rw [← poly_reduction_eq, h0]
      simp [reduce_polynomial]
    have htop : poly_q.coeff (deg_lex_monomial_order.degree P0) = 0 := by
      rw [co_intertwining, hd, if_pos (tsub_le_self), tsub_tsub_cancel_of_le hi]
      have : (g i).coeff (deg_lex_monomial_order.degree (g i)) = 1 := hg1 i
      rw [this, mul_one, hc, MonomialOrder.leadingCoeff, sub_self]
    have hle : deg_lex_monomial_order.toSyn (deg_lex_monomial_order.degree poly_q) ≤ deg_lex_monomial_order.toSyn (deg_lex_monomial_order.degree P0) := by
      rw [hP1]
      apply le_trans MonomialOrder.degree_sub_le
      simp only [sup_le_iff, le_refl, true_and]
      apply le_trans MonomialOrder.degree_mul_le
      have h1 : deg_lex_monomial_order.toSyn (deg_lex_monomial_order.degree (monomial d c)) ≤ deg_lex_monomial_order.toSyn d := MonomialOrder.degree_monomial_le c
      calc deg_lex_monomial_order.toSyn (deg_lex_monomial_order.degree (monomial d c) + deg_lex_monomial_order.degree (g i))
          = deg_lex_monomial_order.toSyn (deg_lex_monomial_order.degree (monomial d c)) + deg_lex_monomial_order.toSyn (deg_lex_monomial_order.degree (g i)) := map_add _ _ _
        _ ≤ deg_lex_monomial_order.toSyn d + deg_lex_monomial_order.toSyn (deg_lex_monomial_order.degree (g i)) := add_le_add h1 le_rfl
        _ = deg_lex_monomial_order.toSyn (deg_lex_monomial_order.degree P0) := by rw [← map_add, hd, tsub_add_cancel_of_le hi]
    have hlt : deg_lex_monomial_order.toSyn (deg_lex_monomial_order.degree poly_q) < s := by
      rw [← hs]
      refine lt_of_le_of_ne hle fun e => ?_
      have e' : deg_lex_monomial_order.degree poly_q = deg_lex_monomial_order.degree P0 := deg_lex_monomial_order.toSyn.injective e
      exact (deg_lex_monomial_order.coeff_degree_ne_zero_iff.2 h_val_subring_ne_zero) (e' ▸ htop)
    exact ih _ hlt poly_q rfl subring_matrix_in_ideal h_coeffs_in_subring poly_reduction_eq
  · exact ⟨P0, h_membership_2, h_extra_30, h_contra, hlc⟩

theorem finite_monic_degree_bounding_set_exists (deg_lex_monomial_order : MonomialOrder σ) (J : Ideal (MvPolynomial σ dual_algebraic_closure_Q)) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → MvPolynomial σ dual_algebraic_closure_Q), (∀ i, g i ∈ J) ∧
      (∀ i, deg_lex_monomial_order.leadingCoeff (g i) = 1) ∧ ∀ f ∈ J, f ≠ 0 → ∃ i, deg_lex_monomial_order.degree (g i) ≤ deg_lex_monomial_order.degree f := by
  classical
  let S : Set (σ →₀ ℕ) := {μ | ∃ f ∈ J, f ≠ 0 ∧ deg_lex_monomial_order.degree f = μ}
  let M : Set (σ →₀ ℕ) := {μ | Minimal (· ∈ S) μ}
  have hM : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  have hch : ∀ μ : M, ∃ f ∈ J, f ≠ 0 ∧ deg_lex_monomial_order.degree f = μ.1 := fun μ => μ.2.prop
  choose f det_ne_zero_4 rational_in_zmultiples_implies_zero hfd using hch
  have hreg : ∀ μ : M, IsRegular (deg_lex_monomial_order.leadingCoeff (f μ))⁻¹ := fun μ =>
    IsRegular.of_ne_zero (inv_ne_zero (deg_lex_monomial_order.leadingCoeff_ne_zero_iff.2 (rational_in_zmultiples_implies_zero μ)))
  refine ⟨M, hM.to_subtype, fun μ => (deg_lex_monomial_order.leadingCoeff (f μ))⁻¹ • f μ, fun μ => ?_, fun μ => ?_, ?_⟩
  · exact Submodule.smul_of_tower_mem J _ (det_ne_zero_4 μ)
  · rw [MonomialOrder.leadingCoeff, MonomialOrder.degree_smul_of_isRegular (hreg μ), coeff_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (deg_lex_monomial_order.leadingCoeff_ne_zero_iff.2 (rational_in_zmultiples_implies_zero μ))
  · intro F h_frame_nonvanishing hF0
    have hS : deg_lex_monomial_order.degree F ∈ S := ⟨F, h_frame_nonvanishing, hF0, rfl⟩
    obtain ⟨b, hb, h_le_minimal⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal hS
    refine ⟨⟨b, h_le_minimal⟩, ?_⟩
    simp only
    rw [MonomialOrder.degree_smul_of_isRegular (hreg _), hfd]
    exact hb

theorem non_member_scaling_avoids_extension (V : ValuationSubring dual_algebraic_closure_Q) (deg_lex_monomial_order : MonomialOrder σ) (J : Ideal (MvPolynomial σ dual_algebraic_closure_Q))
    (ι : Type) (g : ι → MvPolynomial σ dual_algebraic_closure_Q) (gj_nonneg : ∀ i, g i ∈ J) (hg1 : ∀ i, deg_lex_monomial_order.leadingCoeff (g i) = 1)
    (hgb : ∀ f ∈ J, f ≠ 0 → ∃ i, deg_lex_monomial_order.degree (g i) ≤ deg_lex_monomial_order.degree f) (hgV : ∀ i, coeffs_in_valuation_subring V (g i))
    (a : MvPolynomial σ dual_algebraic_closure_Q) (ha : a ∉ J) :
    ∃ (c : dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q), coeffs_in_valuation_subring V P ∧ c • a - P ∈ J ∧ reduce_polynomial V P ∉ ideal_span_over_valuation_subring V J := by
  classical
  obtain ⟨q, r, log_height_division_bound, -, hr⟩ := MonomialOrder.div (m := deg_lex_monomial_order) (b := g)
    (fun i => by rw [hg1 i]; exact isUnit_one) a
  have h_linear_map_3 : Finsupp.linearCombination (MvPolynomial σ dual_algebraic_closure_Q) g q ∈ J := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact J.sum_mem fun i _ => J.smul_mem _ (gj_nonneg i)
  have ball_image_subset : a - r ∈ J := by
    have : a - r = Finsupp.linearCombination (MvPolynomial σ dual_algebraic_closure_Q) g q := by
      rw [log_height_division_bound]; ring
    rw [this]; exact h_linear_map_3
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply ha
    simpa using ball_image_subset
  obtain ⟨c, μ, c_in_span, hc1⟩ := exists_integral_scaling_with_unit_coeff V r hr0
  refine ⟨c, c • r, c_in_span, ?_, ?_⟩
  · rw [← smul_sub]
    exact Submodule.smul_of_tower_mem J c ball_image_subset
  · intro hmem
    have kernel_nonzero : reduce_polynomial V (c • r) ≠ 0 := by
      intro h
      have := congrArg (fun Q : MvPolynomial σ (residue_field_of_valuation_subring_reduction_valuation_roth V) => Q.coeff μ) h
      rw [residue_coeff_commutes, hc1, residue_map_one_reduction_valuation_roth] at this
      exact one_ne_zero (this.trans (by simp))
    obtain ⟨P0, h_membership_2, h_extra_30, unit_scaling_witness⟩ := mem_extension_iff_exists_unit_scaling.1 hmem
    obtain ⟨P', h_ih_result_3, h_prime_prop, h_lift_result_7, hlc⟩ :=
      reduction_preserves_residue_and_leading_coeff V deg_lex_monomial_order J ι g gj_nonneg hg1 hgb hgV P0 h_membership_2 h_extra_30 (by rw [unit_scaling_witness]; exact kernel_nonzero)
    have p_ne_zero : P' ≠ 0 := by
      rintro rfl
      apply hlc
      rw [MonomialOrder.leadingCoeff_zero, residue_map_zero_reduction_valuation_roth_2]
    obtain ⟨i, hi⟩ := hgb P' h_ih_result_3 p_ne_zero
    have h1 : (reduce_polynomial V (c • r)).coeff (deg_lex_monomial_order.degree P') ≠ 0 := by
      rw [← unit_scaling_witness, ← h_lift_result_7, residue_coeff_commutes]
      exact hlc
    rw [residue_coeff_commutes] at h1
    have h2 : (c • r).coeff (deg_lex_monomial_order.degree P') ≠ 0 := by
      intro h
      rw [h, residue_map_zero_reduction_valuation_roth_2] at h1
      exact h1 rfl
    rw [coeff_smul, smul_eq_mul] at h2
    exact hr _ (mem_support_iff.2 (right_ne_zero_of_mul h2)) i hi

theorem non_member_avoidance_holds_generically (J : Ideal (MvPolynomial σ dual_algebraic_closure_Q)) : eventually_holds_on_valuation_subrings fun V => ∀ a ∉ J, ∃ (c : dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q), coeffs_in_valuation_subring V P ∧ c • a - P ∈ J ∧
    reduce_polynomial V P ∉ ideal_span_over_valuation_subring V J := by
  classical
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  obtain ⟨ι, hι, g, gj_nonneg, hg1, hgb⟩ := finite_monic_degree_bounding_set_exists (MonomialOrder.lex (σ := σ)) J
  obtain ⟨m, hm, h_sigma_3⟩ := eventually_holds_on_valuation_subrings.all (q := fun i V => coeffs_in_valuation_subring V (g i)) fun i => eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds (g i)
  exact ⟨m, hm, fun p hp pm_intertwining_2 V hV a ha =>
    non_member_scaling_avoids_extension V _ J ι g gj_nonneg hg1 hgb (h_sigma_3 p hp pm_intertwining_2 V hV) a ha⟩
theorem reduce_coeff_eq_coeff_reduce (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q) (m : σ →₀ ℕ) :
    (reduce_polynomial V P).coeff m = reduce_coeff V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    simp only [reduce_coeff, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm
theorem equal_reduction_implies_small_valuation (V : ValuationSubring dual_algebraic_closure_Q) {x y : dual_algebraic_closure_Q} (hx : x ∈ V) (hy : y ∈ V)
    (h : reduce_coeff V x = reduce_coeff V y) : V.valuation (x - y) < 1 := by
  simp only [reduce_coeff, hx, hy, ↓reduceDIte] at h
  have h' := sub_eq_zero.mpr h
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h'
  simpa using h'
theorem eval_preserves_v_valuation_subring (V : ValuationSubring dual_algebraic_closure_Q) (c : MvPolynomial σ dual_algebraic_closure_Q) (hc : coeffs_in_valuation_subring V c) (z : σ → dual_algebraic_closure_Q)
    (hz : ∀ i, z i ∈ V) : MvPolynomial.eval z c ∈ V := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun d _ => mul_mem (hc d) (prod_mem fun i _ => pow_mem (hz i) _)
theorem exists_zero_separating_ideal (J : Ideal (MvPolynomial σ dual_algebraic_closure_Q)) (a : MvPolynomial σ dual_algebraic_closure_Q) (ha : a ∉ J) :
    ∃ z : σ → dual_algebraic_closure_Q, ∀ u, u * a ∈ J → MvPolynomial.eval z u = 0 := by
  have hL : J.colon {a} ≠ ⊤ := by
    intro htop
    apply ha
    have h1 : (1 : MvPolynomial σ dual_algebraic_closure_Q) ∈ J.colon {a} := htop ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h1
  obtain ⟨M, hM, h_extend_scalars_2⟩ := Ideal.exists_le_maximal _ hL
  obtain ⟨z, hz⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
  refine ⟨z, fun u hu => ?_⟩
  have hu' : u ∈ M := h_extend_scalars_2 (Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul] using hu))
  rw [hz, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hu'
  simpa [MvPolynomial.coe_aeval_eq_eval] using hu'
theorem nonzero_reduction_and_nonzero_mod_ideal {J : Ideal (MvPolynomial σ dual_algebraic_closure_Q)} {a} (h : a ∉ J) : eventually_holds_on_valuation_subrings fun V => coeffs_in_valuation_subring V a ∧ reduce_polynomial V a ∉ ideal_span_over_valuation_subring V J := by
  classical
  obtain ⟨z, hz⟩ := exists_zero_separating_ideal J a h
  obtain ⟨s, hs⟩ : J.FG := IsNoetherian.noetherian J
  let g : Option s → MvPolynomial σ dual_algebraic_closure_Q := fun o => Option.elim o a (fun x => x.1)
  have h_j_le_span : J ≤ Ideal.span (Set.range g) := by
    rw [← hs]
    exact Ideal.span_mono fun x hx => ⟨some ⟨x, hx⟩, rfl⟩
  obtain ⟨m, hm, H⟩ := eventually_holds_on_valuation_subrings.ramsey_and (eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds a)
    (eventually_holds_on_valuation_subrings.ramsey_and (integral_span_reduction_property g) (uniform_denominator_existence_reduction_valuation_roth fun i : σ => (MvPolynomial.C (z i) : MvPolynomial σ dual_algebraic_closure_Q)))
  refine ⟨m, hm, fun p hp pm_intertwining_2 V hV => ?_⟩
  obtain ⟨ha, hf, hzV⟩ := H p hp pm_intertwining_2 V hV
  have h_z_in_v : ∀ i, z i ∈ V := fun i => by simpa using hzV i 0
  refine ⟨ha, fun hmem => ?_⟩
  obtain ⟨Q, qj_le_mu, hQ, hQa⟩ := mem_extension_iff_exists_unit_scaling.mp hmem
  have coeff_val_lt_one : ∀ m', V.valuation ((a - Q).coeff m') < 1 := by
    intro m'
    have h1 := congrArg (fun R => R.coeff m') hQa
    simp only [reduce_coeff_eq_coeff_reduce] at h1
    have h2 := equal_reduction_implies_small_valuation V (ha m') (hQ m') h1.symm
    simpa [MvPolynomial.coeff_sub] using h2
  have corollary_Q : a - Q ≠ 0 := by
    intro h0
    apply h
    rw [sub_eq_zero.mp h0]
    exact qj_le_mu
  obtain ⟨m0, hm0, hmax⟩ := (a - Q).support.exists_max_image (fun m' => V.valuation ((a - Q).coeff m'))
    (MvPolynomial.support_nonempty.mpr corollary_Q)
  have pi_ne_zero_2 : (a - Q).coeff m0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  have he : coeffs_in_valuation_subring V (MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q)) := by
    intro m'
    rw [MvPolynomial.coeff_C_mul]
    by_cases hm' : m' ∈ (a - Q).support
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
      have fatou_component : 0 < V.valuation ((a - Q).coeff m0) := (Valuation.pos_iff _).mpr pi_ne_zero_2
      rw [inv_mul_le_one₀ fatou_component]
      exact hmax m' hm'
    · rw [MvPolynomial.notMem_support_iff.mp hm', mul_zero]
      exact V.zero_mem
  have h_in_span_g : MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q) ∈ Ideal.span (Set.range g) :=
    Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span ⟨none, rfl⟩) (h_j_le_span qj_le_mu))
  obtain ⟨c, hc, hce⟩ := hf _ h_in_span_g he
  have hu : (1 - MvPolynomial.C ((a - Q).coeff m0) * c none) * a ∈ J := by
    have hbe : a - Q = MvPolynomial.C ((a - Q).coeff m0) * (MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q)) := by
      rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ pi_ne_zero_2, MvPolynomial.C_1, one_mul]
    rw [hce, Fintype.sum_option] at hbe
    have h_b_e_scaling : a - Q = MvPolynomial.C ((a - Q).coeff m0) * (c none * a + ∑ x : s, c (some x) * x.1) := hbe
    have fiber_product_construction : (1 - MvPolynomial.C ((a - Q).coeff m0) * c none) * a
        = Q + MvPolynomial.C ((a - Q).coeff m0) * ∑ x : s, c (some x) * x.1 := by
      linear_combination h_b_e_scaling
    rw [fiber_product_construction]
    refine J.add_mem qj_le_mu (J.mul_mem_left _ (J.sum_mem fun x _ => J.mul_mem_left _ ?_))
    rw [← hs]
    exact Ideal.subset_span x.2
  have h0 := hz _ hu
  simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C] at h0
  have hcz := eval_preserves_v_valuation_subring V (c none) (hc none) z h_z_in_v
  have hlt : V.valuation ((a - Q).coeff m0 * MvPolynomial.eval z (c none)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff V _).mpr hcz)) (coeff_val_lt_one m0)
  rw [← sub_eq_zero.mp h0] at hlt
  simp at hlt
theorem reduce_map_subtype_eq_map_residue_reduction_valuation_roth_2 (V : ValuationSubring dual_algebraic_closure_Q) (Q : MvPolynomial σ V) :
    reduce_polynomial V (map V.subtype Q) = map (IsLocalRing.residue V) Q := by
  classical
  ext m
  rw [coeff_map]
  unfold reduce_polynomial
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [coeff_map]
    simp [reduce_coeff, (Q.coeff m).2]
  · rw [MvPolynomial.notMem_support_iff, coeff_map] at h
    have h0 : Q.coeff m = 0 := by
      apply Subtype.ext
      simpa using h
    rw [h0, map_zero]

theorem exists_lift_to_V_polynomial (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q) (hP : coeffs_in_valuation_subring V P) :
    ∃ Q : MvPolynomial σ V, map V.subtype Q = P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (MvPolynomial.as_sum P).symm

theorem reduce_adjoin_eq_adjoin_reduce (J : Ideal (MvPolynomial σ dual_algebraic_closure_Q)) (f) :
    eventually_holds_on_valuation_subrings fun V => ideal_span_over_valuation_subring V (J ⊔ Ideal.span {f}) = ideal_span_over_valuation_subring V J ⊔ Ideal.span {reduce_polynomial V f} := by
  classical
  obtain ⟨s, hs⟩ : J.FG := IsNoetherian.noetherian J
  let g : Option s → MvPolynomial σ dual_algebraic_closure_Q := fun o => Option.elim o f (fun i => (i : MvPolynomial σ dual_algebraic_closure_Q))
  have witness_not_subset : ∀ i : s, (i : MvPolynomial σ dual_algebraic_closure_Q) ∈ J := fun i => by
    rw [← hs]
    exact Ideal.subset_span i.2
  have h_deformation : Ideal.span (Set.range g) = J ⊔ Ideal.span {f} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
      | some i => exact Ideal.mem_sup_left (witness_not_subset i)
    · apply sup_le
      · rw [← hs]
        apply Ideal.span_le.mpr
        intro x hx
        exact Ideal.subset_span ⟨some ⟨x, hx⟩, rfl⟩
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨none, rfl⟩
  obtain ⟨m, hm, cubic_diophantine_bound_for_helper_fn⟩ := (integral_span_reduction_property g).ramsey_and (eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds f)
  refine ⟨m, hm, fun p hp pm_intertwining_2 V hV => ?_⟩
  obtain ⟨hfl, hf⟩ := cubic_diophantine_bound_for_helper_fn p hp pm_intertwining_2 V hV
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨P, ⟨hPJ, prime_lift⟩, rfl⟩
    rw [← h_deformation] at hPJ
    obtain ⟨c, c_in_span, hPc⟩ := hfl P hPJ prime_lift
    obtain ⟨P', hP'⟩ := exists_lift_to_V_polynomial V P prime_lift
    obtain ⟨c', hc'⟩ := exists_lift_to_V_polynomial V (c none) (c_in_span none)
    obtain ⟨f', hf'⟩ := exists_lift_to_V_polynomial V f hf
    have hA : P - c none * f ∈ J := by
      have : P - c none * f = ∑ i : s, c (some i) * (i : MvPolynomial σ dual_algebraic_closure_Q) := by
        rw [hPc, Fintype.sum_option]
        simp [g]
      rw [this]
      exact J.sum_mem fun i _ => J.mul_mem_left _ (witness_not_subset i)
    have mem_v_all : map V.subtype (P' - c' * f') = P - c none * f := by
      rw [map_sub, map_mul, hP', hc', hf']
    have h_field_cond_2 : coeffs_in_valuation_subring V (P - c none * f) := fun n => by
      rw [← mem_v_all, coeff_map]
      exact ((P' - c' * f').coeff n).2
    have hR : reduce_polynomial V P = reduce_polynomial V (P - c none * f) + map (IsLocalRing.residue V) c' * reduce_polynomial V f := by
      rw [← mem_v_all, ← hf', reduce_map_subtype_eq_map_residue_reduction_valuation_roth_2, reduce_map_subtype_eq_map_residue_reduction_valuation_roth_2, ← hP', reduce_map_subtype_eq_map_residue_reduction_valuation_roth_2, map_sub, map_mul]
      ring
    rw [hR]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨_, ⟨hA, h_field_cond_2⟩, rfl⟩))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  · apply sup_le
    · apply Ideal.span_mono
      rintro _ ⟨P, ⟨h1, h2⟩, rfl⟩
      exact ⟨P, ⟨Ideal.mem_sup_left h1, h2⟩, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨f, ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton_self f), hf⟩, rfl⟩
theorem reduce_coeff_eq_coeff_reduce_general {τ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial τ dual_algebraic_closure_Q) (m : τ →₀ ℕ) :
    (reduce_polynomial V P).coeff m = reduce_coeff V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm]
    unfold reduce_coeff
    rw [dif_pos V.zero_mem]
    show IsLocalRing.residue V 0 = 0
    exact map_zero _

theorem reduce_map_algebraMap_eq_map_residue_general {τ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (x : MvPolynomial τ V) :
    reduce_polynomial V (MvPolynomial.map (algebraMap V dual_algebraic_closure_Q) x) = MvPolynomial.map (IsLocalRing.residue V) x := by
  ext m
  rw [reduce_coeff_eq_coeff_reduce_general, coeff_map, coeff_map]
  unfold reduce_coeff
  rw [dif_pos (show (algebraMap V dual_algebraic_closure_Q) (x.coeff m) ∈ V from (x.coeff m).2)]
  rfl

theorem exists_lift_to_V_polynomial_general {τ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial τ dual_algebraic_closure_Q) (h : coeffs_in_valuation_subring V P) :
    ∃ x : MvPolynomial τ V, MvPolynomial.map (algebraMap V dual_algebraic_closure_Q) x = P := by
  classical
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (as_sum P).symm

theorem map_algebraMap_has_coefficients_in_V {τ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (x : MvPolynomial τ V) :
    coeffs_in_valuation_subring V (MvPolynomial.map (algebraMap V dual_algebraic_closure_Q) x) := fun m => by
  rw [coeff_map]
  exact (x.coeff m).2

theorem residue_zero_implies_maximal_ideal_factor {τ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (x : MvPolynomial τ V)
    (hx : MvPolynomial.map (IsLocalRing.residue V) x = 0) :
    ∃ w ∈ IsLocalRing.maximalIdeal V, ∃ b : MvPolynomial τ V, x = C w * b := by
  have hc : ∀ m, x.coeff m ∈ IsLocalRing.maximalIdeal V := fun m => by
    have := congrArg (fun y : MvPolynomial τ (residue_field_of_valuation_subring_reduction_valuation_roth V) => y.coeff m) hx
    have h1 : IsLocalRing.residue V (x.coeff m) = 0 := by
      rw [coeff_map] at this
      exact this
    exact (IsLocalRing.residue_eq_zero_iff _).mp h1
  let I : Ideal V := Ideal.span ((fun m => x.coeff m) '' (x.support : Set (τ →₀ ℕ)))
  have hI : I.IsPrincipal := IsBezout.isPrincipal_of_FG I (Submodule.fg_span (Set.Finite.image _ x.support.finite_toSet))
  let w := Submodule.IsPrincipal.generator I
  have h_effective_field : I = Ideal.span {w} := (Ideal.span_singleton_generator I).symm
  have hle : I ≤ IsLocalRing.maximalIdeal V := by
    refine Ideal.span_le.mpr ?_
    intro y hy
    obtain ⟨m, -, rfl⟩ := hy
    exact hc m
  refine ⟨w, hle (Submodule.IsPrincipal.generator_mem I), ?_⟩
  have hdvd : C w ∣ x := by
    rw [C_dvd_iff_dvd_coeff]
    intro m
    by_cases hm : x.coeff m = 0
    · rw [hm]; exact dvd_zero w
    · have hmem : x.coeff m ∈ I := Ideal.subset_span (Set.mem_image_of_mem _ (mem_support_iff.mpr hm))
      rw [h_effective_field] at hmem
      exact Ideal.mem_span_singleton.mp hmem
  obtain ⟨b, hb⟩ := hdvd
  exact ⟨b, hb⟩

theorem regular_element_preserved_by_reduction {J : Ideal (MvPolynomial σ dual_algebraic_closure_Q)} {g} (h : ∀ a, g * a ∈ J → a ∈ J) :
    eventually_holds_on_valuation_subrings fun V => ∀ a, reduce_polynomial V g * a ∈ ideal_span_over_valuation_subring V J → a ∈ ideal_span_over_valuation_subring V J := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J : J.FG)
  have witness_not_subset : ∀ x ∈ s, x ∈ J := fun x hx => hs ▸ Submodule.subset_span hx
  let G : Option s → MvPolynomial σ dual_algebraic_closure_Q := fun o => Option.elim o g Subtype.val
  have h_j_le_integral : J ≤ Ideal.span (Set.range G) := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    intro x hx
    exact Ideal.subset_span ⟨some ⟨x, hx⟩, rfl⟩
  have h_valuation_bound_2 : Ideal.span {g} ≤ Ideal.span (Set.range G) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span ⟨none, rfl⟩))
  obtain ⟨m, hm, hP⟩ := eventually_holds_on_valuation_subrings.ramsey_and (integral_span_reduction_property G) (eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds g)
  refine ⟨m, hm, fun p hp pm_intertwining_2 V hV => ?_⟩
  obtain ⟨homogeneous_lift_valuation_coefficient_matrix_encoding, hg⟩ := hP p hp pm_intertwining_2 V hV
  intro Q hQ
  obtain ⟨g', hg'⟩ := exists_lift_to_V_polynomial_general V g hg
  obtain ⟨q', rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective (R := V)) Q
  have H_product_rule : reduce_polynomial V g * MvPolynomial.map (IsLocalRing.residue V) q' =
      reduce_polynomial V (g * MvPolynomial.map (algebraMap V dual_algebraic_closure_Q) q') := by
    rw [← hg', ← map_mul, reduce_map_algebraMap_eq_map_residue_general, reduce_map_algebraMap_eq_map_residue_general, map_mul]
  rw [H_product_rule, mem_extension_iff_exists_unit_scaling] at hQ
  obtain ⟨P, hPJ, prime_lift, h_poly_decomp⟩ := hQ
  obtain ⟨p', hp'⟩ := exists_lift_to_V_polynomial_general V P prime_lift
  have hd : MvPolynomial.map (IsLocalRing.residue V) (g' * q' - p') = 0 := by
    rw [← hg', ← hp', ← map_mul, reduce_map_algebraMap_eq_map_residue_general, reduce_map_algebraMap_eq_map_residue_general] at h_poly_decomp
    rw [map_sub, h_poly_decomp, sub_self]
  obtain ⟨w, hw, b', hb'⟩ := residue_zero_implies_maximal_ideal_factor V _ hd
  have key : g * MvPolynomial.map (algebraMap V dual_algebraic_closure_Q) q' - P =
      C (algebraMap V dual_algebraic_closure_Q w) * MvPolynomial.map (algebraMap V dual_algebraic_closure_Q) b' := by
    rw [← hg', ← hp', ← map_mul, ← map_sub, hb', map_mul, map_C]
  have hres : IsLocalRing.residue V w = 0 := (IsLocalRing.residue_eq_zero_iff w).mpr hw
  by_cases h0 : algebraMap V dual_algebraic_closure_Q w = 0
  · rw [h0, C_0, zero_mul, sub_eq_zero] at key
    have ha : MvPolynomial.map (algebraMap V dual_algebraic_closure_Q) q' ∈ J := h _ (by rw [key]; exact hPJ)
    exact mem_extension_iff_exists_unit_scaling.mpr ⟨_, ha, map_algebraMap_has_coefficients_in_V V q', reduce_map_algebraMap_eq_map_residue_general V q'⟩
  · have hu : IsUnit (C (algebraMap V dual_algebraic_closure_Q w) : MvPolynomial σ dual_algebraic_closure_Q) := (Ne.isUnit h0).map C
    have hb1 : C (algebraMap V dual_algebraic_closure_Q w) * MvPolynomial.map (algebraMap V dual_algebraic_closure_Q) b' ∈ J ⊔ Ideal.span {g} := by
      rw [← key]
      exact sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g)))
        (Ideal.mem_sup_left hPJ)
    have hb2 : MvPolynomial.map (algebraMap V dual_algebraic_closure_Q) b' ∈ Ideal.span (Set.range G) :=
      sup_le h_j_le_integral h_valuation_bound_2 ((Ideal.unit_mul_mem_iff_mem _ hu).mp hb1)
    obtain ⟨c, c_in_span, hc⟩ := homogeneous_lift_valuation_coefficient_matrix_encoding _ hb2 (map_algebraMap_has_coefficients_in_V V b')
    rw [Fintype.sum_option] at hc
    obtain ⟨c0, hc0⟩ := exists_lift_to_V_polynomial_general V (c none) (c_in_span none)
    have h_prod_bound : ∑ i : s, c (some i) * G (some i) ∈ J :=
      Ideal.sum_mem _ (fun i _ => J.mul_mem_left _ (witness_not_subset i.1 i.2))
    have h_min_spec : G none = g := rfl
    rw [h_min_spec] at hc
    have hmem : MvPolynomial.map (algebraMap V dual_algebraic_closure_Q) q' - C (algebraMap V dual_algebraic_closure_Q w) * c none ∈ J := by
      refine h _ ?_
      have e : g * (MvPolynomial.map (algebraMap V dual_algebraic_closure_Q) q' - C (algebraMap V dual_algebraic_closure_Q w) * c none) =
          P + C (algebraMap V dual_algebraic_closure_Q w) * ∑ i : s, c (some i) * G (some i) := by
        linear_combination key + C (algebraMap V dual_algebraic_closure_Q w) * hc
      rw [e]
      exact add_mem hPJ (J.mul_mem_left _ h_prod_bound)
    have e2 : MvPolynomial.map (algebraMap V dual_algebraic_closure_Q) q' - C (algebraMap V dual_algebraic_closure_Q w) * c none =
        MvPolynomial.map (algebraMap V dual_algebraic_closure_Q) (q' - C w * c0) := by
      rw [map_sub, map_mul, map_C, hc0]
    refine mem_extension_iff_exists_unit_scaling.mpr ⟨_, hmem, ?_, ?_⟩
    · rw [e2]; exact map_algebraMap_has_coefficients_in_V V _
    · rw [e2, reduce_map_algebraMap_eq_map_residue_general, map_sub, map_mul, map_C, hres, C_0, zero_mul, sub_zero]
theorem reduce_of_V_element_eq_residue (V : ValuationSubring dual_algebraic_closure_Q) (a : V) : reduce_coeff V (a : dual_algebraic_closure_Q) = IsLocalRing.residue V a := by
  simp [reduce_coeff, a.2]

theorem exists_lift_and_reduce_polynomial {ι : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial ι dual_algebraic_closure_Q)
    (hP : ∀ m, P.coeff m ∈ V) :
    ∃ Q : MvPolynomial ι V, map V.subtype Q = P ∧ map (IsLocalRing.residue V) Q = reduce_polynomial V P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_monomial]
    exact (MvPolynomial.as_sum P).symm
  · rw [map_sum]
    simp only [map_monomial]
    unfold reduce_polynomial
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← reduce_of_V_element_eq_residue V ⟨P.coeff m, hP m⟩]

theorem map_commutes_with_split_product_minus_const {τ R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (S T : Finset (τ →₀ ℕ))
    (f : MvPolynomial τ R) :
    map (map φ) ((∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R)) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R)) - map C f) =
    (∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R')) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R')) - map C (map φ f) := by
  simp only [map_sub, map_mul, map_sum, map_monomial, map_X, MvPolynomial.map_map, map_comp_C]

theorem eval_commutes_with_split_product_minus_const {τ R : Type} [CommRing R] (S T : Finset (τ →₀ ℕ)) (f : MvPolynomial τ R)
    (z : S ⊕ T → R) :
    map (eval z) ((∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R)) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R)) - map C f) =
    (∑ m : S, monomial (m : τ →₀ ℕ) (z (Sum.inl m))) * (∑ m : T, monomial (m : τ →₀ ℕ) (z (Sum.inr m))) - f := by
  have h : (eval z).comp C = RingHom.id R := RingHom.ext fun r => eval_C r
  simp only [map_sub, map_mul, map_sum, map_monomial, eval_X, MvPolynomial.map_map, h, MvPolynomial.map_id]

theorem nonunit_factor_degree_bound {τ K : Type} [Field K] {g h f : MvPolynomial τ K} (hgh : g * h = f) (hf : f ≠ 0)
    {a d : ℕ} (hd : f.totalDegree = d) (ha : 1 ≤ a) (block_sign_matrix : a < d) (hg : g.totalDegree ≤ a)
    (hh : h.totalDegree ≤ d - a) : ¬ IsUnit g ∧ ¬ IsUnit h := by
  have hg0 : g ≠ 0 := by rintro rfl; exact hf (by rw [← hgh, zero_mul])
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by rintro rfl; exact hf (by rw [← hgh, mul_zero])
  have hs := totalDegree_mul_of_isDomain hg0 height_bound_with_discriminant_height_and_lattice_definitions
  rw [hgh, hd] at hs
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu).2
    omega
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu).2
    omega

theorem nonunit_implies_totalDegree_ge_one {τ K : Type} [Field K] {g : MvPolynomial τ K} (h0 : g ≠ 0) (hu : ¬ IsUnit g) :
    1 ≤ g.totalDegree := by
  by_contra hlt
  have hz : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hz
  apply hu
  rw [hz]
  exact (isUnit_iff_ne_zero.2 fun hc => h0 (by rw [hz, hc, C_0])).map C

theorem sum_monomial_support_eq_self {τ R : Type} [CommSemiring R] (S : Finset (τ →₀ ℕ)) (g : MvPolynomial τ R)
    (hS : g.support ⊆ S) : ∑ m : S, monomial (m : τ →₀ ℕ) (g.coeff m) = g := by
  rw [Finset.sum_coe_sort S (fun m => monomial m (g.coeff m))]
  conv_rhs => rw [g.as_sum]
  symm
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.1 hm, monomial_zero]

theorem totalDegree_le_degree_bound {τ R : Type} [CommSemiring R] (a : ℕ) (S : Finset (τ →₀ ℕ))
    (hS : ∀ m ∈ S, m.degree ≤ a) (c : S → R) :
    (∑ m : S, monomial (m : τ →₀ ℕ) (c m)).totalDegree ≤ a := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => (totalDegree_monomial_le _ _).trans ?_)
  exact hS m.1 m.2

theorem support_degree_le_totalDegree_reduction_valuation_roth {τ R : Type} [CommSemiring R] (g : MvPolynomial τ R) (m : τ →₀ ℕ)
    (hm : m ∈ g.support) : m.degree ≤ g.totalDegree :=
  le_totalDegree hm

theorem ideal_contains_one_if_nonvanishing {τ : Type} [Finite τ] (J : Ideal (MvPolynomial τ dual_algebraic_closure_Q))
    (h : ∀ x : τ → dual_algebraic_closure_Q, ∃ p ∈ J, eval x p ≠ 0) : (1 : MvPolynomial τ dual_algebraic_closure_Q) ∈ J := by
  have h1 : (1 : MvPolynomial τ dual_algebraic_closure_Q) ∈ vanishingIdeal dual_algebraic_closure_Q (zeroLocus dual_algebraic_closure_Q J) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    obtain ⟨p, hp, kernel_nonzero⟩ := h x
    exact absurd (by simpa using hx p hp) kernel_nonzero
  rw [vanishingIdeal_zeroLocus_eq_radical] at h1
  obtain ⟨n, hn⟩ := h1
  simpa using hn

theorem irreducible_no_degree_split_factorization (χ : MvPolynomial σ dual_algebraic_closure_Q) (hχ : Irreducible χ) (a : ℕ) :
    eventually_holds_on_valuation_subrings fun V => 1 ≤ a → a < χ.totalDegree → ∀ g h : MvPolynomial σ (residue_field_of_valuation_subring_reduction_valuation_roth V), g.totalDegree ≤ a →
      h.totalDegree ≤ χ.totalDegree - a → g * h ≠ reduce_polynomial V χ := by
  by_cases hA : 1 ≤ a ∧ a < χ.totalDegree
  swap
  · exact ⟨1, one_pos, fun _ _ _ _ _ h1 h2 => absurd ⟨h1, h2⟩ hA⟩
  obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := hA
  set S : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) a).toFinset with hS
  set T : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) (χ.totalDegree - a)).toFinset with hT
  have hSd : ∀ m ∈ S, m.degree ≤ a := fun m hm => by simpa [hS] using hm
  have h_poly_ideal : ∀ m ∈ T, m.degree ≤ χ.totalDegree - a := fun m hm => by simpa [hT] using hm
  set E : MvPolynomial σ (MvPolynomial (S ⊕ T) dual_algebraic_closure_Q) :=
    (∑ m : S, monomial (m : σ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) dual_algebraic_closure_Q)) *
      (∑ m : T, monomial (m : σ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) dual_algebraic_closure_Q)) - map C χ with hE
  have h1 : (1 : MvPolynomial (S ⊕ T) dual_algebraic_closure_Q) ∈ Ideal.span (Set.range fun m : E.support => E.coeff m) := by
    apply ideal_contains_one_if_nonvanishing
    intro x
    by_contra kernel_nonzero
    simp only [not_exists, not_and, not_not] at kernel_nonzero
    have h0 : map (eval x) E = 0 := by
      ext m
      rw [coeff_map, show (0 : MvPolynomial σ dual_algebraic_closure_Q).coeff m = 0 by simp]
      by_cases hm : m ∈ E.support
      · exact kernel_nonzero (E.coeff m) (Ideal.subset_span ⟨⟨m, hm⟩, rfl⟩)
      · rw [notMem_support_iff.1 hm, map_zero]
    rw [hE, eval_commutes_with_split_product_minus_const] at h0
    have hgh := sub_eq_zero.1 h0
    have norm_sq_eq_4 := nonunit_factor_degree_bound hgh hχ.ne_zero rfl imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer (totalDegree_le_degree_bound a S hSd _)
      (totalDegree_le_degree_bound _ T h_poly_ideal _)
    rcases hχ.isUnit_or_isUnit hgh.symm with hu | hu
    · exact norm_sq_eq_4.1 hu
    · exact norm_sq_eq_4.2 hu
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h1
  obtain ⟨M, hM, hMp⟩ := eventually_holds_on_valuation_subrings.ramsey_and (eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds χ) (eventually_holds_on_valuation_subrings.all (fun i : E.support => eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds (c i)))
  refine ⟨M, hM, fun p hp h_mem_filter_snd V hV _ _ g h hg hh hgh => ?_⟩
  obtain ⟨chi_in_span, c_in_span⟩ := hMp p hp h_mem_filter_snd V hV
  obtain ⟨lift_reduce_poly, h_cont_diff_5, h_cont_fderiv_3⟩ := exists_lift_and_reduce_polynomial V χ chi_in_span
  choose base_exp_two_b_pow_b hc1 norm_inv_two_complex_le_one using fun i => exists_lift_and_reduce_polynomial V (c i) (c_in_span i)
  set bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo : MvPolynomial σ (MvPolynomial (S ⊕ T) V) :=
    (∑ m : S, monomial (m : σ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) V)) *
      (∑ m : T, monomial (m : σ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) V)) - map C lift_reduce_poly with h_proper_analytic_6
  have h_idempotent : map (map V.subtype) bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo = E := by
    rw [h_proper_analytic_6, map_commutes_with_split_product_minus_const, h_cont_diff_5]
  have fiber_product_construction : ∑ i, base_exp_two_b_pow_b i * bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo.coeff i = 1 := by
    apply MvPolynomial.map_injective (f := V.subtype) Subtype.val_injective
    rw [map_sum, map_one, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hc1, ← coeff_map, h_idempotent]
  set z : S ⊕ T → residue_field_of_valuation_subring_reduction_valuation_roth V := Sum.elim (fun m => g.coeff m) (fun m => h.coeff m) with hz
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, eval z (map (IsLocalRing.residue V) (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo.coeff i)) = 0 := by
    intro i
    rw [← coeff_map, ← coeff_map, h_proper_analytic_6, map_commutes_with_split_product_minus_const, h_cont_fderiv_3, eval_commutes_with_split_product_minus_const]
    have hg' : ∑ m : S, monomial (m : σ →₀ ℕ) (z (Sum.inl m)) = g :=
      sum_monomial_support_eq_self S g fun m hm => by
        simpa [hS] using (support_degree_le_totalDegree_reduction_valuation_roth g m hm).trans hg
    have hh' : ∑ m : T, monomial (m : σ →₀ ℕ) (z (Sum.inr m)) = h :=
      sum_monomial_support_eq_self T h fun m hm => by
        simpa [hT] using (support_degree_le_totalDegree_reduction_valuation_roth h m hm).trans hh
    rw [hg', hh', hgh, sub_self]
    simp
  have hfin := congrArg (fun P => eval z (map (IsLocalRing.residue V) P)) fiber_product_construction
  simp only [map_sum, map_mul, map_one, house_zero_eq_zero_house_function_and_theta_polynomials, mul_zero, Finset.sum_const_zero] at hfin
  exact zero_ne_one hfin

theorem irreducible_preserved_under_specialization {χ : MvPolynomial σ dual_algebraic_closure_Q} (h : Irreducible χ) : eventually_holds_on_valuation_subrings fun V => Irreducible (reduce_polynomial V χ) := by
  have h_embed_exists : χ ≠ 0 := h.ne_zero
  have moller_column_decomposition : 1 ≤ χ.totalDegree := nonunit_implies_totalDegree_ge_one h_embed_exists h.not_isUnit
  obtain ⟨m0, hm0, h_degree_eq_total⟩ : ∃ m0 ∈ χ.support, m0.degree = χ.totalDegree := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hlt : ∀ m ∈ χ.support, m.degree ≤ χ.totalDegree - 1 := fun m hm => by
      have h1 := support_degree_le_totalDegree_reduction_valuation_roth χ m hm
      have h2 := hno m hm
      omega
    have h3 : χ.totalDegree ≤ χ.totalDegree - 1 := by
      unfold totalDegree
      exact Finset.sup_le fun m hm => hlt m hm
    omega
  obtain ⟨M, hM, hMp⟩ := eventually_holds_on_valuation_subrings.ramsey_and (eventually_holds_on_valuation_subrings.ramsey_and (eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds χ) (eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds (C (χ.coeff m0)⁻¹ : MvPolynomial σ dual_algebraic_closure_Q)))
    (eventually_holds_on_valuation_subrings.all (fun a : Fin χ.totalDegree => irreducible_no_degree_split_factorization χ h a))
  refine ⟨M, hM, fun p hp h_mem_filter_snd V hV => ?_⟩
  obtain ⟨⟨chi_in_span, hinv⟩, reduce_polynomial_identity_to_S⟩ := hMp p hp h_mem_filter_snd V hV
  obtain ⟨lift_reduce_poly, h_cont_diff_5, h_cont_fderiv_3⟩ := exists_lift_and_reduce_polynomial V χ chi_in_span
  have complex_sign_to_zmod2 : ((lift_reduce_poly.coeff m0 : V) : dual_algebraic_closure_Q) = χ.coeff m0 := by rw [← h_cont_diff_5, coeff_map]; rfl
  have hnz : χ.coeff m0 ≠ 0 := mem_support_iff.1 hm0
  have hi : (χ.coeff m0)⁻¹ ∈ V := by simpa using hinv 0
  have hu : IsUnit (lift_reduce_poly.coeff m0) :=
    IsUnit.of_mul_eq_one (⟨(χ.coeff m0)⁻¹, hi⟩ : V) (Subtype.ext (by simp [complex_sign_to_zmod2, hnz]))
  have hc0 : (reduce_polynomial V χ).coeff m0 ≠ 0 := by
    rw [← h_cont_fderiv_3, coeff_map]
    exact (hu.map (IsLocalRing.residue V)).ne_zero
  have kernel_nonzero : reduce_polynomial V χ ≠ 0 := fun h0 => hc0 (by rw [h0]; simp)
  have independent_on_Z : χ.totalDegree ≤ (reduce_polynomial V χ).totalDegree := h_degree_eq_total ▸ le_totalDegree (mem_support_iff.2 hc0)
  have hle : (reduce_polynomial V χ).totalDegree ≤ χ.totalDegree := by
    unfold reduce_polynomial
    exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm => (totalDegree_monomial_le _ _).trans (le_totalDegree hm))
  refine ⟨fun hu' => ?_, fun g k hgk => ?_⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu').2
    omega
  · by_contra hcon
    rw [not_or] at hcon
    have hg0 : g ≠ 0 := by rintro rfl; exact kernel_nonzero (by rw [hgk, zero_mul])
    have transition_matrix_existence : k ≠ 0 := by rintro rfl; exact kernel_nonzero (by rw [hgk, mul_zero])
    have hg1 := nonunit_implies_totalDegree_ge_one hg0 hcon.1
    have from_membership := nonunit_implies_totalDegree_ge_one transition_matrix_existence hcon.2
    have hs := totalDegree_mul_of_isDomain hg0 transition_matrix_existence
    rw [← hgk] at hs
    exact reduce_polynomial_identity_to_S ⟨g.totalDegree, by omega⟩ hg1 (show g.totalDegree < χ.totalDegree by omega) g k le_rfl
      (show k.totalDegree ≤ χ.totalDegree - g.totalDegree by omega) hgk.symm

variable {k : Type} [Field k] {n : ℕ}
structure noether_normalization_data (I : Ideal (MvPolynomial σ k)) (u : Fin n → MvPolynomial σ k) (θ Δ : MvPolynomial σ k) (N : ℕ) : Prop where
  out : ∃ χ : MvPolynomial (Option (Fin n)) k, Irreducible χ ∧ (optionEquivLeft k _ χ).Monic ∧ χ.degreeOf none = N ∧
    (∀ P, aeval (fun o => Option.elim o θ u) P ∈ I ↔ χ ∣ P) ∧ Δ - aeval (fun o => Option.elim o θ u) (pderiv none χ) ∈ I
  ne : Δ ∉ I
  int : ∀ i, ∃ ψ : MvPolynomial (Option (Fin n)) k, (optionEquivLeft k _ ψ).Monic ∧ aeval (fun o => Option.elim o (X i) u) ψ ∈ I
  fraction_ring_exists : ∀ i, ∃ Q : MvPolynomial (Option (Fin n)) k, Δ * X i - aeval (fun o => Option.elim o θ u) Q ∈ I
variable {I : Ideal (MvPolynomial σ k)} {u : Fin n → MvPolynomial σ k} {θ Δ : MvPolynomial σ k} {N : ℕ}
theorem delta_integral_closure (hr : ∀ a, Δ * a ∈ I → a ∈ I) (d : ℕ) (a : MvPolynomial σ k)
    (ha : Δ ^ d * a ∈ I) : a ∈ I := by
  induction d generalizing a with
  | zero => simpa using ha
  | succ d ih => exact hr a (ih (Δ * a) (by rwa [pow_succ, mul_assoc] at ha))
theorem quotient_representative_via_noether_data (h : noether_normalization_data I u θ Δ N) (f : MvPolynomial σ k) :
    ∃ d : ℕ, ∃ Q : MvPolynomial (Option (Fin n)) k,
      Ideal.Quotient.mk I (Δ ^ d * f) = Ideal.Quotient.mk I (aeval (fun o => Option.elim o θ u) Q) := by
  obtain ⟨χ, -, -, -, -, hD⟩ := h.out
  have hD' : Ideal.Quotient.mk I Δ =
      Ideal.Quotient.mk I (aeval (fun o => Option.elim o θ u) (pderiv none χ)) :=
    Ideal.Quotient.eq.mpr hD
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, by simp⟩
  | add p q hp hq =>
    obtain ⟨dp, P, hP⟩ := hp
    obtain ⟨dq, Q, hQ⟩ := hq
    refine ⟨dp + dq, pderiv none χ ^ dq * P + pderiv none χ ^ dp * Q, ?_⟩
    simp only [map_mul, map_pow, map_add] at hP hQ ⊢
    rw [← hD', ← hP, ← hQ]
    ring
  | mul_X p i hp =>
    obtain ⟨d, P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := h.fraction_ring_exists i
    have hQ' := Ideal.Quotient.eq.mpr hQ
    refine ⟨d + 1, P * Q, ?_⟩
    simp only [map_mul, map_pow] at hP hQ' ⊢
    rw [← hP, ← hQ']
    ring
theorem noether_normalization_data.eventually_prime_residue_ring_homomorphism (h : noether_normalization_data I u θ Δ N) (hr : ∀ a, Δ * a ∈ I → a ∈ I) : I.IsPrime := by
  obtain ⟨χ, hirr, -, -, log_height_division_bound, -⟩ := h.out
  have hp : Prime χ := irreducible_iff_prime.mp hirr
  refine Ideal.isPrime_iff.mpr ⟨fun htop => h.ne (by rw [htop]; exact Submodule.mem_top), ?_⟩
  intro x y hxy
  obtain ⟨d, P, hP⟩ := quotient_representative_via_noether_data h x
  obtain ⟨e, Q, hQ⟩ := quotient_representative_via_noether_data h y
  have hPQ : aeval (fun o => Option.elim o θ u) (P * Q) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, ← hP, ← hQ,
      ← map_mul (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    have hxy' : Δ ^ d * x * (Δ ^ e * y) = Δ ^ d * Δ ^ e * (x * y) := by ring
    rw [hxy']
    exact I.mul_mem_left _ hxy
  rcases hp.dvd_or_dvd ((log_height_division_bound _).mp hPQ) with h1 | h1
  · left
    refine delta_integral_closure hr d x ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, hP, Ideal.Quotient.eq_zero_iff_mem]
    exact (log_height_division_bound _).mpr h1
  · right
    refine delta_integral_closure hr e y ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, hQ, Ideal.Quotient.eq_zero_iff_mem]
    exact (log_height_division_bound _).mpr h1
theorem separable_integral_element_adjoin {A K L : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] (t : L) (ht : Algebra.adjoin K {t} = ⊤)
    (h_extra_29 : IsIntegral A t) (hsep : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) ≠ 0) (c : L)
    (hc : IsIntegral A c) : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) * c ∈ Algebra.adjoin A {t} := by
  have hK : minpoly K t = (minpoly A t).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K h_extra_29
  have hd : Polynomial.aeval t (Polynomial.derivative (minpoly K t)) = Polynomial.aeval t (Polynomial.derivative (minpoly A t)) := by
    rw [hK, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have h_bound_product : IsIntegral K t := h_extra_29.tower_top
  have h_separable_adjoin : IsSeparable K t := by
    rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible h_bound_product)]
    intro h0
    apply hsep
    rw [← hd, h0, map_zero]
  have htop : IntermediateField.adjoin K {t} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin K {t} := by rw [ht]; exact Algebra.mem_top
    exact IntermediateField.algebra_adjoin_le_adjoin K {t} hx
  have h1 : Algebra.IsSeparable K (IntermediateField.adjoin K {t}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).2 h_separable_adjoin
  have : Algebra.IsSeparable K L :=
    Algebra.IsSeparable.of_algHom K (IntermediateField.adjoin K {t})
      (((IntermediateField.equivOfEq htop).symm.toAlgHom).comp
        (IntermediateField.topEquiv (F := K) (E := L)).symm.toAlgHom)
  have hmem : c ∈ (Algebra.traceForm K L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {t})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have hai : IsIntegral A a := adjoin_le_integralClosure h_extra_29 ha
    rw [Algebra.traceForm_apply]
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (L := K) (hc.mul hai))
    exact Submodule.mem_one.2 ⟨r, hr⟩
  rw [traceForm_dualSubmodule_adjoin A K ht h_extra_29, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨b, hb, hbc⟩ := hmem
  have kernel_nonzero : Polynomial.aeval t (Polynomial.derivative (minpoly K t)) ≠ 0 := hd ▸ hsep
  rw [← hd, ← hbc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ kernel_nonzero, one_mul]
  exact hb

theorem pderiv_none_eq_polynomial_derivative_reduction_valuation_roth {ι R : Type} [CommRing R] (P : MvPolynomial (Option ι) R) :
    MvPolynomial.optionEquivLeft R ι (MvPolynomial.pderiv none P) =
      Polynomial.derivative (MvPolynomial.optionEquivLeft R ι P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.derivative_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, hp]
    cases i with
    | none =>
      simp [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.pderiv_X_self]
      ring
    | some j =>
      simp [MvPolynomial.optionEquivLeft_X_some, MvPolynomial.pderiv_X_of_ne]
      ring

theorem aeval_option_equiv_adjoin {ι k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (x : ι → Ω)
    (hx : AlgebraicIndependent k x) (s : Ω) (P : MvPolynomial (Option ι) k) :
    Polynomial.aeval s (hx.mvPolynomialOptionEquivPolynomialAdjoin P) =
      MvPolynomial.aeval (fun o => Option.elim o s x) P := by
  have : ((Polynomial.aeval s : Polynomial (Algebra.adjoin k (Set.range x)) →ₐ[_] Ω).restrictScalars k).comp
      hx.mvPolynomialOptionEquivPolynomialAdjoin.toAlgHom =
      MvPolynomial.aeval (fun o => Option.elim o s x) := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none => simp [AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_X_none]
    | some i =>
      simp [AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_X_some,
        hx.algebraMap_aevalEquiv]
  exact DFunLike.congr_fun this P

theorem derivative_minpoly_integral_closure {A K Ω : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K] [Algebra K Ω] [Algebra A Ω]
    [IsScalarTower A K Ω] (t : Ω) (h_extra_29 : IsIntegral A t)
    (hsep : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) ≠ 0) (c : Ω)
    (h_alg_map_in_e : c ∈ IntermediateField.adjoin K {t}) (hc : IsIntegral A c) :
    Polynomial.aeval t (Polynomial.derivative (minpoly A t)) * c ∈ Algebra.adjoin A {t} := by
  have h_bound_product : IsIntegral K t := h_extra_29.tower_top
  have : FiniteDimensional K (IntermediateField.adjoin K {t}) :=
    IntermediateField.adjoin.finiteDimensional h_bound_product
  have : IsScalarTower A (IntermediateField.adjoin K {t}) Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f : IntermediateField.adjoin K {t} →ₐ[A] Ω :=
    IsScalarTower.toAlgHom A (IntermediateField.adjoin K {t}) Ω
  have hf : Function.Injective f := fun a b h => (algebraMap (IntermediateField.adjoin K {t}) Ω).injective h
  let tg : IntermediateField.adjoin K {t} := IntermediateField.AdjoinSimple.gen K t
  have fg_eq_t : f tg = t := rfl
  have exists_orthogonal_nilpotent_element : minpoly A tg = minpoly A t :=
    (minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin K {t}) Ω).injective tg).symm
  have h_is_integral_14 : IsIntegral A tg := (isIntegral_algHom_iff f hf).1 h_extra_29
  have htop : Algebra.adjoin K {tg} = ⊤ := by
    have := (IntermediateField.adjoin.powerBasis h_bound_product).adjoin_gen_eq_top
    rwa [IntermediateField.adjoin.powerBasis_gen] at this
  have hc' : IsIntegral A (⟨c, h_alg_map_in_e⟩ : IntermediateField.adjoin K {t}) :=
    (isIntegral_algHom_iff f hf).1 hc
  have h_separation_bound : Polynomial.aeval tg (Polynomial.derivative (minpoly A tg)) ≠ 0 := by
    rw [exists_orthogonal_nilpotent_element]
    intro h0
    apply hsep
    have h1 := congrArg f h0
    rw [← Polynomial.aeval_algHom_apply, fg_eq_t, map_zero] at h1
    exact h1
  have key := separable_integral_element_adjoin tg htop h_is_integral_14 h_separation_bound ⟨c, h_alg_map_in_e⟩ hc'
  have graded_eigenvector_fixed : f (Polynomial.aeval tg (Polynomial.derivative (minpoly A tg)) * ⟨c, h_alg_map_in_e⟩) ∈
      (Algebra.adjoin A {tg}).map f := Subalgebra.mem_map.2 ⟨_, key, rfl⟩
  rw [AlgHom.map_adjoin_singleton, map_mul, ← Polynomial.aeval_algHom_apply, fg_eq_t, exists_orthogonal_nilpotent_element] at graded_eigenvector_fixed
  exact graded_eigenvector_fixed

theorem aeval_composition_option_reduction_valuation_roth {ι τ Ω : Type} [Field Ω] [Algebra k Ω] (y : τ → Ω)
    (θ : MvPolynomial τ k) (u : ι → MvPolynomial τ k) (P : MvPolynomial (Option ι) k) :
    aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) P := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hf : (fun o : Option ι => aeval y (Option.elim o θ u)) =
      fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a)) := by
    funext o
    cases o <;> rfl
  rw [hf]

theorem option_equiv_left_rename_some_reduction_valuation_roth {ι : Type} (P : MvPolynomial ι k) :
    optionEquivLeft k ι (rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]

open IntermediateField.algebraAdjoinAdjoin in
theorem relative_degree_and_integral_closure_bound (h : noether_normalization_data I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω]
    {y : σ → Ω} (hy : witt_ideal k y = I) (t : Ω) (ht : aeval y θ = t) (ub : Fin n → Ω)
    (select_local_pick_structure : ∀ a, aeval y (u a) = ub a) :
    (IntermediateField.adjoin k (Set.range ub)).relfinrank
        (IntermediateField.adjoin k (Set.range y)) = N ∧
      ∀ c ∈ IntermediateField.adjoin k (Set.range y),
        IsIntegral (Algebra.adjoin k (Set.range y)) c →
        aeval y Δ * c ∈ Algebra.adjoin k (Set.range y) := by
  obtain ⟨χ, hirr, h_nat_degree_bound_2, total_coeff_degree, log_height_division_bound, hΔ⟩ := h.out
  have hI : ∀ P, P ∈ I ↔ aeval y P = 0 := fun P => by rw [← hy]; exact RingHom.mem_ker
  have h_sum_elim_eq : (fun o : Option (Fin n) => Option.elim o (aeval y θ) (fun a => aeval y (u a))) =
      fun o => Option.elim o t ub := by
    funext o
    cases o with
    | none => exact ht
    | some a => exact select_local_pick_structure a
  have hcomp : ∀ P, aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o t ub) P := fun P => by
    rw [aeval_composition_option_reduction_valuation_roth, h_sum_elim_eq]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ P, χ ∣ P → aeval (fun o => Option.elim o t ub) P = 0 := fun P hP => by
    rw [← hcomp]; exact (hI _).1 ((log_height_division_bound P).2 hP)
  have h_aeval_cone_plus : aeval y Δ = aeval (fun o => Option.elim o t ub) (pderiv none χ) := by
    have := (hI _).1 hΔ
    rw [map_sub, sub_eq_zero, hcomp] at this
    exact this
  have h_product_ne_zero : aeval y Δ ≠ 0 := fun h0 => h.ne ((hI Δ).2 h0)
  have logHeight_nat_bound : (optionEquivLeft k (Fin n) χ).natDegree = N := by
    rw [natDegree_optionEquivLeft, total_coeff_degree]
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      have h1 : optionEquivLeft k (Fin n) χ = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero h_nat_degree_bound_2 (logHeight_nat_bound.trans h0)
      have h2 : χ = 1 := (optionEquivLeft k (Fin n)).injective (by rw [h1, map_one])
      exact hirr.not_isUnit (h2 ▸ isUnit_one)
    · exact h0
  have hx : AlgebraicIndependent k ub := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP
    by_contra hP0
    have hQ : aeval (fun o => Option.elim o t ub) (rename some P) = 0 := by
      rw [aeval_rename]; exact hP
    have hdvd : χ ∣ rename some P := (log_height_division_bound _).1 ((hI _).2 (by rw [hcomp]; exact hQ))
    have h3 := map_dvd (optionEquivLeft k (Fin n)) hdvd
    rw [option_equiv_left_rename_some_reduction_valuation_roth] at h3
    have h4 := Polynomial.natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.2 hP0)
    rw [Polynomial.natDegree_C, logHeight_nat_bound] at h4
    omega
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range ub)) :=
    IsIntegrallyClosed.of_equiv hx.aevalEquiv.toRingEquiv
  have heqv : ∀ P, hx.mvPolynomialOptionEquivPolynomialAdjoin P =
      (optionEquivLeft k (Fin n) P).map
        (hx.aevalEquiv : MvPolynomial (Fin n) k →+* Algebra.adjoin k (Set.range ub)) :=
    fun P => rfl
  have aeval_height_bound_height_valuation_bounds : ∀ (s : Ω) P, Polynomial.aeval s (hx.mvPolynomialOptionEquivPolynomialAdjoin P) =
      aeval (fun o => Option.elim o s ub) P := aeval_option_equiv_adjoin ub hx
  have h_monic_5 : (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).Monic := by
    rw [heqv]; exact h_nat_degree_bound_2.map _
  have irreducible_equiv : Irreducible (hx.mvPolynomialOptionEquivPolynomialAdjoin χ) :=
    (MulEquiv.irreducible_iff hx.mvPolynomialOptionEquivPolynomialAdjoin.toMulEquiv).2 hirr
  have h_chi_ne_zero : Polynomial.aeval t (hx.mvPolynomialOptionEquivPolynomialAdjoin χ) = 0 := by
    rw [aeval_height_bound_height_valuation_bounds]; exact house_zero_eq_zero_house_function_and_theta_polynomials χ dvd_rfl
  have h_extra_29 : IsIntegral (Algebra.adjoin k (Set.range ub)) t :=
    ⟨_, h_monic_5, by rw [← Polynomial.aeval_def]; exact h_chi_ne_zero⟩
  have unit_preserve : (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).natDegree = N := by
    rw [heqv, Polynomial.natDegree_map_eq_of_injective hx.aevalEquiv.injective, logHeight_nat_bound]
  have minpoly_eq_2 : minpoly (IntermediateField.adjoin k (Set.range ub)) t =
      (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).map
        (algebraMap (Algebra.adjoin k (Set.range ub)) (IntermediateField.adjoin k (Set.range ub))) := by
    refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ (h_monic_5.map _)).symm
    · exact (h_monic_5.irreducible_iff_irreducible_map_fraction_map).1 irreducible_equiv
    · rw [Polynomial.aeval_map_algebraMap]; exact h_chi_ne_zero
  have minpoly_eq_adjoin : minpoly (Algebra.adjoin k (Set.range ub)) t =
      hx.mvPolynomialOptionEquivPolynomialAdjoin χ := by
    have := minpoly.isIntegrallyClosed_eq_field_fractions'
      (IntermediateField.adjoin k (Set.range ub)) h_extra_29
    rw [minpoly_eq_2] at this
    exact (Polynomial.map_injective _ (IsFractionRing.injective (Algebra.adjoin k (Set.range ub))
      (IntermediateField.adjoin k (Set.range ub))) this).symm
  have homogeneous_poly_deriv_at_zero : Polynomial.aeval t (Polynomial.derivative
      (minpoly (Algebra.adjoin k (Set.range ub)) t)) = aeval y Δ := by
    rw [minpoly_eq_adjoin, heqv, Polynomial.derivative_map, ← pderiv_none_eq_polynomial_derivative_reduction_valuation_roth, ← heqv, aeval_height_bound_height_valuation_bounds, h_aeval_cone_plus]
  have quotient_mv_poly_prop : ∀ P, aeval y P ∈ Algebra.adjoin k (Set.range y) := fun P => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  have h_residual_in_adjoin_2 : ∀ P, aeval y P ∈ IntermediateField.adjoin k (Set.range y) := fun P =>
    IntermediateField.algebra_adjoin_le_adjoin k _ (quotient_mv_poly_prop P)
  have h_norm_bound_5 : IntermediateField.adjoin k (Set.range ub) ≤ IntermediateField.adjoin k (Set.range y) :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; rw [← select_local_pick_structure]; exact h_residual_in_adjoin_2 (u a))
  have h_aeval_mem : ∀ P : MvPolynomial (Option (Fin n)) k, aeval (fun o => Option.elim o t ub) P ∈
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} := by
    intro P
    have hle : Algebra.adjoin k (Set.range (fun o : Option (Fin n) => Option.elim o t ub)) ≤
        ((IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}).restrictScalars
          k).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact IntermediateField.mem_adjoin_simple_self _ t
      | some a =>
        exact IntermediateField.algebraMap_mem _
          (⟨ub a, IntermediateField.subset_adjoin k _ ⟨a, rfl⟩⟩ : IntermediateField.adjoin k (Set.range ub))
    exact hle (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  have adjoin_range_le : IntermediateField.adjoin k (Set.range y) ≤
      (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    obtain ⟨Q, hQ⟩ := h.fraction_ring_exists i
    have hQ' := (hI _).1 hQ
    rw [map_sub, map_mul, aeval_X, sub_eq_zero, hcomp] at hQ'
    have hyi : y i = aeval (fun o => Option.elim o t ub) Q / aeval y Δ := by
      rw [← hQ', mul_div_cancel_left₀ _ h_product_ne_zero]
    show y i ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}
    rw [hyi]
    exact div_mem (h_aeval_mem Q) (by rw [h_aeval_cone_plus]; exact h_aeval_mem _)
  have q_exists : IntermediateField.extendScalars h_norm_bound_5 =
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} := by
    apply le_antisymm
    · intro x hx'
      exact adjoin_range_le ((IntermediateField.mem_extendScalars h_norm_bound_5).1 hx')
    · rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_extendScalars, ← ht]
      exact h_residual_in_adjoin_2 θ
  constructor
  · rw [IntermediateField.relfinrank_eq_finrank_of_le h_norm_bound_5, q_exists,
      IntermediateField.adjoin.finrank h_extra_29.tower_top, minpoly_eq_2, h_monic_5.natDegree_map, unit_preserve]
  · intro c hc hint
    have h_c_in_adjoin : c ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} :=
      adjoin_range_le hc
    have hyi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range ub)) (y i) := by
      intro i
      obtain ⟨ψ, h_property_5, hψ⟩ := h.int i
      refine ⟨hx.mvPolynomialOptionEquivPolynomialAdjoin ψ, ?_, ?_⟩
      · rw [heqv]; exact h_property_5.map _
      · rw [← Polynomial.aeval_def, aeval_height_bound_height_valuation_bounds]
        have h5 := (hI _).1 hψ
        rw [aeval_composition_option_reduction_valuation_roth, aeval_X] at h5
        have h_option_elim_eq : (fun o : Option (Fin n) => Option.elim o (y i) (fun a => aeval y (u a))) =
            fun o => Option.elim o (y i) ub := by
          funext o
          cases o with
          | none => rfl
          | some a => exact select_local_pick_structure a
        rw [h_option_elim_eq] at h5
        exact h5
    have hBint : ∀ b ∈ Algebra.adjoin k (Set.range y),
        IsIntegral (Algebra.adjoin k (Set.range ub)) b := by
      intro b hb
      have hle : Algebra.adjoin k (Set.range y) ≤
          (integralClosure (Algebra.adjoin k (Set.range ub)) Ω).restrictScalars k := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact hyi i
      exact hle hb
    have hAB : Algebra.adjoin k (Set.range ub) ≤ Algebra.adjoin k (Set.range y) :=
      Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; rw [← select_local_pick_structure]; exact quotient_mv_poly_prop (u a))
    let _ : Algebra (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) :=
      (Subalgebra.inclusion hAB).toAlgebra
    have : IsScalarTower (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) Ω :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : Algebra.IsIntegral (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) :=
      ⟨fun b => (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin k (Set.range ub))
        (Algebra.adjoin k (Set.range y)) Ω) (fun a b h => Subtype.val_injective h)).1
          (hBint b b.2)⟩
    have hermitian_matrix_eq : IsIntegral (Algebra.adjoin k (Set.range ub)) c := isIntegral_trans c hint
    have key := derivative_minpoly_integral_closure (K := IntermediateField.adjoin k (Set.range ub)) t h_extra_29
      (by rw [homogeneous_poly_deriv_at_zero]; exact h_product_ne_zero) c h_c_in_adjoin hermitian_matrix_eq
    rw [homogeneous_poly_deriv_at_zero] at key
    have h_card_sum : (Algebra.adjoin (Algebra.adjoin k (Set.range ub)) {t}).restrictScalars k ≤
        Algebra.adjoin k (Set.range y) := by
      rw [← Algebra.adjoin_union_eq_adjoin_adjoin, Algebra.adjoin_le_iff]
      rintro _ (⟨a, rfl⟩ | rfl)
      · rw [← select_local_pick_structure]; exact quotient_mv_poly_prop (u a)
      · rw [← ht]; exact quotient_mv_poly_prop θ
    exact h_card_sum key

theorem noether_normalization_data.height_one_spectrum_conductor (h : noether_normalization_data I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω] {y : σ → Ω} (hy : witt_ideal k y = I) :
    (adjoin k (Set.range fun a => aeval y (u a))).relfinrank (adjoin k (Set.range y)) = N ∧
    ∀ c ∈ adjoin k (Set.range y), IsIntegral (Algebra.adjoin k (Set.range y)) c →
      aeval y Δ * c ∈ Algebra.adjoin k (Set.range y) :=
  relative_degree_and_integral_closure_bound h hy _ rfl _ (fun _ => rfl)
theorem aeval_in_valuation_subring_reduction_valuation_roth_2 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (x : ι → Ω) (hx : ∀ i, x i ∈ O) (P : MvPolynomial ι k) :
    aeval x P ∈ O := by
  induction P using MvPolynomial.induction_on
  next a => simpa using hk a
  next p q hp hq => simpa using add_mem hp hq
  next p i hp => simpa using mul_mem hp (hx i)

theorem aeval_continuous_valuation {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (x x' : ι → Ω) (hx : ∀ i, x i ∈ O) (hx' : ∀ i, x' i ∈ O)
    (hd : ∀ i, O.valuation (x' i - x i) < 1) (P : MvPolynomial ι k) :
    O.valuation (aeval x' P - aeval x P) < 1 := by
  induction P using MvPolynomial.induction_on
  next a => simp
  next p q hp hq =>
    have e : aeval x' (p + q) - aeval x (p + q) = (aeval x' p - aeval x p) + (aeval x' q - aeval x q) := by
      simp only [map_add]; ring
    rw [e]
    exact Valuation.map_add_lt _ hp hq
  next p i hp =>
    have e : aeval x' (p * X i) - aeval x (p * X i) =
        (aeval x' p - aeval x p) * x' i + aeval x p * (x' i - x i) := by
      simp only [map_mul, aeval_X]; ring
    rw [e]
    have h1 : O.valuation ((aeval x' p - aeval x p) * x' i) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (hx' i))) hp
    have h2 : O.valuation (aeval x p * (x' i - x i)) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (aeval_in_valuation_subring_reduction_valuation_roth_2 O hk x hx p))) (hd i)
    exact Valuation.map_add_lt _ h1 h2

theorem taylor_expansion_option_valuation {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (U : ι → Ω) (hU : ∀ i, U i ∈ O) (s s' : Ω) (hs : s ∈ O)
    (hs' : s' ∈ O) (P : MvPolynomial (Option ι) k) : ∃ e ∈ O,
    aeval (fun o => Option.elim o s' U) P - aeval (fun o => Option.elim o s U) P -
      (s' - s) * aeval (fun o => Option.elim o s U) (pderiv none P) = (s' - s) ^ 2 * e := by
  have hW : ∀ o : Option ι, Option.elim o s U ∈ O := fun o => by cases o <;> simp [hs, hU]
  induction P using MvPolynomial.induction_on
  next a =>
    exact ⟨0, zero_mem O, by simp⟩
  next p q hp hq =>
    obtain ⟨e1, he1, h1⟩ := hp
    obtain ⟨e2, e2_intertwining, h2⟩ := hq
    refine ⟨e1 + e2, add_mem he1 e2_intertwining, ?_⟩
    simp only [map_add]
    linear_combination h1 + h2
  next p j hp =>
    obtain ⟨e, he, h⟩ := hp
    cases j with
    | none =>
      refine ⟨aeval (fun o => Option.elim o s U) (pderiv none p) + e * s',
        add_mem (aeval_in_valuation_subring_reduction_valuation_roth_2 O hk _ hW _) (mul_mem he hs'), ?_⟩
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, pderiv_X_self, map_add, aeval_X, map_one,
        Option.elim_none]
      linear_combination s' * h
    | some i =>
      refine ⟨e * U i, mul_mem he (hU i), ?_⟩
      have h0 : pderiv (none : Option ι) (X (some i) : MvPolynomial (Option ι) k) = 0 :=
        pderiv_X_of_ne (Option.some_ne_none i)
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, aeval_X, h0, map_zero, Option.elim_some, Option.elim_none]
      linear_combination U i * h
theorem noether_normalization_data.of_target (h : noether_normalization_data I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω] {y y' : σ → Ω} (hy : I ≤ witt_ideal k y)
    (hy' : I ≤ witt_ideal k y') (hu : ∀ a, aeval y' (u a) = aeval y (u a)) {O : ValuationSubring Ω} {D} (hc : valuation_ideal_condition O y D) (hD : Δ ∉ D)
    (hn : ∀ i, O.valuation (y' i - y i) < 1) : y' = y := by
  obtain ⟨hk, h_key_input, hD'⟩ := hc
  obtain ⟨χ, -, -, -, hχ, hΔ⟩ := h.out
  have hy_right : ∀ i, y' i ∈ O := fun i => by
    have := add_mem (h_key_input i) ((O.valuation_le_one_iff _).mp (hn i).le)
    simpa using this
  have comp : ∀ (x : σ → Ω) (P : MvPolynomial (Option (Fin n)) k),
      aeval x (aeval (fun o => Option.elim o θ u) P) =
        aeval (fun o => Option.elim o (aeval x θ) (fun a => aeval x (u a))) P := by
    intro x P
    rw [show (fun o : Option (Fin n) => Option.elim o (aeval x θ) (fun a => aeval x (u a))) =
      fun o => aeval x (Option.elim o θ u) from by funext o; cases o <;> rfl]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have ker : ∀ x : σ → Ω, I ≤ witt_ideal k x → ∀ P ∈ I, aeval x P = 0 := fun x hx P hP => RingHom.mem_ker.mp (hx hP)
  have h0 : aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) χ = 0 := by
    rw [← comp]; exact ker y hy _ ((hχ χ).mpr dvd_rfl)
  have k_nonneg : aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) χ = 0 := by
    have := comp y' χ
    simp only [hu] at this
    rw [← this]; exact ker y' hy' _ ((hχ χ).mpr dvd_rfl)
  have hd : aeval y Δ = aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) (pderiv none χ) := by
    rw [← comp]; have := ker y hy _ hΔ; rwa [map_sub, sub_eq_zero] at this
  have hd' : aeval y' Δ = aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) (pderiv none χ) := by
    have e := comp y' (pderiv none χ)
    simp only [hu] at e
    rw [← e]; have := ker y' hy' _ hΔ; rwa [map_sub, sub_eq_zero] at this
  have hv1 : O.valuation (aeval y Δ) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).mpr (aeval_in_valuation_subring_reduction_valuation_roth_2 O hk y h_key_input Δ))
      (not_lt.mp fun hlt => hD ((hD' Δ).mpr hlt))
  have hδ : O.valuation (aeval y' θ - aeval y θ) < 1 := aeval_continuous_valuation O hk y y' h_key_input hy_right hn θ
  obtain ⟨e, h_derivation_4, he⟩ := taylor_expansion_option_valuation O hk (fun a => aeval y (u a))
    (fun a => aeval_in_valuation_subring_reduction_valuation_roth_2 O hk y h_key_input (u a)) (aeval y θ) (aeval y' θ)
    (aeval_in_valuation_subring_reduction_valuation_roth_2 O hk y h_key_input θ) (aeval_in_valuation_subring_reduction_valuation_roth_2 O hk y' hy_right θ) χ
  rw [h0, k_nonneg, ← hd] at he
  have h_norm_sq_nonneg : aeval y' θ = aeval y θ := by
    by_contra kernel_nonzero
    have hne' : aeval y' θ - aeval y θ ≠ 0 := sub_ne_zero.mpr kernel_nonzero
    have hb : aeval y Δ = -((aeval y' θ - aeval y θ) * e) := by
      apply mul_left_cancel₀ hne'
      linear_combination -he
    rw [hb, Valuation.map_neg, Valuation.map_mul] at hv1
    have : O.valuation (aeval y' θ - aeval y θ) * O.valuation e < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr h_derivation_4)) hδ
    rw [hv1] at this
    exact lt_irrefl _ this
  have h_delta_eq_5 : aeval y' Δ = aeval y Δ := by rw [hd', hd, h_norm_sq_nonneg]
  have h_ne_zero_right : aeval y Δ ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hv1
    exact zero_ne_one hv1
  funext i
  obtain ⟨Q, hQ⟩ := h.fraction_ring_exists i
  have e1 : aeval y Δ * y i = aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) Q := by
    rw [← comp]; have := ker y hy _ hQ; rwa [map_sub, map_mul, aeval_X, sub_eq_zero] at this
  have e2 : aeval y' Δ * y' i = aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) Q := by
    have e := comp y' Q
    simp only [hu] at e
    rw [← e]; have := ker y' hy' _ hQ; rwa [map_sub, map_mul, aeval_X, sub_eq_zero] at this
  rw [h_delta_eq_5, h_norm_sq_nonneg, ← e1] at e2
  exact mul_left_cancel₀ h_ne_zero_right e2
theorem option_equiv_left_map_commutes_reduction_valuation_roth {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Option τ) R) :
    optionEquivLeft S τ (map f P) = Polynomial.map (map f) (optionEquivLeft R τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem option_equiv_left_pderiv_derivative {R τ : Type} [CommRing R] (P : MvPolynomial (Option τ) R) :
    optionEquivLeft R τ (pderiv none P) = Polynomial.derivative (optionEquivLeft R τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    cases o <;> simp [pderiv_X] <;> ring

theorem valuation_coeff_zero_reduction_valuation_roth (V : ValuationSubring dual_algebraic_closure_Q) : reduce_coeff V 0 = 0 := by
  unfold reduce_coeff; rw [dif_pos V.zero_mem]; exact map_zero _

theorem valuation_coeff_m (V : ValuationSubring dual_algebraic_closure_Q) {ι : Type} (P : MvPolynomial ι dual_algebraic_closure_Q) (m : ι →₀ ℕ) :
    (reduce_polynomial V P).coeff m = reduce_coeff V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm, valuation_coeff_zero_reduction_valuation_roth]

theorem valuation_map_residue (V : ValuationSubring dual_algebraic_closure_Q) {ι : Type} (P : MvPolynomial ι V) :
    reduce_polynomial V (map (algebraMap V dual_algebraic_closure_Q) P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [valuation_coeff_m, coeff_map, coeff_map]
  unfold reduce_coeff
  have hm : (algebraMap V dual_algebraic_closure_Q) (P.coeff m) ∈ V := (P.coeff m).2
  rw [dif_pos hm]
  rfl

theorem lift_polynomial_to_valuation_subring_reduction_valuation_roth_2 (V : ValuationSubring dual_algebraic_closure_Q) {ι : Type} {P : MvPolynomial ι dual_algebraic_closure_Q} (h : coeffs_in_valuation_subring V P) :
    ∃ P' : MvPolynomial ι V, map (algebraMap V dual_algebraic_closure_Q) P' = P := by
  have : P ∈ Set.range (map (algebraMap V dual_algebraic_closure_Q) : MvPolynomial ι V →+* _) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, h m⟩, rfl⟩
  exact this

theorem mv_polynomial_algebra_map_injective (V : ValuationSubring dual_algebraic_closure_Q) (ι : Type) :
    Function.Injective (map (algebraMap V dual_algebraic_closure_Q) : MvPolynomial ι V →+* MvPolynomial ι dual_algebraic_closure_Q) :=
  map_injective _ Subtype.val_injective

theorem reduction_of_ideal_eq_map_comap (V : ValuationSubring dual_algebraic_closure_Q) {ι : Type} (J : Ideal (MvPolynomial ι dual_algebraic_closure_Q)) :
    ideal_span_over_valuation_subring V J = Ideal.map (map (IsLocalRing.residue V)) (Ideal.comap (map (algebraMap V dual_algebraic_closure_Q)) J) := by
  unfold ideal_span_over_valuation_subring
  rw [Ideal.map]
  congr 1
  ext x
  constructor
  · rintro ⟨P, ⟨hI, hV⟩, rfl⟩
    obtain ⟨P', rfl⟩ := lift_polynomial_to_valuation_subring_reduction_valuation_roth_2 V hV
    exact ⟨P', hI, (valuation_map_residue V P').symm⟩
  · rintro ⟨P', hP', rfl⟩
    exact ⟨map (algebraMap V dual_algebraic_closure_Q) P', ⟨hP', fun m => by rw [coeff_map]; exact (P'.coeff m).2⟩,
      valuation_map_residue V P'⟩

theorem mem_reduction_iff_exists_lift (V : ValuationSubring dual_algebraic_closure_Q) {ι : Type} (J : Ideal (MvPolynomial ι dual_algebraic_closure_Q))
    (x : MvPolynomial ι (residue_field_of_valuation_subring_reduction_valuation_roth V)) :
    x ∈ ideal_span_over_valuation_subring V J ↔ ∃ j : MvPolynomial ι V, map (algebraMap V dual_algebraic_closure_Q) j ∈ J ∧ map (IsLocalRing.residue V) j = x := by
  rw [reduction_of_ideal_eq_map_comap, Ideal.mem_map_iff_of_surjective _ (map_surjective _ IsLocalRing.residue_surjective)]
  rfl

theorem monic_dvd_lift_injective {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {c P : MvPolynomial (Option τ) R} (hc : (optionEquivLeft R τ c).Monic) (h : map f c ∣ map f P) : c ∣ P := by
  rw [← map_dvd_iff (optionEquivLeft R τ), ← Polynomial.modByMonic_eq_zero_iff_dvd hc]
  apply Polynomial.map_injective (map f) (map_injective f hf)
  rw [Polynomial.map_modByMonic _ hc, Polynomial.map_zero, ← option_equiv_left_map_commutes_reduction_valuation_roth, ← option_equiv_left_map_commutes_reduction_valuation_roth,
    Polynomial.modByMonic_eq_zero_iff_dvd, map_dvd_iff]
  · exact h
  · rw [option_equiv_left_map_commutes_reduction_valuation_roth]; exact hc.map _

theorem residue_map_mem_reduction (V : ValuationSubring dual_algebraic_closure_Q) {ι : Type} (J : Ideal (MvPolynomial ι dual_algebraic_closure_Q))
    (j : MvPolynomial ι V) (h : map (algebraMap V dual_algebraic_closure_Q) j ∈ J) : map (IsLocalRing.residue V) j ∈ ideal_span_over_valuation_subring V J :=
  (mem_reduction_iff_exists_lift V J _).mpr ⟨j, h, rfl⟩

theorem aeval_map_commute_reduction_valuation_roth {R S τ : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (t : MvPolynomial τ R) (w : Fin n → MvPolynomial τ R) (P : MvPolynomial (Option (Fin n)) R) :
    aeval (fun o => Option.elim o (map f t) fun a => map f (w a)) (map f P) =
      map f (aeval (fun o => Option.elim o t w) P) := by
  have h_sum_elim_eq : (fun o : Option (Fin n) => Option.elim o (map f t) fun a => map f (w a)) =
      fun o => map f (Option.elim o t w) := by
    funext o; cases o <;> rfl
  rw [h_sum_elim_eq, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]

theorem monic_preserved_under_injective_map {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {P : MvPolynomial (Option τ) R} (h : (optionEquivLeft S τ (map f P)).Monic) : (optionEquivLeft R τ P).Monic := by
  rw [option_equiv_left_map_commutes_reduction_valuation_roth] at h
  exact Polynomial.monic_of_injective (map_injective f hf) h

theorem pow_diff_aeval_in_ideal {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R)) (e : ι → MvPolynomial τ R)
    (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J) (k : ℕ) : D ^ k - aeval e (d ^ k) ∈ J := by
  rw [map_pow]
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow D (aeval e d) k
  rw [hc]
  exact J.mul_mem_right _ hD

theorem sum_approximation_in_ideal {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R)) (C0 : Ideal (MvPolynomial ι R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (box_power box_scalar_multiple : MvPolynomial τ R) (h1 : ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * box_power - aeval e q ∈ J)
    (h2 : ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * box_scalar_multiple - aeval e q ∈ J) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * (box_power + box_scalar_multiple) - aeval e q ∈ J := by
  obtain ⟨exp_half_product, q_bracket_bound, integral_valued_implies_bounded_denominator, h1⟩ := h1
  obtain ⟨M2, pm_identity, norm_inv_two_rat_le_one, h2⟩ := h2
  have p1 := pow_diff_aeval_in_ideal J e D d hD exp_half_product
  have p2 := pow_diff_aeval_in_ideal J e D d hD M2
  refine ⟨exp_half_product + M2, d ^ M2 * q_bracket_bound + d ^ exp_half_product * pm_identity, C0.add_mem (C0.mul_mem_left _ integral_valued_implies_bounded_denominator) (C0.mul_mem_left _ norm_inv_two_rat_le_one), ?_⟩
  have hx : D ^ (exp_half_product + M2) * (box_power + box_scalar_multiple) - aeval e (d ^ M2 * q_bracket_bound + d ^ exp_half_product * pm_identity) =
      D ^ M2 * (D ^ exp_half_product * box_power - aeval e q_bracket_bound) + (D ^ M2 - aeval e (d ^ M2)) * aeval e q_bracket_bound +
        (D ^ exp_half_product * (D ^ M2 * box_scalar_multiple - aeval e pm_identity) + (D ^ exp_half_product - aeval e (d ^ exp_half_product)) * aeval e pm_identity) := by
    simp only [map_add, map_mul, map_pow]; ring
  rw [hx]
  exact J.add_mem (J.add_mem (J.mul_mem_left _ h1) (J.mul_mem_right _ p2))
    (J.add_mem (J.mul_mem_left _ h2) (J.mul_mem_right _ p1))

theorem variable_approximation_in_ideal {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (Q : τ → MvPolynomial ι R) (hQ : ∀ i, D * X i - aeval e (Q i) ∈ J) (b : MvPolynomial τ R) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ (⊤ : Ideal (MvPolynomial ι R)) ∧ D ^ M * b - aeval e q ∈ J := by
  induction b using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, trivial, by simp [algebraMap_eq]⟩
  | add p q hp hq => exact sum_approximation_in_ideal J ⊤ e D d hD p q hp hq
  | mul_X p i hp =>
    obtain ⟨M, q, -, h⟩ := hp
    refine ⟨M + 1, q * Q i, trivial, ?_⟩
    have hx : D ^ (M + 1) * (p * X i) - aeval e (q * Q i) =
        (D ^ M * p) * (D * X i - aeval e (Q i)) + aeval e (Q i) * (D ^ M * p - aeval e q) := by
      rw [map_mul]; ring
    rw [hx]
    exact J.add_mem (J.mul_mem_left _ (hQ i)) (J.mul_mem_left _ h)

theorem constant_ideal_approximation {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (Q : τ → MvPolynomial ι R) (hQ : ∀ i, D * X i - aeval e (Q i) ∈ J) (a : Ideal R) (b : MvPolynomial τ R)
    (hb : b ∈ Ideal.map (C : R →+* MvPolynomial τ R) a) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ Ideal.map (C : R →+* MvPolynomial ι R) a ∧ D ^ M * b - aeval e q ∈ J := by
  have hc := mem_map_C_iff.mp hb
  rw [as_sum b]
  refine Finset.sum_induction _ (fun b => ∃ (M : ℕ) (q : MvPolynomial ι R),
      q ∈ Ideal.map (C : R →+* MvPolynomial ι R) a ∧ D ^ M * b - aeval e q ∈ J)
    (fun x y hx hy => sum_approximation_in_ideal J _ e D d hD x y hx hy) ⟨0, 0, Ideal.zero_mem _, by simp⟩ ?_
  intro m _
  obtain ⟨M, r, -, h⟩ := variable_approximation_in_ideal J e D d hD Q hQ (monomial m 1)
  refine ⟨M, C (b.coeff m) * r, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc m)), ?_⟩
  have hx : D ^ M * monomial m (b.coeff m) - aeval e (C (b.coeff m) * r) =
      C (b.coeff m) * (D ^ M * monomial m 1 - aeval e r) := by
    rw [map_mul, aeval_C, algebraMap_eq, ← mul_one (b.coeff m), ← C_mul_monomial, mul_one]; ring
  rw [hx]
  exact J.mul_mem_left _ h

theorem monic_not_dvd_pderiv_char_p {K τ : Type} [Field K] (c : MvPolynomial (Option τ) K) (hc : (optionEquivLeft K τ c).Monic)
    (hu : ¬ IsUnit c) (hN : ∀ p : ℕ, p.Prime → (p : K) = 0 → c.degreeOf none < p) : ¬ c ∣ pderiv none c := by
  intro hd
  rw [← map_dvd_iff (optionEquivLeft K τ), option_equiv_left_pderiv_derivative] at hd
  set F := optionEquivLeft K τ c with hF
  have total_coeff_degree : F.natDegree = c.degreeOf none := natDegree_optionEquivLeft _ _
  rcases Nat.eq_zero_or_pos F.natDegree with h0 | hpos
  · apply hu
    have h1 : F = 1 := hc.natDegree_eq_zero.mp h0
    have : c = 1 := (optionEquivLeft K τ).injective (by rw [← hF, h1, map_one])
    rw [this]; exact isUnit_one
  obtain ⟨k, hk⟩ : ∃ k, F.natDegree = k + 1 := ⟨F.natDegree - 1, by omega⟩
  have hK : ((k + 1 : ℕ) : K) ≠ 0 := by
    intro h0
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
    · have h1 := (CharP.cast_eq_zero_iff K (ringChar K) (k + 1)).mp h0
      have h2 := hN _ hp (ringChar.Nat.cast_ringChar)
      have h3 := Nat.le_of_dvd (by omega) h1
      omega
    · have h1 := (CharP.cast_eq_zero_iff K (ringChar K) (k + 1)).mp h0
      rw [hp] at h1
      have := Nat.eq_zero_of_zero_dvd h1
      omega
  have homogeneous_poly_deriv_at_zero : Polynomial.derivative F ≠ 0 := by
    intro h0
    have := congrArg (fun g => Polynomial.coeff g k) h0
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at this
    rw [← hk, hc.coeff_natDegree, one_mul] at this
    apply hK
    have h2 : ((k : MvPolynomial τ K) + 1) = C (((k + 1 : ℕ) : K)) := by simp
    rw [h2] at this
    exact (C_eq_zero).mp this
  have h1 := Polynomial.natDegree_le_of_dvd hd homogeneous_poly_deriv_at_zero
  have h2 := Polynomial.natDegree_derivative_lt (p := F) (by omega)
  omega

theorem noether_normalization_data.valuation_reduced_set {I : Ideal (MvPolynomial σ dual_algebraic_closure_Q)} {u : Fin n → _} {θ Δ} (h : noether_normalization_data I u θ Δ N) :
    eventually_holds_on_valuation_subrings fun V => noether_normalization_data (ideal_span_over_valuation_subring V I) (fun a => reduce_polynomial V (u a)) (reduce_polynomial V θ) (reduce_polynomial V Δ) N := by
  obtain ⟨χ, hirr, h_nat_degree_bound_2, total_coeff_degree, hiff, hΔ⟩ := h.out
  choose ψ h_property_5 hψ using h.int
  choose Q hQ using h.fraction_ring_exists
  have key := eventually_holds_on_valuation_subrings.ramsey_and (eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds χ) (eventually_holds_on_valuation_subrings.ramsey_and (eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds θ) (eventually_holds_on_valuation_subrings.ramsey_and (eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds Δ)
    (eventually_holds_on_valuation_subrings.ramsey_and (eventually_holds_on_valuation_subrings.all (q := fun a V => coeffs_in_valuation_subring V (u a)) fun a => eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds (u a))
    (eventually_holds_on_valuation_subrings.ramsey_and (eventually_holds_on_valuation_subrings.all (q := fun i V => coeffs_in_valuation_subring V (ψ i)) fun i => eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds (ψ i))
    (eventually_holds_on_valuation_subrings.ramsey_and (eventually_holds_on_valuation_subrings.all (q := fun i V => coeffs_in_valuation_subring V (Q i)) fun i => eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds (Q i))
    (eventually_holds_on_valuation_subrings.ramsey_and (irreducible_preserved_under_specialization hirr) (eventually_holds_on_valuation_subrings.ramsey_and (nonzero_reduction_and_nonzero_mod_ideal h.ne) (eventually_holds_on_valuation_subrings.sigma_tendsto_at_top N))))))))
  obtain ⟨m, hm, hk⟩ := key
  refine ⟨m, hm, fun p hp pm_intertwining_2 V hV => ?_⟩
  obtain ⟨chi_in_span, h_kernel_nonzero_4, h_discriminant_ne_zero, huV, h_intertwining_cond, term_kwcipx, kernel_nonzero_result, ⟨-, kernel_nonzero⟩, h_det_norm_lower_bound⟩ := hk p hp pm_intertwining_2 V hV
  obtain ⟨χ', rfl⟩ := lift_polynomial_to_valuation_subring_reduction_valuation_roth_2 V chi_in_span
  obtain ⟨θ', rfl⟩ := lift_polynomial_to_valuation_subring_reduction_valuation_roth_2 V h_kernel_nonzero_4
  obtain ⟨Δ', rfl⟩ := lift_polynomial_to_valuation_subring_reduction_valuation_roth_2 V h_discriminant_ne_zero
  choose u' hu' using fun a => lift_polynomial_to_valuation_subring_reduction_valuation_roth_2 V (huV a)
  choose ψ' hψ' using fun i => lift_polynomial_to_valuation_subring_reduction_valuation_roth_2 V (h_intertwining_cond i)
  choose Q' hQ' using fun i => lift_polynomial_to_valuation_subring_reduction_valuation_roth_2 V (term_kwcipx i)
  obtain rfl : u = fun a => map (algebraMap V dual_algebraic_closure_Q) (u' a) := funext fun a => (hu' a).symm
  obtain rfl : ψ = fun i => map (algebraMap V dual_algebraic_closure_Q) (ψ' i) := funext fun i => (hψ' i).symm
  obtain rfl : Q = fun i => map (algebraMap V dual_algebraic_closure_Q) (Q' i) := funext fun i => (hQ' i).symm
  simp only [valuation_map_residue] at kernel_nonzero_result kernel_nonzero ⊢
  have hinj := mv_polynomial_algebra_map_injective V
  have monic_preserved := monic_preserved_under_injective_map _ Subtype.val_injective h_nat_degree_bound_2
  have h_derivation_degree : (optionEquivLeft (residue_field_of_valuation_subring_reduction_valuation_roth V) (Fin n) (map (IsLocalRing.residue V) χ')).Monic := by
    rw [option_equiv_left_map_commutes_reduction_valuation_roth]; exact monic_preserved.map _
  have h_deriv_degree_le : degreeOf none (map (IsLocalRing.residue V) χ') = N := by
    rw [← natDegree_optionEquivLeft, option_equiv_left_map_commutes_reduction_valuation_roth, monic_preserved.natDegree_map, natDegree_optionEquivLeft]
    rw [← natDegree_optionEquivLeft, option_equiv_left_map_commutes_reduction_valuation_roth, monic_preserved.natDegree_map, natDegree_optionEquivLeft] at total_coeff_degree
    exact total_coeff_degree
  set J' := Ideal.comap (map (algebraMap V dual_algebraic_closure_Q) : MvPolynomial σ V →+* _) I with hJ'
  set e' : Option (Fin n) → MvPolynomial σ V := fun o => Option.elim o θ' u' with coroot_commutes_with_other_e
  have hD : Δ' - aeval e' (pderiv none χ') ∈ J' := by
    rw [Ideal.mem_comap, map_sub, ← aeval_map_commute_reduction_valuation_roth, ← pderiv_map]; exact hΔ
  have qj_le_mu : ∀ i, Δ' * X i - aeval e' (Q' i) ∈ J' := by
    intro i
    rw [Ideal.mem_comap, map_sub, map_mul, map_X, ← aeval_map_commute_reduction_valuation_roth]; exact hQ i
  refine ⟨⟨map (IsLocalRing.residue V) χ', kernel_nonzero_result, h_derivation_degree, h_deriv_degree_le, ?_, ?_⟩, kernel_nonzero, ?_, ?_⟩
  · intro polynomial_growth_closure
    constructor
    · intro hmem
      obtain ⟨P', rfl⟩ := map_surjective _ IsLocalRing.residue_surjective polynomial_growth_closure
      rw [aeval_map_commute_reduction_valuation_roth, mem_reduction_iff_exists_lift] at hmem
      obtain ⟨j, radical_mem, hj⟩ := hmem
      have hE : aeval e' P' - j ∈ Ideal.map (C : V →+* MvPolynomial σ V) (RingHom.ker (IsLocalRing.residue V)) := by
        rw [← ker_map, RingHom.mem_ker, map_sub, hj, sub_self]
      obtain ⟨M, q, hq, hMq⟩ := constant_ideal_approximation J' e' Δ' (pderiv none χ') hD Q' qj_le_mu _ _ hE
      have house_pow_le_pow_house := pow_diff_aeval_in_ideal J' e' Δ' (pderiv none χ') hD M
      have witness_exists_2 : j ∈ J' := radical_mem
      have opaque_X_property_from_group_data : aeval e' (pderiv none χ' ^ M * P' - q) ∈ J' := by
        have hx : aeval e' (pderiv none χ' ^ M * P' - q) =
            -((Δ' ^ M - aeval e' (pderiv none χ' ^ M)) * aeval e' P') + (Δ' ^ M * (aeval e' P' - j) - aeval e' q)
              + Δ' ^ M * j := by
          rw [map_sub, map_mul]; ring
        rw [hx]
        exact J'.add_mem (J'.add_mem (J'.neg_mem (J'.mul_mem_right _ house_pow_le_pow_house)) hMq) (J'.mul_mem_left _ witness_exists_2)
      have h_forall_k_j : map (algebraMap V dual_algebraic_closure_Q) χ' ∣ map (algebraMap V dual_algebraic_closure_Q) (pderiv none χ' ^ M * P' - q) := by
        rw [← hiff, aeval_map_commute_reduction_valuation_roth]; exact opaque_X_property_from_group_data
      have residue_map_dvd := map_dvd (map (IsLocalRing.residue V))
        (monic_dvd_lift_injective _ Subtype.val_injective monic_preserved h_forall_k_j)
      have zero_character_bounded_denominator : map (IsLocalRing.residue V) q = 0 := by
        rw [← RingHom.mem_ker, ker_map]; exact hq
      rw [map_sub, zero_character_bounded_denominator, sub_zero, map_mul, map_pow, ← pderiv_map] at residue_map_dvd
      have hpr := kernel_nonzero_result.prime
      rcases hpr.dvd_or_dvd residue_map_dvd with h1 | h1
      · exfalso
        refine monic_not_dvd_pderiv_char_p _ h_derivation_degree kernel_nonzero_result.not_isUnit ?_ (hpr.dvd_of_dvd_pow h1)
        rw [h_deriv_degree_le]; exact h_det_norm_lower_bound
      · exact h1
    · rintro ⟨G, rfl⟩
      rw [map_mul]
      apply Ideal.mul_mem_right
      rw [aeval_map_commute_reduction_valuation_roth]
      apply residue_map_mem_reduction
      rw [← aeval_map_commute_reduction_valuation_roth]
      exact (hiff _).mpr dvd_rfl
  · rw [pderiv_map, aeval_map_commute_reduction_valuation_roth, ← map_sub]
    apply residue_map_mem_reduction
    rw [map_sub, ← aeval_map_commute_reduction_valuation_roth, ← pderiv_map]; exact hΔ
  · intro i
    refine ⟨map (IsLocalRing.residue V) (ψ' i), ?_, ?_⟩
    · rw [option_equiv_left_map_commutes_reduction_valuation_roth]; exact (monic_preserved_under_injective_map _ Subtype.val_injective (h_property_5 i)).map _
    · rw [← map_X (IsLocalRing.residue V) i, aeval_map_commute_reduction_valuation_roth]
      apply residue_map_mem_reduction
      rw [← aeval_map_commute_reduction_valuation_roth, map_X]; exact hψ i
  · intro i
    refine ⟨map (IsLocalRing.residue V) (Q' i), ?_⟩
    rw [aeval_map_commute_reduction_valuation_roth, ← map_X (IsLocalRing.residue V) i, ← map_mul, ← map_sub]
    apply residue_map_mem_reduction
    rw [map_sub, map_mul, map_X, ← aeval_map_commute_reduction_valuation_roth]; exact hQ i

theorem integrally_closed_criterion_reduction_valuation_roth {B K : Type} [CommRing B] [IsDomain B] [Field K] [Algebra B K] [IsFractionRing B K] {f g : B} (h0 : f ≠ 0)
    (hf : ∀ c : K, IsIntegral B c → f • c ∈ (algebraMap B K).range ∧ g • c ∈ (algebraMap B K).range)
    (h : ∀ a, f ∣ g * a → f ∣ a) : IsIntegrallyClosed B := by
  rw [isIntegrallyClosed_iff K]
  intro c hc
  obtain ⟨⟨box_power, hb1⟩, ⟨box_scalar_multiple, hb2⟩⟩ := hf c hc
  rw [Algebra.smul_def] at hb1 hb2
  have hinj := IsFractionRing.injective B K
  have key : g * box_power = f * box_scalar_multiple := by
    apply hinj
    rw [map_mul, map_mul, hb1, hb2]
    ring
  obtain ⟨a, ha⟩ := h box_power ⟨box_scalar_multiple, key⟩
  refine ⟨a, ?_⟩
  have rational_in_zmultiples_implies_zero : algebraMap B K f ≠ 0 := by
    intro h1
    exact h0 (hinj (by rw [h1, map_zero]))
  apply mul_left_cancel₀ rational_in_zmultiples_implies_zero
  rw [← map_mul, ← ha, hb1]
end

section
variable {k : Type} [Field k] [IsAlgClosed k] {Ω : Type} [Field Ω] [Algebra k Ω]
theorem alg_indep_from_integral_adjoin (S : geometric_setup_reduction_valuation_roth k) (y : S.ι → Ω) (hy : S.span_relation_weighted_sum_generators y) (u : Fin S.n → S.R)
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i)) :
    AlgebraicIndependent k (fun a => aeval y (u a)) := by
  classical
  set A' := Algebra.adjoin k (Set.range fun a => aeval y (u a)) with hA'
  let D' : Subalgebra A' Ω := Algebra.adjoin A' (Set.range y)
  have adjoin_is_integral : Algebra.IsIntegral A' D' := Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact hi i)
  let Y_function_D_at_s : Fin S.n → D' := fun j => ⟨y (.inl j), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  have h_alg_ind_indep : AlgebraicIndependent k (fun j => y (.inl j)) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply S.indep
    rw [← hy]
    show aeval y (rename Sum.inl p) = 0
    rw [aeval_rename]; exact hp
  have h_alg_independent : AlgebraicIndependent k Y_function_D_at_s := by
    apply AlgebraicIndependent.of_comp ((D'.val).restrictScalars k)
    exact h_alg_ind_indep
  have h1 : Cardinal.mk (Fin S.n) ≤ Algebra.trdeg k D' := h_alg_independent.cardinalMk_le_trdeg
  have bilinear_form_sub_left : FaithfulSMul A' D' := (faithfulSMul_iff_algebraMap_injective A' D').mpr
    (fun a b h => by
      have h' := congrArg (fun z : D' => (z : Ω)) h
      exact Subtype.ext h')
  have h2 : Algebra.trdeg k A' + Algebra.trdeg A' D' = Algebra.trdeg k D' := trdeg_add_eq k A' (A := D')
  have h3 : Algebra.trdeg A' D' = 0 := by
    have : Algebra.IsAlgebraic A' D' := inferInstance
    exact _root_.trdeg_eq_zero
  rw [h3, add_zero] at h2
  let pi_pow_mem_A : Fin S.n → A' := fun a => ⟨aeval y (u a), Algebra.subset_adjoin ⟨a, rfl⟩⟩
  have htop : Algebra.adjoin k (Set.range pi_pow_mem_A) = ⊤ := by
    rw [← Algebra.adjoin_adjoin_coe_preimage (R := k) (s := Set.range fun a => aeval y (u a))]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_preimage, pi_pow_mem_A]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩; exact ⟨a, Subtype.ext ha⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range pi_pow_mem_A)) A' := ⟨fun a => by
    have ha : a ∈ Algebra.adjoin k (Set.range pi_pow_mem_A) := htop ▸ Algebra.mem_top
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k (Set.range pi_pow_mem_A))⟩
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k pi_pow_mem_A (h2 ▸ h1)
  exact hb.1.map' (f := A'.val) Subtype.val_injective

theorem minpoly_deriv_adjoin_membership (A K L : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (x : L) (hx : Algebra.adjoin K {x} = ⊤) (hAx : IsIntegral A x) (c : L)
    (hc : IsIntegral A c) :
    Polynomial.aeval x (Polynomial.derivative (minpoly A x)) * c ∈ Algebra.adjoin A {x} := by
  have hD := traceForm_dualSubmodule_adjoin A K hx hAx
  have exists_orthogonal_nilpotent_element : minpoly K x = (minpoly A x).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hAx
  have homogeneous_poly_deriv_at_zero : Polynomial.aeval x (Polynomial.derivative (minpoly K x)) =
      Polynomial.aeval x (Polynomial.derivative (minpoly A x)) := by
    rw [exists_orthogonal_nilpotent_element, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have kernel_nonzero : Polynomial.aeval x (Polynomial.derivative (minpoly K x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K x).aeval_derivative_ne_zero (minpoly.aeval K x)
  have h_entropy_bound_5 : c ∈ (Algebra.traceForm K L).dualSubmodule (Subalgebra.toSubmodule (Algebra.adjoin A {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro b hb
    have main_hypothesis_chain_two_unconditional : IsIntegral A b := by
      have h1 := Algebra.IsIntegral.adjoin (R := A) (S := ({x} : Set L)) (by simpa using hAx)
      exact (h1.isIntegral (⟨b, hb⟩ : Algebra.adjoin A {x})).map (Algebra.adjoin A {x}).val
    have hint : IsIntegral A (Algebra.trace K L (c * b)) := Algebra.isIntegral_trace (hc.mul main_hypothesis_chain_two_unconditional)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [Algebra.traceForm_apply, ← ha]
    exact ⟨a, by simp [Algebra.algebraMap_eq_smul_one]⟩
  rw [hD] at h_entropy_bound_5
  obtain ⟨b, hb, hbc⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp h_entropy_bound_5
  rw [← homogeneous_poly_deriv_at_zero, ← hbc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ kernel_nonzero, one_mul]
  exact hb
theorem derivative_minpoly_mul_element_in_adjoin [CharZero k] (s : Set Ω) (hA : IsIntegrallyClosed (Algebra.adjoin k s)) (t c : Ω)
    (ht : IsIntegral (Algebra.adjoin k s) t) (hc : IsIntegral (Algebra.adjoin k s) c)
    (hmem : c ∈ IntermediateField.adjoin (IntermediateField.adjoin k s) {t}) :
    Polynomial.aeval t (Polynomial.derivative (minpoly (Algebra.adjoin k s) t)) * c ∈
      Algebra.adjoin (Algebra.adjoin k s) {t} := by
  have adjoin_le_adjoin := IntermediateField.algebra_adjoin_le_adjoin k s
  have log_height_division_bound : ∀ z ∈ IntermediateField.adjoin k s, ∃ r ∈ Algebra.adjoin k s, ∃ q ∈ Algebra.adjoin k s, z = r / q :=
    fun z hz => IntermediateField.mem_adjoin_iff_div.1 hz
  generalize Algebra.adjoin k s = A at *
  generalize IntermediateField.adjoin k s = K at *
  have := hA
  let φ : A →+* K :=
    { toFun := fun a => ⟨a.1, adjoin_le_adjoin a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra A K := φ.toAlgebra
  have : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2
    (fun a b h => Subtype.ext (congrArg Subtype.val h :))
  have : IsFractionRing A K := IsFractionRing.of_field A K (fun z => by
    obtain ⟨r, hr, q, hq, hz⟩ := log_height_division_bound z.1 z.2
    refine ⟨⟨r, hr⟩, ⟨q, hq⟩, Subtype.ext ?_⟩
    simp only [IntermediateField.coe_div]
    exact hz)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have weighted_sum_bound_sieve_approximation_implications : IsIntegral K t := ht.tower_top
  let L := IntermediateField.adjoin K {t}
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional weighted_sum_bound_sieve_approximation_implications
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsSeparable K L := inferInstance
  let f : L →ₐ[A] Ω := IsScalarTower.toAlgHom A L Ω
  have hf : Function.Injective f := Subtype.val_injective
  let x : L := IntermediateField.AdjoinSimple.gen K t
  have hfx : f x = t := rfl
  have hx : Algebra.adjoin K {x} = ⊤ := (IntermediateField.adjoin.powerBasis weighted_sum_bound_sieve_approximation_implications).adjoin_gen_eq_top
  have hAx : IsIntegral A x := (isIntegral_algHom_iff f hf).1 ht
  let c' : L := ⟨c, hmem⟩
  have hfc : f c' = c := rfl
  have hc' : IsIntegral A c' := (isIntegral_algHom_iff f hf).1 hc
  have key := minpoly_deriv_adjoin_membership A K L x hx hAx c' hc'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at key
  obtain ⟨q, hq⟩ := key
  change Polynomial.aeval x q = _ at hq
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨q, ?_⟩
  change Polynomial.aeval t q = _
  have h2 := congrArg f hq
  rw [map_mul, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, ← minpoly.algHom_eq f hf x,
    hfx, hfc] at h2
  exact h2

theorem mapAlgEquiv_eq_map_ring_hom (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (p : Polynomial (MvPolynomial (Fin m) k)) :
    Polynomial.mapAlgEquiv f p = p.map (f : MvPolynomial (Fin m) k →+* B) := by
  simp [Polynomial.mapAlgEquiv]
theorem pderiv_commutes_with_option_equiv_map (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (P : MvPolynomial (Option (Fin m)) k) :
    ((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)) (pderiv none P) =
      Polynomial.derivative (((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.derivative_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p o hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, ← hp]
    rcases o with _ | i
    · simp [optionEquivLeft_X_none, pderiv_X, mul_comm, add_comm]
    · simp [optionEquivLeft_X_some, pderiv_X, mul_comm]
theorem monic_preserved_under_option_equiv_map (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (p : Polynomial B) (hp : p.Monic) :
    (optionEquivLeft k (Fin m) (((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)).symm p)).Monic := by
  rw [AlgEquiv.symm_trans_apply, AlgEquiv.apply_symm_apply]
  have : (Polynomial.mapAlgEquiv f).symm p = p.map (f.symm : B →+* MvPolynomial (Fin m) k) := by
    simp [Polynomial.mapAlgEquiv]
  rw [this]
  exact hp.map _
theorem aeval_option_elim_composition_reduction_valuation_roth (S : geometric_setup_reduction_valuation_roth k) (y : S.ι → Ω) (u : Fin S.n → S.R)
    (hind : AlgebraicIndependent k (fun a => aeval y (u a))) (θ : S.R) (P : MvPolynomial (Option (Fin S.n)) k) :
    aeval y (aeval (fun o => Option.elim o θ u) P) =
      Polynomial.aeval (aeval y θ) (((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)) P) := by
  have h : (aeval y).comp (aeval (fun o => Option.elim o θ u)) =
      ((Polynomial.aeval (aeval y θ)).restrictScalars k).comp
        ((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a
    · simp [optionEquivLeft_X_none]
    · have e1 : ((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)) (X (some a)) =
          Polynomial.C (hind.aevalEquiv (X a)) := by
        rw [AlgEquiv.trans_apply, optionEquivLeft_X_some, mapAlgEquiv_eq_map_ring_hom, Polynomial.map_C]
        rfl
      have e2 := hind.algebraMap_aevalEquiv (X a)
      rw [aeval_X] at e2
      simp only [AlgHom.comp_apply, aeval_X, Option.elim_some, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
      rw [e1, Polynomial.aeval_C, e2]
  exact congrArg (fun g => g P) h
theorem existence_of_discriminant_and_norm [CharZero k] (S : geometric_setup_reduction_valuation_roth k) {y : S.ι → Ω} (hy : S.span_relation_weighted_sum_generators y) (u : Fin S.n → S.R) (θ : S.R)
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i))
    (hθ : adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = S.subfield_gen y) : ∃ Δ N, noether_normalization_data S.I u θ Δ N := by
  classical
  have hind := alg_indep_from_integral_adjoin S y hy u hi
  set A' := Algebra.adjoin k (Set.range fun a => aeval y (u a)) with hA'
  have hic : IsIntegrallyClosed A' := IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  set e := (optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv) with he
  set t := aeval y θ with h_t_def
  have hI : ∀ P : S.R, P ∈ S.I ↔ aeval y P = 0 := by
    intro P; rw [← hy]; exact RingHom.mem_ker
  have hint : ∀ P : S.R, IsIntegral A' (aeval y P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, IsScalarTower.algebraMap_apply k A' Ω]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hi i)
  have ht : IsIntegral A' t := hint θ
  set m := minpoly A' t with hm
  have mem_map_witness : e (e.symm m) = m := e.apply_symm_apply m
  refine ⟨aeval (fun o => Option.elim o θ u) (pderiv none (e.symm m)), (e.symm m).degreeOf none,
    ⟨⟨e.symm m, ?_, monic_preserved_under_option_equiv_map S.n A' hind.aevalEquiv m (minpoly.monic ht), rfl, ?_, by simp⟩, ?_, ?_, ?_⟩⟩
  · rw [← MulEquiv.irreducible_iff e, mem_map_witness]
    exact minpoly.irreducible ht
  · intro P
    rw [hI, aeval_option_elim_composition_reduction_valuation_roth S y u hind θ P, minpoly.isIntegrallyClosed_dvd_iff ht]
    have h_forall_k_j := map_dvd_iff e (a := e.symm m) (b := P)
    rw [mem_map_witness] at h_forall_k_j
    exact h_forall_k_j
  · have hΔ : aeval y (aeval (fun o => Option.elim o θ u) (pderiv none (e.symm m))) =
        Polynomial.aeval t (Polynomial.derivative m) := by
      rw [aeval_option_elim_composition_reduction_valuation_roth S y u hind θ, pderiv_commutes_with_option_equiv_map S.n A' hind.aevalEquiv, ← he, mem_map_witness]
    rw [hI, hΔ]
    intro h0
    have hdvd : m ∣ Polynomial.derivative m := minpoly.isIntegrallyClosed_dvd ht h0
    have hpos : 0 < m.natDegree := minpoly.natDegree_pos ht
    have hz : Polynomial.derivative m = 0 :=
      Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd (Polynomial.natDegree_derivative_lt hpos.ne')
    have : CharZero A' := charZero_of_injective_algebraMap (algebraMap k A').injective
    have := Polynomial.derivative_eq_zero.mp hz
    omega
  · intro i
    refine ⟨e.symm (minpoly A' (y i)), monic_preserved_under_option_equiv_map S.n A' hind.aevalEquiv _ (minpoly.monic (hi i)), ?_⟩
    rw [hI, aeval_option_elim_composition_reduction_valuation_roth S y u hind (X i), ← he, e.apply_symm_apply, aeval_X]
    exact minpoly.aeval _ _
  · intro i
    have hmem : y i ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t} := by
      have h1 : y i ∈ S.subfield_gen y := IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      rw [← hθ] at h1
      have h2 : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮t⟯ ≤
          (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t}).restrictScalars k := by
        refine sup_le ?_ ?_
        · intro x hx
          exact (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t}).algebraMap_mem
            (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)))
        · rw [IntermediateField.adjoin_simple_le_iff]
          exact IntermediateField.mem_adjoin_simple_self _ t
      exact h2 h1
    have hd := derivative_minpoly_mul_element_in_adjoin (Set.range fun a => aeval y (u a)) hic t (y i) ht (hi i) hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
    obtain ⟨q, hq⟩ := hd
    refine ⟨e.symm q, ?_⟩
    rw [hI, map_sub, map_mul, aeval_X, aeval_option_elim_composition_reduction_valuation_roth S y u hind θ, aeval_option_elim_composition_reduction_valuation_roth S y u hind θ,
      pderiv_commutes_with_option_equiv_map S.n A' hind.aevalEquiv, ← he, mem_map_witness, e.apply_symm_apply]
    rw [sub_eq_zero]
    exact hq.symm
theorem coeff_aeval_weighted_substitution {τ R : Type} [CommRing R] (w : τ → ℕ) (c : R) (P : MvPolynomial τ R)
    (m : τ →₀ ℕ) : (aeval (fun i => C (c ^ w i) * X i) P).coeff m = c ^ Finsupp.weight w m * P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n a =>
    have H_product_rule : (n.prod fun i e => (C (c ^ w i) * X i : MvPolynomial τ R) ^ e) =
        C (c ^ Finsupp.weight w n) * monomial n 1 := by
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
      rw [monomial_eq, C_1, one_mul, ← map_finsuppProd]
      congr 2
      rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, smul_eq_mul, mul_comm]
    rw [aeval_monomial, H_product_rule, coeff_monomial, algebraMap_eq, ← mul_assoc, ← map_mul, coeff_C_mul,
      coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hp, hq, mul_add]

theorem aeval_weighted_homogeneous_scales {τ R : Type} [CommRing R] (w : τ → ℕ) (c : R) (P : MvPolynomial τ R) (e : ℕ)
    (h : IsWeightedHomogeneous w P e) : aeval (fun i => C (c ^ w i) * X i) P = C (c ^ e) * P := by
  ext m
  rw [coeff_aeval_weighted_substitution, coeff_C_mul]
  by_cases hm : P.coeff m = 0
  · simp [hm]
  · rw [h hm]

theorem weighted_homogeneous_from_aeval_c2 {τ R : Type} [Field R] [CharZero R] (w : τ → ℕ) (P : MvPolynomial τ R) (e : ℕ)
    (h : aeval (fun i => C ((2 : R) ^ w i) * X i) P = C (2 ^ e) * P) : IsWeightedHomogeneous w P e := by
  intro m hm
  have h1 := congrArg (fun Q : MvPolynomial τ R => Q.coeff m) h
  rw [coeff_aeval_weighted_substitution, coeff_C_mul] at h1
  have h2 : (2 : R) ^ Finsupp.weight w m = 2 ^ e := mul_right_cancel₀ hm h1
  have h3 : ((2 ^ Finsupp.weight w m : ℕ) : R) = ((2 ^ e : ℕ) : R) := by push_cast; exact h2
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective h3)

theorem iterated_bind1_aeval_commute (S : geometric_setup_reduction_valuation_roth k) {L : Type} [Field L] [Algebra k L] (l : ℕ) (P : S.R)
    (y : S.ι → L) : aeval y ((bind₁ S.F)^[l] P) = aeval (S.ack_le_add_iter^[l] y) P := by
  induction l generalizing P y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, ih, aeval_bind₁, Function.iterate_succ_apply']
    rfl

theorem iterated_bind1_preserves_homogeneity (S : graded_system k) (l : ℕ) (P : S.R) (e : ℕ) (hP : P.IsHomogeneous e) :
    ((bind₁ S.F)^[l] P).IsHomogeneous (S.d ^ l * e) := by
  induction l generalizing P e with
  | zero => simpa using hP
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have h1 : (bind₁ S.F P).IsHomogeneous (S.d * e) := hP.aeval S.F S.map_field_element
    have := ih _ _ h1
    rwa [pow_succ, mul_assoc]

theorem isIntegral_iff_valuation_subring {L : Type} [Field L] [Algebra k L] (A : Subalgebra k L) (x : L) :
    IsIntegral A x ↔ ∀ O : ValuationSubring L, (∀ a ∈ A, a ∈ O) → x ∈ O := by
  have h := iInf_valuationSubring_superset (K := L) (s := (A : Set L))
  have hc : Subring.closure (A : Set L) = A.toSubring := Subring.closure_eq A.toSubring
  rw [hc] at h
  have h2 : x ∈ (integralClosure A.toSubring L).toSubring ↔ _ := Iff.of_eq (congrArg (x ∈ ·) h.symm)
  rw [Subring.mem_iInf] at h2
  constructor
  · intro hx O hO
    exact h2.mp hx ⟨O, fun a ha => hO a ha⟩
  · intro H
    exact h2.mpr fun V => H V.1 fun a ha => V.2 ha

theorem valuation_membership_one_step (S : geometric_setup_reduction_valuation_roth k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (z : S.ι → L) (hz : S.is_pull_family z) (h : ∀ a, S.ack_le_add_iter z (.inl a) ∈ O) : ∀ a, z (.inl a) ∈ O := by
  have hp := S.pole L z O hO hz
  have h1 : value_group_of_family O (fun i => aeval z (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (h i)
  rw [max_eq_left h1] at hp
  have h2 : max 1 (value_group_of_family O fun i => z (.inl i)) ≤ 1 := by
    have hle : max 1 (value_group_of_family O fun i => z (.inl i)) ≤ max 1 (value_group_of_family O fun i => z (.inl i)) ^ S.d :=
      le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
    rw [← hp] at hle
    exact hle
  intro a
  rw [← O.valuation_le_one_iff]
  exact le_trans (Finset.le_sup (f := fun i => O.valuation (z (.inl i))) (Finset.mem_univ a))
    (le_trans (le_max_right _ _) h2)

theorem valuation_membership_iterated (S : geometric_setup_reduction_valuation_roth k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (l : ℕ) : ∀ y : S.ι → L, S.is_pull_family y → (∀ a, (S.ack_le_add_iter^[l] y) (.inl a) ∈ O) → ∀ a, y (.inl a) ∈ O := by
  induction l with
  | zero => intro y _ h; exact h
  | succ l ih =>
    intro y hy h
    apply valuation_membership_one_step S O hO y hy
    apply ih (S.ack_le_add_iter y) hy.ack_le_add_iter
    intro a
    rw [← Function.iterate_succ_apply]
    exact h a

theorem valuation_membership_right_injected (S : geometric_setup_reduction_valuation_roth k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (y : S.ι → L) (hy : S.is_pull_family y) (h : ∀ a, y (.inl a) ∈ O) (j : Fin S.M) : y (.inr j) ∈ O := by
  let A := Algebra.adjoin k (Set.range fun a => y (.inl a))
  have hint : IsIntegral A (y (.inr j)) := by
    obtain ⟨χ, hm, hχ⟩ := S.integral j
    let φ : MvPolynomial (Fin S.n) k →ₐ[k] A := aeval fun a => ⟨y (.inl a), Algebra.subset_adjoin ⟨a, rfl⟩⟩
    refine ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have key : (algebraMap A L).comp φ.toRingHom = (aeval (R := k) y).toRingHom.comp (rename Sum.inl).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro a; simp [φ]
    have hx : y (.inr j) = (aeval (R := k) y).toRingHom (X (.inr j)) := by simp
    rw [key, hx, ← Polynomial.hom_eval₂]
    exact RingHom.mem_ker.mp (hy hχ)
  let B : Subalgebra k L := { O.toSubring with algebraMap_mem' := hO }
  have hAB : A ≤ B := Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact h a)
  exact (isIntegral_iff_valuation_subring A _).mp hint O fun a ha => hAB ha

theorem valuation_membership_all_from_bind1_iterate (S : geometric_setup_reduction_valuation_roth k) {L : Type} [Field L] [Algebra k L] (l : ℕ) (y : S.ι → L) (hy : S.is_pull_family y)
    (O : ValuationSubring L) (hO : Over k O) (h : ∀ a, aeval y ((bind₁ S.F)^[l] (X (.inl a))) ∈ O) :
    ∀ i, y i ∈ O := by
  have h' : ∀ a, (S.ack_le_add_iter^[l] y) (.inl a) ∈ O := fun a => by
    have := h a
    rwa [iterated_bind1_aeval_commute, aeval_X] at this
  have hl := valuation_membership_iterated S O hO l y hy h'
  rintro (a | j)
  · exact hl a
  · exact valuation_membership_right_injected S O hO y hy hl j

theorem separable_adjoin_via_infinite_field {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] (C : Set F) (hC : C.Infinite) {ι : Type} (y : ι → E) (s : Finset ι) :
    ∃ c : ι → F, (∀ i, c i ∈ C) ∧ F⟮∑ i ∈ s, algebraMap F E (c i) * y i⟯ = adjoin F (y '' s) := by
  classical
  have : Finite (IntermediateField F E) :=
    Field.finite_intermediateField_of_exists_primitive_element F E (Field.exists_primitive_element F E)
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨c0, hc0⟩ := hC.nonempty
    exact ⟨fun _ => c0, fun _ => hc0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, h_witness_77, hc⟩ := ih
    set γ := ∑ i ∈ s, algebraMap F E (c i) * y i with h_gcd_def
    let f : C → IntermediateField F E := fun x => F⟮γ + algebraMap F E (x : F) * y a⟯
    have : Infinite C := hC.to_subtype
    obtain ⟨x, x', kernel_nonzero, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have h_extra_51 : γ + algebraMap F E (x : F) * y a ∈ f x := mem_adjoin_simple_self F _
    have h_mem_f_x : γ + algebraMap F E (x' : F) * y a ∈ f x := by
      rw [heq]; exact mem_adjoin_simple_self F _
    have hya : y a ∈ f x := by
      have hsub := sub_mem h_extra_51 h_mem_f_x
      have e1 : (γ + algebraMap F E (x : F) * y a) - (γ + algebraMap F E (x' : F) * y a) =
          algebraMap F E ((x : F) - x') * y a := by rw [map_sub]; ring
      rw [e1] at hsub
      have hne' : ((x : F) - x') ≠ 0 := sub_ne_zero.mpr fun h => kernel_nonzero (Subtype.ext h)
      have := mul_mem ((f x).algebraMap_mem ((x : F) - x')⁻¹) hsub
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne', map_one, one_mul] at this
    have hγ : γ ∈ f x := by
      have := sub_mem h_extra_51 (mul_mem ((f x).algebraMap_mem (x : F)) hya)
      simpa using this
    refine ⟨Function.update c a x, fun i => ?_, ?_⟩
    · by_cases h : i = a
      · subst h; simp [x.2]
      · simp [h, h_witness_77 i]
    · rw [Finset.sum_insert ha, Function.update_self]
      have hs : ∑ i ∈ s, algebraMap F E (Function.update c a (x : F) i) * y i = γ :=
        Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
      rw [hs, add_comm]
      change f x = _
      apply le_antisymm
      · rw [adjoin_simple_le_iff]
        apply add_mem
        · have : γ ∈ adjoin F (y '' s) := hc ▸ mem_adjoin_simple_self F γ
          exact adjoin.mono F _ _ (Set.image_mono (by simp)) this
        · exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin F _ ⟨a, by simp, rfl⟩)
      · rw [adjoin_le_iff]
        rintro _ ⟨i, hi, rfl⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hi) with rfl | hi
        · exact hya
        · have h1 : y i ∈ adjoin F (y '' s) := subset_adjoin F _ ⟨i, hi, rfl⟩
          rw [← hc] at h1
          exact (adjoin_simple_le_iff.mpr hγ) h1

theorem weighted_homogeneous_degree_bound_reduction_valuation_roth {R : Type} [Field R] [CharZero R] {n : ℕ} (w : Option (Fin n) → ℕ)
    (hw : w none = 1) (χ : MvPolynomial (Option (Fin n)) R) (N : ℕ) (hirr : Irreducible χ)
    (h_nat_degree_bound_2 : (optionEquivLeft R (Fin n) χ).Monic) (total_coeff_degree : χ.degreeOf none = N)
    (hdvd : χ ∣ aeval (fun o => C ((2 : R) ^ w o) * X o) χ) : IsWeightedHomogeneous w χ N ∧ 0 < N := by
  classical
  set p := optionEquivLeft R (Fin n) χ with hp
  have h_prime_contains : p.natDegree = N := by rw [hp, natDegree_optionEquivLeft, total_coeff_degree]
  have h_pos_n : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      rw [h] at h_prime_contains
      have hp1 := h_nat_degree_bound_2.natDegree_eq_zero.mp h_prime_contains
      have h1 : χ = 1 := (optionEquivLeft R (Fin n)).injective (by rw [← hp, hp1, map_one])
      exact hirr.not_isUnit (h1 ▸ isUnit_one)
    · exact h
  set P := aeval (fun o => C ((2 : R) ^ w o) * X o) χ - C ((2 : R) ^ N) * χ with hP
  have h_divides : χ ∣ P := dvd_sub hdvd (dvd_mul_left _ _)
  have h_deg : ∀ m : Option (Fin n) →₀ ℕ, N ≤ m none → P.coeff m = 0 := by
    intro m hm
    have e1 : P.coeff m = (2 : R) ^ Finsupp.weight w m * χ.coeff m - 2 ^ N * χ.coeff m := by
      rw [hP, MvPolynomial.coeff_sub, coeff_aeval_weighted_substitution, coeff_C_mul]
    by_cases hc : χ.coeff m = 0
    · rw [e1, hc]; ring
    have hmem : m ∈ χ.support := mem_support_iff.mpr hc
    have hle := monomial_le_degreeOf none hmem
    have hmN : m none = N := le_antisymm (total_coeff_degree ▸ hle) hm
    have e2 : m = (Finsupp.some m).optionElim (m none) := by
      ext o; cases o <;> simp
    have hc' : (p.coeff (m none)).coeff (Finsupp.some m) ≠ 0 := by
      rw [hp, optionEquivLeft_coeff_coeff, ← e2]; exact hc
    rw [hmN, ← h_prime_contains, h_nat_degree_bound_2.coeff_natDegree, coeff_one] at hc'
    have hs : 0 = Finsupp.some m := by
      by_contra h; simp [h] at hc'
    have hwt : Finsupp.weight w m = N := by
      rw [Finsupp.weight_eq_sum, Fintype.sum_option, hmN, hw]
      have : ∀ a : Fin n, m (some a) = 0 := fun a => by
        have := DFunLike.congr_fun hs a
        rw [Finsupp.some_apply] at this
        exact this.symm
      simp [this]
    rw [e1, hwt]; ring
  have hP0 : P = 0 := by
    by_contra kernel_nonzero
    obtain ⟨g, hg⟩ := h_divides
    have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact kernel_nonzero hg
    have equiv_left_ne_zero : optionEquivLeft R (Fin n) g ≠ 0 :=
      (map_ne_zero_iff _ (optionEquivLeft R (Fin n)).injective).mpr hg0
    have h1 : (optionEquivLeft R (Fin n) P).natDegree = N + (optionEquivLeft R (Fin n) g).natDegree := by
      rw [hg, map_mul, ← hp, h_nat_degree_bound_2.natDegree_mul' equiv_left_ne_zero, h_prime_contains]
    have h2 : P.degreeOf none < N := (degreeOf_lt_iff h_pos_n).mpr fun m hm => by
      by_contra h
      exact (mem_support_iff.mp hm) (h_deg m (not_lt.mp h))
    rw [natDegree_optionEquivLeft] at h1
    omega
  exact ⟨weighted_homogeneous_from_aeval_c2 w χ N (sub_eq_zero.mp hP0), h_pos_n⟩

theorem elim_2 [CharZero k] (S : graded_system k) (l : ℕ) : ∃ θ Δ N e,
    noether_normalization_data S.I (fun a => (bind₁ S.F)^[l] (X (.inl a))) θ Δ N ∧ Δ.IsHomogeneous e := by
  classical
  obtain ⟨L, _, _, y, hy, htop⟩ := geometric_setup_reduction_valuation_roth.gen_from_step_converse S.togeometric_setup_reduction_valuation_roth
  set u : Fin S.n → S.R := fun a => (bind₁ S.F)^[l] (X (.inl a)) with hu
  have h_main_implication_4 : S.is_pull_family y := le_of_eq hy.symm
  have hO : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → (∀ a, aeval y (u a) ∈ O) →
      ∀ i, y i ∈ O := fun O h1 h2 => valuation_membership_all_from_bind1_iterate S.togeometric_setup_reduction_valuation_roth l y h_main_implication_4 O h1 h2
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i) := fun i =>
    (isIntegral_iff_valuation_subring _ _).mpr fun O hA =>
      hO O (fun c => hA _ (Subalgebra.algebraMap_mem _ c)) (fun a => hA _ (Algebra.subset_adjoin ⟨a, rfl⟩)) i
  set K : IntermediateField k L := IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) with hK
  have h_dim_extension : ∀ i, IsIntegral K (y i) := fun i =>
    (isIntegral_iff_valuation_subring K.toSubalgebra (y i)).mpr fun O hA =>
      hO O (fun c => hA _ (K.algebraMap_mem c)) (fun a => hA _ (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩)) i
  have h_goal : IntermediateField.adjoin K (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (Set.range y) := by
      have h0 : S.subfield_gen y = ⊤ := htop
      rw [geometric_setup_reduction_valuation_roth.subfield_gen] at h0
      rw [h0]
      trivial
    have hle : IntermediateField.adjoin k (Set.range y) ≤
        (IntermediateField.adjoin K (Set.range y)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin K _ hz
    exact hle hx
  have : FiniteDimensional K L := by
    have h0 := IntermediateField.finiteDimensional_adjoin (K := K) (S := Set.range y)
      (fun x ⟨i, hi'⟩ => hi' ▸ h_dim_extension i)
    rw [h_goal] at h0
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsSeparable K L := inferInstance
  have : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨c, h_witness_77, hc⟩ := separable_adjoin_via_infinite_field (F := K) (E := L) (Set.range (algebraMap k K))
    (Set.infinite_range_of_injective (algebraMap k K).injective) y Finset.univ
  choose c0 hc0 using h_witness_77
  set θ : S.R := ∑ i, C (c0 i) * X i with h_theta_def
  have aeval_eq_sum_x : aeval y θ = ∑ i, algebraMap K L (c i) * y i := by
    rw [h_theta_def, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, aeval_X, ← hc0 i]
    rfl
  have hθ : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = S.subfield_gen y := by
    have h1 : K⟮aeval y θ⟯ = ⊤ := by rw [aeval_eq_sum_x, hc, Finset.coe_univ, Set.image_univ, h_goal]
    have h2 := congrArg (IntermediateField.restrictScalars k) h1
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
      IntermediateField.adjoin_union, IntermediateField.adjoin_self] at h2
    rw [h2]
    exact htop.symm
  obtain ⟨Δ, N, hch⟩ := existence_of_discriminant_and_norm S.togeometric_setup_reduction_valuation_roth hy u θ hi hθ
  obtain ⟨χ, hirr, h_nat_degree_bound_2, total_coeff_degree, log_height_division_bound, hΔ⟩ := hch.out
  set ev : Option (Fin S.n) → S.R := fun o => Option.elim o θ u with aeval_height_bound_height_valuation_bounds
  set Δ' := aeval ev (pderiv none χ) with delta_ne_zero_5
  have h_second_component_8 : noether_normalization_data S.I u θ Δ' N := by
    refine ⟨⟨χ, hirr, h_nat_degree_bound_2, total_coeff_degree, log_height_division_bound, by rw [sub_self]; exact S.I.zero_mem⟩, ?_, hch.int, ?_⟩
    · intro h
      apply hch.ne
      have h0 := S.I.add_mem hΔ h
      rwa [sub_add_cancel] at h0
    · intro i
      obtain ⟨Q, hQ⟩ := hch.fraction_ring_exists i
      refine ⟨Q, ?_⟩
      have h0 := S.I.sub_mem hQ (S.I.mul_mem_right (X i) hΔ)
      convert h0 using 1
      ring
  set D := S.d ^ l with hD
  have integral_generator : θ.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have u_degree_bound : ∀ a, (u a).IsHomogeneous D := fun a => by
    simpa using iterated_bind1_preserves_homogeneity S l (X (.inl a)) 1 (isHomogeneous_X _ _)
  let sc : S.ι → S.R := fun i => C ((2 : k) ^ (1 : S.ι → ℕ) i) * X i
  let w : Option (Fin S.n) → ℕ := fun o => Option.elim o 1 (fun _ => D)
  let sg : Option (Fin S.n) → MvPolynomial (Option (Fin S.n)) k := fun o => C ((2 : k) ^ w o) * X o
  have hcomm : ∀ Q : MvPolynomial (Option (Fin S.n)) k,
      aeval (R := k) sc (aeval (R := k) ev Q) = aeval (R := k) ev (aeval (R := k) sg Q) := by
    intro Q
    have h0 : (aeval (R := k) sc).comp (aeval (R := k) ev) = (aeval (R := k) ev).comp (aeval (R := k) sg) := by
      apply MvPolynomial.algHom_ext
      intro o
      simp only [AlgHom.comp_apply, aeval_X, sg, map_mul, aeval_C, algebraMap_eq]
      cases o with
      | none => exact aeval_weighted_homogeneous_scales 1 2 θ 1 integral_generator
      | some a => exact aeval_weighted_homogeneous_scales 1 2 (u a) D (u_degree_bound a)
    exact DFunLike.congr_fun h0 Q
  have h_sym_in_implies : ∀ P ∈ S.I, aeval sc P ∈ S.I := by
    intro P hP
    rw [← sum_homogeneousComponent P, map_sum]
    refine sum_mem fun j _ => ?_
    rw [aeval_weighted_homogeneous_scales 1 2 _ j (homogeneousComponent_isHomogeneous j P)]
    exact Ideal.mul_mem_left _ _ (S.hom P hP j)
  have hdvd : χ ∣ aeval sg χ := by
    apply (log_height_division_bound _).mp
    have h0 := h_sym_in_implies _ ((log_height_division_bound χ).mpr dvd_rfl)
    rw [hcomm] at h0
    exact h0
  obtain ⟨h_degree_bound_2, h_pos_n⟩ := weighted_homogeneous_degree_bound_reduction_valuation_roth w rfl χ N hirr h_nat_degree_bound_2 total_coeff_degree hdvd
  have h_is_unit_diff : IsWeightedHomogeneous w (pderiv none χ) (N - 1) := by
    intro m hm
    rw [coeff_pderiv] at hm
    have h1 : χ.coeff (m + Finsupp.single none 1) ≠ 0 := left_ne_zero_of_mul hm
    have h2 := h_degree_bound_2 h1
    have hw1 : w none = 1 := rfl
    rw [map_add, Finsupp.weight_single, hw1, smul_eq_mul, mul_one] at h2
    omega
  have theorem_aux : aeval sg (pderiv none χ) = C ((2 : k) ^ (N - 1)) * pderiv none χ :=
    aeval_weighted_homogeneous_scales w 2 _ _ h_is_unit_diff
  refine ⟨θ, Δ', N, N - 1, h_second_component_8, ?_⟩
  apply weighted_homogeneous_from_aeval_c2 1 Δ' (N - 1)
  show aeval (R := k) sc (aeval (R := k) ev (pderiv none χ)) = _
  rw [hcomm, theorem_aux, map_mul, aeval_C, algebraMap_eq]
theorem nonmember_avoidance_in_prime_ideal [CharZero k] (S : geometric_setup_reduction_valuation_roth k) {D} (h : S.is_good_prime D) : ∃ (u : Fin S.n → S.R) (θ Δ : S.R) (N : ℕ),
    noether_normalization_data S.I u θ Δ N ∧ Δ ∉ D := by
  classical
  obtain ⟨Ω, _, _, _, y, hy⟩ := reduction_valuation_roth.D.evaluation_2 S.prime
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨O, hc⟩ := reduction_valuation_roth.D.shift_by_neg_mean y h.1 (hy.le.trans h.2.1)
  obtain ⟨u, θ, hi, hu⟩ := integral_separation_by_finite_data S h hy hc
  have hm : ∀ P : S.R, aeval y P ∈ S.subfield_gen y := fun P =>
    aeval_preserves_subring_reduction_valuation_roth (S.subfield_gen y).toSubring (fun i => subset_adjoin k _ ⟨i, rfl⟩) fun _ => (S.subfield_gen y).algebraMap_mem _
  obtain ⟨Δ, N, hΔ⟩ := existence_of_discriminant_and_norm S hy u θ hi (le_antisymm
    (sup_le (adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hm _)) (adjoin_simple_le_iff.2 (hm _))) (adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      generalize hE : adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = E
      have h1 : ∀ a, aeval y (u a) ∈ E := fun a => (le_sup_left.trans hE.le) (subset_adjoin k _ ⟨a, rfl⟩)
      have h2 : aeval y θ ∈ E := (le_sup_right.trans hE.le) (mem_adjoin_simple_self k _)
      have h3 : IsAlgebraic E (y i) := IsAlgebraic.tower_top_of_subalgebra_le (B := E.toSubalgebra)
        (Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact h1 a)) (hi i).isAlgebraic
      obtain ⟨c, e⟩ := C.holds_operator_norm_indicator_properties (y i) h3 fun τ => by
        have h4 : ∀ P : S.R, aeval y P ∈ E → aeval (τ ∘ y) P = aeval y P := fun P hP =>
          (zeta_theta_valuation_subring.aeval_composition_aeval_homogeneous_representation (τ.restrictScalars k : Ω →ₐ[k] Ω) y P).trans (τ.commutes ⟨_, hP⟩)
        exact congrFun (hu (τ ∘ y) (hy.symm.trans (alg_equiv_preserves_witt_ideal (τ.restrictScalars k : Ω →ₐ[k] Ω) y).symm).le
          (fun a => h4 _ (h1 a)) (by simp [h4 _ h2])) i
      exact e ▸ c.2)))
  refine ⟨u, θ, Δ, N, hΔ, fun hD => ?_⟩
  obtain ⟨χ, -, h1, -, h2, h3⟩ := hΔ.out
  have h4 : ∀ P, aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) P := fun P =>
    (comp_aeval_apply _ _ P).trans (by congr 2; ext (_ | a) <;> rfl)
  have h5 := h1.map (aeval fun a => aeval y (u a) : _ →ₐ[k] Ω).toRingHom
  have reduction_coordinate_height_dichotomy : aeval y Δ = _ := (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hy.ge h3))).trans ((h4 _).trans
    ((aeval_option_decomposition_reduction_valuation_roth _ _ χ).2.trans ((IsAlgClosed.splits _).eval_root_derivative h5 ((Polynomial.mem_roots h5.ne_zero).2
      ((aeval_option_decomposition_reduction_valuation_roth _ _ χ).1.symm.trans ((h4 χ).symm.trans (hy.ge ((h2 χ).2 dvd_rfl))))))))
  have h7 := (hc.2.2 Δ).1 hD
  rw [reduction_coordinate_height_dichotomy, map_multiset_prod] at h7
  refine h7.not_ge (Multiset.one_le_prod_of_one_le fun b hb => ?_)
  obtain ⟨_, hb', rfl⟩ := Multiset.mem_map.1 hb
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hb'
  refine not_lt.1 fun hlt => hΔ.ne (hy.le (reduction_coordinate_height_dichotomy.trans (Multiset.prod_eq_zero ?_)))
  suffices aeval y θ - r = 0 from this ▸ hb'
  have z_sub_x_ne_zero := (aeval_option_decomposition_reduction_valuation_roth _ r χ).1.trans (Polynomial.isRoot_of_mem_roots (Multiset.mem_of_mem_erase hr))
  obtain ⟨ξ, hξ⟩ := transcendence_degree_ring_hom_extension (k := k) (y := fun o => Option.elim o (aeval y θ) fun a => aeval y (u a))
    (z := fun o => Option.elim o r fun a => aeval y (u a)) fun P hP => by
      obtain ⟨Q, rfl⟩ := (h2 P).1 (hy.le ((h4 P).trans hP))
      exact (map_mul _ _ _).trans (mul_eq_zero_of_left z_sub_x_ne_zero _)
  obtain ⟨O₁, hO, φ, h_sub_ne_zero, -⟩ := valuation_subring_extension_alg_closed _ ξ
  have eval_sum_result : ∀ (a : Ω) (P : MvPolynomial (Option (Fin S.n)) k), aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) P = a → ∃ h : a ∈ O₁,
      φ ⟨a, h⟩ = aeval (fun o => Option.elim o r fun a => aeval y (u a)) P := by
    rintro _ P rfl
    exact ⟨hO ⟨P, rfl⟩, (h_sub_ne_zero ⟨_, P, rfl⟩).trans (hξ P)⟩
  have hd_one_one : ∀ i, y i ∈ O₁ := fun i => integral_elem_in_valuation_subring_reduction_valuation_roth O₁ _
    (zeta_theta_valuation_subring.aeval_t_in_adjoin_t (fun c => (eval_sum_result _ _ (aeval_C _ c)).1) fun a => (eval_sum_result _ _ (aeval_X _ (some a))).1) (aeval_is_integral_elem _ (hi i))
  have h12 : ∀ (P : S.R) (Q : MvPolynomial (Option (Fin S.n)) k), aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) Q = aeval y P →
      aeval (fun i => φ ⟨y i, hd_one_one i⟩) P = aeval (fun o => Option.elim o r fun a => aeval y (u a)) Q := fun P Q e => by
    obtain ⟨c, e'⟩ := subring_pair_aeval_mem (O₁.subtype.prod φ).range (y := y) (fun i => ⟨⟨y i, hd_one_one i⟩, rfl⟩) (P := P) fun α =>
      ⟨⟨_, (eval_sum_result _ _ (aeval_C _ (P.coeff α))).1⟩, Prod.ext rfl ((eval_sum_result _ _ (aeval_C _ (P.coeff α))).2.trans (aeval_C _ _))⟩
    exact (congrArg Prod.snd e').symm.trans ((congrArg φ (Subtype.ext (congrArg Prod.fst e'))).trans (eval_sum_result _ _ e).2)
  have h13 : aeval (fun i => φ ⟨y i, hd_one_one i⟩) θ = r := (h12 θ _ (aeval_X _ none)).trans (aeval_X _ none)
  rw [← h13, hu _ (fun P hP => (h12 P 0 ((map_zero _).trans (hy.ge hP).symm)).trans (map_zero _))
    (fun a => (h12 _ _ (aeval_X _ (some a))).trans (aeval_X _ _)) (by rwa [h13]), sub_self]
theorem integral_transfer_along_ring_map {R₁ R₂ L : Type} [CommRing R₁] [CommRing R₂] [CommRing L] [Algebra R₁ L]
    [Algebra R₂ L] (φ : R₁ →+* R₂) (hφ : ∀ r, algebraMap R₂ L (φ r) = algebraMap R₁ L r) {x : L}
    (hx : IsIntegral R₁ x) : IsIntegral R₂ x := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map φ, hm.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (algebraMap R₂ L).comp φ = algebraMap R₁ L := RingHom.ext hφ
  rw [this]; exact hp

theorem integral_evaluation_in_adjoin (S : geometric_setup_reduction_valuation_roth k) (L : Type) [CommRing L] [Algebra k L] (z : S.ι → L)
    (hz : ∀ P ∈ S.I, aeval z P = 0) (P : S.R) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (aeval z P) := by
  set C := Algebra.adjoin k (Set.range fun i => z (Sum.inl i)) with hC
  have hgen : ∀ i, IsIntegral C (z i) := by
    intro i
    rcases i with i | j
    · exact isIntegral_algebraMap (R := C) (A := L) (x := ⟨z (Sum.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩)
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      let φ : MvPolynomial (Fin S.n) k →+* C :=
        (aeval fun i => (⟨z (Sum.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : C)).toRingHom
      refine ⟨χ.map φ, hm.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have hc : (algebraMap C L).comp φ = (aeval (R := k) z).toRingHom.comp
          (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ]
        · intro i; simp [φ]
      have hx : z (Sum.inr j) = (aeval (R := k) z).toRingHom (X (Sum.inr j)) := by simp
      rw [hc, hx, ← Polynomial.hom_eval₂]
      exact hz _ hχ
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, IsScalarTower.algebraMap_apply k C L]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hgen i)


theorem valuation_ring_closed_under_evaluation {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) {σ : Type} (s : σ → K)
    (hs : ∀ i, s i ∈ valuation_subring_of_valuation_reduction_valuation_roth v) (P : MvPolynomial σ k) : aeval s P ∈ valuation_subring_of_valuation_reduction_valuation_roth v := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using k_in_integral_closure_range v a
  | add p q hp hq => simpa using (valuation_subring_of_valuation_reduction_valuation_roth v).add_mem _ _ hp hq
  | mul_X p i hp => simpa using (valuation_subring_of_valuation_reduction_valuation_roth v).mul_mem _ _ hp (hs i)

theorem residue_map_is_residue {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (x : K) (hx : x ∈ valuation_subring_of_valuation_reduction_valuation_roth v) :
    valuation_reduced_set v x = IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) ⟨x, hx⟩ := by
  simp [valuation_reduced_set, hx]

theorem residue_commutes_with_evaluation {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) {σ : Type} (s : σ → K)
    (hs : ∀ i, s i ∈ valuation_subring_of_valuation_reduction_valuation_roth v) (P : MvPolynomial σ k) :
    aeval (fun i => valuation_reduced_set v (s i)) P = valuation_reduced_set v (aeval s P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, residue_map_is_residue v _ (k_in_integral_closure_range v a)]
    rfl
  | add p q hp hq =>
    have hmp := valuation_ring_closed_under_evaluation v s hs p
    have integrality_iff_real_cast := valuation_ring_closed_under_evaluation v s hs q
    rw [map_add, map_add, hp, hq, residue_map_is_residue v _ hmp, residue_map_is_residue v _ integrality_iff_real_cast,
      residue_map_is_residue v _ ((valuation_subring_of_valuation_reduction_valuation_roth v).add_mem _ _ hmp integrality_iff_real_cast), ← map_add]
    rfl
  | mul_X p i hp =>
    have hmp := valuation_ring_closed_under_evaluation v s hs p
    rw [map_mul, map_mul, hp, aeval_X, aeval_X, residue_map_is_residue v _ hmp,
      residue_map_is_residue v _ (hs i),
      residue_map_is_residue v _ ((valuation_subring_of_valuation_reduction_valuation_roth v).mul_mem _ _ hmp (hs i)), ← map_mul]
    rfl


theorem valuation_lt_one_iff_val_lt_one_reduction_valuation_roth {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (x : K) :
    (valuation_subring_of_valuation_reduction_valuation_roth v).valuation x < 1 ↔ v.val x < 1 :=
  ((Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one).symm

theorem unit_residue_has_val_one {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (x : valuation_subring_of_valuation_reduction_valuation_roth v)
    (h : IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) x ≠ 0) : v.val (x : K) = 1 := by
  have hx : v.val (x : K) ≤ 1 := x.2
  refine le_antisymm hx (not_lt.1 fun hlt => h ?_)
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h1 : ((u : valuation_subring_of_valuation_reduction_valuation_roth v) : K) * ((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v) = 1 := by
    rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  have h2 : v.val (((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v) : K) ≤ 1 := ((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v).2
  have h3 := congrArg v.val h1
  rw [map_mul, map_one] at h3
  have : v.val ((u : valuation_subring_of_valuation_reduction_valuation_roth v) : K) * v.val (((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v) : K) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

theorem alg_indep_extending_with_valuation_unit {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) {ι : Type} (x : ι → valuation_subring_of_valuation_reduction_valuation_roth v)
    (hx : AlgebraicIndependent k fun i => IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) (x i)) :
    AlgebraicIndependent k fun o : Option ι => o.elim v.pair_AD_satisfies fun i => (x i : K) := by
  let φ : MvPolynomial ι k →+* valuation_subring_of_valuation_reduction_valuation_roth v := eval₂Hom ((algebraMap k K).codRestrict (valuation_subring_of_valuation_reduction_valuation_roth v) (k_in_integral_closure_range v)) x
  have hA : ∀ Q : MvPolynomial ι k, ((φ Q : valuation_subring_of_valuation_reduction_valuation_roth v) : K) = aeval (fun i => (x i : K)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; rfl
    | mul_X p i hp =>
      rw [map_mul, map_mul, ← hp, aeval_X]
      exact congrArg₂ (· * ·) rfl (by simp [φ])
  have hB : ∀ Q : MvPolynomial ι k, IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) (φ Q) =
      aeval (fun i => IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) (x i)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp only [φ, coe_eval₂Hom, eval₂_C, aeval_C]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, φ, eval₂Hom_X', aeval_X]
  have hC : ∀ y ∈ Algebra.adjoin k (Set.range fun i => (x i : K)), v.val y ≤ 1 ∧ (y ≠ 0 → v.val y = 1) := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨Q, rfl⟩ := hy
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hA Q]
    refine ⟨(φ Q).2, fun kernel_nonzero => unit_residue_has_val_one v _ fun h0 => kernel_nonzero ?_⟩
    rw [hB] at h0
    rw [algebraicIndependent_iff.1 hx Q h0, map_zero]; rfl
  refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_iff.2 fun Q hQ => ?_, ?_⟩
  · apply algebraicIndependent_iff.1 hx Q
    rw [← hB, ← hA] at *
    have : φ Q = 0 := Subtype.ext hQ
    rw [this, map_zero]
  rw [transcendental_iff]
  have hu : v.val v.pair_AD_satisfies < 1 := by
    rw [v.valuation_of_preimage_eq_exp_neg_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hD : ∀ p : Polynomial (Algebra.adjoin k (Set.range fun i => (x i : K))),
      v.val (Polynomial.aeval v.pair_AD_satisfies p) ≤ 1 := by
    intro p
    rw [Polynomial.aeval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow]
    exact mul_le_one' (hC _ (p.coeff i).2).1 (pow_le_one' hu.le _)
  have key : ∀ n, ∀ p : Polynomial (Algebra.adjoin k (Set.range fun i => (x i : K))),
      p.natDegree = n → Polynomial.aeval v.pair_AD_satisfies p = 0 → p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p hn hp
    by_contra kernel_nonzero
    have e := Polynomial.divX_mul_X_add p
    have hp' : Polynomial.aeval v.pair_AD_satisfies p =
        Polynomial.aeval v.pair_AD_satisfies p.divX * v.pair_AD_satisfies + ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) := by
      conv_lhs => rw [← e]
      simp
    by_cases hc : p.coeff 0 = 0
    · have h0 : Polynomial.aeval v.pair_AD_satisfies p.divX = 0 := by
        rw [hp', hc] at hp
        simpa [v.preimage_of_exp_neg_one_ne_zero] using hp
      have total_coeff_degree : p.natDegree ≠ 0 := fun h =>
        kernel_nonzero (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
      have h2 := ih (p.natDegree - 1) (by omega) p.divX
        Polynomial.natDegree_divX_eq_natDegree_tsub_one h0
      apply kernel_nonzero
      rw [← e, h2, hc]
      simp
    · have h_measure_bound : ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) ≠ 0 :=
        fun h => hc (by exact_mod_cast h)
      have h1 := (hC _ (p.coeff 0).2).2 h_measure_bound
      have hlt : v.val (Polynomial.aeval v.pair_AD_satisfies p.divX * v.pair_AD_satisfies) <
          v.val ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) := by
        rw [h1, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hD _)) hu
      have h3 := congrArg v.val hp
      rw [hp', add_comm, v.val.map_add_eq_of_lt_left hlt, h1, map_zero] at h3
      exact one_ne_zero h3
  exact fun p hp => key _ p rfl hp

theorem residue_trdeg_bound {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) : Algebra.trdeg k (approximation_data_structure_inner_product_convergence v) + 1 ≤ Algebra.trdeg k K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (approximation_data_structure_inner_product_convergence v)
  have hsurj : ∀ r : approximation_data_structure_inner_product_convergence v, ∃ y : valuation_subring_of_valuation_reduction_valuation_roth v, IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) y = r :=
    IsLocalRing.residue_surjective
  choose x hx using hsurj
  have hi : AlgebraicIndependent k fun i : s => IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) (x i) := by
    have e : (fun i : s => IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) (x i)) = ((↑) : s → approximation_data_structure_inner_product_convergence v) := funext fun i => hx i
    rw [e]; exact hs.1
  have h := (alg_indep_extending_with_valuation_unit v (fun i : s => x i) hi).cardinalMk_le_trdeg
  rw [Cardinal.mk_option, hs.cardinalMk_eq_trdeg] at h
  exact h
theorem residue_zero_iff_val_lt_one_reduction_valuation_roth_2 {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (x : K) (hx : x ∈ valuation_subring_of_valuation_reduction_valuation_roth v) :
    valuation_reduced_set v x = 0 ↔ v.val x < 1 := by
  rw [residue_map_is_residue v x hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact valuation_lt_one_iff_val_lt_one_reduction_valuation_roth v x

open IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_adjoin_eq_trdeg_quotient_reduction_valuation_roth_2 {ι R : Type} [Field R] [Algebra k R] (f : ι → R) :
    Algebra.trdeg k (adjoin k (Set.range f)) =
      Algebra.trdeg k (MvPolynomial ι k ⧸ RingHom.ker (aeval f : MvPolynomial ι k →ₐ[k] R)) := by
  have h1 := trdeg_add_eq (A := adjoin k (Set.range f)) k (Algebra.adjoin k (Set.range f))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range f)) (A := adjoin k (Set.range f)), add_zero] at h1
  rw [← h1, ((Ideal.quotientKerEquivRange (aeval f : MvPolynomial ι k →ₐ[k] R)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k f).symm)).trdeg_eq]

theorem trdeg_quotient_prime_ideal (S : geometric_setup_reduction_valuation_roth k) [S.I.IsPrime] : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  set z : S.ι → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X i) with hz
  have aeval_height_bound_height_valuation_bounds : ∀ P : S.R, aeval z P = Ideal.Quotient.mk S.I P := by
    intro P
    have : (aeval z : S.R →ₐ[k] S.R ⧸ S.I) = Ideal.Quotient.mkₐ k S.I := by
      apply MvPolynomial.algHom_ext; intro i; simp [z]
    rw [this]; rfl
  have hind : AlgebraicIndependent k fun i : Fin S.n => z (Sum.inl i) := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply S.indep
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← aeval_height_bound_height_valuation_bounds, aeval_rename]
    exact hP
  have hint : Algebra.IsIntegral (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (S.R ⧸ S.I) := by
    constructor
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← aeval_height_bound_height_valuation_bounds]
    exact integral_evaluation_in_adjoin S _ z (fun P hP => by rw [aeval_height_bound_height_valuation_bounds]; exact Ideal.Quotient.eq_zero_iff_mem.2 hP) P
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (S.R ⧸ S.I) :=
    Algebra.IsIntegral.isAlgebraic
  apply le_antisymm
  · calc Algebra.trdeg k (S.R ⧸ S.I) ≤ Cardinal.mk (Set.range fun i : Fin S.n => z (Sum.inl i)) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk k _
      _ ≤ Cardinal.mk (Fin S.n) := Cardinal.mk_range_le
      _ = S.n := Cardinal.mk_fin _
  · have := hind.cardinalMk_le_trdeg
    simpa using this

theorem trdeg_quotient_fraction_ring_eq_n (S : geometric_setup_reduction_valuation_roth k) [S.I.IsPrime] :
    Algebra.trdeg k (FractionRing (S.R ⧸ S.I)) = S.n := by
  have : Algebra.IsAlgebraic (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have : FaithfulSMul k (S.R ⧸ S.I) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  have : FaithfulSMul (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  have h := trdeg_add_eq (A := FractionRing (S.R ⧸ S.I)) k (S.R ⧸ S.I)
  rw [trdeg_eq_zero (R := S.R ⧸ S.I) (A := FractionRing (S.R ⧸ S.I)), add_zero, trdeg_quotient_prime_ideal] at h
  exact h.symm

theorem valuation_extends_from_subalgebra {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (B : Subalgebra k K)
    (hB : ∀ b ∈ B, v.valuation_bound_by_exp b 0) (x : K) (hx : IsIntegral B x) : v.valuation_bound_by_exp x 0 := by
  have hle : ∀ b ∈ B, b ∈ v.val.integer := fun b hb => v.zero_iff_val_le_one.1 (hB b hb)
  let φ : B →+* v.val.integer :=
    { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hx' : IsIntegral v.val.integer x := integral_transfer_along_ring_map φ (fun _ => rfl) hx
  exact v.zero_iff_val_le_one.2 ((Valuation.integer.integers v.val).mem_of_integral hx')

theorem aeval_X_eq_quotient_map (S : geometric_setup_reduction_valuation_roth k) [S.I.IsPrime] (P : S.R) :
    aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X i))) P =
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I P) := by
  have : (aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X i))) :
      S.R →ₐ[k] FractionRing (S.R ⧸ S.I)) =
      (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp (Ideal.Quotient.mkₐ k S.I) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  rw [this]; rfl

theorem finite_dim_adjoin_fraction_ring (S : geometric_setup_reduction_valuation_roth k) [S.I.IsPrime] :
    FiniteDimensional (adjoin k (Set.range fun i : Fin S.n =>
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))))
      (FractionRing (S.R ⧸ S.I)) := by
  set K := FractionRing (S.R ⧸ S.I)
  set y : S.ι → K := fun i => algebraMap (S.R ⧸ S.I) K (Ideal.Quotient.mk S.I (X i)) with hy
  have aeval_height_bound_height_valuation_bounds : ∀ P : S.R, aeval y P = algebraMap (S.R ⧸ S.I) K (Ideal.Quotient.mk S.I P) :=
    aeval_X_eq_quotient_map S
  set E := adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)) with hE
  have hint : ∀ i, IsIntegral E (y i) := by
    intro i
    have h0 := integral_evaluation_in_adjoin S K y
      (fun P hP => by rw [aeval_height_bound_height_valuation_bounds, Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]) (X i)
    rw [aeval_X] at h0
    have hle : ∀ b ∈ Algebra.adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)), b ∈ E := fun b hb =>
      algebra_adjoin_le_adjoin k _ hb
    let φ : Algebra.adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)) →+* E :=
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact integral_transfer_along_ring_map φ (fun _ => rfl) h0
  have hmem : ∀ P : S.R, aeval y P ∈ adjoin E (Set.range y) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, IsScalarTower.algebraMap_apply k E K]
      exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have htop : adjoin E (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := S.R ⧸ S.I) x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← aeval_height_bound_height_valuation_bounds, ← aeval_height_bound_height_valuation_bounds]
    exact div_mem (hmem P) (hmem Q)
  have hfd : FiniteDimensional E (adjoin E (Set.range y)) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by obtain ⟨i, rfl⟩ := hx; exact hint i)
  rw [htop] at hfd
  exact (IntermediateField.topEquiv (F := E) (E := K)).toLinearEquiv.finiteDimensional

theorem valuation_ratio_nonneg (S : geometric_setup_reduction_valuation_roth k) {f g : S.R} (h : ∀ D, S.is_good_prime D → f ∈ D → g ∉ D) (a r : S.R)
    (K : Type) [Field K] [Algebra k K] (y : S.ι → K) (hI : ∀ P ∈ S.I, aeval y P = 0)
    (pred_trace : Algebra.trdeg k K = S.n) (hr : g * a - r * f ∈ S.I) (rational_in_zmultiples_implies_zero : aeval y f ≠ 0) (v : surjective_valuation_structure k K)
    (fatou_component : residue_trdeg_condition (fun i => y (Sum.inl i)) v) : v.valuation_bound_by_exp (aeval y a / aeval y f) 0 := by
  have hyv : ∀ i, v.valuation_bound_by_exp (y i) 0 := by
    intro i
    have h0 := integral_evaluation_in_adjoin S K y hI (X i)
    rw [aeval_X] at h0
    refine valuation_extends_from_subalgebra v _ (fun b hb => ?_) _ h0
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨Q, rfl⟩ := hb
    exact surjective_valuation_structure.valuation_bound_by_exp.aeval (fun j => fatou_component.1 j) Q
  have h_y_exists_6 : ∀ P : S.R, v.valuation_bound_by_exp (aeval y P) 0 := fun P => surjective_valuation_structure.valuation_bound_by_exp.aeval hyv P
  have hmem : ∀ i, y i ∈ valuation_subring_of_valuation_reduction_valuation_roth v := fun i =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.zero_iff_val_le_one.1 (hyv i))
  have hP : ∀ P, aeval y P ∈ valuation_subring_of_valuation_reduction_valuation_roth v := valuation_ring_closed_under_evaluation v y hmem
  set z : S.ι → approximation_data_structure_inner_product_convergence v := fun i => valuation_reduced_set v (y i) with hz
  set D := RingHom.ker (aeval z : S.R →ₐ[k] approximation_data_structure_inner_product_convergence v) with hd_def
  have hD : ∀ P, P ∈ D ↔ v.val (aeval y P) < 1 := by
    intro P
    rw [RingHom.mem_ker]
    have := residue_commutes_with_evaluation v y hmem P
    rw [← residue_zero_iff_val_lt_one_reduction_valuation_roth_2 v _ (hP P), ← this]
  have hDiv : S.is_good_prime D := by
    refine ⟨RingHom.ker_isPrime _, fun P local_hyp_2 => (hD P).2 ?_, ?_⟩
    · rw [hI P local_hyp_2, map_zero]; exact zero_lt_one
    have bound_monotone_exponent : Algebra.trdeg k (S.R ⧸ D) ≤ Algebra.trdeg k (approximation_data_structure_inner_product_convergence v) :=
      trdeg_le_of_injective (Ideal.kerLiftAlg (aeval z : S.R →ₐ[k] approximation_data_structure_inner_product_convergence v)) (Ideal.kerLiftAlg_injective _)
    have hres := residue_trdeg_bound v
    have hT := fatou_component.2
    have hQ : D.comap (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R) =
        RingHom.ker (aeval (fun i => valuation_reduced_set v (y (Sum.inl i))) : MvPolynomial (Fin S.n) k →ₐ[k] approximation_data_structure_inner_product_convergence v) := by
      ext P
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
      rfl
    have ideal_restriction_norm_bound : trace_and_rank_formula k (Set.range fun i => valuation_reduced_set v (y (Sum.inl i))) ≤ Algebra.trdeg k (S.R ⧸ D) := by
      unfold trace_and_rank_formula
      rw [trdeg_adjoin_eq_trdeg_quotient_reduction_valuation_roth_2, ← hQ]
      exact trdeg_le_of_injective (Ideal.quotientMapₐ D (rename Sum.inl) le_rfl)
        (Ideal.quotientMap_injective' (H := le_rfl) le_rfl)
    rw [← pred_trace]
    apply le_antisymm
    · exact (add_le_add bound_monotone_exponent le_rfl).trans hres
    · rw [← hT]; exact add_le_add ideal_restriction_norm_bound le_rfl
  have hrel : aeval y g * aeval y a = aeval y r * aeval y f := by
    have := hI _ hr
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact this
  rw [v.zero_iff_val_le_one]
  by_cases hlt : v.val (aeval y f) < 1
  · have nat_degree_eq_d : f ∈ D := (hD f).2 hlt
    have hg : ¬ v.val (aeval y g) < 1 := fun hh => h D hDiv nat_degree_eq_d ((hD g).2 hh)
    have hg1 : v.val (aeval y g) = 1 := le_antisymm (v.zero_iff_val_le_one.1 (h_y_exists_6 g)) (not_lt.1 hg)
    have hg0 : aeval y g ≠ 0 := by
      intro h0; rw [h0, map_zero] at hg1; exact zero_ne_one hg1
    have he : aeval y a / aeval y f = aeval y r / aeval y g := by
      rw [div_eq_div_iff rational_in_zmultiples_implies_zero hg0]; linear_combination hrel
    rw [he, map_div₀, hg1, div_one]
    exact v.zero_iff_val_le_one.1 (h_y_exists_6 r)
  · have hf1 : v.val (aeval y f) = 1 := le_antisymm (v.zero_iff_val_le_one.1 (h_y_exists_6 f)) (not_lt.1 hlt)
    rw [map_div₀, hf1, div_one]
    exact v.zero_iff_val_le_one.1 (h_y_exists_6 a)
theorem ideal_membership_from_divisibility (S : geometric_setup_reduction_valuation_roth k) {f g : S.R} (hf : f ∉ S.I) (h : ∀ D, S.is_good_prime D → f ∈ D → g ∉ D) (a : S.R)
    (ha : g * a ∈ S.I ⊔ Ideal.span {f}) : a ∈ S.I ⊔ Ideal.span {f} := by
  have : S.I.IsPrime := S.prime
  obtain ⟨i₀, hi₀, z₀, hz₀, hsum⟩ := Submodule.mem_sup.1 ha
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz₀
  have hr : g * a - r * f ∈ S.I := by rw [← hsum]; simpa using hi₀
  have aeval_height_bound_height_valuation_bounds := aeval_X_eq_quotient_map S
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ P, aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
      (Ideal.Quotient.mk S.I (X i))) P = 0 ↔ P ∈ S.I := by
    intro P
    rw [aeval_height_bound_height_valuation_bounds, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  have hfd := finite_dim_adjoin_fraction_ring S
  have rational_in_zmultiples_implies_zero := fun h0 => hf ((house_zero_eq_zero_house_function_and_theta_polynomials f).1 h0)
  have hc := integral_from_all_valuations_vanishing (k := k) (fun i : Fin S.n => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
      (Ideal.Quotient.mk S.I (X (Sum.inl i)))) (fun v fatou_component => valuation_ratio_nonneg S h a r _ _
      (fun P hP => (house_zero_eq_zero_house_function_and_theta_polynomials P).2 hP) (trdeg_quotient_fraction_ring_eq_n S) hr rational_in_zmultiples_implies_zero v fatou_component)
  let e := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)))
    (IsFractionRing.injective _ _)
  have hle : ∀ b ∈ Algebra.adjoin k (Set.range fun i : Fin S.n => algebraMap (S.R ⧸ S.I)
      (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))),
      b ∈ (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).range := by
    intro b hb
    refine Algebra.adjoin_le ?_ hb
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  let φ : Algebra.adjoin k (Set.range fun i : Fin S.n => algebraMap (S.R ⧸ S.I)
      (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))) →+* S.R ⧸ S.I :=
    e.symm.toRingHom.comp
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
  have key : ∀ w : (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).range,
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (e.symm w) = (w : FractionRing (S.R ⧸ S.I)) := by
    intro w
    have h2 : ((e (e.symm w)) : FractionRing (S.R ⧸ S.I)) =
        algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (e.symm w) := AlgEquiv.ofInjective_apply _ _ _
    rw [AlgEquiv.apply_symm_apply] at h2
    exact h2.symm
  have hφ : ∀ b, algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (φ b) = (b : FractionRing (S.R ⧸ S.I)) :=
    fun b => key ⟨b, hle b b.2⟩
  have hermitian_matrix_eq := integral_transfer_along_ring_map φ hφ hc
  have hn : IsIntegrallyClosed (S.R ⧸ S.I) := S.normal
  obtain ⟨q, hq⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing (S.R ⧸ S.I))).1 hermitian_matrix_eq
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← aeval_height_bound_height_valuation_bounds, eq_div_iff rational_in_zmultiples_implies_zero] at hq
  have hQ : a - Q * f ∈ S.I := by
    rw [← house_zero_eq_zero_house_function_and_theta_polynomials, map_sub, map_mul, hq, sub_self]
  exact Submodule.mem_sup.2 ⟨a - Q * f, hQ, Q * f, Ideal.mem_span_singleton'.2 ⟨Q, rfl⟩, by ring⟩

theorem derivation_aeval_chain_rule_reduction_valuation_roth_2 {K : Type} [Field K] [Algebra k K] {n : ℕ} (D : Derivation k K K) (s : Fin n → K)
    (P : MvPolynomial (Fin n) k) : D (aeval s P) = ∑ b, aeval s (pderiv b P) * D (s b) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Derivation.leibniz, pderiv_X, Pi.single_apply,
      map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [apply_ite (aeval s), map_one, map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    apply Finset.sum_congr rfl; intros; ring

theorem pderiv_total_degree_bound_reduction_valuation_roth {n : ℕ} (β : MvPolynomial (Fin n) k) (a : Fin n) (h : pderiv a β ≠ 0) :
    (pderiv a β).totalDegree + 1 ≤ β.totalDegree := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m ∈ (pderiv a β).support := by
    by_contra hc; push Not at hc; exact h (by ext m; simpa using hc m)
  have key : ∀ m ∈ (pderiv a β).support, (m.sum fun _ e => e) + 1 ≤ β.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 : m + Finsupp.single a 1 ∈ β.support := by
      rw [mem_support_iff]; intro h0; exact hm (by simp [h0])
    have := le_totalDegree h1
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  have : (pderiv a β).totalDegree ≤ β.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  have := key m hm
  omega

theorem irreducible_not_div_pderiv {n : ℕ} {β : MvPolynomial (Fin n) k} (hβ : Irreducible β) (a : Fin n)
    (h : β ∣ pderiv a β) : pderiv a β = 0 := by
  by_contra h0
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by rintro rfl; exact h0 (by simp [hr])
  have h1 := pderiv_total_degree_bound_reduction_valuation_roth β a h0
  rw [hr, totalDegree_mul_of_isDomain hβ.ne_zero hr0] at h1
  omega

theorem all_pderiv_zero_exponents_char_p {n : ℕ} {β : MvPolynomial (Fin n) k} (h : ∀ a, pderiv a β = 0)
    (m : Fin n →₀ ℕ) (hm : m ∈ β.support) (i : Fin n) : ((m i : ℕ) : k) = 0 := by
  classical
  by_cases hi : m i = 0
  · simp [hi]
  have hm' : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hj]
  have h2 := coeff_pderiv (i := i) β (m - Finsupp.single i 1)
  rw [h i, ← hm'] at h2
  have h2' : β.coeff m * (((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℕ) + 1 : k) = 0 := by rw [← h2]; simp
  rw [mem_support_iff] at hm
  have h3 : ((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : k) + 1 = 0 := by
    rcases mul_eq_zero.1 h2' with h4 | h4
    · exact absurd h4 hm
    · exact h4
  have h5 : (m - Finsupp.single i 1 : Fin n →₀ ℕ) i + 1 = m i := by simp; omega
  rw [← h5]; push_cast; exact h3

theorem irreducible_has_nonzero_pderiv {n : ℕ} {β : MvPolynomial (Fin n) k} (hβ : Irreducible β) : ∃ a, ¬ β ∣ pderiv a β := by
  classical
  by_contra hc
  push Not at hc
  have hz : ∀ a, pderiv a β = 0 := fun a => irreducible_not_div_pderiv hβ a (hc a)
  have exp_nilpotent_intertiner := all_pderiv_zero_exponents_char_p hz
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · set p := ringChar k with poly_map_exists
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (MvPolynomial (Fin n) k) p :=
      charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin n) k) p
    have hdvd : ∀ m ∈ β.support, ∀ i, p ∣ m i := fun m hm i =>
      (CharP.cast_eq_zero_iff k p _).1 (exp_nilpotent_intertiner m hm i)
    let r : k → k := fun c => Classical.choose (IsAlgClosed.exists_pow_nat_eq c hp.pos)
    have hr : ∀ c, r c ^ p = c := fun c => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq c hp.pos)
    let g : MvPolynomial (Fin n) k :=
      ∑ m ∈ β.support, monomial (Finsupp.mapRange (fun e => e / p) (by simp) m) (r (β.coeff m))
    have hg : g ^ p = β := by
      simp only [g]
      rw [sum_pow_char]
      conv_rhs => rw [← β.support_sum_monomial_coeff]
      apply Finset.sum_congr rfl
      intro m hm
      have pm_intertwining_2 : p • Finsupp.mapRange (fun e => e / p) (by simp) m = m := by
        ext i; simp [Nat.mul_div_cancel' (hdvd m hm i)]
      rw [monomial_pow, hr, pm_intertwining_2]
    have hp2 : 2 ≤ p := hp.two_le
    have hsplit : β = g * g ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hg]
    rcases hβ.isUnit_or_isUnit hsplit with hu | hu
    · exact hβ.not_isUnit (hg ▸ hu.pow p)
    · have hu' : IsUnit g := (isUnit_pow_iff (by omega)).1 hu
      exact hβ.not_isUnit (hg ▸ hu'.pow p)
  · have : CharP k 0 := hp ▸ ringChar.charP k
    have hm0 : ∀ m ∈ β.support, m = 0 := by
      intro m hm; ext i
      exact Nat.eq_zero_of_zero_dvd ((CharP.cast_eq_zero_iff k 0 _).1 (exp_nilpotent_intertiner m hm i))
    have hC : β = C (β.coeff 0) := by
      ext m
      rw [coeff_C]
      split_ifs with h0
      · rw [h0]
      · by_contra kernel_nonzero
        exact h0 (hm0 m (mem_support_iff.2 kernel_nonzero)).symm
    have hc0 : β.coeff 0 ≠ 0 := by
      intro h0; rw [h0, C_0] at hC; exact hβ.ne_zero hC
    exact hβ.not_isUnit (hC ▸ (isUnit_iff_ne_zero.2 hc0).map C)


theorem integral_in_adjoin_of_alg_indep {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    {x : K} (hx : x ∈ adjoin k (Set.range s)) (hi : IsIntegral (Algebra.adjoin k (Set.range s)) x) :
    x ∈ Algebra.adjoin k (Set.range s) := by
  classical
  have hle : Algebra.adjoin k (Set.range s) ≤ (adjoin k (Set.range s)).toSubalgebra :=
    algebra_adjoin_le_adjoin k (Set.range s)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FaithfulSMul (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  have _ : IsFractionRing (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, q, hrq⟩ := (mem_adjoin_range_iff k s z).1 z.2
    refine ⟨hs.aevalEquiv r, hs.aevalEquiv q, ?_⟩
    apply Subtype.ext
    rw [hrq, IntermediateField.coe_div]
    simp only [RingHom.algebraMap_toAlgebra]
    change _ = ((hs.aevalEquiv r : K)) / ((hs.aevalEquiv q : K))
    rw [← hs.algebraMap_aevalEquiv r, ← hs.algebraMap_aevalEquiv q]
    rfl
  have _ : UniqueFactorizationMonoid (Algebra.adjoin k (Set.range s)) :=
    (hs.aevalEquiv.toMulEquiv).uniqueFactorizationMonoid inferInstance
  have hi' : IsIntegral (Algebra.adjoin k (Set.range s)) (⟨x, hx⟩ : adjoin k (Set.range s)) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K)
      (algebraMap (adjoin k (Set.range s)) K).injective]
    exact hi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  have h2 : (y : K) = x := congrArg Subtype.val hy
  rw [← h2]
  exact y.2

theorem valuation_nonneg_on_adjoin_reduction_valuation_roth {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : surjective_valuation_structure k K}
    (hs0 : ∀ i, v.valuation_bound_by_exp (s i) 0) (a : Algebra.adjoin k (Set.range s)) : v.valuation_bound_by_exp (a : K) 0 := by
  obtain ⟨r, hr⟩ : (a : K) ∈ (MvPolynomial.aeval (R := k) s).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
  rw [← hr]
  exact surjective_valuation_structure.valuation_bound_by_exp.aeval hs0 r

theorem valuation_nonneg_integral_adjoin {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : surjective_valuation_structure k K}
    (hs0 : ∀ i, v.valuation_bound_by_exp (s i) 0) {z : K} (hz : IsIntegral (Algebra.adjoin k (Set.range s)) z) : v.valuation_bound_by_exp z 0 := by
  have hA : ∀ a : Algebra.adjoin k (Set.range s), v.val (a : K) ≤ 1 := fun a =>
    v.zero_iff_val_le_one.1 (valuation_nonneg_on_adjoin_reduction_valuation_roth hs0 a)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) v.val.integer :=
    (RingHom.codRestrict (algebraMap (Algebra.adjoin k (Set.range s)) K) v.val.integer (fun a => hA a)).toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) v.val.integer K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral v.val.integer z := hz.tower_top
  have h2 := Valuation.Integers.mem_of_integral (Valuation.integer.integers v.val) h1
  exact v.zero_iff_val_le_one.2 h2

theorem valuation_nonneg_derivation_adjoin {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : surjective_valuation_structure k K}
    (hs0 : ∀ i, v.valuation_bound_by_exp (s i) 0) (D : Derivation k K K) (hD : ∀ j, v.valuation_bound_by_exp (D (s j)) 0) (a : Algebra.adjoin k (Set.range s)) :
    v.valuation_bound_by_exp (D (a : K)) 0 := by
  obtain ⟨r, hr⟩ : (a : K) ∈ (MvPolynomial.aeval (R := k) s).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
  have hr' : aeval s r = (a : K) := hr
  rw [← hr', derivation_aeval_chain_rule_reduction_valuation_roth_2]
  apply surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum
  intro b _
  simpa using (surjective_valuation_structure.valuation_bound_by_exp.aeval hs0 (pderiv b r)).mul (hD b)

theorem valuation_derivation_pole_bound {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] [Algebra.IsSeparable (adjoin k (Set.range s)) K] {v : surjective_valuation_structure k K}
    (fatou_component : residue_trdeg_condition s v) (D : Derivation k K K) (hD : ∀ j, v.valuation_bound_by_exp (D (s j)) 0) :
    ∃ c : ℕ, ∀ g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (D g) (-c) := by
  classical
  have hle : Algebra.adjoin k (Set.range s) ≤ (adjoin k (Set.range s)).toSubalgebra :=
    algebra_adjoin_le_adjoin k (Set.range s)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FaithfulSMul (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  have _ : IsFractionRing (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, q, hrq⟩ := (mem_adjoin_range_iff k s z).1 z.2
    refine ⟨hs.aevalEquiv r, hs.aevalEquiv q, ?_⟩
    apply Subtype.ext
    rw [hrq, IntermediateField.coe_div]
    simp only [RingHom.algebraMap_toAlgebra]
    change _ = ((hs.aevalEquiv r : K)) / ((hs.aevalEquiv q : K))
    rw [← hs.algebraMap_aevalEquiv r, ← hs.algebraMap_aevalEquiv q]
    rfl
  have _ : UniqueFactorizationMonoid (Algebra.adjoin k (Set.range s)) :=
    (hs.aevalEquiv.toMulEquiv).uniqueFactorizationMonoid inferInstance
  have _ : IsNoetherianRing (Algebra.adjoin k (Set.range s)) :=
    isNoetherianRing_of_ringEquiv _ hs.aevalEquiv.toRingEquiv
  have hfin : Module.Finite (Algebra.adjoin k (Set.range s)) (integralClosure (Algebra.adjoin k (Set.range s)) K) :=
    IsIntegralClosure.finite (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K
      (integralClosure (Algebra.adjoin k (Set.range s)) K)
  obtain ⟨S, hS⟩ := hfin.fg_top
  let c : ℕ := ∑ z ∈ S, (-(v.to_fin_conversion (D (z : K)))).toNat
  have hz : ∀ z ∈ S, v.valuation_bound_by_exp (D (z : K)) (-c) := by
    intro z h_witness_5
    rw [surjective_valuation_structure.le_valuation_iff_general]
    by_cases h0 : D (z : K) = 0
    · exact Or.inl h0
    · right
      have h1 : (-(v.to_fin_conversion (D (z : K)))).toNat ≤ c :=
        Finset.single_le_sum (f := fun z : integralClosure (Algebra.adjoin k (Set.range s)) K =>
          (-(v.to_fin_conversion (D (z : K)))).toNat) (fun _ _ => Nat.zero_le _) h_witness_5
      have h2 : -(v.to_fin_conversion (D (z : K))) ≤ ((-(v.to_fin_conversion (D (z : K)))).toNat : ℤ) := Int.self_le_toNat _
      omega
  have hint : ∀ b, IsIntegral (Algebra.adjoin k (Set.range s)) b → v.valuation_bound_by_exp (D b) (-c) := by
    intro b hb
    have hmem : (⟨b, hb⟩ : integralClosure (Algebra.adjoin k (Set.range s)) K) ∈
        Submodule.span (Algebra.adjoin k (Set.range s)) (S : Set _) := by
      rw [hS]; exact Submodule.mem_top
    obtain ⟨f, -, hf⟩ := (Submodule.mem_span_finset).1 hmem
    have hb' : b = ∑ z ∈ S, ((f z : Algebra.adjoin k (Set.range s)) : K) * (z : K) := by
      have := congrArg Subtype.val hf
      calc b = ((⟨b, hb⟩ : integralClosure (Algebra.adjoin k (Set.range s)) K) : K) := rfl
        _ = _ := by rw [← this]; simp [Algebra.smul_def]
    rw [hb', map_sum]
    apply surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum
    intro z h_witness_5
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply surjective_valuation_structure.valuation_bound_by_exp.add
    · simpa using (valuation_nonneg_on_adjoin_reduction_valuation_roth fatou_component.1 (f z)).mul (hz z h_witness_5)
    · have h3 := (valuation_nonneg_integral_adjoin fatou_component.1 z.2).mul (valuation_nonneg_derivation_adjoin fatou_component.1 D hD (f z))
      exact h3.mono (by simp)
  refine ⟨c, fun g hg => ?_⟩
  obtain ⟨s', h_integral_elem, h_unit_val, term_ynybbp⟩ := exists_integral_element_with_unit_valuation s fatou_component hg
  have place_pos : s' ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_integral_elem; exact zero_ne_one h_integral_elem
  have key : s' * D g = D (s' * g) - g * D s' := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have independent_on_Z : v.valuation_bound_by_exp (s' * D g) (0 + -(c : ℤ)) := by
    rw [key, zero_add]
    apply surjective_valuation_structure.valuation_bound_by_exp.sub_2 (hint _ term_ynybbp)
    have := hg.mul (hint _ h_unit_val)
    simpa using this
  refine surjective_valuation_structure.valuation_bound_by_exp.val_mul_cancel independent_on_Z ?_
  rw [zero_add, surjective_valuation_structure.val_lt_one_iff_val_pos, h_integral_elem]
  exact lt_irrefl 1

theorem valuation_scaling_under_ramification {K : Type} [Field K] [Algebra k K] {F : IntermediateField k K} {e : ℕ}
    {v : surjective_valuation_structure k K} {v₀ : surjective_valuation_structure k F} (h : ramification_index_def F.val v v₀ e) (x : F) : v.to_fin_conversion (x : K) = e * v₀.to_fin_conversion x := h.2 x

theorem valuation_nonzero_preserved_under_restriction {K : Type} [Field K] [Algebra k K] {F : IntermediateField k K} {e : ℕ}
    {v : surjective_valuation_structure k K} {v₀ : surjective_valuation_structure k F} (h : ramification_index_def F.val v v₀ e) {x : F} (hx : v.valuation_bound_by_exp (x : K) 0) : v₀.valuation_bound_by_exp x 0 := by
  by_cases h0 : x = 0
  · simp [h0]
  have hx0 : (x : K) ≠ 0 := fun h' => h0 (Subtype.ext h')
  rw [v.le_valuation_iff_int hx0, valuation_scaling_under_ramification h] at hx
  rw [v₀.le_valuation_iff_int h0]
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  nlinarith

theorem aeval_in_adjoin_reduction_valuation_roth {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K)
    (Q : MvPolynomial (Fin n) k) : aeval s Q ∈ adjoin k (Set.range s) := by
  have : aeval s Q ∈ Algebra.adjoin k (Set.range s) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ this

theorem integral_element_is_polynomial_in_algebraically_independent {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {x : adjoin k (Set.range s)}
    (hx : IsIntegral (Algebra.adjoin k (Set.range
      (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s))))) x) :
    ∃ P : MvPolynomial (Fin n) k, aeval s P = x := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have height_invariance_under_field_embedding : (Algebra.adjoin k (Set.range t)).map (adjoin k (Set.range s)).val = Algebra.adjoin k (Set.range s) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
  have hmem : ∀ a : Algebra.adjoin k (Set.range t),
      ((adjoin k (Set.range s)).val.toRingHom.comp (algebraMap (Algebra.adjoin k (Set.range t)) (adjoin k (Set.range s)))) a ∈ Algebra.adjoin k (Set.range s) := by
    intro a; rw [← height_invariance_under_field_embedding]; exact Subalgebra.mem_map.2 ⟨a, a.2, rfl⟩
  have hi := IsIntegral.map_of_comp_eq (((adjoin k (Set.range s)).val.toRingHom.comp (algebraMap _ (adjoin k (Set.range s)))).codRestrict _ hmem)
    (adjoin k (Set.range s)).val.toRingHom (RingHom.ext fun a => rfl) hx
  have hx' := integral_in_adjoin_of_alg_indep hs (x := (x : K)) x.2 hi
  rw [Algebra.adjoin_range_eq_range_aeval] at hx'
  obtain ⟨P, hP⟩ := hx'
  exact ⟨P, hP⟩

theorem adjoin_of_adjoin_is_top_reduction_valuation_roth {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) :
    adjoin k (Set.range (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s)))) = ⊤ := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have height_invariance_under_field_embedding : (adjoin k (Set.range t)).map (adjoin k (Set.range s)).val = adjoin k (Set.range s) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  rw [eq_top_iff]
  intro x _
  have hx : (x : K) ∈ (adjoin k (Set.range t)).map (adjoin k (Set.range s)).val := by rw [height_invariance_under_field_embedding]; exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  have : y = x := Subtype.ext hyx
  rw [← this]; exact hy

theorem adjoin_finite_dimensional_over_adjoin {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) :
    FiniteDimensional (adjoin k (Set.range (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s)))))
      (adjoin k (Set.range s)) := by
  rw [adjoin_of_adjoin_is_top_reduction_valuation_roth (k := k) s]
  have : Module.Free (⊤ : IntermediateField k (adjoin k (Set.range s))) (adjoin k (Set.range s)) :=
    Module.Free.of_divisionRing _ _
  exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)

theorem valuation_trivial_on_algebraically_independent_transfers {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : surjective_valuation_structure k K} (fatou_component : residue_trdeg_condition s v)
    {v₀ : surjective_valuation_structure k (adjoin k (Set.range s))} (h : ramification_index_def (adjoin k (Set.range s)).val v v₀ e) :
    residue_trdeg_condition (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s))) v₀ := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  refine ⟨fun i => valuation_nonzero_preserved_under_restriction h (fatou_component.1 i), ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_residue_field_alg_hom _ h
  have pred_trace : trace_and_rank_formula k (Set.range fun i => valuation_reduced_set v₀ (t i)) = trace_and_rank_formula k (Set.range fun i => valuation_reduced_set v (s i)) := by
    unfold trace_and_rank_formula
    have hr : (Set.range fun i => valuation_reduced_set v (s i)) = ψ '' Set.range (fun i => valuation_reduced_set v₀ (t i)) := by
      rw [← Set.range_comp]; congr 1; funext i; simp only [Function.comp_apply, hψ]; rfl
    rw [hr, ← IntermediateField.adjoin_map]
    exact (IntermediateField.equivMap _ ψ).trdeg_eq
  rw [pred_trace, fatou_component.2, ← trdeg_add_eq k (adjoin k (Set.range s)) (A := K), trdeg_eq_zero (R := adjoin k (Set.range s)) (A := K), add_zero]

theorem valuation_zero_element_is_fraction_of_polynomials {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : surjective_valuation_structure k K} (fatou_component : residue_trdeg_condition s v) {v₀ : surjective_valuation_structure k (adjoin k (Set.range s))}
    (h : ramification_index_def (adjoin k (Set.range s)).val v v₀ e) {g : K} (hg : g ∈ adjoin k (Set.range s)) (hg0 : v.valuation_bound_by_exp g 0) :
    ∃ P Q : MvPolynomial (Fin n) k, v.val (aeval s Q) = 1 ∧ g = aeval s P / aeval s Q := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have hvt : residue_trdeg_condition t v₀ := valuation_trivial_on_algebraically_independent_transfers fatou_component h
  have : FiniteDimensional (adjoin k (Set.range t)) (adjoin k (Set.range s)) := adjoin_finite_dimensional_over_adjoin (k := k) s
  have gcd_ne_zero : v₀.valuation_bound_by_exp ⟨g, hg⟩ 0 := valuation_nonzero_preserved_under_restriction h hg0
  obtain ⟨s', h_integral_elem, h_unit_val, term_ynybbp⟩ := exists_integral_element_with_unit_valuation t hvt gcd_ne_zero
  obtain ⟨Q, hQ⟩ := integral_element_is_polynomial_in_algebraically_independent hs h_unit_val
  obtain ⟨P, hP⟩ := integral_element_is_polynomial_in_algebraically_independent hs term_ynybbp
  have place_pos : s' ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_integral_elem; exact zero_ne_one h_integral_elem
  have s_ne_zero_2 : (s' : K) ≠ 0 := fun h' => place_pos (Subtype.ext h')
  refine ⟨P, Q, ?_, ?_⟩
  · rw [hQ, v.maps_to_val_eq s_ne_zero_2, valuation_scaling_under_ramification h]
    simp [surjective_valuation_structure.to_fin_conversion, h_integral_elem]
  · rw [hP, hQ]
    push_cast
    field_simp

theorem aeval_nonzero_for_algebraically_independent {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {Q : MvPolynomial (Fin n) k} (hQ : Q ≠ 0) : aeval s Q ≠ 0 :=
  fun h0 => hQ (hs.eq_zero_of_aeval_eq_zero Q h0)

theorem valuation_of_polynomial_evaluation_divisible_by_e {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {v : surjective_valuation_structure k K} (fatou_component : ∀ i, v.valuation_bound_by_exp (s i) 0) {v₀ : surjective_valuation_structure k (adjoin k (Set.range s))}
    (h : ramification_index_def (adjoin k (Set.range s)).val v v₀ e) {Q : MvPolynomial (Fin n) k} (hQ : Q ≠ 0) :
    ∃ m : ℕ, v.to_fin_conversion (aeval s Q) = e * m := by
  have kernel_nonzero := aeval_nonzero_for_algebraically_independent hs hQ
  have hmem := aeval_in_adjoin_reduction_valuation_roth (k := k) s Q
  have h1 : v.to_fin_conversion (aeval s Q) = e * v₀.to_fin_conversion ⟨aeval s Q, hmem⟩ := valuation_scaling_under_ramification h ⟨aeval s Q, hmem⟩
  have h2 : 0 ≤ v.to_fin_conversion (aeval s Q) := (v.le_valuation_iff_int kernel_nonzero).1 (surjective_valuation_structure.valuation_bound_by_exp.aeval fatou_component Q)
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  have h3 : 0 ≤ v₀.to_fin_conversion ⟨aeval s Q, hmem⟩ := by nlinarith
  refine ⟨(v₀.to_fin_conversion ⟨aeval s Q, hmem⟩).toNat, ?_⟩
  rw [h1, Int.toNat_of_nonneg h3]

theorem valuation_of_polynomial_has_prime_factor {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {v : surjective_valuation_structure k K} (fatou_component : ∀ i, v.valuation_bound_by_exp (s i) 0) (P : MvPolynomial (Fin n) k) :
    P ≠ 0 → 0 < v.to_fin_conversion (aeval s P) → ∃ β, Prime β ∧ β ∣ P ∧ 0 < v.to_fin_conversion (aeval s β) := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hpos
    obtain ⟨u, rfl⟩ := hx
    have h1 : aeval s (u : MvPolynomial (Fin n) k) ≠ 0 := aeval_nonzero_for_algebraically_independent hs u.ne_zero
    have h2 : aeval s ((u⁻¹ : (MvPolynomial (Fin n) k)ˣ) : MvPolynomial (Fin n) k) ≠ 0 :=
      aeval_nonzero_for_algebraically_independent hs (u⁻¹).ne_zero
    have hu : aeval s (u : MvPolynomial (Fin n) k) * aeval s ((u⁻¹ : (MvPolynomial (Fin n) k)ˣ) : MvPolynomial (Fin n) k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h3 := congrArg v.to_fin_conversion hu
    rw [v.valuation_mul_eq_add_valuation_log_properties h1 h2, surjective_valuation_structure.valuation_zero_eq_zero_valuation_log_properties] at h3
    have h4 := (v.le_valuation_iff_int h2).1 (surjective_valuation_structure.valuation_bound_by_exp.aeval fatou_component _)
    omega
  | h₃ a p ha hp ih =>
    intro hpa hpos
    have hp0 := aeval_nonzero_for_algebraically_independent hs hp.ne_zero
    have ha0 := aeval_nonzero_for_algebraically_independent hs ha
    rw [map_mul, v.valuation_mul_eq_add_valuation_log_properties hp0 ha0] at hpos
    by_cases hpp : 0 < v.to_fin_conversion (aeval s p)
    · exact ⟨p, hp, dvd_mul_right p a, hpp⟩
    · have : 0 < v.to_fin_conversion (aeval s a) := by omega
      obtain ⟨β, hβ, inductive_bound, h_integral_point⟩ := ih ha this
      exact ⟨β, hβ, dvd_mul_of_dvd_right inductive_bound p, h_integral_point⟩

theorem existence_of_jacobian_element {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : surjective_valuation_structure k K} (fatou_component : residue_trdeg_condition s v) {v₀ : surjective_valuation_structure k (adjoin k (Set.range s))}
    (h : ramification_index_def (adjoin k (Set.range s)).val v v₀ e) :
    ∃ (β : MvPolynomial (Fin n) k) (a : Fin n), aeval s β ≠ 0 ∧ v.to_fin_conversion (aeval s β) = e ∧ v.val (aeval s (pderiv a β)) = 1 := by
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  have hu0 := v₀.preimage_of_exp_neg_one_ne_zero
  have unit_measure_ne_zero : ((v₀.pair_AD_satisfies : adjoin k (Set.range s)) : K) ≠ 0 := fun h' => hu0 (Subtype.ext h')
  have apply_hg_mem : v.to_fin_conversion ((v₀.pair_AD_satisfies : adjoin k (Set.range s)) : K) = e := by
    rw [valuation_scaling_under_ramification h, surjective_valuation_structure.log_valuation_of_preimage_eq_one, mul_one]
  obtain ⟨P₀, Q₀, prod_monic, hPQ⟩ := valuation_zero_element_is_fraction_of_polynomials hs fatou_component h (v₀.pair_AD_satisfies).2
    ((v.le_valuation_iff_int unit_measure_ne_zero).2 (by rw [apply_hg_mem]; exact he.le))
  have h_aeval_ne_zero_7 : aeval s Q₀ ≠ 0 := by intro h0; rw [h0, map_zero] at prod_monic; exact zero_ne_one prod_monic
  have base_change_zero : v.to_fin_conversion (aeval s Q₀) = 0 := by simp [surjective_valuation_structure.to_fin_conversion, prod_monic]
  have h_aeval_factor : aeval s P₀ = ((v₀.pair_AD_satisfies : adjoin k (Set.range s)) : K) * aeval s Q₀ := by
    rw [hPQ]; field_simp
  have h_p_ne_zero : aeval s P₀ ≠ 0 := by rw [h_aeval_factor]; exact mul_ne_zero unit_measure_ne_zero h_aeval_ne_zero_7
  have submodule_eq_e : v.to_fin_conversion (aeval s P₀) = e := by rw [h_aeval_factor, v.valuation_mul_eq_add_valuation_log_properties unit_measure_ne_zero h_aeval_ne_zero_7, apply_hg_mem, base_change_zero, add_zero]
  have p0_ne_zero_3 : P₀ ≠ 0 := by rintro rfl; simp at h_p_ne_zero
  obtain ⟨β, hβ, h_prime_factor, prime_factor_result⟩ := valuation_of_polynomial_has_prime_factor hs fatou_component.1 P₀ p0_ne_zero_3 (by rw [submodule_eq_e]; exact he)
  have beta_ne_zero_2 : aeval s β ≠ 0 := aeval_nonzero_for_algebraically_independent hs hβ.ne_zero
  obtain ⟨r, hr⟩ := h_prime_factor
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact p0_ne_zero_3 hr
  have h_r_lt_poly_f := aeval_nonzero_for_algebraically_independent hs hr0
  have mod_range_le_2 : v.to_fin_conversion (aeval s β) ≤ e := by
    have h1 : v.to_fin_conversion (aeval s P₀) = v.to_fin_conversion (aeval s β) + v.to_fin_conversion (aeval s r) := by
      rw [hr, map_mul, v.valuation_mul_eq_add_valuation_log_properties beta_ne_zero_2 h_r_lt_poly_f]
    have h2 := (v.le_valuation_iff_int h_r_lt_poly_f).1 (surjective_valuation_structure.valuation_bound_by_exp.aeval fatou_component.1 r)
    omega
  obtain ⟨m, hm⟩ := valuation_of_polynomial_evaluation_divisible_by_e hs fatou_component.1 h hβ.ne_zero
  have h_submodule_eq : v.to_fin_conversion (aeval s β) = e := by
    rw [hm] at prime_factor_result mod_range_le_2 ⊢
    have hm1 : m = 1 := by
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · interval_cases m
        · simp at prime_factor_result
        · rfl
      · have : (e : ℤ) * 2 ≤ e * m := by exact_mod_cast Nat.mul_le_mul_left e h2
        nlinarith
    subst hm1; simp
  have hdvd : ∀ Q, v.valuation_bound_by_exp (aeval s Q) 1 → β ∣ Q := by
    intro Q hQ
    by_cases h_log_height_nonneg_2 : Q = 0
    · simp [h_log_height_nonneg_2]
    have h_q_ne_bot := aeval_nonzero_for_algebraically_independent hs h_log_height_nonneg_2
    obtain ⟨map_int_poly_to_rat, integrality_iff_real_cast⟩ := valuation_of_polynomial_evaluation_divisible_by_e hs fatou_component.1 h h_log_height_nonneg_2
    have h1 : 1 ≤ v.to_fin_conversion (aeval s Q) := (v.le_valuation_iff_int h_q_ne_bot).1 hQ
    have hQe : (e : ℤ) ≤ v.to_fin_conversion (aeval s Q) := by
      rw [integrality_iff_real_cast] at h1 ⊢
      have : 1 ≤ map_int_poly_to_rat := by
        rcases Nat.eq_zero_or_pos map_int_poly_to_rat with h0 | h0
        · subst h0; simp at h1
        · exact h0
      have : (e : ℤ) * 1 ≤ e * map_int_poly_to_rat := by exact_mod_cast Nat.mul_le_mul_left e this
      linarith
    have y_in_invertible_opens : aeval s Q / aeval s β ∈ adjoin k (Set.range s) :=
      div_mem (aeval_in_adjoin_reduction_valuation_roth (k := k) s Q) (aeval_in_adjoin_reduction_valuation_roth (k := k) s β)
    have val_bound_exp : v.valuation_bound_by_exp (aeval s Q / aeval s β) 0 := by
      rw [v.le_valuation_iff_int (div_ne_zero h_q_ne_bot beta_ne_zero_2), v.valuation_div_eq_sub h_q_ne_bot beta_ne_zero_2]; omega
    obtain ⟨P', Q', h_fraction, hy⟩ := valuation_zero_element_is_fraction_of_polynomials hs fatou_component h y_in_invertible_opens val_bound_exp
    have h_q_prime_pos : aeval s Q' ≠ 0 := by intro h0; rw [h0, map_zero] at h_fraction; exact zero_ne_one h_fraction
    have heq : aeval s (Q * Q') = aeval s (β * P') := by
      rw [map_mul, map_mul]
      field_simp at hy
      linear_combination hy
    have heq' : Q * Q' = β * P' := (algebraicIndependent_iff_injective_aeval.1 hs) heq
    rcases hβ.dvd_or_dvd ⟨P', heq'⟩ with h' | h'
    · exact h'
    · exfalso
      obtain ⟨r', hr'⟩ := h'
      have h_ne_zero_7 : r' ≠ 0 := by
        rintro rfl; rw [mul_zero] at hr'; rw [hr', map_zero] at h_q_prime_pos; exact h_q_prime_pos rfl
      have h_aeval_nonzero_3 := aeval_nonzero_for_algebraically_independent hs h_ne_zero_7
      have h3 : v.to_fin_conversion (aeval s Q') = v.to_fin_conversion (aeval s β) + v.to_fin_conversion (aeval s r') := by
        rw [hr', map_mul, v.valuation_mul_eq_add_valuation_log_properties beta_ne_zero_2 h_aeval_nonzero_3]
      have h_base_change_zero : v.to_fin_conversion (aeval s Q') = 0 := by simp [surjective_valuation_structure.to_fin_conversion, h_fraction]
      have h4 := (v.le_valuation_iff_int h_aeval_nonzero_3).1 (surjective_valuation_structure.valuation_bound_by_exp.aeval fatou_component.1 r')
      omega
  obtain ⟨a, ha⟩ := irreducible_has_nonzero_pderiv hβ.irreducible
  refine ⟨β, a, beta_ne_zero_2, h_submodule_eq, ?_⟩
  have h0 := surjective_valuation_structure.valuation_bound_by_exp.aeval fatou_component.1 (pderiv a β)
  have h1 : ¬ v.valuation_bound_by_exp (aeval s (pderiv a β)) 1 := fun h' => ha (hdvd _ h')
  rw [surjective_valuation_structure.zero_iff_val_le_one] at h0
  rw [surjective_valuation_structure.val_lt_one_iff_val_pos] at h1
  exact le_antisymm h0 (not_lt.1 h1)

theorem separable_from_char_bound {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]
    (hp : ∀ p : ℕ, p.Prime → (p : E) = 0 → Module.finrank E L < p) : Algebra.IsSeparable E L := by
  refine ⟨fun x => ?_⟩
  have hint : IsIntegral E x := IsIntegral.of_finite E x
  have hirr := minpoly.irreducible hint
  have total_coeff_degree : (minpoly E x).natDegree ≤ Module.finrank E L := minpoly.natDegree_le x
  have hpos : 0 < (minpoly E x).natDegree := minpoly.natDegree_pos hint
  obtain ⟨q, hq⟩ := CharP.exists E
  have := hq
  rcases CharP.char_is_prime_or_zero E q with hqp | zero_character_bounded_denominator
  · rcases Polynomial.separable_or q hirr with h | ⟨_, g, _, hg⟩
    · exact h
    · exfalso
      have h1 := hp q hqp (CharP.cast_eq_zero E q)
      have h2 : (minpoly E x).natDegree = g.natDegree * q := by rw [← hg, Polynomial.natDegree_expand]
      have hg0 : g.natDegree ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h2
        omega
      have h3 : q ≤ g.natDegree * q := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hg0)
      omega
  · subst zero_character_bounded_denominator
    have := CharP.charP_to_charZero E
    exact hirr.separable

theorem existence_of_dual_derivations_reduction_valuation_roth {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] [Algebra.IsSeparable (adjoin k (Set.range s)) K] :
    ∃ D : Fin n → Derivation k K K, ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  classical
  let F := adjoin k (Set.range s)
  let t : Fin n → F := fun i => ⟨s i, subset_adjoin k _ (Set.mem_range_self i)⟩
  letI : Algebra (MvPolynomial (Fin n) k) F := (aeval t).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) k) K := (aeval s).toRingHom.toAlgebra
  have complex_sign_to_zmod2 : ∀ P : MvPolynomial (Fin n) k, ((aeval t P : F) : K) = aeval s P := by
    intro P
    have := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := k) t F.val) P
    simpa [t] using this
  have : IsScalarTower (MvPolynomial (Fin n) k) F K := IsScalarTower.of_algebraMap_eq (fun P => (complex_sign_to_zmod2 P).symm)
  have : IsScalarTower k (MvPolynomial (Fin n) k) K := IsScalarTower.of_algebraMap_eq (fun c => ((aeval s).commutes c).symm)
  have hinj : Function.Injective (aeval s : MvPolynomial (Fin n) k →ₐ[k] K) :=
    (algebraicIndependent_iff_injective_aeval).mp hs
  have : FaithfulSMul (MvPolynomial (Fin n) k) F := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).mpr fun P Q h => hinj ?_
    have h' := congrArg (fun z : F => (z : K)) h
    change ((aeval t P : F) : K) = ((aeval t Q : F) : K) at h'
    rwa [complex_sign_to_zmod2, complex_sign_to_zmod2] at h'
  have : IsFractionRing (MvPolynomial (Fin n) k) F := IsFractionRing.of_field (MvPolynomial (Fin n) k) F (fun z => by
    obtain ⟨r, q, h⟩ := (mem_adjoin_range_iff k s (z : K)).mp z.2
    refine ⟨r, q, Subtype.ext ?_⟩
    change (z : K) = ((aeval t r / aeval t q : F) : K)
    rw [IntermediateField.coe_div, complex_sign_to_zmod2, complex_sign_to_zmod2]
    exact h)
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) F :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := F) (nonZeroDivisors _)
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) K := Algebra.FormallyEtale.comp _ F K
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial (Fin n) k) K
  refine ⟨fun a => KaehlerDifferential.linearMapEquivDerivation k K (hbc.lift
    ((KaehlerDifferential.linearMapEquivDerivation k (MvPolynomial (Fin n) k)).symm
      (MvPolynomial.mkDerivation k (fun i => if a = i then (1 : K) else 0)))), fun a b => ?_⟩
  have quadratic_form_bound_by_rank : s b = algebraMap (MvPolynomial (Fin n) k) K (X b) := by
    change s b = aeval s (X b)
    simp
  rw [quadratic_form_bound_by_rank]
  change hbc.lift _ (KaehlerDifferential.D k K (algebraMap (MvPolynomial (Fin n) k) K (X b))) = _
  rw [← KaehlerDifferential.map_D k k (MvPolynomial (Fin n) k) K, IsBaseChange.lift_eq]
  change Derivation.liftKaehlerDifferential _ (KaehlerDifferential.D k _ (X b)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.mkDerivation_X]

theorem valuation_algebra_extension_bound {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : surjective_valuation_structure k K}
    {v₀ : surjective_valuation_structure k (adjoin k (Set.range s))} (h : ramification_index_def (adjoin k (Set.range s)).val v v₀ e) :
    ∃ ψ : approximation_data_structure_inner_product_convergence v₀ →ₐ[k] approximation_data_structure_inner_product_convergence v, (∀ a, ψ (valuation_reduced_set v₀ a) = valuation_reduced_set v ((adjoin k (Set.range s)).val a)) ∧ 0 < rank_in_subset ψ ∧
      e * rank_in_subset ψ ≤ Module.finrank (adjoin k (Set.range s)) K := by
  have hsep : Algebra.IsSeparable (adjoin k (Set.range s)) K := separable_from_char_bound fun p hpr hp0 => hp p hpr (by
    have : algebraMap k (adjoin k (Set.range s)) (p : k) = 0 := by rw [map_natCast]; exact hp0
    exact (map_eq_zero_iff _ (algebraMap k (adjoin k (Set.range s))).injective).1 this)
  have key : ∀ E : IntermediateField k K, E = adjoin k (Set.range s) →
      Algebra.IsSeparable E K ∧ Module.finrank E K = Module.finrank (adjoin k (Set.range s)) K := by
    rintro E rfl; exact ⟨hsep, rfl⟩
  obtain ⟨h_separation_bound, hrk⟩ := key (adjoin k (Set.range s)).val.fieldRange (fieldRange_val _)
  have hpos : 0 < rank_in_subset (adjoin k (Set.range s)).val := by
    unfold rank_in_subset; rw [hrk]; exact Module.finrank_pos
  obtain ⟨S, ring_hom_preserves_poly_eval, d_dx2, hS1, hS2, det_diophantine, alg_dep_matroid_closure⟩ := valuation_extension_decomposition_general (adjoin k (Set.range s)).val hpos v₀
  obtain ⟨h_mem_set_6, hee⟩ := (hS1 v e).1 h
  obtain ⟨ψ, hψ⟩ := exists_residue_field_alg_hom (adjoin k (Set.range s)).val h
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [hS2 v h_mem_set_6 ψ hψ]; exact det_diophantine v h_mem_set_6
  · rw [hS2 v h_mem_set_6 ψ hψ, hee]
    have : ring_hom_preserves_poly_eval v * d_dx2 v ≤ ∑ w ∈ S, ring_hom_preserves_poly_eval w * d_dx2 w :=
      Finset.single_le_sum (f := fun w => ring_hom_preserves_poly_eval w * d_dx2 w) (fun _ _ => Nat.zero_le _) h_mem_set_6
    rw [alg_dep_matroid_closure] at this
    unfold rank_in_subset at this; rw [hrk] at this; exact this

theorem ramification_index_nonzero_in_base {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : surjective_valuation_structure k K}
    {v₀ : surjective_valuation_structure k (adjoin k (Set.range s))} (h : ramification_index_def (adjoin k (Set.range s)).val v v₀ e) : (e : k) ≠ 0 := by
  obtain ⟨ψ, -, hpos, hle⟩ := valuation_algebra_extension_bound hp h
  have he : 0 < e := h.1
  have hle' : e ≤ Module.finrank (adjoin k (Set.range s)) K := le_trans (Nat.le_mul_of_pos_right e hpos) hle
  intro h0
  obtain ⟨p, hchar⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpr | hp0
  · have hdvd : p ∣ e := (CharP.cast_eq_zero_iff k p e).1 h0
    have hlt := hp p hpr (CharP.cast_eq_zero k p)
    have := Nat.le_of_dvd he hdvd
    omega
  · subst hp0
    have : CharZero k := CharP.charP_to_charZero k
    exact (Nat.cast_ne_zero.2 he.ne') h0

theorem residue_eq_val_map {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (y : valuation_subring_of_valuation_reduction_valuation_roth v) :
    valuation_reduced_set v (y : K) = IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) y := by
  simp [valuation_reduced_set, y.2]

theorem valuation_ring_iff_val_zero {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) {g : K} :
    v.valuation_bound_by_exp g 0 ↔ g ∈ valuation_subring_of_valuation_reduction_valuation_roth v := by
  rw [v.zero_iff_val_le_one, Valuation.mem_valuationSubring_iff]

theorem isUnit_iff_val_eq_one_reduction_valuation_roth {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (y : valuation_subring_of_valuation_reduction_valuation_roth v) :
    IsUnit y ↔ v.val (y : K) = 1 := by
  have hy1 : v.val (y : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 y.2
  constructor
  · intro hu
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
    have hw' : (y : K) * (w : K) = 1 := by
      have := congrArg (fun z : valuation_subring_of_valuation_reduction_valuation_roth v => (z : K)) hw
      simpa using this
    have hw1 : v.val (w : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 w.2
    by_contra kernel_nonzero
    have hlt : v.val (y : K) < 1 := lt_of_le_of_ne hy1 kernel_nonzero
    have h2 : v.val (y : K) * v.val (w : K) ≤ v.val (y : K) * 1 := by gcongr
    rw [← map_mul, hw', map_one, mul_one] at h2
    exact absurd (lt_of_le_of_lt h2 hlt) (lt_irrefl _)
  · intro h1
    have hy0 : (y : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hmem : (y : K)⁻¹ ∈ valuation_subring_of_valuation_reduction_valuation_roth v := by
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, h1, inv_one]
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    simp [mul_inv_cancel₀ hy0]

theorem residue_zero_iff_val_ge_one {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (y : valuation_subring_of_valuation_reduction_valuation_roth v) :
    (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) y = 0 → v.valuation_bound_by_exp (y : K) 1) ∧ (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) y ≠ 0 → ¬ v.valuation_bound_by_exp (y : K) 1) := by
  have hy1 : v.val (y : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 y.2
  rw [v.val_lt_one_iff_val_pos]
  constructor
  · intro h0
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_iff_val_eq_one_reduction_valuation_roth] at h0
    exact lt_of_le_of_ne hy1 h0
  · intro h0
    rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not,
      isUnit_iff_val_eq_one_reduction_valuation_roth] at h0
    rw [h0]; exact lt_irrefl _

theorem polynomial_eval_commutes {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (q : Polynomial (valuation_subring_of_valuation_reduction_valuation_roth v))
    (x₀ : valuation_subring_of_valuation_reduction_valuation_roth v) : (q.map (SubringClass.subtype (valuation_subring_of_valuation_reduction_valuation_roth v))).eval (x₀ : K) = ((q.eval x₀ : valuation_subring_of_valuation_reduction_valuation_roth v) : K) ∧
      IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) (q.eval x₀) =
        (q.map (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v))).eval (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) x₀) := by
  constructor
  · have := Polynomial.eval₂_hom (p := q) (SubringClass.subtype (valuation_subring_of_valuation_reduction_valuation_roth v)) x₀
    rw [Polynomial.eval_map]; exact this
  · rw [Polynomial.eval_map, Polynomial.eval₂_hom]

theorem restrict_val_nonneg {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} {v : surjective_valuation_structure k K}
    {v₀ : surjective_valuation_structure k (adjoin k (Set.range s))} (h : ramification_index_def (adjoin k (Set.range s)).val v v₀ e) (a : adjoin k (Set.range s))
    (ha : v₀.valuation_bound_by_exp a 0) : v.valuation_bound_by_exp (a : K) 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have hK : (a : K) ≠ 0 := by simpa using ha0
    rw [v.le_valuation_iff_int hK]; rw [v₀.le_valuation_iff_int ha0] at ha
    have h2 : v.to_fin_conversion (a : K) = e * v₀.to_fin_conversion a := h.2 a
    rw [h2]; exact mul_nonneg (Nat.cast_nonneg e) ha

theorem hensel_lift_polynomial_approx {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : surjective_valuation_structure k K} (fatou_component : residue_trdeg_condition s v)
    {v₀ : surjective_valuation_structure k (adjoin k (Set.range s))} (h : ramification_index_def (adjoin k (Set.range s)).val v v₀ e) (x : K) (hx : v.valuation_bound_by_exp x 0) :
    ∃ f : Polynomial K, (∀ i, ∃ P Q : MvPolynomial (Fin n) k, v.val (aeval s Q) = 1 ∧ f.coeff i = aeval s P / aeval s Q) ∧
      v.valuation_bound_by_exp (f.eval x) 1 ∧ ¬ v.valuation_bound_by_exp (f.derivative.eval x) 1 := by
  obtain ⟨ψ, hψ, hpos, hle⟩ := valuation_algebra_extension_bound hp h
  have : FiniteDimensional ψ.fieldRange (approximation_data_structure_inner_product_convergence v) := Module.finite_of_finrank_pos hpos
  have : Algebra.IsSeparable ψ.fieldRange (approximation_data_structure_inner_product_convergence v) := separable_from_char_bound fun p hpr hp0 => by
    have hk : (p : k) = 0 := (map_eq_zero_iff (algebraMap k ψ.fieldRange) (algebraMap k ψ.fieldRange).injective).1
      (by rw [map_natCast]; exact hp0)
    have h1 := hp p hpr hk
    have h2 : rank_in_subset ψ ≤ e * rank_in_subset ψ := Nat.le_mul_of_pos_left _ h.1
    exact lt_of_le_of_lt (le_trans h2 hle) h1
  have hx' : x ∈ valuation_subring_of_valuation_reduction_valuation_roth v := (valuation_ring_iff_val_zero v).1 hx
  let x₀ : valuation_subring_of_valuation_reduction_valuation_roth v := ⟨x, hx'⟩
  have h_separable : (minpoly ψ.fieldRange (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) x₀)).Separable :=
    Algebra.IsSeparable.isSeparable _ _
  have hρ : ∀ z : valuation_subring_of_valuation_reduction_valuation_roth v₀, ((z : adjoin k (Set.range s)) : K) ∈ valuation_subring_of_valuation_reduction_valuation_roth v := fun z =>
    (valuation_ring_iff_val_zero v).1 (restrict_val_nonneg h _ ((valuation_ring_iff_val_zero v₀).2 z.2))
  let g : valuation_subring_of_valuation_reduction_valuation_roth v₀ →+* K := (algebraMap (adjoin k (Set.range s)) K).comp (SubringClass.subtype (valuation_subring_of_valuation_reduction_valuation_roth v₀))
  let ρ : valuation_subring_of_valuation_reduction_valuation_roth v₀ →+* valuation_subring_of_valuation_reduction_valuation_roth v := g.codRestrict (valuation_subring_of_valuation_reduction_valuation_roth v) hρ
  let τ : valuation_subring_of_valuation_reduction_valuation_roth v₀ →+* approximation_data_structure_inner_product_convergence v := ψ.toRingHom.comp (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v₀))
  have hτ : (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v)).comp ρ = τ := by
    ext z
    simp only [RingHom.comp_apply]
    rw [← residue_eq_val_map]
    have h3 := residue_eq_val_map v₀ z
    change valuation_reduced_set v ((z : adjoin k (Set.range s)) : K) = ψ (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v₀) z)
    rw [← h3]; exact (hψ _).symm
  have hlift : (minpoly ψ.fieldRange (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) x₀)).map (algebraMap ψ.fieldRange (approximation_data_structure_inner_product_convergence v)) ∈
      Polynomial.lifts τ := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro i
    rw [Polynomial.coeff_map]
    obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 ((minpoly ψ.fieldRange (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) x₀)).coeff i).2
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨z, hy⟩
  obtain ⟨f₀, hf₀⟩ := (Polynomial.mem_lifts _).1 hlift
  refine ⟨(f₀.map ρ).map (SubringClass.subtype (valuation_subring_of_valuation_reduction_valuation_roth v)), ?_, ?_, ?_⟩
  · intro i
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    obtain ⟨P, Q, hQ, hPQ⟩ := valuation_zero_element_is_fraction_of_polynomials hs fatou_component h
      (g := (((f₀.coeff i : valuation_subring_of_valuation_reduction_valuation_roth v₀) : adjoin k (Set.range s)) : K)) (SetLike.coe_mem _)
      ((valuation_ring_iff_val_zero v).2 (hρ _))
    exact ⟨P, Q, hQ, hPQ⟩
  · obtain ⟨h1, h2⟩ := polynomial_eval_commutes v (f₀.map ρ) x₀
    have h_coeff_eq_10 : ((f₀.map ρ).map (SubringClass.subtype (valuation_subring_of_valuation_reduction_valuation_roth v))).eval x = _ := h1
    rw [h_coeff_eq_10]
    apply (residue_zero_iff_val_ge_one v _).1
    rw [h2, Polynomial.map_map, hτ, hf₀, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval _ _
  · rw [Polynomial.derivative_map]
    obtain ⟨h1, h2⟩ := polynomial_eval_commutes v (f₀.map ρ).derivative x₀
    have h_coeff_eq_10 : ((f₀.map ρ).derivative.map (SubringClass.subtype (valuation_subring_of_valuation_reduction_valuation_roth v))).eval x = _ := h1
    rw [h_coeff_eq_10]
    apply (residue_zero_iff_val_ge_one v _).2
    rw [h2, ← Polynomial.derivative_map, Polynomial.map_map, hτ, hf₀, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap]
    exact h_separable.aeval_derivative_ne_zero (minpoly.aeval _ _)

theorem derivation_polynomial_eval_lemma {K : Type} [Field K] [Algebra k K] (D : Derivation k K K) (f : Polynomial K) (x : K) :
    D (f.eval x) = f.derivative.eval x * D x + f.sum (fun i a => D a * x ^ i) := by
  rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval]
  simp only [Polynomial.sum_def, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem normalize_by_uniformizer {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) {b : K} {e : ℕ} (h0 : b ≠ 0)
    (add_order_eq_n : v.to_fin_conversion b = e) : b / v.pair_AD_satisfies ^ e ≠ 0 ∧ v.to_fin_conversion (b / v.pair_AD_satisfies ^ e) = 0 ∧ v.valuation_bound_by_exp (b / v.pair_AD_satisfies ^ e) 0 ∧
      v.val (b / v.pair_AD_satisfies ^ e) = 1 ∧ b = v.pair_AD_satisfies ^ e * (b / v.pair_AD_satisfies ^ e) := by
  have hu := v.preimage_of_exp_neg_one_ne_zero
  have hw : b / v.pair_AD_satisfies ^ e ≠ 0 := div_ne_zero h0 (pow_ne_zero _ hu)
  have ho : v.to_fin_conversion (b / v.pair_AD_satisfies ^ e) = 0 := by
    rw [v.valuation_div_eq_sub h0 (pow_ne_zero _ hu), v.order_of_power_lower_bound, surjective_valuation_structure.log_valuation_of_preimage_eq_one, add_order_eq_n]; ring
  refine ⟨hw, ho, (v.le_valuation_iff_int hw).2 ho.ge, ?_, ?_⟩
  · rw [v.maps_to_val_eq hw, ho]; rfl
  · field_simp

theorem derivation_power_product_rule_reduction_valuation_roth {K : Type} [Field K] [Algebra k K] (D : Derivation k K K) (π w : K) (e : ℕ) :
    D (π ^ e * w) = π ^ e * D w + (e : K) * w * π ^ (e - 1) * D π := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem derivation_drops_valuation {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (D : Derivation k K K)
    (hD : ∀ g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (D g) 0) {b : K} {e : ℕ} (he : 0 < e) (h0 : b ≠ 0) (add_order_eq_n : v.to_fin_conversion b = e) :
    v.valuation_bound_by_exp (D b) ((e : ℤ) - 1) := by
  obtain ⟨hw, -, hw0, -, hb⟩ := normalize_by_uniformizer v h0 add_order_eq_n
  rw [hb, derivation_power_product_rule_reduction_valuation_roth]
  have pi_ne_zero_2 : v.valuation_bound_by_exp v.pair_AD_satisfies 0 := (v.le_valuation_iff_int v.preimage_of_exp_neg_one_ne_zero).2 (by simp)
  have h_level_bound_2 : v.valuation_bound_by_exp v.pair_AD_satisfies 1 := (v.le_valuation_iff_int v.preimage_of_exp_neg_one_ne_zero).2 (by simp)
  refine surjective_valuation_structure.valuation_bound_by_exp.add ?_ ?_
  · have := (h_level_bound_2.pow e).mul (hD _ hw0)
    exact this.mono (by push_cast; omega)
  · have h1 : v.valuation_bound_by_exp ((e : K) * (b / v.pair_AD_satisfies ^ e)) 0 := by
      have := (v.algebraMap_val_nonneg (e : k)).mul hw0
      simpa using this
    have h2 := (h1.mul (h_level_bound_2.pow (e - 1))).mul (hD _ pi_ne_zero_2)
    exact h2.mono (by push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; omega)

theorem derivation_uniformizer_valuation_bound {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (D : Derivation k K K) {b : K} {e : ℕ}
    (he : 0 < e) (h_div_le : (e : k) ≠ 0) (h0 : b ≠ 0) (add_order_eq_n : v.to_fin_conversion b = e) (h_param_power_bound : v.valuation_bound_by_exp (D b) ((e : ℤ) - 1)) :
    ∀ c : ℕ, 1 ≤ c → (∀ g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (D g) (-c)) → v.valuation_bound_by_exp (D v.pair_AD_satisfies) (1 - c) := by
  intro c hc hb
  obtain ⟨hw, hwo, hw0, -, hbe⟩ := normalize_by_uniformizer v h0 add_order_eq_n
  set w := b / v.pair_AD_satisfies ^ e
  have h_level_bound_2 : v.valuation_bound_by_exp v.pair_AD_satisfies 1 := (v.le_valuation_iff_int v.preimage_of_exp_neg_one_ne_zero).2 (by simp)
  have key : (e : K) * w * v.pair_AD_satisfies ^ (e - 1) * D v.pair_AD_satisfies = D b - v.pair_AD_satisfies ^ e * D w := by
    conv_rhs => rw [hbe, derivation_power_product_rule_reduction_valuation_roth]
    ring
  have independent_on_Z : v.valuation_bound_by_exp ((e : K) * w * v.pair_AD_satisfies ^ (e - 1) * D v.pair_AD_satisfies) (((e : ℤ) - 1) + (1 - c)) := by
    rw [key]
    refine surjective_valuation_structure.valuation_bound_by_exp.sub_2 (h_param_power_bound.mono (by omega)) ?_
    have := (h_level_bound_2.pow e).mul (hb w hw0)
    exact this.mono (by push_cast; omega)
  have h_all_e_in_k2 : (e : K) = algebraMap k K (e : k) := by simp
  have h_bound_39 : (e : K) * w * v.pair_AD_satisfies ^ (e - 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hw) (pow_ne_zero _ v.preimage_of_exp_neg_one_ne_zero)
    rw [h_all_e_in_k2]; exact (map_ne_zero _).2 h_div_le
  have hUo : v.to_fin_conversion ((e : K) * w * v.pair_AD_satisfies ^ (e - 1)) = (e : ℤ) - 1 := by
    have hc0 : (e : K) ≠ 0 := by rw [h_all_e_in_k2]; exact (map_ne_zero _).2 h_div_le
    rw [v.valuation_mul_eq_add_valuation_log_properties (mul_ne_zero hc0 hw) (pow_ne_zero _ v.preimage_of_exp_neg_one_ne_zero), v.valuation_mul_eq_add_valuation_log_properties hc0 hw, hwo, v.order_of_power_lower_bound,
      surjective_valuation_structure.log_valuation_of_preimage_eq_one, h_all_e_in_k2, surjective_valuation_structure.valuation_algebra_map_eq_zero]
    push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; ring
  refine surjective_valuation_structure.valuation_bound_by_exp.val_mul_cancel independent_on_Z ?_
  rw [v.le_valuation_iff_int h_bound_39, hUo]; omega

theorem derivation_preserves_valuation_ring_reduction_valuation_roth {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (D : Derivation k K K) (π : K)
    (h_level_bound_2 : v.to_fin_conversion π = 1)
    (hS : ∀ x, v.valuation_bound_by_exp x 0 → ∃ f : Polynomial K, (∀ i, v.valuation_bound_by_exp (f.coeff i) 0 ∧ v.valuation_bound_by_exp (D (f.coeff i)) 0) ∧ v.valuation_bound_by_exp (f.eval x) 1 ∧
      ¬ v.valuation_bound_by_exp (f.derivative.eval x) 1)
    (hπ : ∀ c : ℕ, 1 ≤ c → (∀ g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (D g) (-c)) → v.valuation_bound_by_exp (D π) (1 - c))
    (hfin : ∃ c : ℕ, ∀ g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (D g) (-c)) : ∀ g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (D g) 0 := by
  have pi_ne_zero_2 : π ≠ 0 := by
    intro h; rw [h, surjective_valuation_structure.valuation_one_eq_zero_valuation_log_properties] at h_level_bound_2; exact absurd h_level_bound_2 (by decide)
  have step : ∀ c : ℕ, (∀ g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (D g) (-((c + 1 : ℕ) : ℤ))) → ∀ g, v.valuation_bound_by_exp g 0 → v.valuation_bound_by_exp (D g) (-c) := by
    intro c hb x hx
    obtain ⟨f, hf, hfx, hf'⟩ := hS x hx
    have h_val_bound_6 := hπ (c + 1) (by omega) hb
    set y := f.eval x / π
    have hy : v.valuation_bound_by_exp y 0 := by
      by_cases h : f.eval x = 0
      · simp [y, h]
      rw [v.le_valuation_iff_int h] at hfx
      rw [v.le_valuation_iff_int (div_ne_zero h pi_ne_zero_2), v.valuation_div_eq_sub h pi_ne_zero_2, h_level_bound_2]; omega
    have hfy : f.eval x = π * y := by simp only [y]; field_simp
    have hsum : v.valuation_bound_by_exp (f.sum (fun i a => D a * x ^ i)) 0 := by
      rw [Polynomial.sum_def]
      refine surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun i _ => ?_
      simpa using (hf i).2.mul (hx.pow i)
    have h_valuation_bound_27 : v.valuation_bound_by_exp π 1 := (v.le_valuation_iff_int pi_ne_zero_2).2 h_level_bound_2.ge
    have h_valuation_bound_21 : v.valuation_bound_by_exp (D (f.eval x)) (-c) := by
      rw [hfy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine surjective_valuation_structure.valuation_bound_by_exp.add ?_ ?_
      · exact (h_valuation_bound_27.mul (hb y hy)).mono (by push_cast; omega)
      · exact (hy.mul h_val_bound_6).mono (by push_cast; omega)
    have log_bound : v.valuation_bound_by_exp (f.derivative.eval x * D x) (0 + -c) := by
      have e1 : f.derivative.eval x * D x = D (f.eval x) - f.sum (fun i a => D a * x ^ i) := by
        rw [derivation_polynomial_eval_lemma]; ring
      rw [e1, zero_add]
      exact h_valuation_bound_21.sub_2 (hsum.mono (by omega))
    exact surjective_valuation_structure.valuation_bound_by_exp.val_mul_cancel log_bound (by simpa using hf')
  obtain ⟨c, hc⟩ := hfin
  induction c with
  | zero => simpa using hc
  | succ c ih => exact ih (step c hc)

theorem det_update_col_mulVec_reduction_valuation_roth {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (g : Fin n → K)
    (a : Fin n) : (M.updateCol a (M.mulVec g)).det = M.det * g a := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec M (M.mulVec g)) a
  rw [Matrix.cramer_apply, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  rw [h]; simp

theorem det_identity_update_col {K : Type} [Field K] {n : ℕ} (a : Fin n) (x : Fin n → K) :
    ((1 : Matrix (Fin n) (Fin n) K).updateCol a x).det = x a := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec (1 : Matrix (Fin n) (Fin n) K) x) a
  rw [Matrix.cramer_apply, Matrix.adjugate_one, Matrix.one_mulVec] at h
  exact h

theorem det_valuation_column_bound {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (a : Fin n) (m : ℤ) (h1 : ∀ i j, j ≠ a → v.valuation_bound_by_exp (N i j) 0) (h2 : ∀ i, v.valuation_bound_by_exp (N i a) m) :
    v.valuation_bound_by_exp N.det m := by
  rw [Matrix.det_apply]
  refine surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun σ _ => ?_
  have hp : v.valuation_bound_by_exp (∏ i, N (σ i) i) (∑ i, if i = a then m else 0) :=
    surjective_valuation_structure.valuation_bound_by_exp.finset_prod_x fun i _ => by
      by_cases h : i = a
      · subst h; simpa using h2 (σ i)
      · simpa [h] using h1 (σ i) i h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using hp
  · simpa [h, Units.smul_def] using hp.rel_neg_x

theorem valuation_quotient_deriv_closed {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (D : Derivation k K K) {n : ℕ}
    (s : Fin n → K) (hs0 : ∀ j, v.valuation_bound_by_exp (s j) 0) (hD : ∀ j, v.valuation_bound_by_exp (D (s j)) 0) (P Q : MvPolynomial (Fin n) k)
    (hQ : v.val (aeval s Q) = 1) : v.valuation_bound_by_exp (aeval s P / aeval s Q) 0 ∧ v.valuation_bound_by_exp (D (aeval s P / aeval s Q)) 0 := by
  have h_log_height_nonneg_2 : aeval s Q ≠ 0 := by intro h; rw [h, map_zero] at hQ; exact zero_ne_one hQ
  have hinv : v.valuation_bound_by_exp (aeval s Q)⁻¹ 0 := by
    rw [surjective_valuation_structure.zero_iff_val_le_one, map_inv₀, hQ, inv_one]
  have h_divisor_2 : ∀ R : MvPolynomial (Fin n) k, v.valuation_bound_by_exp (D (aeval s R)) 0 := by
    intro R
    rw [derivation_aeval_chain_rule_reduction_valuation_roth_2]
    exact surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun j _ => by simpa using (surjective_valuation_structure.valuation_bound_by_exp.aeval hs0 (pderiv j R)).mul (hD j)
  have hP := surjective_valuation_structure.valuation_bound_by_exp.aeval hs0 P
  have hQ' := surjective_valuation_structure.valuation_bound_by_exp.aeval hs0 Q
  refine ⟨by simpa [div_eq_mul_inv] using hP.mul hinv, ?_⟩
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine surjective_valuation_structure.valuation_bound_by_exp.add ?_ ?_
  · have := hP.mul ((hinv.pow 2).mul (h_divisor_2 Q))
    simpa using this.rel_neg_x
  · simpa using hinv.mul (h_divisor_2 P)

theorem hasht_differential_bound {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : surjective_valuation_structure k K} (fatou_component : residue_trdeg_condition s v)
    {v₀} (h : ramification_index_def (adjoin k (Set.range s)).val v v₀ e) : (∀ D, is_orthogonal_all_levels v D → v.valuation_bound_by_exp (witness_determinant D s) (e - 1)) ∧
      ∃ D, is_orthogonal_all_levels v D ∧ witness_determinant D s ≠ 0 ∧ v.to_fin_conversion (witness_determinant D s) = e - 1 := by
  obtain ⟨β, a, beta_ne_zero_2, jacobian_wt, hga⟩ := existence_of_jacobian_element hs fatou_component h
  have he : 0 < e := h.1
  have hs0 : ∀ j, v.valuation_bound_by_exp (s j) 0 := fatou_component.1
  set g : Fin n → K := fun j => aeval s (pderiv j β) with hg
  have hg0 : ∀ j, v.valuation_bound_by_exp (g j) 0 := fun j => surjective_valuation_structure.valuation_bound_by_exp.aeval hs0 _
  have h_bound_in_sphere : v.val (g a) = 1 := hga
  have h_ga_nonneg : g a ≠ 0 := by intro h0; rw [h0, map_zero] at h_bound_in_sphere; exact zero_ne_one h_bound_in_sphere
  have submodule_map_zero : v.to_fin_conversion (g a) = 0 := by
    have h1 := (v.le_valuation_iff_int h_ga_nonneg).1 (hg0 a)
    have h2 : ¬ v.valuation_bound_by_exp (g a) 1 := by rw [surjective_valuation_structure.val_lt_one_iff_val_pos, h_bound_in_sphere]; exact lt_irrefl _
    rw [v.le_valuation_iff_int h_ga_nonneg] at h2; omega
  have h_level_bound_2 : v.valuation_bound_by_exp v.pair_AD_satisfies 1 := (v.le_valuation_iff_int v.preimage_of_exp_neg_one_ne_zero).2 (by simp)
  constructor
  · intro D hD
    have h_param_power_bound : ∀ i, v.valuation_bound_by_exp (D i (aeval s β)) ((e : ℤ) - 1) := fun i =>
      derivation_drops_valuation v (D i) (fun x hx => hD i x hx) he beta_ne_zero_2 jacobian_wt
    set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => D i (s j) with hM
    have hMg : M.mulVec g = fun i => D i (aeval s β) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, M, g, Matrix.of_apply, derivation_aeval_chain_rule_reduction_valuation_roth_2, mul_comm]
    have independent_on_Z : v.valuation_bound_by_exp (M.updateCol a (M.mulVec g)).det ((e : ℤ) - 1) := by
      refine det_valuation_column_bound v _ a _ (fun i j hj => ?_) (fun i => ?_)
      · rw [Matrix.updateCol_ne hj]; exact hD i _ (hs0 j)
      · rw [Matrix.updateCol_self, hMg]; exact h_param_power_bound i
    rw [det_update_col_mulVec_reduction_valuation_roth] at independent_on_Z
    show v.valuation_bound_by_exp M.det _
    refine surjective_valuation_structure.valuation_bound_by_exp.val_mul_cancel (m := 0) (u := g a) ?_ ?_
    · rw [zero_add, mul_comm]; exact independent_on_Z
    · rw [zero_add, v.le_valuation_iff_int h_ga_nonneg, submodule_map_zero]; omega
  · have : Algebra.IsSeparable (adjoin k (Set.range s)) K := separable_from_char_bound fun p hp' h0 =>
      hp p hp' ((algebraMap k (adjoin k (Set.range s))).injective (by rw [map_natCast, map_zero]; exact h0))
    obtain ⟨d, hd⟩ := existence_of_dual_derivations_reduction_valuation_roth hs
    have h_div_le := ramification_index_nonzero_in_base hp h
    have h_destruct_2 : v.valuation_bound_by_exp (g a)⁻¹ 0 := by rw [surjective_valuation_structure.zero_iff_val_le_one, map_inv₀, h_bound_in_sphere, inv_one]
    let x : Fin n → K := fun i => if i = a then v.pair_AD_satisfies ^ (e - 1) * (g a)⁻¹ else -(g i * (g a)⁻¹)
    let D : Fin n → Derivation k K K := fun i =>
      if i = a then (v.pair_AD_satisfies ^ (e - 1) * (g a)⁻¹) • d a else d i - (g i * (g a)⁻¹) • d a
    have hDs : ∀ i j, D i (s j) = (Matrix.updateCol (1 : Matrix (Fin n) (Fin n) K) a x) i j := by
      intro i j
      by_cases hj : j = a
      · subst hj
        rw [Matrix.updateCol_self]
        by_cases hi : i = j
        · subst hi; simp [D, x, hd]
        · simp [D, x, hd, hi]
      · rw [Matrix.updateCol_ne hj, Matrix.one_apply]
        by_cases hi : i = a
        · subst hi; simp [D, hd, Ne.symm hj]
        · simp [D, hd, hi, Ne.symm hj]
    have h_valuation_bound_26 : ∀ i j, v.valuation_bound_by_exp (D i (s j)) 0 := by
      intro i j
      rw [hDs]
      by_cases hj : j = a
      · subst hj
        rw [Matrix.updateCol_self]
        by_cases hi : i = j
        · simp only [x, hi, ite_true]
          exact ((h_level_bound_2.pow (e - 1)).mono (by positivity)).mul h_destruct_2 |>.mono (by simp)
        · simp only [x, hi, ite_false]
          exact ((hg0 i).mul h_destruct_2).rel_neg_x.mono (by simp)
      · rw [Matrix.updateCol_ne hj, Matrix.one_apply]
        split_ifs
        · exact v.one_val_nonneg
        · exact v.zero_all 0
    have d_eq_g : ∀ b, d b (aeval s β) = g b := by
      intro b
      rw [derivation_aeval_chain_rule_reduction_valuation_roth_2]
      simp [hd, g]
    have h_valuation_bound_17 : ∀ i, v.valuation_bound_by_exp (D i (aeval s β)) ((e : ℤ) - 1) := by
      intro i
      by_cases hi : i = a
      · subst hi
        have : D i (aeval s β) = v.pair_AD_satisfies ^ (e - 1) := by
          simp only [D, ite_true, Derivation.smul_apply, d_eq_g, smul_eq_mul]
          field_simp
        rw [this]
        exact (h_level_bound_2.pow (e - 1)).mono (by push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; omega)
      · have : D i (aeval s β) = 0 := by
          simp only [D, hi, ite_false, Derivation.sub_apply, Derivation.smul_apply, d_eq_g, smul_eq_mul]
          field_simp; ring
        rw [this]; exact v.zero_all _
    have det_ratio_eq : witness_determinant D s = v.pair_AD_satisfies ^ (e - 1) * (g a)⁻¹ := by
      unfold witness_determinant
      have : (Matrix.of fun i j => D i (s j)) = Matrix.updateCol 1 a x := by
        ext i j; exact hDs i j
      rw [this, det_identity_update_col]; simp [x]
    refine ⟨D, fun i y hy => ?_, ?_, ?_⟩
    · refine derivation_preserves_valuation_ring_reduction_valuation_roth v (D i) v.pair_AD_satisfies v.log_valuation_of_preimage_eq_one (fun z hz => ?_)
        (derivation_uniformizer_valuation_bound v (D i) he h_div_le beta_ne_zero_2 jacobian_wt (h_valuation_bound_17 i)) (valuation_derivation_pole_bound hs fatou_component (D i) (h_valuation_bound_26 i)) y hy
      obtain ⟨f, h_deg, hfx, hf'⟩ := hensel_lift_polynomial_approx hs hp fatou_component h z hz
      refine ⟨f, fun l => ?_, hfx, hf'⟩
      obtain ⟨P, Q, hQ, hc⟩ := h_deg l
      rw [hc]
      exact valuation_quotient_deriv_closed v (D i) s hs0 (h_valuation_bound_26 i) P Q hQ
    · rw [det_ratio_eq]; exact mul_ne_zero (pow_ne_zero _ v.preimage_of_exp_neg_one_ne_zero) (inv_ne_zero h_ga_nonneg)
    · rw [det_ratio_eq, v.valuation_mul_eq_add_valuation_log_properties (pow_ne_zero _ v.preimage_of_exp_neg_one_ne_zero) (inv_ne_zero h_ga_nonneg), v.order_of_power_lower_bound, surjective_valuation_structure.log_valuation_of_preimage_eq_one, surjective_valuation_structure.valuation_inv_eq_neg,
        submodule_map_zero]
      push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; ring
def jacobian_determinant_condition (S : geometric_setup_reduction_valuation_roth k) (δ J : S.R) : Prop := δ ∉ S.I ∧ J ∉ S.I ∧ ∃ (N : Matrix (Fin S.n) (Fin S.n) S.R) (r : ℕ)
  (g : Fin r → S.R) (c : Fin S.n → Fin r → S.R), J = N.det ∧ (∀ s, g s ∈ S.I) ∧ ∀ b i,
    δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i - ∑ s, c b s * pderiv i (g s) ∈ S.I
theorem pderiv_rename_inl_extra_vars_zero {k : Type} [Field k] {n M : ℕ} (c : MvPolynomial (Fin n) k) (j' : Fin M) :
    pderiv (Sum.inr j') ((rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k) c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp, rename_X, pderiv_X]
    simp [Pi.single_apply]

theorem pderiv_eval2_X_inr {k : Type} [Field k] {n M : ℕ} (χ : Polynomial (MvPolynomial (Fin n) k)) (j j' : Fin M) :
    pderiv (Sum.inr j') (χ.eval₂ (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k).toRingHom
      (X (Sum.inr j))) = if j = j' then (Polynomial.derivative χ).eval₂
        (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k).toRingHom (X (Sum.inr j)) else 0 := by
  induction χ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
    split_ifs <;> simp
  | monomial m c =>
    rw [Polynomial.eval₂_monomial, Derivation.leibniz]
    have h0 := pderiv_rename_inl_extra_vars_zero (M := M) c j'
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0 ⊢
    rw [h0, smul_zero, add_zero, Derivation.leibniz_pow, pderiv_X, Polynomial.derivative_monomial,
      Polynomial.eval₂_monomial]
    split_ifs with h
    · subst h
      simp only [Pi.single_eq_same, smul_eq_mul, mul_one, RingHom.coe_coe, map_mul, map_natCast]
      ring
    · simp [Pi.single_apply, Ne.symm h]

theorem exists_poly_nondeg_derivative_mod_ideal {k : Type} [Field k] [CharZero k] (S : geometric_setup_reduction_valuation_roth k) (j : Fin S.M) :
    ∃ χ : Polynomial (MvPolynomial (Fin S.n) k),
      χ.eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ S.I ∧
      (Polynomial.derivative χ).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
        (X (Sum.inr j)) ∉ S.I := by
  classical
  have hex : ∃ m : ℕ, ∃ χ : Polynomial (MvPolynomial (Fin S.n) k), χ ≠ 0 ∧ χ.natDegree = m ∧
      χ.eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ S.I := by
    obtain ⟨χ, hm, h⟩ := S.integral j
    exact ⟨_, χ, hm.ne_zero, rfl, h⟩
  obtain ⟨χ, kernel_nonzero, total_coeff_degree, hmem⟩ := Nat.find_spec hex
  refine ⟨χ, hmem, fun hd => ?_⟩
  by_cases h0 : χ.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hmem
    have hc := S.indep _ hmem
    apply kernel_nonzero
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  · have h_det_ne_zero_7 : Polynomial.derivative χ ≠ 0 := by
      intro h
      exact h0 (Polynomial.derivative_eq_zero.mp h)
    have hlt := Polynomial.natDegree_derivative_lt h0
    have exists_orthogonal_nilpotent_element := Nat.find_min' hex ⟨_, h_det_ne_zero_7, rfl, hd⟩
    omega

theorem derivation_aeval_multivariate_reduction_valuation_roth {κ σ K : Type} [CommRing κ] [Fintype σ] [CommRing K] [Algebra κ K]
    (D : Derivation κ K K) (y : σ → K) (P : MvPolynomial σ κ) :
    D (aeval y P) = ∑ i, aeval y (pderiv i P) * D (y i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, pderiv_X, Pi.single_apply]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      map_one, map_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp [pderiv_X]
      · intro b _ hb
        simp [pderiv_X, Pi.single_apply, Ne.symm hb]
      · simp
    · exact Finset.sum_congr rfl fun i _ => by ring

theorem derivation_aeval_polynomial_subring {κ K : Type} [CommRing κ] [Field K] [Algebra κ K]
    (D : Derivation κ K K) (T : Subring K) (hT : ∀ a ∈ T, D a = 0) (x : K) (p : Polynomial T) :
    D (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n a =>
    have ha : D (algebraMap T K a) = 0 := hT _ a.2
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, ha]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

theorem derivation_integral_element_zero {κ K : Type} [CommRing κ] [Field K] [CharZero K] [Algebra κ K]
    (D : Derivation κ K K) (T : Subring K) (hT : ∀ a ∈ T, D a = 0) {x : K} (hx : IsIntegral T x) : D x = 0 := by
  have : CharZero T := ⟨fun a b h => by
    have := congrArg (fun z : T => (z : K)) h
    simpa using this⟩
  have hex : ∃ m : ℕ, ∃ p : Polynomial T, p ≠ 0 ∧ p.natDegree = m ∧ Polynomial.aeval x p = 0 := by
    obtain ⟨p, hm, hp⟩ := hx
    exact ⟨_, p, hm.ne_zero, rfl, hp⟩
  classical
  obtain ⟨p, hp0, hpd, hpx⟩ := Nat.find_spec hex
  by_contra hD
  have h1 := derivation_aeval_polynomial_subring D T hT x p
  rw [hpx, map_zero] at h1
  have h2 : Polynomial.aeval x (Polynomial.derivative p) = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h hD
  have total_coeff_degree : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hpx hp0
    simp only [Polynomial.aeval_C, Polynomial.algebraMap_apply] at hpx
    have : p.coeff 0 = 0 := by
      have : ((p.coeff 0 : T) : K) = 0 := hpx
      exact_mod_cast this
    exact hp0 (by rw [this, map_zero])
  have moller_character_formula : Polynomial.derivative p ≠ 0 := by
    intro h
    exact total_coeff_degree (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative p).natDegree < p.natDegree := Polynomial.natDegree_derivative_lt total_coeff_degree
  have := Nat.find_min' hex ⟨_, moller_character_formula, rfl, h2⟩
  omega

theorem generators_integral_over_closure {k : Type} [Field k] (S : geometric_setup_reduction_valuation_roth k) {K : Type} [Field K] [Algebra k K] (y : S.ι → K)
    (hy : S.is_pull_family y) (a : Fin S.n) : IsIntegral (Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K))) (y (.inl a)) := by
  by_contra kernel_nonzero
  have hmem : y (.inl a) ∉ (integralClosure (Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K))) K).toSubring := fun h => kernel_nonzero h
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at hmem
  push Not at hmem
  obtain ⟨⟨O, hs⟩, hO⟩ := hmem
  have h_second_intro : Over k O := fun c => hs (Or.inr ⟨c, rfl⟩)
  have hp := S.pole K y O h_second_intro hy
  have hL : value_group_of_family O (fun i => aeval y (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (hs (Or.inl ⟨i, rfl⟩))
  have h1 : 1 < O.valuation (y (.inl a)) := by
    rw [← not_le, O.valuation_le_one_iff]; exact hO
  have h2 : O.valuation (y (.inl a)) ≤ value_group_of_family O (fun i => y (.inl i)) :=
    Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ a)
  have h3 : 1 < max 1 (value_group_of_family O (fun i => y (.inl i))) := lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (le_max_right _ _)
  have h4 : 1 < max 1 (value_group_of_family O (fun i => y (.inl i))) ^ S.d := one_lt_pow₀ h3 (by have := S.two_le; omega)
  rw [← hp, max_eq_left hL] at h4
  exact lt_irrefl _ h4

theorem formally_etale_coordinate_derivations {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) k) K] [IsScalarTower k (MvPolynomial (Fin n) k) K]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) k) K] (a : Fin n) :
    ∃ D : Derivation k K K, ∀ b, D (algebraMap (MvPolynomial (Fin n) k) K (X b)) = if b = a then 1 else 0 := by
  let d : Derivation k (MvPolynomial (Fin n) k) K := MvPolynomial.mkDerivation k (fun b => if b = a then (1 : K) else 0)
  let L : Ω[K⁄k] →ₗ[K] K := (d.liftKaehlerDifferential.liftBaseChange K).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k) K).symm.toLinearMap
  refine ⟨L.compDer (KaehlerDifferential.D k K), fun b => ?_⟩
  show L (KaehlerDifferential.D k K (algebraMap (MvPolynomial (Fin n) k) K (X b))) = _
  simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul,
    Derivation.liftKaehlerDifferential_comp_D, d, MvPolynomial.mkDerivation_X]

theorem formally_etale_integral_fraction_ring {P A K : Type} [CommRing P] [IsDomain P] [CommRing A] [IsDomain A] [Field K]
    [Algebra P A] [Algebra A K] [IsFractionRing A K] [Algebra P K] [IsScalarTower P A K] [Algebra.IsIntegral P A]
    [CharZero K] (hinj : Function.Injective (algebraMap P A)) : Algebra.FormallyEtale P K := by
  have coeff_zero_injective : Function.Injective (algebraMap P K) := by
    rw [IsScalarTower.algebraMap_eq P A K]
    exact (IsFractionRing.injective A K).comp hinj
  haveI : FaithfulSMul P K := (faithfulSMul_iff_algebraMap_injective P K).mpr coeff_zero_injective
  letI := FractionRing.liftAlgebra P K
  haveI := FractionRing.isScalarTower_liftAlgebra P K
  haveI : Algebra.IsAlgebraic (FractionRing P) K := isAlgebraic_of_isFractionRing P A (FractionRing P) K
  haveI : CharZero (FractionRing P) := (algebraMap (FractionRing P) K).charZero
  haveI : Algebra.IsSeparable (FractionRing P) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale (FractionRing P) K := Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale P (FractionRing P) := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  exact Algebra.FormallyEtale.comp P (FractionRing P) K

theorem exists_field_with_dual_derivations {k : Type} [Field k] [CharZero k] (S : geometric_setup_reduction_valuation_roth k)
    [Algebra (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I)]
    (hρ : ∀ p, algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) p = Ideal.Quotient.mk S.I (rename Sum.inl p)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (y : S.ι → K), S.span_relation_weighted_sum_generators y ∧ ∀ a : Fin S.n, ∃ D : Derivation k K K, ∀ b, D (y (.inl b)) = if b = a then 1 else 0 := by
  have : S.I.IsPrime := S.prime
  letI : SMul (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := Algebra.toSMul
  let y : S.ι → FractionRing (S.R ⧸ S.I) := fun i => algebraMap (S.R ⧸ S.I) _ (Ideal.Quotient.mk S.I (X i))
  have aeval_height_bound_height_valuation_bounds : ∀ Q : S.R, aeval y Q = algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I Q) := by
    intro Q
    have h1 : (aeval y : S.R →ₐ[k] FractionRing (S.R ⧸ S.I)) =
        (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp (Ideal.Quotient.mkₐ k S.I) := by
      ext i; simp [y]
    rw [h1]; rfl
  have hmem : ∀ Q : S.R, aeval y Q = 0 ↔ Q ∈ S.I := by
    intro Q
    rw [aeval_height_bound_height_valuation_bounds, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨FractionRing (S.R ⧸ S.I), inferInstance, inferInstance, y, ?_, ?_⟩
  · ext Q
    simp only [geometric_setup_reduction_valuation_roth.span_relation_weighted_sum_generators, witt_ideal, RingHom.mem_ker]
    exact hmem Q
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [hρ, Ideal.Quotient.eq_zero_iff_mem] at hp
    exact S.indep p hp
  haveI : IsScalarTower k (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [hρ, MvPolynomial.algebraMap_eq, rename_C]; rfl)
  letI : Algebra (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    ((algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp
      (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I))).toAlgebra
  letI : SMul (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) := Algebra.toSMul
  haveI : IsScalarTower (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change _ = algebraMap (S.R ⧸ S.I) _ (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (algebraMap k _ c))
      rw [← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I),
        ← IsScalarTower.algebraMap_apply k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))])
  haveI : Algebra.IsIntegral (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := by
    constructor
    intro q
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk S.I (C c) = algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (C c) := by
        rw [hρ, rename_C]
      rw [this]; exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      rcases i with b | j
      · have : Ideal.Quotient.mk S.I (X (Sum.inl b)) = algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (X b) := by
          rw [hρ, rename_X]
        rw [this]; exact isIntegral_algebraMap
      · obtain ⟨χ, hm, hχ⟩ := S.integral j
        refine ⟨χ, hm, ?_⟩
        rw [← Ideal.Quotient.eq_zero_iff_mem] at hχ
        rw [← hχ, Polynomial.hom_eval₂]
        congr 1
        ext p <;> simp only [RingHom.comp_apply, hρ] <;> rfl
  haveI : CharZero (FractionRing (S.R ⧸ S.I)) :=
    charZero_of_injective_algebraMap (algebraMap k (FractionRing (S.R ⧸ S.I))).injective
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    formally_etale_integral_fraction_ring hinj
  intro a
  obtain ⟨D, hD⟩ := formally_etale_coordinate_derivations (K := FractionRing (S.R ⧸ S.I)) (k := k) a
  refine ⟨D, fun b => ?_⟩
  rw [← hD b]
  change _ = D (algebraMap (S.R ⧸ S.I) _ (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (X b)))
  rw [hρ, rename_X]

theorem exists_field_with_dual_derivations_unconditional {k : Type} [Field k] [CharZero k] (S : geometric_setup_reduction_valuation_roth k) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (y : S.ι → K), S.span_relation_weighted_sum_generators y ∧ ∀ a : Fin S.n, ∃ D : Derivation k K K, ∀ b, D (y (.inl b)) = if b = a then 1 else 0 := by
  letI : Algebra (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) :=
    ((Ideal.Quotient.mkₐ k S.I).comp (rename Sum.inl)).toRingHom.toAlgebra
  exact exists_field_with_dual_derivations S (fun _ => rfl)

theorem jacobian_determinant_nonzero_from_dual_derivations {k : Type} [Field k] (S : geometric_setup_reduction_valuation_roth k) {K : Type} [Field K] [CharZero K] [Algebra k K]
    (y : S.ι → K) (hy : S.is_pull_family y) (D : Fin S.n → Derivation k K K)
    (hD : ∀ a b, D a (y (.inl b)) = if b = a then 1 else 0) :
    (Matrix.of fun a b => D a (aeval y (S.F (.inl b)))).det ≠ 0 := by
  intro h0
  obtain ⟨v, cons_le_sum_pairs, fatou_component⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  let D' : Derivation k K K := ∑ a, v a • D a
  have hD' : ∀ x, D' x = ∑ a, v a * D a x := by
    intro x
    simp only [D', _root_.sum_apply, Derivation.smul_apply, smul_eq_mul]
  have hz : ∀ b, D' (aeval y (S.F (.inl b))) = 0 := by
    intro b
    have := congrFun fatou_component b
    rw [hD']
    simpa [Matrix.vecMul, dotProduct] using this
  have hT : ∀ x ∈ Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K)), D' x = 0 := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨b, rfl⟩ | ⟨c, rfl⟩
      · exact hz b
      · exact D'.map_algebraMap c
    | zero => exact D'.map_zero
    | one => exact D'.map_one_eq_zero
    | add x z _ _ hx hz => rw [D'.map_add, hx, hz, add_zero]
    | neg x _ hx => rw [D'.map_neg, hx, neg_zero]
    | mul x z _ _ hx hz => rw [D'.leibniz, hx, hz, smul_zero, smul_zero, add_zero]
  apply cons_le_sum_pairs
  funext a'
  have h1 := derivation_integral_element_zero D' _ hT (generators_integral_over_closure S y hy a')
  rw [hD'] at h1
  simpa [hD] using h1

theorem aeval_matrix_entry_equals_delta_times_deriv {k : Type} [Field k] (S : geometric_setup_reduction_valuation_roth k) {K : Type} [Field K] [Algebra k K]
    (y : S.ι → K) (hy : S.is_pull_family y) (D : Derivation k K K) (a : Fin S.n)
    (hD : ∀ b, D (y (.inl b)) = if b = a then 1 else 0) (δ : S.R) (N : Matrix (Fin S.n) (Fin S.n) S.R) (r : ℕ)
    (g : Fin r → S.R) (c : Fin S.n → Fin r → S.R) (hg : ∀ s, g s ∈ S.I)
    (h : ∀ b i, δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i -
      ∑ s, c b s * pderiv i (g s) ∈ S.I) (b : Fin S.n) :
    aeval y (N a b) = aeval y δ * D (aeval y (S.F (.inl b))) := by
  have hz : ∀ P ∈ S.I, aeval y P = 0 := fun P hP => hy hP
  have hgs : ∀ s, ∑ i, aeval y (pderiv i (g s)) * D (y i) = 0 := by
    intro s
    rw [← derivation_aeval_multivariate_reduction_valuation_roth, hz _ (hg s), D.map_zero]
  have hi : ∀ i, aeval y δ * aeval y (pderiv i (S.F (.inl b))) =
      aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) + ∑ s, aeval y (c b s) * aeval y (pderiv i (g s)) := by
    intro i
    have := hz _ (h b i)
    simp only [map_sub, map_mul, map_sum] at this
    linear_combination this
  rw [derivation_aeval_multivariate_reduction_valuation_roth, Finset.mul_sum]
  have : ∑ i, aeval y δ * (aeval y (pderiv i (S.F (.inl b))) * D (y i)) =
      ∑ i, aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) * D (y i) +
        ∑ s, aeval y (c b s) * ∑ i, aeval y (pderiv i (g s)) * D (y i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun s i => aeval y (c b s) * (aeval y (pderiv i (g s)) * D (y i))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hi i, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [this]
  simp only [hgs, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    map_zero, zero_mul, hD, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem existence_of_delta_and_J [CharZero k] (S : geometric_setup_reduction_valuation_roth k) : ∃ δ J, jacobian_determinant_condition S δ J := by
  obtain ⟨K, _, _, y, hy, hD⟩ := exists_field_with_dual_derivations_unconditional S
  choose D hD using hD
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  choose χ h_cont_diff_5 h_cont_fderiv_3 using exists_poly_nondeg_derivative_mod_ideal S
  let g : Fin S.M → S.R := fun j =>
    (χ j).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j))
  let e : Fin S.M → S.R := fun j =>
    (Polynomial.derivative (χ j)).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (X (Sum.inr j))
  let δ : S.R := ∏ j, e j
  let c : Fin S.n → Fin S.M → S.R := fun b j =>
    (∏ j' ∈ Finset.univ.erase j, e j') * pderiv (Sum.inr j) (S.F (Sum.inl b))
  let N : Matrix (Fin S.n) (Fin S.n) S.R := Matrix.of fun a b =>
    δ * pderiv (Sum.inl a) (S.F (Sum.inl b)) - ∑ j, c b j * pderiv (Sum.inl a) (g j)
  have hprime := S.prime
  have hδ : δ ∉ S.I := by
    intro h
    obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact h_cont_fderiv_3 j hj
  have hcong : ∀ b i, δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i -
      ∑ s, c b s * pderiv i (g s) ∈ S.I := by
    intro b i
    rcases i with a | j'
    · simp only [Sum.elim_inl, N, Matrix.of_apply, sub_sub_cancel, sub_self]
      exact S.I.zero_mem
    · have hpd : ∀ j, pderiv (Sum.inr j') (g j) = if j = j' then e j else 0 :=
        fun j => pderiv_eval2_X_inr (χ j) j j'
      simp only [Sum.elim_inr, sub_zero, hpd, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have : δ = (∏ j'' ∈ Finset.univ.erase j', e j'') * e j' := (Finset.prod_erase_mul _ _ (Finset.mem_univ j')).symm
      have h0 : δ * pderiv (Sum.inr j') (S.F (Sum.inl b)) - c b j' * e j' = 0 := by
        simp only [c]; rw [this]; ring
      rw [h0]; exact S.I.zero_mem
  have h_sum_bound_5 : ∀ s, g s ∈ S.I := h_cont_diff_5
  refine ⟨δ, N.det, hδ, ?_, N, S.M, g, c, rfl, h_sum_bound_5, hcong⟩
  have hyI : ∀ P, P ∈ S.I ↔ aeval y P = 0 := by
    intro P
    rw [← hy]
    rfl
  rw [hyI]
  have height_invariance_under_field_embedding : (aeval y : S.R →ₐ[k] K).toRingHom.mapMatrix N =
      aeval y δ • Matrix.of fun a b => D a (aeval y (S.F (.inl b))) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_matrix_entry_equals_delta_times_deriv S y (le_of_eq hy.symm) (D a) a (hD a) δ N S.M g c h_sum_bound_5 hcong b
  have det_bound_divisibility := RingHom.map_det (aeval y : S.R →ₐ[k] K).toRingHom N
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at det_bound_divisibility
  rw [det_bound_divisibility]
  simp only [AlgHom.toRingHom_eq_coe] at height_invariance_under_field_embedding
  rw [height_invariance_under_field_embedding, Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ ?_) (jacobian_determinant_nonzero_from_dual_derivations S y (le_of_eq hy.symm) D hD)
  exact fun h => hδ ((hyI δ).mpr h)
def generic_point_structure (O : ValuationSubring Ω) (E : Set Ω) (β : Ω) : Prop := β ∈ E ∧ β ≠ 0 ∧ O.valuation β < 1 ∧
  ∀ a ∈ E, a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation β ^ n
variable {S : geometric_setup_reduction_valuation_roth k} {δ J : S.R} {y y' : S.ι → Ω} {O : ValuationSubring Ω} {D D' : Ideal S.R}
theorem valuation_lt_one_iff_reduction_valuation_roth_3 {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, not_le, A.valuation.one_lt_val_iff (inv_ne_zero hx), inv_inv]

theorem valuation_comap_lt_one_reduction_valuation_roth {K L : Type} [Field K] [Field L] (f : K →+* L) (A : ValuationSubring L) (x : K) :
    (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_reduction_valuation_roth_3, valuation_lt_one_iff_reduction_valuation_roth_3, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem valuation_eq_of_mutual_divisibility {K : Type} [Field K] (A : ValuationSubring K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a / b ∈ A) (h2 : b / a ∈ A) : A.valuation a = A.valuation b := by
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀] at h1 h2
  have ha' : A.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : A.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  exact le_antisymm ((div_le_one₀ (zero_lt_iff.2 hb')).1 h1) ((div_le_one₀ (zero_lt_iff.2 ha')).1 h2)

theorem adjoin_adjoin_eq_top {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (s : ι → Ω) :
    adjoin k (Set.range fun a => (⟨s a, subset_adjoin _ _ ⟨a, rfl⟩⟩ : adjoin k (Set.range s))) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨x, hx⟩ -
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact subset_adjoin _ _ ⟨a, rfl⟩
  | algebraMap c => exact _root_.algebraMap_mem _ c
  | add x y hx hy ihx ihy => exact add_mem ihx ihy
  | inv x hx ih => exact inv_mem ih
  | mul x y hx hy ihx ihy => exact mul_mem ihx ihy

theorem top_is_finite_dimensional {k E : Type} [Field k] [Field E] [Algebra k E] (L : IntermediateField k E) (h : L = ⊤) :
    FiniteDimensional L E := by
  subst h
  exact Module.finite_of_finrank_eq_succ IntermediateField.finrank_top

open IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_of_algebraically_independent_set {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ} (s : Fin n → Ω)
    (hs : AlgebraicIndependent k s) : Algebra.trdeg k (adjoin k (Set.range s)) = n := by
  have h1 := trdeg_add_eq (A := adjoin k (Set.range s)) k (Algebra.adjoin k (Set.range s))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range s)) (A := adjoin k (Set.range s)), add_zero] at h1
  rw [← h1, ← hs.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain]
  simp
theorem trdeg_quotient_via_mvpoly_eval {k : Type} [Field k] (S : geometric_setup_reduction_valuation_roth k) (D : Ideal S.R) (hD : D.IsPrime) (hI : S.I ≤ D) :
    Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸ RingHom.ker
      (aeval (fun a => Ideal.Quotient.mk D (X (Sum.inl a) : S.R)) : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) =
      Algebra.trdeg k (S.R ⧸ D) := by
  set f : Fin S.n → S.R ⧸ D := fun a => Ideal.Quotient.mk D (X (Sum.inl a)) with hf
  set A := Algebra.adjoin k (Set.range f) with hA
  have e1 : Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸
      RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) = Algebra.trdeg k A :=
    ((Ideal.quotientKerEquivRange (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k f).symm)).trdeg_eq
  rw [e1]
  have : IsDomain (S.R ⧸ D) := Ideal.Quotient.isDomain D
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  have : FaithfulSMul A (S.R ⧸ D) := (faithfulSMul_iff_algebraMap_injective A _).mpr Subtype.val_injective
  let g : MvPolynomial (Fin S.n) k →+* A :=
    (aeval fun a => (⟨f a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : A)).toRingHom
  have hg : (algebraMap A (S.R ⧸ D)).comp g =
      (Ideal.Quotient.mk D).comp (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [g]
      rfl
    · intro a
      simp [g, f]
  have hx : ∀ i : S.ι, IsIntegral A (Ideal.Quotient.mk D (X i : S.R)) := by
    rintro (a | j)
    · show IsIntegral A (algebraMap A (S.R ⧸ D) ⟨f a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
      exact isIntegral_algebraMap
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ.map g, hm.map g, ?_⟩
      rw [Polynomial.eval₂_map, hg, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact hI hχ
  have : Algebra.IsIntegral A (S.R ⧸ D) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk D (C c : S.R) = algebraMap A (S.R ⧸ D) (algebraMap k A c) := rfl
      rw [this]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hx i)
  have h2 := trdeg_add_eq k A (A := S.R ⧸ D)
  rw [trdeg_eq_zero (R := A) (A := S.R ⧸ D), add_zero] at h2
  exact h2
theorem existence_valuation_generator_in_adjoin (hy : S.span_relation_weighted_sum_generators y) (hD : S.is_good_prime D) (hc : valuation_ideal_condition O y D) :
    ∃ β, generic_point_structure O (adjoin k (Set.range fun a => y (.inl a))) β := by
  set s : Fin S.n → Ω := fun a => y (.inl a) with hs
  set E := adjoin k (Set.range s) with hE
  set t : Fin S.n → E := fun a => ⟨s a, subset_adjoin _ _ ⟨a, rfl⟩⟩ with ht
  have : FiniteDimensional (adjoin k (Set.range t)) E := top_is_finite_dimensional _ (adjoin_adjoin_eq_top s)
  set O' := O.comap (algebraMap E Ω) with h_comap_bound
  set f : Fin S.n → S.R ⧸ D := fun a => Ideal.Quotient.mk D (X (Sum.inl a)) with hf
  have existence_of_differentiable_determinant_function : ∀ P, P ∈ RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D) ↔
      rename Sum.inl P ∈ D := by
    intro P
    have : (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D) = (Ideal.Quotient.mkₐ k D).comp (rename Sum.inl) :=
      MvPolynomial.algHom_ext fun a => by simp [f]
    rw [RingHom.mem_ker, this, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hcoe : ∀ P : MvPolynomial (Fin S.n) k, algebraMap E Ω (aeval t P) = aeval s P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]; rfl
  have h_val_ideal : valuation_ideal_condition O' t (RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) := by
    refine ⟨fun c => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hc.1 c
    · rw [ValuationSubring.mem_comap]
      exact hc.2.1 (.inl i)
    · rw [existence_of_differentiable_determinant_function, hc.2.2, aeval_rename, valuation_comap_lt_one_reduction_valuation_roth, hcoe]
      exact Iff.rfl
  have hind : AlgebraicIndependent k s := by
    rw [algebraicIndependent_iff]
    intro P hP
    have h1 : rename Sum.inl P ∈ witt_ideal k y := by
      rw [witt_ideal, RingHom.mem_ker, aeval_rename]
      exact hP
    rw [hy] at h1
    exact S.indep P h1
  have pred_trace : Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸
      RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) + 1 = Algebra.trdeg k E := by
    rw [trdeg_quotient_via_mvpoly_eval S D hD.1 hD.2.1, hD.2.2, trdeg_of_algebraically_independent_set s hind]
  obtain ⟨v, fatou_component, -⟩ := valuation_ring_extension_exists_reduction_valuation_roth t O' _ h_val_ideal pred_trace
  have hmem : ∀ x : E, x ∈ O' ↔ v.valuation_bound_by_exp x 0 := by
    intro x
    rw [← fatou_component, surjective_valuation_structure.zero_iff_val_le_one]
    exact Iff.rfl
  have hu : (v.pair_AD_satisfies : E) ≠ 0 := v.preimage_of_exp_neg_one_ne_zero
  refine ⟨algebraMap E Ω v.pair_AD_satisfies, v.pair_AD_satisfies.2, (map_ne_zero _).2 hu, ?_, ?_⟩
  · rw [← valuation_comap_lt_one_reduction_valuation_roth (algebraMap E Ω) O, valuation_lt_one_iff_reduction_valuation_roth_3]
    right
    rw [hmem, v.le_valuation_iff_int (inv_ne_zero hu), surjective_valuation_structure.valuation_inv_eq_neg, surjective_valuation_structure.log_valuation_of_preimage_eq_one]
    norm_num
  · intro a ha ha0
    set a' : E := ⟨a, ha⟩
    have ha' : a' ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
    refine ⟨v.to_fin_conversion a', ?_⟩
    have hz : v.pair_AD_satisfies ^ v.to_fin_conversion a' ≠ 0 := zpow_ne_zero _ hu
    have key : ∀ b c : E, b ≠ 0 → c ≠ 0 → v.to_fin_conversion b = v.to_fin_conversion c → algebraMap E Ω b / algebraMap E Ω c ∈ O := by
      intro b c hb hc' h
      rw [← map_div₀, ← ValuationSubring.mem_comap, hmem, v.le_valuation_iff_int (div_ne_zero hb hc'), surjective_valuation_structure.valuation_div_eq_sub _ hb hc', h,
        sub_self]
    have add_order_eq_n : v.to_fin_conversion a' = v.to_fin_conversion (v.pair_AD_satisfies ^ v.to_fin_conversion a') := by rw [surjective_valuation_structure.valuation_pow_int_valuation_log_properties, surjective_valuation_structure.log_valuation_of_preimage_eq_one, mul_one]
    rw [← map_zpow₀, ← map_zpow₀ (algebraMap E Ω)]
    show O.valuation (algebraMap E Ω a') = _
    exact valuation_eq_of_mutual_divisibility O ((map_ne_zero _).2 ha') ((map_ne_zero _).2 hz) (key _ _ ha' hz add_order_eq_n)
      (key _ _ hz ha' add_order_eq_n.symm)
theorem isIntegral_mono {A B : Subalgebra k Ω} (h : A ≤ B) {x : Ω} (hx : IsIntegral A x) : IsIntegral B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem aeval_mem_adjoin_reduction_valuation_roth {n : ℕ} (t : Fin n → Ω) (P : MvPolynomial (Fin n) k) :
    aeval t P ∈ Algebra.adjoin k (Set.range t) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P, rfl⟩

theorem independence_integrality_and_positive_rank (S : geometric_setup_reduction_valuation_roth k) (y : S.ι → Ω) (hy : S.span_relation_weighted_sum_generators y) :
    AlgebraicIndependent k (fun a => y (.inl a)) ∧
    (∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => y (.inl a))) (y i)) ∧
    0 < (adjoin k (Set.range fun a => y (.inl a))).relfinrank (S.subfield_gen y) := by
  set t : Fin S.n → Ω := fun a => y (.inl a) with ht
  have specialization_transfer_preservation_polynomial_evaluation_and_n : (aeval y).comp (rename (Sum.inl : Fin S.n → S.ι)) = (aeval t : MvPolynomial (Fin S.n) k →ₐ[k] Ω) := by
    ext a; simp [ht]
  have hind : AlgebraicIndependent k t := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply S.indep
    rw [← hy]
    change aeval y (rename Sum.inl P) = 0
    rw [← AlgHom.comp_apply, specialization_transfer_preservation_polynomial_evaluation_and_n]
    exact hP
  have hint : ∀ i, IsIntegral (Algebra.adjoin k (Set.range t)) (y i) := by
    rintro (a | j)
    · exact isIntegral_algebraMap (R := Algebra.adjoin k (Set.range t)) (A := Ω)
        (x := (⟨y (.inl a), Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin k (Set.range t)))
    · obtain ⟨χ, hχ, chi_integral_property⟩ := S.integral j
      let φ : MvPolynomial (Fin S.n) k →ₐ[k] Algebra.adjoin k (Set.range t) :=
        (aeval t).codRestrict _ (aeval_mem_adjoin_reduction_valuation_roth t)
      refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 := by
        rw [← hy] at chi_integral_property
        exact chi_integral_property
      have h1 := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] MvPolynomial S.ι k).toRingHom
        (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom (X (Sum.inr j))
      have e : (algebraMap (Algebra.adjoin k (Set.range t)) Ω).comp φ.toRingHom =
          (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom.comp
            (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] MvPolynomial S.ι k).toRingHom := by
        refine RingHom.ext fun P => ?_
        change aeval t P = aeval y (rename Sum.inl P)
        rw [← AlgHom.comp_apply, specialization_transfer_preservation_polynomial_evaluation_and_n]
      rw [e]
      have h2 : (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom (X (Sum.inr j)) = y (Sum.inr j) := by simp
      rw [← h2, ← h1]
      exact h0
  refine ⟨hind, hint, ?_⟩
  have hle : adjoin k (Set.range t) ≤ S.subfield_gen y :=
    adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨Sum.inl a, rfl⟩)
  rw [relfinrank_eq_finrank_of_le hle]
  have hE : extendScalars hle = adjoin (adjoin k (Set.range t)) (Set.range y) := extendScalars_adjoin hle
  have hfd : FiniteDimensional (adjoin k (Set.range t)) (adjoin (adjoin k (Set.range t)) (Set.range y)) := by
    apply finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact isIntegral_mono (algebra_adjoin_le_adjoin k _) (hint i)
  have : FiniteDimensional (adjoin k (Set.range t)) (extendScalars hle) := by rw [hE]; exact hfd
  exact Module.finrank_pos

theorem derivation_valuation_bound_reduction_valuation_roth {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) (v : surjective_valuation_structure k K)
    (fatou_component : residue_trdeg_condition s v) (β : K) (hβ : β ∈ adjoin k (Set.range s)) (beta_ne_zero_2 : β ≠ 0) (one_le_exp_beta : v.val β < 1)
    (hgen : ∀ a ∈ adjoin k (Set.range s), a ≠ 0 → ∃ m : ℤ, v.val a = v.val β ^ m) :
    (∀ D : Fin n → Derivation k K K, is_orthogonal_all_levels v D → v.valuation_bound_by_exp (witness_determinant D s) (v.to_fin_conversion β - 1)) ∧
      ∃ D : Fin n → Derivation k K K, is_orthogonal_all_levels v D ∧ witness_determinant D s ≠ 0 ∧ v.to_fin_conversion (witness_determinant D s) = v.to_fin_conversion β - 1 := by
  set E := adjoin k (Set.range s) with hE
  have hrk : 0 < rank_in_subset E.val := by
    unfold rank_in_subset
    rw [IntermediateField.fieldRange_val]
    exact Module.finrank_pos
  obtain ⟨⟨v₀, e⟩, hL, -⟩ := exists_chart_structure E.val hrk v
  have hft := hasht_differential_bound hs hp fatou_component hL
  have he : 0 < e := hL.1
  have add_order_eq_n : v.to_fin_conversion β = e := by
    set a : E := v₀.pair_AD_satisfies
    have ha0 : (a : K) ≠ 0 := fun h0 => v₀.preimage_of_exp_neg_one_ne_zero (Subtype.ext h0)
    obtain ⟨m, hm⟩ := hgen (a : K) a.2 ha0
    have h1 : v.to_fin_conversion (a : K) = m * v.to_fin_conversion β := by
      rw [surjective_valuation_structure.to_fin_conversion, hm, WithZero.log_zpow, surjective_valuation_structure.to_fin_conversion, smul_eq_mul]
      ring
    have h2 : v.to_fin_conversion (a : K) = e * v₀.to_fin_conversion a := hL.2 a
    rw [surjective_valuation_structure.log_valuation_of_preimage_eq_one, mul_one] at h2
    set b : E := ⟨β, hβ⟩
    have h3 : v.to_fin_conversion β = e * v₀.to_fin_conversion b := hL.2 b
    have h4 : 1 ≤ v.to_fin_conversion β := by
      have := (v.val_lt_one_iff_val_pos (u := β)).2 one_le_exp_beta
      exact (v.le_valuation_iff_int beta_ne_zero_2).1 this
    have coroot_commutes_with_other_e : (0 : ℤ) < e := by exact_mod_cast he
    have h5 : 1 ≤ v₀.to_fin_conversion b := by
      by_contra hc
      push Not at hc
      have : (e : ℤ) * v₀.to_fin_conversion b ≤ 0 := by nlinarith
      omega
    have reduction_coordinate_height_dichotomy : (e : ℤ) * (m * v₀.to_fin_conversion b) = e * 1 := by
      linear_combination (-1 : ℤ) * h1 + h2 - m * h3
    have h7 : m * v₀.to_fin_conversion b = 1 := mul_left_cancel₀ (ne_of_gt coroot_commutes_with_other_e) reduction_coordinate_height_dichotomy
    have z_sub_x_ne_zero : v₀.to_fin_conversion b = 1 := Int.eq_one_of_mul_eq_one_left (by omega) h7
    rw [h3, z_sub_x_ne_zero, mul_one]
  rw [add_order_eq_n]
  exact hft

theorem eq_residue {K : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) {a : K} (h : a ∈ valuation_subring_of_valuation_reduction_valuation_roth v) :
    valuation_reduced_set v a = IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) ⟨a, h⟩ := by
  unfold valuation_reduced_set; rw [dite_cond_eq_true (eq_true h)]

theorem residue_commutes_with_aeval_reduction_valuation_roth_2 {K ι : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (x : ι → K)
    (hx : ∀ i, x i ∈ valuation_subring_of_valuation_reduction_valuation_roth v) (P : MvPolynomial ι k) :
    ∃ h : aeval x P ∈ valuation_subring_of_valuation_reduction_valuation_roth v, valuation_reduced_set v (aeval x P) = aeval (fun i => valuation_reduced_set v (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : aeval x (C c : MvPolynomial ι k) ∈ valuation_subring_of_valuation_reduction_valuation_roth v := by simpa using k_in_integral_closure_range v c
    refine ⟨h0, ?_⟩
    rw [eq_residue v h0]
    simp only [aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨h1, e1⟩ := hp
    obtain ⟨h2, e2⟩ := hq
    have h3 : aeval x (p + q) ∈ valuation_subring_of_valuation_reduction_valuation_roth v := by rw [map_add]; exact add_mem h1 h2
    refine ⟨h3, ?_⟩
    rw [eq_residue v h3, map_add (aeval fun i => valuation_reduced_set v (x i)), ← e1, ← e2,
      eq_residue v h1, eq_residue v h2, ← map_add]
    congr 1
    ext
    simp
  | mul_X p i hp =>
    obtain ⟨h1, e1⟩ := hp
    have h3 : aeval x (p * X i) ∈ valuation_subring_of_valuation_reduction_valuation_roth v := by rw [map_mul, aeval_X]; exact mul_mem h1 (hx i)
    refine ⟨h3, ?_⟩
    rw [eq_residue v h3, map_mul (aeval fun i => valuation_reduced_set v (x i)), ← e1, aeval_X,
      eq_residue v h1, eq_residue v (hx i), ← map_mul]
    congr 1
    ext
    simp

theorem adjoin_eq_of_algebraic_cross {L : Type} [Field L] [Algebra k L] (S T : Set L) (hST : S ⊆ adjoin k T)
    (hT : ∀ t ∈ T, IsAlgebraic (adjoin k S) t) : trace_and_rank_formula k S = trace_and_rank_formula k T := by
  have hAB : adjoin k S ≤ adjoin k T := adjoin_le_iff.2 hST
  have hle : adjoin k T ≤ (algebraicClosure (adjoin k S) L).restrictScalars k :=
    adjoin_le_iff.2 fun t ht => (mem_algebraicClosure_iff).2 (hT t ht)
  have halg : Algebra.IsAlgebraic (adjoin k S) (extendScalars hAB) :=
    ⟨fun x => (IntermediateField.isAlgebraic_iff).2 ((mem_algebraicClosure_iff).1 (hle x.2))⟩
  have : FaithfulSMul (adjoin k S) (extendScalars hAB) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have bound_add_diophantine_approximation_bounds_7 := trdeg_add_eq k (adjoin k S) (A := extendScalars hAB)
  have h0 : Algebra.trdeg (adjoin k S) (extendScalars hAB) = 0 := trdeg_eq_zero
  rw [h0, add_zero] at bound_add_diophantine_approximation_bounds_7
  unfold trace_and_rank_formula
  rw [bound_add_diophantine_approximation_bounds_7]
  exact AlgEquiv.trdeg_eq
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

theorem integral_preserved_under_valuation_map {K ι' : Type} [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (s : ι' → K)
    (hs0 : ∀ i, s i ∈ valuation_subring_of_valuation_reduction_valuation_roth v) (x : K) (hx0 : x ∈ valuation_subring_of_valuation_reduction_valuation_roth v) (hx : IsIntegral (Algebra.adjoin k (Set.range s)) x) :
    IsIntegral (adjoin k (Set.range fun i => valuation_reduced_set v (s i))) (valuation_reduced_set v x) := by
  set pair_relation_def := Algebra.adjoin k (Set.range s) with pair_relation_def_2
  have r_nonneg : ∀ c : pair_relation_def, ∃ h : (c : K) ∈ valuation_subring_of_valuation_reduction_valuation_roth v, valuation_reduced_set v c ∈ adjoin k (Set.range fun i => valuation_reduced_set v (s i)) := by
    intro c
    have hc : (c : K) ∈ Algebra.adjoin k (Set.range s) := c.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hc
    obtain ⟨P, hP⟩ := hc
    change aeval s P = (c : K) at hP
    obtain ⟨h1, h2⟩ := residue_commutes_with_aeval_reduction_valuation_roth_2 v s hs0 P
    rw [hP] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  let j : pair_relation_def →+* valuation_subring_of_valuation_reduction_valuation_roth v :=
    { toFun := fun c => ⟨c, (r_nonneg c).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ : pair_relation_def →+* IsLocalRing.ResidueField (valuation_subring_of_valuation_reduction_valuation_roth v) := (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v)).comp j
  have hφ : ∀ c, φ c ∈ adjoin k (Set.range fun i => valuation_reduced_set v (s i)) := by
    intro c
    obtain ⟨h1, h2⟩ := r_nonneg c
    rw [eq_residue v h1] at h2
    exact h2
  let ψ := φ.codRestrict (adjoin k (Set.range fun i => valuation_reduced_set v (s i))) hφ
  obtain ⟨p, pm_intertwining_2, hp⟩ := hx
  refine ⟨p.map ψ, pm_intertwining_2.map ψ, ?_⟩
  have hj : (p.eval₂ j ⟨x, hx0⟩ : valuation_subring_of_valuation_reduction_valuation_roth v) = 0 := by
    apply Subtype.ext
    have := Polynomial.hom_eval₂ p j (valuation_subring_of_valuation_reduction_valuation_roth v).subtype ⟨x, hx0⟩
    have e : (valuation_subring_of_valuation_reduction_valuation_roth v).subtype.comp j = algebraMap pair_relation_def K := rfl
    rw [e] at this
    exact this.trans hp
  rw [Polynomial.eval₂_map, eq_residue v hx0]
  have e1 : (algebraMap (adjoin k (Set.range fun i => valuation_reduced_set v (s i))) (approximation_data_structure_inner_product_convergence v)).comp ψ =
      (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v)).comp j := rfl
  rw [e1, ← Polynomial.hom_eval₂, hj, map_zero]

theorem valuation_equivalence_symmetric {K ι ι' : Type} [Field K] [Algebra k K] [Fintype ι] [Fintype ι'] (y : ι → K)
    (s : ι' → K) (v : surjective_valuation_structure k K) (fatou_component : residue_trdeg_condition y v) (hs : ∀ i, s i ∈ Algebra.adjoin k (Set.range y))
    (hy : ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (y i)) : residue_trdeg_condition s v := by
  obtain ⟨hyv, pred_trace⟩ := fatou_component
  have zero_mem_V : ∀ g : K, v.valuation_bound_by_exp g 0 ↔ g ∈ valuation_subring_of_valuation_reduction_valuation_roth v := fun g =>
    (surjective_valuation_structure.zero_iff_val_le_one v).trans (Valuation.mem_valuationSubring_iff _ _).symm
  have hy0 : ∀ i, y i ∈ valuation_subring_of_valuation_reduction_valuation_roth v := fun i => (zero_mem_V _).1 (hyv i)
  have hsP : ∀ i, ∃ P : MvPolynomial ι k, aeval y P = s i := fun i => by
    have := hs i
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose P hP using hsP
  have hs0 : ∀ i, s i ∈ valuation_subring_of_valuation_reduction_valuation_roth v := fun i => by
    obtain ⟨h1, _⟩ := residue_commutes_with_aeval_reduction_valuation_roth_2 v y hy0 (P i)
    rwa [hP i] at h1
  have hsr : ∀ i, valuation_reduced_set v (s i) = aeval (fun j => valuation_reduced_set v (y j)) (P i) := fun i => by
    obtain ⟨_, h2⟩ := residue_commutes_with_aeval_reduction_valuation_roth_2 v y hy0 (P i)
    rwa [hP i] at h2
  refine ⟨fun i => (zero_mem_V _).2 (hs0 i), ?_⟩
  rw [← pred_trace]
  congr 1
  apply adjoin_eq_of_algebraic_cross
  · rintro _ ⟨i, rfl⟩
    show valuation_reduced_set v (s i) ∈ _
    rw [hsr i]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact (integral_preserved_under_valuation_map v s hs0 (y i) (hy0 i) (hy i)).isAlgebraic

theorem derivation_chain_rule_mvpolynomial_reduction_valuation_roth {K σ : Type} [Field K] [Algebra k K] [Fintype σ] (y : σ → K)
    (D : Derivation k K K) (P : MvPolynomial σ k) :
    D (aeval y P) = ∑ i, aeval y (pderiv i P) * D (y i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, map_add, map_mul, pderiv_X, aeval_X, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    · simp [Pi.single_apply]
    · exact Finset.sum_congr rfl fun x _ => by ring

theorem valuation_ratio_identity_reduction_valuation_roth {K : Type} [Field K] [Algebra k K] (S : geometric_setup_reduction_valuation_roth k) {δ J : S.R} (h : jacobian_determinant_condition S δ J)
    (y : S.ι → K) (hy : S.span_relation_weighted_sum_generators y) (D : Fin S.n → Derivation k K K) :
    aeval y δ ^ S.n * witness_determinant D (fun b => S.ack_le_add_iter y (.inl b)) = witness_determinant D (fun a => y (.inl a)) * aeval y J := by
  classical
  obtain ⟨-, -, N, r, g, c, h_commute_4, hg, hmem⟩ := h
  have hz : ∀ P ∈ S.I, aeval y P = 0 := fun P hP => by
    have h1 : P ∈ witt_ideal k y := by rw [hy]; exact hP
    exact (RingHom.mem_ker).1 h1
  have key : ∀ a b, aeval y δ * D a (S.ack_le_add_iter y (.inl b)) =
      ∑ c', D a (y (.inl c')) * aeval y (N c' b) := by
    intro a b
    have hb : ∀ i, aeval y δ * aeval y (pderiv i (S.F (.inl b))) =
        aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) + ∑ s, aeval y (c b s) * aeval y (pderiv i (g s)) := by
      intro i
      have e := hz _ (hmem b i)
      simp only [map_sub, map_mul, map_sum] at e
      rw [sub_sub, sub_eq_zero] at e
      rw [e]
    have hgs : ∀ s, ∑ i, aeval y (pderiv i (g s)) * D a (y i) = 0 := by
      intro s
      rw [← derivation_chain_rule_mvpolynomial_reduction_valuation_roth, hz _ (hg s), map_zero]
    rw [geometric_setup_reduction_valuation_roth.ack_le_add_iter, derivation_chain_rule_mvpolynomial_reduction_valuation_roth, Finset.mul_sum]
    simp_rw [← mul_assoc, hb, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i s => aeval y (c b s) * aeval y (pderiv i (g s)) * D a (y i))]
    have h0 : ∑ s, ∑ i, aeval y (c b s) * aeval y (pderiv i (g s)) * D a (y i) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hgs s, mul_zero]
    rw [h0, add_zero, Fintype.sum_sum_type]
    simp [mul_comm]
  have h_matrix_def_2 : aeval y δ • (Matrix.of fun a b => D a (S.ack_le_add_iter y (.inl b))) =
      (Matrix.of fun a b => D a (y (.inl b))) * (N.map (aeval y)) := by
    ext a b
    simp [Matrix.mul_apply, key]
  have det_bound_divisibility := congrArg Matrix.det h_matrix_def_2
  rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at det_bound_divisibility
  unfold witness_determinant
  rw [det_bound_divisibility, h_commute_4, AlgHom.map_det]
  rfl

theorem aeval_commutes_with_intermediate_field_embedding {σ : Type} (F : IntermediateField k Ω) (x : σ → F) (P : MvPolynomial σ k) :
    ((aeval x P : F) : Ω) = aeval (fun i => (x i : Ω)) P := by
  simp

theorem valuation_comap_is_equiv_reduction_valuation_roth (F : IntermediateField k Ω) (O : ValuationSubring Ω) :
    (O.comap F.val.toRingHom).valuation.IsEquiv (O.valuation.comap F.val.toRingHom) := by
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
  ext x
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.mem_comap]

theorem valuation_lift_to_intermediate_field (F : IntermediateField k Ω) (O : ValuationSubring Ω) {m : ℕ} (u : Fin m → F) {β : Ω}
    (h : generic_point_structure O (adjoin k (Set.range fun a => (u a : Ω))) β) :
    ∃ b : F, (b : Ω) = β ∧ generic_point_structure (O.comap F.val.toRingHom) (adjoin k (Set.range u)) b := by
  have hl : adjoin k (Set.range fun a => (u a : Ω)) = lift (adjoin k (Set.range u)) := by
    rw [lift_adjoin, ← Set.range_comp]; rfl
  have e := valuation_comap_is_equiv_reduction_valuation_roth F O
  obtain ⟨hm, h0, h1, hg⟩ := h
  rw [hl] at hm hg
  have h_bound_28 : β ∈ F := lift_le _ hm
  set b : F := ⟨β, h_bound_28⟩ with hb
  have h_b_le_e : b ∈ adjoin k (Set.range u) := (mem_lift b).1 hm
  refine ⟨b, rfl, h_b_le_e, fun h => h0 (by simpa [hb] using congrArg Subtype.val h), ?_, ?_⟩
  · have := (e.lt_iff_lt (x := b) (y := 1)).2 (by
      rw [Valuation.comap_apply, Valuation.comap_apply, map_one, map_one]; exact h1)
    rwa [map_one] at this
  · intro a ha ha0
    have h_a_le_l : (a : Ω) ∈ lift (adjoin k (Set.range u)) := (mem_lift a).2 ha
    have a_ne_zero : (a : Ω) ≠ 0 := fun h => ha0 (Subtype.ext h)
    obtain ⟨n, hn⟩ := hg _ h_a_le_l a_ne_zero
    refine ⟨n, ?_⟩
    rw [← map_zpow₀]
    refine (e.eq_iff (r := a) (s := b ^ n)).2 ?_
    rw [Valuation.comap_apply, Valuation.comap_apply]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_val, map_zpow₀]
    rw [hn]


theorem valuation_ratio_transfer (hy : S.span_relation_weighted_sum_generators y') (hc : valuation_ideal_condition O y' D) {β β' : Ω}
    (hβ : generic_point_structure O (adjoin k (Set.range fun a => y' (.inl a))) β)
    (hβ' : generic_point_structure O (adjoin k (Set.range fun a => S.ack_le_add_iter y' (.inl a))) β') :
    ∃ (z : S.ι → ↥(S.subfield_gen y')) (frame_weight_bounds_and_trilinear_estimates : ValuationSubring ↥(S.subfield_gen y')) (b b' : ↥(S.subfield_gen y')), S.span_relation_weighted_sum_generators z ∧ valuation_ideal_condition frame_weight_bounds_and_trilinear_estimates z D ∧
      S.subfield_gen z = ⊤ ∧ generic_point_structure frame_weight_bounds_and_trilinear_estimates (adjoin k (Set.range fun a => z (.inl a))) b ∧
      generic_point_structure frame_weight_bounds_and_trilinear_estimates (adjoin k (Set.range fun a => S.ack_le_add_iter z (.inl a))) b' ∧
      (frame_weight_bounds_and_trilinear_estimates.valuation (aeval z J / aeval z δ ^ S.n) * frame_weight_bounds_and_trilinear_estimates.valuation b = frame_weight_bounds_and_trilinear_estimates.valuation b' →
        O.valuation (aeval y' J / aeval y' δ ^ S.n) * O.valuation β = O.valuation β') := by
  set F := S.subfield_gen y' with hF
  let z : S.ι → F := fun i => ⟨y' i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have element_in_b : ∀ P : MvPolynomial S.ι k, ((aeval z P : F) : Ω) = aeval y' P := fun P => by
    rw [aeval_commutes_with_intermediate_field_embedding]
  have e := valuation_comap_is_equiv_reduction_valuation_roth F O
  obtain ⟨b, hb, hbG⟩ := valuation_lift_to_intermediate_field F O (fun a => z (.inl a)) (β := β) hβ
  obtain ⟨b', hb', lift_result_2⟩ := valuation_lift_to_intermediate_field F O (fun a => S.ack_le_add_iter z (.inl a)) (β := β') (by
    have : (fun a => ((S.ack_le_add_iter z (.inl a) : F) : Ω)) = fun a => S.ack_le_add_iter y' (.inl a) := by
      funext a; exact element_in_b _
    rw [this]; exact hβ')
  refine ⟨z, O.comap F.val.toRingHom, b, b', ?_, ?_, ?_, hbG, lift_result_2, ?_⟩
  · unfold geometric_setup_reduction_valuation_roth.span_relation_weighted_sum_generators at hy ⊢
    rw [← hy]
    ext P
    simp only [witt_ideal, RingHom.mem_ker]
    exact ⟨fun h => by rw [← element_in_b, h]; rfl, fun h => Subtype.ext (by rw [element_in_b, h]; rfl)⟩
  · obtain ⟨hO, h_key_input, hD⟩ := hc
    refine ⟨fun c => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap]; simpa using hO c
    · rw [ValuationSubring.mem_comap]; exact h_key_input i
    · rw [hD P]
      have := e.lt_iff_lt (x := aeval z P) (y := 1)
      simp only [Valuation.comap_apply, map_one] at this
      rw [this, ← element_in_b P]
      rfl
  · apply lift_injective
    rw [geometric_setup_reduction_valuation_roth.subfield_gen, lift_adjoin, lift_top, ← Set.range_comp]; rfl
  · intro H
    have H2 : (O.comap F.val.toRingHom).valuation ((aeval z J / aeval z δ ^ S.n) * b) =
        (O.comap F.val.toRingHom).valuation b' := by rw [map_mul, H]
    have ideal_generation_bounds := (e.eq_iff).1 H2
    simp only [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_val, map_mul, map_div₀,
      map_pow] at ideal_generation_bounds
    rw [← map_mul, ← hb, ← hb', ← element_in_b, ← element_in_b]
    convert ideal_generation_bounds using 2
    simp

theorem valuation_ratio_identity_main (h : jacobian_determinant_condition S δ J) (hS : S.chain_and_tails_property) (hy : S.span_relation_weighted_sum_generators y) (hD : S.is_good_prime D) (hc : valuation_ideal_condition O y D)
    (htop : S.subfield_gen y = ⊤) {β β' : Ω}
    (hβ : generic_point_structure O (adjoin k (Set.range fun a => y (.inl a))) β) (hβ' : generic_point_structure O (adjoin k (Set.range fun a => S.ack_le_add_iter y (.inl a))) β') :
    O.valuation (aeval y J / aeval y δ ^ S.n) * O.valuation β = O.valuation β' := by
  have h_main_implication_4 : S.is_pull_family y := by unfold geometric_setup_reduction_valuation_roth.is_pull_family; rw [hy]
  have hy' : S.span_relation_weighted_sum_generators (S.ack_le_add_iter y) := (S.algebraic_independence_iff_after h_main_implication_4).2 hy
  obtain ⟨hind, hint, hpos⟩ := independence_integrality_and_positive_rank S y hy
  obtain ⟨aeval_injective, hint', h_diag_im_lower_bound⟩ := independence_integrality_and_positive_rank S (S.ack_le_add_iter y) hy'
  set E := adjoin k (Set.range fun a => y (.inl a)) with hE
  set E' := adjoin k (Set.range fun a => S.ack_le_add_iter y (.inl a)) with h_k_exists_2
  have h_subfield_gen : E' ≤ S.subfield_gen (S.ack_le_add_iter y) := adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨.inl a, rfl⟩)
  have happ : S.subfield_gen (S.ack_le_add_iter y) ≤ S.subfield_gen y := by rw [htop]; exact le_top
  have hmul := relfinrank_mul_relfinrank h_subfield_gen happ
  rw [S.relfinrank_eq_d_pow_n hy] at hmul
  have hfE : Module.finrank E Ω = E.relfinrank (S.subfield_gen y) := by rw [htop, relfinrank_top_right]
  have h_last_cond_3 : Module.finrank E' Ω = E'.relfinrank (S.subfield_gen y) := by rw [htop, relfinrank_top_right]
  have h_mul_ne_zero : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank E Ω < p := by
    intro p hp hp0
    have := hS p hp hp0 Ω y hy
    rw [hfE]
    have h1 : 1 ≤ S.d ^ S.n := Nat.one_le_pow _ _ (by have := S.two_le; omega)
    calc E.relfinrank (S.subfield_gen y) ≤ E.relfinrank (S.subfield_gen y) * S.d ^ S.n := Nat.le_mul_of_pos_right _ h1
      _ < p := this
  have push_iterate_eq : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank E' Ω < p := by
    intro p hp hp0
    have := hS p hp hp0 Ω (S.ack_le_add_iter y) hy'
    rw [h_last_cond_3, ← hmul]
    exact this
  haveI : FiniteDimensional E Ω := Module.finite_of_finrank_pos (by rw [hfE]; exact hpos)
  haveI : FiniteDimensional E' Ω := Module.finite_of_finrank_pos (by rw [h_last_cond_3, ← hmul]; exact Nat.mul_pos h_diag_im_lower_bound (by
    have := S.two_le; positivity))

  have pred_trace : Algebra.trdeg k Ω = S.n := by
    have h1 := (S.spanning_set_iff_vanishing h_main_implication_4).1 hy
    unfold trace_and_rank_formula at h1
    rw [← (topEquiv (F := k) (E := Ω)).trdeg_eq, ← h1]
    show Algebra.trdeg k (⊤ : IntermediateField k Ω) = Algebra.trdeg k (S.subfield_gen y)
    rw [htop]
  haveI : FiniteDimensional (adjoin k (Set.range y)) Ω := by
    have h1 : adjoin k (Set.range y) = ⊤ := htop
    rw [h1]
    exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)
  obtain ⟨v, h_val_psi_iff, hvy⟩ := valuation_ring_extension_exists_reduction_valuation_roth y O D hc (by rw [pred_trace, ← hD.2.2])
  have hequiv : v.val.IsEquiv O.valuation := by
    have := Valuation.isEquiv_valuation_valuationSubring v.val
    rw [show v.val.valuationSubring = O from h_val_psi_iff] at this
    exact this

  have hvt : residue_trdeg_condition (fun a => y (.inl a)) v :=
    valuation_equivalence_symmetric y _ v hvy (fun a => Algebra.subset_adjoin ⟨.inl a, rfl⟩) hint
  have h_residue_trdeg : residue_trdeg_condition (fun a => S.ack_le_add_iter y (.inl a)) v := by
    refine valuation_equivalence_symmetric y _ v hvy (fun a => ?_) (fun i => ?_)
    · rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
    · rw [reduction_valuation_roth.D.integral_iff_valuation_subring]
      intro O' h_comap_bound
      have h1 : ∀ j, S.ack_le_add_iter y j ∈ O' := fun j => (reduction_valuation_roth.D.integral_iff_valuation_subring _ _).1 (hint' j) O' h_comap_bound
      have h2 : ∀ a ∈ Algebra.adjoin k (Set.range (S.ack_le_add_iter y)), a ∈ O' := by
        intro a ha
        rw [Algebra.adjoin_range_eq_range_aeval] at ha
        obtain ⟨P, rfl⟩ := ha
        have hC : ∀ c : k, algebraMap k Ω c ∈ O' := fun c =>
          h_comap_bound _ (Subalgebra.algebraMap_mem _ c)
        induction P using MvPolynomial.induction_on with
        | C a => simpa using hC a
        | add p q hp hq => simpa using O'.add_mem _ _ hp hq
        | mul_X p i hp => simpa using O'.mul_mem _ _ hp (h1 i)
      exact (reduction_valuation_roth.D.integral_iff_valuation_subring _ _).1 (S.integral_element_under_transform h_main_implication_4 i) O' h2
  have hgen : ∀ {F : IntermediateField k Ω} {b : Ω}, generic_point_structure O F b → v.val b < 1 ∧
      ∀ a ∈ F, a ≠ 0 → ∃ m : ℤ, v.val a = v.val b ^ m := by
    intro F b hb
    refine ⟨?_, fun a ha ha0 => ?_⟩
    · have := (hequiv.lt_iff_lt (x := b) (y := 1)).2 (by simpa using hb.2.2.1)
      simpa using this
    · obtain ⟨m, hm⟩ := hb.2.2.2 a ha ha0
      refine ⟨m, ?_⟩
      rw [← map_zpow₀]
      exact hequiv.eq_iff.2 (by rw [map_zpow₀]; exact hm)
  obtain ⟨A1, norm_quotient_bound, hK0, hj0, h_o_nonneg⟩ := derivation_valuation_bound_reduction_valuation_roth (fun a => y (.inl a)) hind h_mul_ne_zero v hvt β hβ.1 hβ.2.1
    (hgen hβ).1 (hgen hβ).2
  obtain ⟨sl2_triple_module_conversion, D1, hK1, hj1, h_eq_image⟩ := derivation_valuation_bound_reduction_valuation_roth (fun a => S.ack_le_add_iter y (.inl a)) aeval_injective push_iterate_eq v h_residue_trdeg β' hβ'.1
    hβ'.2.1 (hgen hβ').1 (hgen hβ').2
  have hδ : aeval y δ ≠ 0 := by
    intro h0
    apply h.1
    rw [← hy]
    exact h0
  set r := aeval y J / aeval y δ ^ S.n with hr
  have hch : ∀ D : Fin S.n → Derivation k Ω Ω, witness_determinant D (fun b => S.ack_le_add_iter y (.inl b)) = witness_determinant D (fun a => y (.inl a)) * r := by
    intro D
    have := valuation_ratio_identity_reduction_valuation_roth S h y hy D
    rw [hr, mul_div_assoc', eq_div_iff (pow_ne_zero _ hδ), mul_comm _ (aeval y δ ^ S.n), this]
  have h_ch_2 := hch D1
  have h_norm_quotient_2 := hch norm_quotient_bound
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h_ch_2; exact hj1 h_ch_2
  have h_wronskian_ne_zero : witness_determinant D1 (fun a => y (.inl a)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h_ch_2; exact hj1 h_ch_2
  have h_wronskian_ne_zero_2 : witness_determinant norm_quotient_bound (fun b => S.ack_le_add_iter y (.inl b)) ≠ 0 := by
    rw [h_norm_quotient_2]; exact mul_ne_zero hj0 hr0
  have e1 := (v.le_valuation_iff_int h_wronskian_ne_zero).1 (A1 D1 hK1)
  have e2 := (v.le_valuation_iff_int h_wronskian_ne_zero_2).1 (sl2_triple_module_conversion norm_quotient_bound hK0)
  rw [h_ch_2, v.valuation_mul_eq_add_valuation_log_properties h_wronskian_ne_zero hr0] at h_eq_image
  rw [h_norm_quotient_2, v.valuation_mul_eq_add_valuation_log_properties hj0 hr0, h_o_nonneg] at e2
  have add_order_eq_n : v.to_fin_conversion (r * β) = v.to_fin_conversion β' := by
    rw [v.valuation_mul_eq_add_valuation_log_properties hr0 hβ.2.1]; omega
  have complex_sign_to_zmod2 : v.val (r * β) = v.val β' := by
    rw [v.maps_to_val_eq (mul_ne_zero hr0 hβ.2.1), v.maps_to_val_eq hβ'.2.1, add_order_eq_n]
  rw [← map_mul]
  exact hequiv.eq_iff.1 complex_sign_to_zmod2

theorem jacobian_determinant_condition.val (h : jacobian_determinant_condition S δ J) (hS : S.chain_and_tails_property) (hy : S.span_relation_weighted_sum_generators y) (hD : S.is_good_prime D) (hc : valuation_ideal_condition O y D) {β β' : Ω}
    (hβ : generic_point_structure O (adjoin k (Set.range fun a => y (.inl a))) β) (hβ' : generic_point_structure O (adjoin k (Set.range fun a => S.ack_le_add_iter y (.inl a))) β') :
    O.valuation (aeval y J / aeval y δ ^ S.n) * O.valuation β = O.valuation β' := by
  obtain ⟨z, frame_weight_bounds_and_trilinear_estimates, b, b', h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := valuation_ratio_transfer hy hc hβ hβ'
  exact reduction_coordinate_height_dichotomy (valuation_ratio_identity_main h hS h1 hD h2 h3 h4 h5)
def iterated_ratio_product (S : geometric_setup_reduction_valuation_roth k) (δ J : S.R) (l : ℕ) (y : S.ι → Ω) : Ω :=
  ∏ i ∈ Finset.range l, aeval (S.ack_le_add_iter^[i] y) J / aeval (S.ack_le_add_iter^[i] y) δ ^ S.n
theorem pigeonhole_filter_bound (p : ℕ → Prop) [DecidablePred p] (n c L l : ℕ)
    (hl : 2 * c + 2 * n * L < l) (hV : l ≤ n * ((Finset.range l).filter p).card + c) :
    ∃ m, m + L ≤ l ∧ ∀ u ≤ L, u ≤ 2 * n * ((Finset.range u).filter fun i => p (m + i)).card := by
  classical
  set g : ℕ → ℕ := fun i => if p i then 1 else 0 with hg
  have hcard : ∀ a u, ((Finset.range u).filter fun i => p (a + i)).card = ∑ i ∈ Finset.range u, g (a + i) := by
    intro a u; rw [Finset.card_filter]
  have hcard0 : ∀ u, ((Finset.range u).filter p).card = ∑ i ∈ Finset.range u, g i := by
    intro u; rw [Finset.card_filter]
  have gen_monotone_in_generators : ∀ i, g i ≤ 1 := by intro i; simp only [hg]; split_ifs <;> omega
  have h_sum_bound_6 : ∀ a u, ∑ i ∈ Finset.range u, g (a + i) ≤ u := by
    intro a u
    calc ∑ i ∈ Finset.range u, g (a + i) ≤ ∑ _i ∈ Finset.range u, 1 := Finset.sum_le_sum fun i _ => gen_monotone_in_generators _
      _ = u := by simp
  set V : ℕ → ℕ := fun i => ∑ t ∈ Finset.range i, g t with h_eval_2
  have h_v_sum_decomp : ∀ a u, V (a + u) = V a + ∑ i ∈ Finset.range u, g (a + i) := fun a u => Finset.sum_range_add _ _ _
  set f : ℕ → ℤ := fun i => 2 * n * (V i : ℤ) - i with hf_def
  obtain ⟨m, hm, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image (Finset.range (l + 1)) f ⟨0, by simp⟩
  have hm' : m ≤ l := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hm
  have rational_in_zmultiples_implies_zero : f 0 = 0 := by simp [hf_def, h_eval_2]
  have hfm : f m ≤ 0 := rational_in_zmultiples_implies_zero ▸ exists_orthogonal_nilpotent_element 0 (by simp)
  have h_linear_bound : 2 * (n : ℤ) * (V m : ℤ) - m ≤ 0 := by simpa [hf_def] using hfm
  have hVl : l ≤ n * V l + c := by rw [hcard0] at hV; exact hV
  refine ⟨m, ?_, ?_⟩
  · by_contra hcon
    obtain ⟨r, hr⟩ : ∃ r, l = m + r := ⟨l - m, by omega⟩
    have h_r_in_l : r < L := by omega
    have h1 := h_v_sum_decomp m r
    have h2 := h_sum_bound_6 m r
    rw [← hr] at h1
    set s := ∑ i ∈ Finset.range r, g (m + i)
    have h3 : n * s ≤ n * L := Nat.mul_le_mul_left n (by omega)
    have h_integer_bound : (l : ℤ) ≤ n * ((V m : ℤ) + s) + c := by
      have := hVl; rw [h1] at this; exact_mod_cast this
    have h_g3_fixed : (n : ℤ) * s ≤ n * L := by exact_mod_cast h3
    have hl' : 2 * (c : ℤ) + 2 * n * L < l := by exact_mod_cast hl
    have hr' : (l : ℤ) = m + r := by exact_mod_cast hr
    nlinarith
  · intro u hu
    have h_mu_bound_2 : m + u ∈ Finset.range (l + 1) := by
      by_contra hcon
      have : l < m + u := by simpa [Finset.mem_range] using hcon
      exact absurd this (by
        have key : m + L ≤ l := by
          by_contra norm_inv_two_complex_le_one
          obtain ⟨r, hr⟩ : ∃ r, l = m + r := ⟨l - m, by omega⟩
          have h_r_in_l : r < L := by omega
          have h1 := h_v_sum_decomp m r
          have h2 := h_sum_bound_6 m r
          rw [← hr] at h1
          set s := ∑ i ∈ Finset.range r, g (m + i)
          have h3 : n * s ≤ n * L := Nat.mul_le_mul_left n (by omega)
          have h_integer_bound : (l : ℤ) ≤ n * ((V m : ℤ) + s) + c := by
            have := hVl; rw [h1] at this; exact_mod_cast this
          have h_g3_fixed : (n : ℤ) * s ≤ n * L := by exact_mod_cast h3
          have hl' : 2 * (c : ℤ) + 2 * n * L < l := by exact_mod_cast hl
          have hr' : (l : ℤ) = m + r := by exact_mod_cast hr
          nlinarith
        omega)
    have hle := exists_orthogonal_nilpotent_element _ h_mu_bound_2
    have h1 := h_v_sum_decomp m u
    rw [hcard]
    set s := ∑ i ∈ Finset.range u, g (m + i)
    have : f m ≤ 2 * n * ((V m : ℤ) + s) - (m + u : ℕ) := by
      have := hle; simp only [hf_def] at this ⊢; rw [h1] at this; push_cast at this ⊢; linarith
    simp only [hf_def] at this
    have : (u : ℤ) ≤ 2 * n * s := by push_cast at this; linarith
    exact_mod_cast this


open Classical in
theorem orbit_construction_with_vanishing_bound (S : geometric_setup_reduction_valuation_roth k) (Δ : S.R) (z : S.ι → k) (C : ℕ)
    (h_det_norm_lower_bound : ∀ l, ∃ y, S.is_pull_family y ∧ S.ack_le_add_iter^[l] y = z ∧ S.d ^ l ≤
      C * S.d ^ (S.n * ((Finset.range l).filter fun i => MvPolynomial.eval (S.ack_le_add_iter^[i] y) Δ = 0).card)) (L : ℕ) :
    ∃ (w : ℕ → S.ι → k) (j : ℕ), S.ack_le_add_iter^[j] (w 0) = z ∧ ∀ u ≤ L, S.ack_le_add_iter (w (u + 1)) = w u ∧
      u ≤ 2 * S.n * {i | i < u ∧ MvPolynomial.eval (w i) Δ = 0}.ncard := by
  obtain ⟨y, hy, hyz, h_directed⟩ := h_det_norm_lower_bound (2 * C + 2 * S.n * (L + 2) + 1)
  set l := 2 * C + 2 * S.n * (L + 2) + 1 with hl
  set V := ((Finset.range l).filter fun i => MvPolynomial.eval (S.ack_le_add_iter^[i] y) Δ = 0).card with h_eval_2
  have h_l_in_v : l ≤ S.n * V + C := by
    by_contra hcon
    have h2 : 1 < S.d := by have := S.two_le; omega
    have h3 : C + 1 < S.d ^ (C + 1) := Nat.lt_pow_self h2
    have h4 : S.d ^ (S.n * V) * S.d ^ (C + 1) ≤ S.d ^ l := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hX : 0 < S.d ^ (S.n * V) := by positivity
    nlinarith
  have hrefl : ((Finset.range l).filter fun i => MvPolynomial.eval (S.ack_le_add_iter^[l - 1 - i] y) Δ = 0).card = V := by
    rw [h_eval_2, Finset.card_filter, Finset.card_filter]
    exact Finset.sum_range_reflect (fun j => if MvPolynomial.eval (S.ack_le_add_iter^[j] y) Δ = 0 then 1 else 0) l
  obtain ⟨m, hm, h_k_g_snd⟩ := pigeonhole_filter_bound (fun i => MvPolynomial.eval (S.ack_le_add_iter^[l - 1 - i] y) Δ = 0) S.n C (L + 2) l
    (by omega) (by rw [hrefl]; exact h_l_in_v)
  refine ⟨fun i => S.ack_le_add_iter^[l - 1 - (m + i)] y, m + 1, ?_, ?_⟩
  · show S.ack_le_add_iter^[m + 1] (S.ack_le_add_iter^[l - 1 - (m + 0)] y) = z
    rw [← Function.iterate_add_apply, ← hyz]
    congr 1
    omega
  · intro u hu
    refine ⟨?_, ?_⟩
    · show S.ack_le_add_iter (S.ack_le_add_iter^[l - 1 - (m + (u + 1))] y) = S.ack_le_add_iter^[l - 1 - (m + u)] y
      rw [← Function.iterate_succ_apply' S.ack_le_add_iter]
      congr 1
      omega
    · have hc := h_k_g_snd u (by omega)
      have hs : {i | i < u ∧ MvPolynomial.eval (S.ack_le_add_iter^[l - 1 - (m + i)] y) Δ = 0} =
          ↑((Finset.range u).filter fun i => MvPolynomial.eval (S.ack_le_add_iter^[l - 1 - (m + i)] y) Δ = 0) := by
        ext i; simp
      rw [hs, Set.ncard_coe_finset]
      exact hc

open Classical in
theorem localization_degree_bound (S : geometric_setup_reduction_valuation_roth k) (hS : S.chain_and_tails_property) (Δ : S.R) (hΔ : ∀ D : Ideal S.R, Δ ∉ D → S.Loc 1 D 1) :
    ∀ (l : ℕ) (y : S.ι → k), S.is_pull_family y → ∃ e, S.Loc l (witt_ideal k y) e ∧
      e ≤ S.d ^ (S.n * ((Finset.range l).filter fun i => MvPolynomial.eval (S.ack_le_add_iter^[i] y) Δ = 0).card) := by
  have hprime : ∀ y : S.ι → k, (witt_ideal k y).IsPrime := fun y => by unfold witt_ideal; exact RingHom.ker_isPrime _
  intro l
  induction l with
  | zero =>
    intro y hy
    obtain ⟨e, -, he, hl, -⟩ := S.exists_loc_at_point hS 0 (hprime y) hy
    exact ⟨e, hl, by simpa using he⟩
  | succ l ih =>
    intro y hy
    obtain ⟨e', coroot_commutes_with_other_e, hb'⟩ := ih (S.ack_le_add_iter y) hy.ack_le_add_iter
    have h_push_eq_2 : S.push^[1] (witt_ideal k y) = witt_ideal k (S.ack_le_add_iter y) := by rw [Function.iterate_one, S.commutation_of_transform_and_push]
    have he'' : S.Loc l (S.push^[1] (witt_ideal k y)) e' := by rw [h_push_eq_2]; exact coroot_commutes_with_other_e
    have hc : ((Finset.range (l + 1)).filter fun i => MvPolynomial.eval (S.ack_le_add_iter^[i] y) Δ = 0).card =
        (if MvPolynomial.eval y Δ = 0 then 1 else 0) +
          ((Finset.range l).filter fun i => MvPolynomial.eval (S.ack_le_add_iter^[i] (S.ack_le_add_iter y)) Δ = 0).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', add_comm]
      congr 1
    by_cases hz : MvPolynomial.eval y Δ = 0
    · obtain ⟨e1, -, he1, l_ne_one, -⟩ := S.exists_loc_at_point hS 1 (hprime y) hy
      refine ⟨e1 * e', ?_, ?_⟩
      · have := S.localization_composition hS l_ne_one he''
        rwa [add_comm] at this
      · rw [hc, if_pos hz, mul_add, pow_add, mul_one]
        exact Nat.mul_le_mul (by simpa using he1) hb'
    · have h1 : S.Loc 1 (witt_ideal k y) 1 := hΔ _ (by
        simp only [witt_ideal, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval]; exact hz)
      refine ⟨1 * e', ?_, ?_⟩
      · have := S.localization_composition hS h1 he''
        rwa [add_comm] at this
      · rw [hc, if_neg hz]
        simpa using hb'

theorem orbit_construction_non_degenerate (hS : S.chain_and_tails_property) {Δ : S.R} (hΔ : ∀ D : Ideal S.R, Δ ∉ D → S.Loc 1 D 1) {z : S.ι → k} (hz : S.is_pull_family z)
    (h : ¬ S.nondegenerate_shift_orbit z) (L : ℕ) : ∃ (w : ℕ → S.ι → k) (j : ℕ), S.ack_le_add_iter^[j] (w 0) = z ∧ ∀ u ≤ L, S.ack_le_add_iter (w (u + 1)) = w u ∧
      u ≤ 2 * S.n * {i | i < u ∧ eval (w i) Δ = 0}.ncard := by
  obtain ⟨P, hP, hPz⟩ : ∃ P ∉ S.I, ∀ (j : ℕ) (z' : S.ι → k), S.is_pull_family z' → S.ack_le_add_iter^[j] z' = z → eval z' P = 0 := by
    by_contra hc
    apply h
    intro P hP
    by_contra norm_inv_two_complex_le_one
    apply hc
    refine ⟨P, hP, fun j z' h1 h2 => ?_⟩
    by_contra h3
    exact norm_inv_two_complex_le_one ⟨j, z', h1, h2, h3⟩
  obtain ⟨C, hC⟩ := S.fiber_cardinality_bound_ideal_transform_3 hP
  refine orbit_construction_with_vanishing_bound S Δ z C ?_ L
  intro l
  obtain ⟨y, e, hy, hyz, hloc, hbl⟩ := S.fiber_cardinality_bound_with_ramification (Ω := k) hS l hz
  obtain ⟨e', hfl_result, hb'⟩ := localization_degree_bound S hS Δ hΔ l y hy
  obtain ⟨e0, -, -, -, huniq⟩ := S.exists_loc_at_point hS l (D := witt_ideal k y) (by unfold witt_ideal; exact RingHom.ker_isPrime _) hy
  have hee : e = e' := (huniq e hloc).trans (huniq e' hfl_result).symm
  have last_component_3 : {y' | S.is_pull_family y' ∧ S.ack_le_add_iter^[l] y' = z ∧ aeval y' P = 0} = {y' | S.is_pull_family y' ∧ S.ack_le_add_iter^[l] y' = z} := by
    ext y'
    simp only [Set.mem_setOf_eq]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · intro h
      exact ⟨h.1, h.2, by simpa [MvPolynomial.coe_aeval_eq_eval] using hPz l y' h.1 h.2⟩
  have h_span_ideal := hC k l z
  rw [last_component_3] at h_span_ideal
  refine ⟨y, hy, hyz, ?_⟩
  have hpos : 0 < S.d ^ (l * S.n) := by have := S.two_le; positivity
  have hm : S.d ^ (l * S.n) * S.d ^ l ≤ S.d ^ (l * S.n) * (C * e) := by
    calc S.d ^ (l * S.n) * S.d ^ l ≤ e * {y' | S.is_pull_family y' ∧ S.ack_le_add_iter^[l] y' = z}.ncard * S.d ^ l :=
          Nat.mul_le_mul_right _ hbl
      _ = e * ({y' | S.is_pull_family y' ∧ S.ack_le_add_iter^[l] y' = z}.ncard * S.d ^ l) := by ring
      _ ≤ e * (C * S.d ^ (l * S.n)) := Nat.mul_le_mul_left _ h_span_ideal
      _ = S.d ^ (l * S.n) * (C * e) := by ring
  calc S.d ^ l ≤ C * e := Nat.le_of_mul_le_mul_left hm hpos
    _ ≤ _ := Nat.mul_le_mul_left _ (hee ▸ hb')
end

theorem iterate_ring_hom_preserves_ideal_chain {R : Type} [CommRing R] (φ : R →+* R) (p : ℕ → Ideal R)
    (hφ : ∀ u, (p (u + 1)).comap φ = p u) (b : ℕ) : ∀ (n : ℕ) (a : R), a ∈ p n → φ^[b] a ∈ p (n + b) := by
  induction b with
  | zero => intro n a ha; simpa using ha
  | succ b ih =>
    intro n a ha
    have h1 : φ a ∈ p (n + 1) := by
      have : a ∈ (p (n + 1)).comap φ := by rw [hφ n]; exact ha
      exact this
    have h2 := ih (n + 1) (φ a) h1
    rw [Function.iterate_succ_apply]
    have e : n + 1 + b = n + (b + 1) := by omega
    rw [e] at h2
    exact h2

theorem exists_invariant_ideal_below_prime_chain {R : Type} [CommRing R] [IsNoetherianRing R] (φ : R →+* R) (p : ℕ → Ideal R) (hp : ∀ u, (p u).IsPrime)
    (hφ : ∀ u, (p (u + 1)).comap φ = p u) {g : R} (h : ¬ multivariate_ideal_membership {u | g ∈ p u}) : ∃ (Y : Ideal R) (b u : ℕ), 0 < b ∧ g ∈ Y ∧
      (∀ a ∈ Y, φ^[b] a ∈ Y) ∧ Y ≤ p u := by
  obtain ⟨Y, h_prime_ideal_4, hL, hmax⟩ := prime_ideal_intersection_property_reduction_valuation_roth p hp {u | g ∈ p u} h
  have h_fiberwise_renaming : g ∈ Y := by
    by_contra hg
    apply hL
    refine multivariate_ideal_membership.mono (hmax g hg) ?_
    intro u hu
    exact ⟨hu.1, hu.2, hu.1⟩
  obtain ⟨b, hb, hT⟩ := not_bounded_density_implies_no_shift_pair hL
  have kernel_nonzero : ({u | u ∈ {u | g ∈ p u} ∧ Y ≤ p u} : Set ℕ).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    apply hL
    rw [he]
    exact multivariate_ideal_membership.finite_set_has_bounded_density Set.finite_empty
  obtain ⟨u, kernel_nonzero_mem, hu2⟩ := kernel_nonzero
  refine ⟨Y, b, u, hb, h_fiberwise_renaming, ?_, hu2⟩
  intro a ha
  by_contra hab
  apply hT
  have hA := (has_bounded_density_shift_iff {u | u ∈ {u | g ∈ p u} ∧ Y ≤ p u ∧ φ^[b] a ∈ p u} b).2 (hmax _ hab)
  refine multivariate_ideal_membership.mono hA ?_
  intro n hn
  obtain ⟨hn1, hn2⟩ := hn
  exact ⟨hn2.1, hn2.2, iterate_ring_hom_preserves_ideal_chain φ p hφ b n a (hn1.2 ha)⟩
def valuation_subring_extension_property_reduction_valuation_roth {Ω ι : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q) (W : ValuationSubring Ω) (t : ι → Ω) : Prop :=
  ∀ P : MvPolynomial ι dual_algebraic_closure_Q, coeffs_in_valuation_subring V P → aeval t P ∈ W ∧ (W.valuation (aeval t P) < 1 ↔ reduce_polynomial V P = 0)
theorem aeval_in_subring_closure_reduction_valuation_roth {Ω ι : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [Fintype ι] (V : ValuationSubring dual_algebraic_closure_Q)
    (t : ι → Ω) (P : MvPolynomial ι dual_algebraic_closure_Q) (hP : coeffs_in_valuation_subring V P) :
    aeval t P ∈ Subring.closure (algebraMap dual_algebraic_closure_Q Ω '' V ∪ Set.range t) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Subring.sum_mem _ fun d _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · exact Subring.subset_closure (Or.inl ⟨_, hP d, rfl⟩)
  · exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)

theorem valuation_of_zero_is_zero_reduction_valuation_roth (V : ValuationSubring dual_algebraic_closure_Q) : reduce_coeff V 0 = 0 := by
  rw [reduce_coeff, dite_cond_eq_true (eq_true V.zero_mem)]
  exact map_zero (IsLocalRing.residue V)

theorem coeff_valuation_eq_valuation_of_coeff {ι : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial ι dual_algebraic_closure_Q)
    (m : ι →₀ ℕ) : (reduce_polynomial V P).coeff m = reduce_coeff V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h]
    exact (valuation_of_zero_is_zero_reduction_valuation_roth V).symm

theorem valuation_lt_one_iff_mem_subring {c : dual_algebraic_closure_Q} (V : ValuationSubring dual_algebraic_closure_Q) (hc : c ∈ V) :
    reduce_coeff V c = 0 ↔ V.valuation c < 1 := by
  simp only [reduce_coeff, hc, dite_true]
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem valuation_lt_one_iff_inverse_not_in_subring_reduction_valuation_roth {K : Type} [Field K] (O : ValuationSubring K) {y : K} (hy : y ≠ 0) :
    O.valuation y < 1 ↔ y⁻¹ ∉ O := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  simp [hy]

theorem valuation_comap_lt_one_iff_reduction_valuation_roth {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap dual_algebraic_closure_Q Ω) = V) (c : dual_algebraic_closure_Q) :
    O.valuation (algebraMap dual_algebraic_closure_Q Ω c) < 1 ↔ V.valuation c < 1 := by
  by_cases h0 : c = 0
  · subst h0; simp
  have h1 : algebraMap dual_algebraic_closure_Q Ω c ≠ 0 := (map_ne_zero _).2 h0
  rw [valuation_lt_one_iff_inverse_not_in_subring_reduction_valuation_roth O h1, valuation_lt_one_iff_inverse_not_in_subring_reduction_valuation_roth V h0, ← map_inv₀, ← hO,
    ValuationSubring.mem_comap]

theorem valuation_comap_le_one_iff_mem {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap dual_algebraic_closure_Q Ω) = V) (c : dual_algebraic_closure_Q) :
    O.valuation (algebraMap dual_algebraic_closure_Q Ω c) ≤ 1 ↔ c ∈ V := by
  rw [ValuationSubring.valuation_le_one_iff, ← hO, ValuationSubring.mem_comap]

theorem aeval_valuation_le_one_iff_integral {Ω ι : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap dual_algebraic_closure_Q Ω) = V) (t : ι → Ω)
    (complex_sign_to_zmod2 : ∀ P : MvPolynomial ι dual_algebraic_closure_Q,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap dual_algebraic_closure_Q Ω (P.coeff α)))
    (P : MvPolynomial ι dual_algebraic_closure_Q) : O.valuation (aeval t P) ≤ 1 ↔ coeffs_in_valuation_subring V P := by
  rw [complex_sign_to_zmod2, Finset.sup_le_iff]
  constructor
  · intro h m
    by_cases hm : m ∈ P.support
    · exact (valuation_comap_le_one_iff_mem V O hO _).1 (h m hm)
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact V.zero_mem
  · intro h m _
    exact (valuation_comap_le_one_iff_mem V O hO _).2 (h m)

theorem aeval_valuation_lt_one_iff_val_transform_zero {Ω ι : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap dual_algebraic_closure_Q Ω) = V) (t : ι → Ω)
    (complex_sign_to_zmod2 : ∀ P : MvPolynomial ι dual_algebraic_closure_Q,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap dual_algebraic_closure_Q Ω (P.coeff α)))
    (P : MvPolynomial ι dual_algebraic_closure_Q) (hP : coeffs_in_valuation_subring V P) : O.valuation (aeval t P) < 1 ↔ reduce_polynomial V P = 0 := by
  rw [complex_sign_to_zmod2, Finset.sup_lt_iff (by rw [bot_eq_zero'']; exact zero_lt_iff.2 one_ne_zero)]
  rw [MvPolynomial.ext_iff]
  simp only [coeff_valuation_eq_valuation_of_coeff, AddMonoidAlgebra.coeff_zero]
  constructor
  · intro h m
    by_cases hm : m ∈ P.support
    · exact (valuation_lt_one_iff_mem_subring V (hP m)).2 ((valuation_comap_lt_one_iff_reduction_valuation_roth V O hO _).1 (h m hm))
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact valuation_of_zero_is_zero_reduction_valuation_roth V
  · intro h m _
    exact (valuation_comap_lt_one_iff_reduction_valuation_roth V O hO _).2 ((valuation_lt_one_iff_mem_subring V (hP m)).1 (h m))

theorem to_mv_polynomial_coeff_single {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    (p.toMvPolynomial ()).coeff (Finsupp.single () n) = p.coeff n := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, Polynomial.coeff_add]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    simp only [(Finsupp.single_injective ()).eq_iff]

theorem monic_factor_coeff_in_subring {K : Type} [Field K] (O : ValuationSubring K) (F Q G : Polynomial K)
    (hF : F.Monic) (hG : G = F * Q) (h_continuous_on_6 : ∀ n, G.coeff n ∈ O) (h_last_bound_2 : G.leadingCoeff ≠ 0)
    (hl : G.leadingCoeff⁻¹ ∈ O) (n : ℕ) : F.coeff n ∈ O := by
  classical
  let L := FractionRing (MvPolynomial Unit K)
  let x : Unit → L := fun s => algebraMap (MvPolynomial Unit K) L (MvPolynomial.X s)
  have hx : AlgebraicIndependent K x :=
    (MvPolynomial.algebraicIndependent_X _ _ :
      AlgebraicIndependent K (MvPolynomial.X : Unit → MvPolynomial Unit K)).map'
      (f := IsScalarTower.toAlgHom K (MvPolynomial Unit K) L) (IsFractionRing.injective _ _)
  obtain ⟨O', hcomap, h_comap_bound⟩ := valuation_subring_extension_comap O x hx
  have hmem : ∀ c : K, algebraMap K L c ∈ O' ↔ c ∈ O := fun c => by
    rw [← ValuationSubring.mem_comap, hcomap]
  let ν : Polynomial K → O'.ValueGroup := fun p => O'.valuation (Polynomial.aeval (x ()) p)
  have hν : ∀ p : Polynomial K, ν p = (p.toMvPolynomial ()).support.sup
      fun α => O'.valuation (algebraMap K L ((p.toMvPolynomial ()).coeff α)) := fun p => by
    show O'.valuation (Polynomial.aeval (x ()) p) = _
    rw [← MvPolynomial.aeval_toMvPolynomial x () p, h_comap_bound]
  have h_deg : ∀ (p : Polynomial K) (k : ℕ), O'.valuation (algebraMap K L (p.coeff k)) ≤ ν p := fun p k => by
    rw [hν]
    by_cases hk : p.coeff k = 0
    · rw [hk, map_zero, map_zero]; exact zero_le'
    · have hα : Finsupp.single () k ∈ (p.toMvPolynomial ()).support := by
        rw [MvPolynomial.mem_support_iff, to_mv_polynomial_coeff_single]; exact hk
      have := Finset.le_sup (f := fun α => O'.valuation (algebraMap K L ((p.toMvPolynomial ()).coeff α))) hα
      rwa [to_mv_polynomial_coeff_single] at this
  have wronskian_valuation_bounds_2 : ν G ≤ 1 := by
    rw [hν]
    refine Finset.sup_le fun α _ => ?_
    rw [ValuationSubring.valuation_le_one_iff, hmem,
      show α = Finsupp.single () (α ()) from Finsupp.unique_single α, to_mv_polynomial_coeff_single]
    exact h_continuous_on_6 _
  have hlc : G.leadingCoeff = Q.leadingCoeff := by
    rw [hG, Polynomial.leadingCoeff_mul, hF.leadingCoeff, one_mul]
  have h_q_plus_one_bound : 1 ≤ ν Q := by
    refine le_trans ?_ (h_deg Q Q.natDegree)
    have e1 : Q.coeff Q.natDegree = G.leadingCoeff := hlc.symm
    rw [e1]
    have h2 : (algebraMap K L G.leadingCoeff)⁻¹ ∈ O' := by rw [← map_inv₀, hmem]; exact hl
    have h3 := O'.valuation.map_mul (algebraMap K L G.leadingCoeff) (algebraMap K L G.leadingCoeff)⁻¹
    rw [mul_inv_cancel₀ ((map_ne_zero _).2 h_last_bound_2), map_one] at h3
    calc (1 : O'.ValueGroup) = _ := h3
      _ ≤ _ := mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff _ _).2 h2)
  have spectrum_map_composition_2 : ν F ≤ 1 := by
    have hm : ν G = ν F * ν Q := by
      show O'.valuation (Polynomial.aeval (x ()) G) =
        O'.valuation (Polynomial.aeval (x ()) F) * O'.valuation (Polynomial.aeval (x ()) Q)
      rw [hG, map_mul, map_mul]
    calc ν F ≤ ν F * ν Q := le_mul_of_one_le_right' h_q_plus_one_bound
      _ = ν G := hm.symm
      _ ≤ 1 := wronskian_valuation_bounds_2
  rw [← hmem, ← ValuationSubring.valuation_le_one_iff]
  exact (h_deg F n).trans spectrum_map_composition_2

theorem subring_closure_mem_valuation_subring {Ω ι : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap dual_algebraic_closure_Q Ω) = V) (t : ι → Ω)
    (complex_sign_to_zmod2 : ∀ P : MvPolynomial ι dual_algebraic_closure_Q,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap dual_algebraic_closure_Q Ω (P.coeff α))) :
    ∀ y ∈ Subring.closure (algebraMap dual_algebraic_closure_Q Ω '' V ∪ Set.range t), y ∈ O := by
  classical
  have : Subring.closure (algebraMap dual_algebraic_closure_Q Ω '' V ∪ Set.range t) ≤ O.toSubring := by
    rw [Subring.closure_le]
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · show _ ∈ O
      rw [← ValuationSubring.valuation_le_one_iff, valuation_comap_le_one_iff_mem V O hO]
      exact hc
    · show _ ∈ O
      rw [← MvPolynomial.aeval_X (R := dual_algebraic_closure_Q) t i, ← ValuationSubring.valuation_le_one_iff,
        aeval_valuation_le_one_iff_integral V O hO t complex_sign_to_zmod2]
      intro m
      rw [MvPolynomial.coeff_X']
      split_ifs
      exacts [V.one_mem, V.zero_mem]
  exact fun y hy => this hy

theorem integral_element_in_subring_closure_reduction_valuation_roth {Ω ι : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [Fintype ι] (V : ValuationSubring dual_algebraic_closure_Q)
    {t : ι → Ω} (ht : AlgebraicIndependent dual_algebraic_closure_Q t) {a : Ω} (ha : IsIntegral (Algebra.adjoin dual_algebraic_closure_Q (Set.range t)) a)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap dual_algebraic_closure_Q Ω) = V)
    (complex_sign_to_zmod2 : ∀ P : MvPolynomial ι dual_algebraic_closure_Q,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap dual_algebraic_closure_Q Ω (P.coeff α)))
    (G : Polynomial Ω) (h_continuous_on_6 : ∀ n, G.coeff n ∈ Subring.closure (algebraMap dual_algebraic_closure_Q Ω '' V ∪ Set.range t))
    (w_analytic_at : Polynomial.eval a G = 0) (h_last_bound_2 : G.leadingCoeff ≠ 0) (hl : G.leadingCoeff⁻¹ ∈ O) :
    IsIntegral (Subring.closure (algebraMap dual_algebraic_closure_Q Ω '' V ∪ Set.range t)) a := by
  classical
  set B := Subring.closure (algebraMap dual_algebraic_closure_Q Ω '' V ∪ Set.range t) with hB
  let _ : Algebra (MvPolynomial ι dual_algebraic_closure_Q) Ω := (aeval t : MvPolynomial ι dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] Ω).toRingHom.toAlgebra
  have ham : ∀ P : MvPolynomial ι dual_algebraic_closure_Q, algebraMap (MvPolynomial ι dual_algebraic_closure_Q) Ω P = aeval t P := fun _ => rfl
  have hinj : Function.Injective (algebraMap (MvPolynomial ι dual_algebraic_closure_Q) Ω) :=
    algebraicIndependent_iff_injective_aeval.1 ht
  have : Module.IsTorsionFree (MvPolynomial ι dual_algebraic_closure_Q) Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have h_ceil_bound_2 : IsIntegral (MvPolynomial ι dual_algebraic_closure_Q) a := by
    obtain ⟨p, pm_intertwining_2, hp⟩ := ha
    refine ⟨p.map (ht.aevalEquiv.symm : Algebra.adjoin dual_algebraic_closure_Q (Set.range t) ≃ₐ[dual_algebraic_closure_Q] MvPolynomial ι dual_algebraic_closure_Q).toRingEquiv.toRingHom,
      pm_intertwining_2.map _, ?_⟩
    have e : (algebraMap (MvPolynomial ι dual_algebraic_closure_Q) Ω).comp
        (ht.aevalEquiv.symm : Algebra.adjoin dual_algebraic_closure_Q (Set.range t) ≃ₐ[dual_algebraic_closure_Q] MvPolynomial ι dual_algebraic_closure_Q).toRingEquiv.toRingHom =
        algebraMap (Algebra.adjoin dual_algebraic_closure_Q (Set.range t)) Ω := RingHom.ext fun y => ht.aeval_repr y
    rw [Polynomial.eval₂_map, e]
    exact hp
  have h_b_le_c_n : ∀ y ∈ B, y ∈ Set.range (algebraMap (MvPolynomial ι dual_algebraic_closure_Q) Ω) := by
    have : B ≤ (algebraMap (MvPolynomial ι dual_algebraic_closure_Q) Ω).range := by
      rw [hB, Subring.closure_le]
      rintro _ (⟨c, -, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨MvPolynomial.C c, by rw [ham, MvPolynomial.aeval_C]⟩
      · exact ⟨MvPolynomial.X i, by rw [ham, MvPolynomial.aeval_X]⟩
    intro y hy
    exact RingHom.mem_range.1 (this hy)
  obtain ⟨algebraic_group_decomposition, all_evals_vanish_4⟩ := (Polynomial.mem_lifts G).1 ((Polynomial.lifts_iff_coeff_lifts G).2 fun n => h_b_le_c_n _ (h_continuous_on_6 n))
  have h_aeval_zero_4 : Polynomial.aeval a algebraic_group_decomposition = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, all_evals_vanish_4]
    exact w_analytic_at
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd h_ceil_bound_2 h_aeval_zero_4
  have h_subset_8 := subring_closure_mem_valuation_subring V O hO t complex_sign_to_zmod2
  have hFc : ∀ n, ((minpoly (MvPolynomial ι dual_algebraic_closure_Q) a).map (algebraMap (MvPolynomial ι dual_algebraic_closure_Q) Ω)).coeff n ∈ O :=
    fun n => monic_factor_coeff_in_subring O _ (Q.map (algebraMap (MvPolynomial ι dual_algebraic_closure_Q) Ω)) G
      ((minpoly.monic h_ceil_bound_2).map _) (by rw [← all_evals_vanish_4, hQ, Polynomial.map_mul]) (fun n => h_subset_8 _ (h_continuous_on_6 n)) h_last_bound_2 hl n
  have h_witness_75 : ∀ n, ((minpoly (MvPolynomial ι dual_algebraic_closure_Q) a).map (algebraMap (MvPolynomial ι dual_algebraic_closure_Q) Ω)).coeff n ∈ B := by
    intro n
    have h1 := hFc n
    rw [Polynomial.coeff_map, ham] at h1 ⊢
    exact aeval_in_subring_closure_reduction_valuation_roth V t _ ((aeval_valuation_le_one_iff_integral V O hO t complex_sign_to_zmod2 _).1
      ((ValuationSubring.valuation_le_one_iff _ _).2 h1))
  set F' := (minpoly (MvPolynomial ι dual_algebraic_closure_Q) a).map (algebraMap (MvPolynomial ι dual_algebraic_closure_Q) Ω) with hF'
  have hsub : (↑F'.coeffs : Set Ω) ⊆ B := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact h_witness_75 n
  refine ⟨F'.toSubring B hsub, (Polynomial.monic_toSubring _ _ _).2 ((minpoly.monic h_ceil_bound_2).map _), ?_⟩
  have e2 : (algebraMap B Ω) = B.subtype := rfl
  rw [e2, ← Polynomial.eval_map, Polynomial.map_toSubring, hF', Polynomial.eval_map, ← Polynomial.aeval_def,
    minpoly.aeval]

theorem integral_closure_of_valuation_membership {Ω ι : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω] [Fintype ι] (V : ValuationSubring dual_algebraic_closure_Q)
    {t : ι → Ω} (ht : AlgebraicIndependent dual_algebraic_closure_Q t) {a : Ω} (ha : IsIntegral (Algebra.adjoin dual_algebraic_closure_Q (Set.range t)) a)
    (h : ∀ W : ValuationSubring Ω, valuation_subring_extension_property_reduction_valuation_roth V W t → a ∈ W) :
    IsIntegral (Subring.closure (algebraMap dual_algebraic_closure_Q Ω '' V ∪ Set.range t)) a := by
  classical
  obtain ⟨O, hO, complex_sign_to_zmod2⟩ := valuation_subring_extension_comap V t ht
  set B := Subring.closure (algebraMap dual_algebraic_closure_Q Ω '' V ∪ Set.range t) with hB
  have h_subset_8 := subring_closure_mem_valuation_subring V O hO t complex_sign_to_zmod2
  by_contra hni
  have ha0 : a ≠ 0 := by rintro rfl; exact hni isIntegral_zero
  let h_coeff_8 : B →+* O := B.subtype.codRestrict O (fun y => h_subset_8 y y.2)
  let P0 : Ideal B := (IsLocalRing.maximalIdeal O).comap h_coeff_8
  have hP0 : ∀ y : B, y ∈ P0 ↔ O.valuation (y : Ω) < 1 := fun y => by
    show h_coeff_8 y ∈ IsLocalRing.maximalIdeal O ↔ _
    rw [ValuationSubring.valuation_lt_one_iff]
    rfl
  let pair_relation_def := LocalSubring.ofPrime B P0
  have h_le_subring : B ≤ pair_relation_def.toSubring := LocalSubring.le_ofPrime B P0
  have hS1 : ∀ y : B, y ∉ P0 → O.valuation (y : Ω) = 1 := fun y hy =>
    le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (h_subset_8 _ y.2))
      (not_lt.1 fun h' => hy ((hP0 y).2 h'))
  have subring_elem_in_o : ∀ r : pair_relation_def.toSubring, (r : Ω) ∈ O := by
    intro r
    obtain ⟨⟨y, s⟩, unique_derivation_implies_homogeneous_irreducibility⟩ := IsLocalization.surj P0.primeCompl r
    have e : (r : Ω) * ((s : B) : Ω) = (y : Ω) := congrArg Subtype.val unique_derivation_implies_homogeneous_irreducibility
    rw [← ValuationSubring.valuation_le_one_iff]
    have h1 := congrArg O.valuation e
    rw [map_mul, hS1 s s.2, mul_one] at h1
    rw [h1]
    exact (ValuationSubring.valuation_le_one_iff _ _).2 (h_subset_8 _ y.2)
  have hinv : ∀ r : pair_relation_def.toSubring, IsUnit r → ∃ s : pair_relation_def.toSubring, (r : Ω) * (s : Ω) = 1 := by
    rintro r ⟨u, rfl⟩
    exact ⟨((u⁻¹ : pair_relation_def.toSubringˣ) : pair_relation_def.toSubring), congrArg Subtype.val u.mul_inv⟩
  have unit_inverse_in_integral_closure : ∀ r : pair_relation_def.toSubring, IsUnit r → (r : Ω)⁻¹ ∈ O := by
    intro r hr
    obtain ⟨s, hs⟩ := hinv r hr
    rw [inv_eq_of_mul_eq_one_right hs]
    exact subring_elem_in_o s
  let _ : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ha0)
  let B' := Algebra.adjoin pair_relation_def.toSubring {a⁻¹}
  let xinv : B' := ⟨a⁻¹, Algebra.subset_adjoin rfl⟩
  by_cases htop : (IsLocalRing.maximalIdeal pair_relation_def.toSubring).map (algebraMap pair_relation_def.toSubring B') ⊔
      Ideal.span {xinv} = ⊤
  · obtain ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top (a⁻¹) _
      (IsLocalRing.maximalIdeal.isMaximal pair_relation_def.toSubring).ne_top htop
    have H : IsUnit p.leadingCoeff := of_not_not fun h ↦ by simpa using sub_mem h hp
    have hpa : Polynomial.aeval a p = 0 := by simpa [invOf_eq_inv] using hpx
    obtain ⟨b, hb, h_g_bound⟩ := IsLocalization.integerNormalization_spec P0.primeCompl p
    set valuation_bound_with_finsets := IsLocalization.integerNormalization P0.primeCompl p
    let G : Polynomial Ω := valuation_bound_with_finsets.map B.subtype
    have const_fn_bound : G = Polynomial.C (b : Ω) * p.map pair_relation_def.toSubring.subtype := by
      ext n
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map]
      have := congrArg (fun q => q.coeff n) h_g_bound
      simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at this
      have := congrArg Subtype.val this
      rw [Algebra.smul_def] at this
      exact this
    have h_continuous_on_6 : ∀ n, G.coeff n ∈ B := fun n => by
      rw [Polynomial.coeff_map]
      exact (valuation_bound_with_finsets.coeff n).2
    have hpe : Polynomial.eval a (p.map pair_relation_def.toSubring.subtype) = Polynomial.aeval a p := by
      rw [Polynomial.eval_map, Polynomial.aeval_def]
      rfl
    have w_analytic_at : Polynomial.eval a G = 0 := by
      rw [const_fn_bound, Polynomial.eval_mul, Polynomial.eval_C, hpe, hpa, mul_zero]
    have hlc : G.leadingCoeff = (b : Ω) * (p.leadingCoeff : Ω) := by
      rw [const_fn_bound, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_map_of_injective pair_relation_def.toSubring.subtype_injective]
      rfl
    have hbu : IsUnit (algebraMap B pair_relation_def.toSubring b) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff pair_relation_def.toSubring P0 b).2 hb
    obtain ⟨eval_sum_poly, quadratic_form_bound_by_rank⟩ := hinv _ hbu
    obtain ⟨sp, homogeneous_submodule_as_span⟩ := hinv _ H
    have corollary_Q : (b : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one quadratic_form_bound_by_rank
    have hp0 : (p.leadingCoeff : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one homogeneous_submodule_as_span
    refine hni (integral_element_in_subring_closure_reduction_valuation_roth V ht ha O hO complex_sign_to_zmod2 G h_continuous_on_6 w_analytic_at ?_ ?_)
    · rw [hlc]; exact mul_ne_zero corollary_Q hp0
    · rw [hlc, mul_inv]
      exact O.mul_mem _ _ (unit_inverse_in_integral_closure _ hbu) (unit_inverse_in_integral_closure _ H)
  · obtain ⟨W, hW⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B'.toSubring) _ htop
    have a_not_mem_w : a ∉ W := (W.inv_mem_nonunits_iff.mp
      (hW.2 ⟨_, le_sup_right (a := (IsLocalRing.maximalIdeal pair_relation_def.toSubring).map (algebraMap pair_relation_def.toSubring B'))
        (Ideal.subset_span rfl), rfl⟩)).resolve_left ha0
    apply a_not_mem_w
    apply h W
    intro P hP
    have hmem : aeval t P ∈ B := aeval_in_subring_closure_reduction_valuation_roth V t P hP
    have h_subring_mem : ∀ y ∈ pair_relation_def.toSubring, y ∈ W := fun y hy => hW.1 (B'.algebraMap_mem ⟨y, hy⟩)
    refine ⟨h_subring_mem _ (h_le_subring hmem), ?_⟩
    rw [← aeval_valuation_lt_one_iff_val_transform_zero V O hO t complex_sign_to_zmod2 P hP]
    let y : B := ⟨aeval t P, hmem⟩
    change W.valuation (y : Ω) < 1 ↔ O.valuation (y : Ω) < 1
    rw [← hP0 y]
    constructor
    · intro cont_diff_at
      by_contra hy
      have hu : IsUnit (algebraMap B pair_relation_def.toSubring y) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff pair_relation_def.toSubring P0 y).2 hy
      obtain ⟨s, hs⟩ := hinv _ hu
      have h3 := congrArg W.valuation hs
      rw [map_mul, map_one] at h3
      have h4 : W.valuation (s : Ω) ≤ 1 := (W.valuation_le_one_iff _).2 (h_subring_mem _ s.2)
      have h5 : (1 : W.ValueGroup) ≤ W.valuation (y : Ω) := h3 ▸ mul_le_of_le_one_right' h4
      exact absurd cont_diff_at (not_lt.2 h5)
    · intro hy
      have h1 : algebraMap B pair_relation_def.toSubring y ∈ IsLocalRing.maximalIdeal pair_relation_def.toSubring := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact ((IsLocalization.AtPrime.isUnit_to_map_iff pair_relation_def.toSubring P0 y).1 hu) hy
      have h2 := hW.2 ⟨_, le_sup_left (b := Ideal.span {xinv}) (Ideal.mem_map_of_mem _ h1), rfl⟩
      exact (W.mem_nonunits_iff).1 h2

variable (S : graded_system dual_algebraic_closure_Q)
theorem ideal_is_prime_reduction_valuation_roth_2 : eventually_holds_on_valuation_subrings fun V => (reduction_ideal S V).IsPrime := by
  obtain ⟨θ, Δ, N, e, hc, -⟩ := elim_2 S 0
  have hr : ∀ a, Δ * a ∈ S.I → a ∈ S.I := fun a ha =>
    (S.prime.mem_or_mem ha).resolve_left hc.ne
  obtain ⟨m, hm, h⟩ := eventually_holds_on_valuation_subrings.ramsey_and (noether_normalization_data.valuation_reduced_set hc) (regular_element_preserved_by_reduction hr)
  refine ⟨m, hm, fun p hp pm_intertwining_2 V hV => ?_⟩
  obtain ⟨h1, h2⟩ := h p hp pm_intertwining_2 V hV
  rw [valuation_subring_integral_closure_eq]
  exact noether_normalization_data.eventually_prime_residue_ring_homomorphism h1 h2
theorem map_subtype_eq_residue_map {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (Q : MvPolynomial σ V) :
    reduce_polynomial V (MvPolynomial.map V.subtype Q) = MvPolynomial.map (IsLocalRing.residue V) Q := by
  classical
  ext m
  have h1 : (reduce_polynomial V (MvPolynomial.map V.subtype Q)).coeff m = reduce_coeff V ((MvPolynomial.map V.subtype Q).coeff m) := by
    unfold reduce_polynomial
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      simp only [reduce_coeff, ZeroMemClass.zero_mem, ↓reduceDIte]
      exact (map_zero (IsLocalRing.residue V)).symm
  rw [h1, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  simp [reduce_coeff]

theorem lift_polynomial_to_valuation_subring_reduction_valuation_roth_3 {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) {P : MvPolynomial σ dual_algebraic_closure_Q} (h : coeffs_in_valuation_subring V P) :
    ∃ Q : MvPolynomial σ V, MvPolynomial.map V.subtype Q = P := by
  have : P ∈ Set.range (MvPolynomial.map (σ := σ) V.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨P.coeff m, h m⟩, rfl⟩
  exact this

theorem map_subtype_satisfies_condition {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (Q : MvPolynomial σ V) :
    coeffs_in_valuation_subring V (MvPolynomial.map V.subtype Q) := by
  intro m
  rw [MvPolynomial.coeff_map]
  exact (Q.coeff m).2

theorem finite_sum_product {σ ι : Type} (V : ValuationSubring dual_algebraic_closure_Q) (s : Finset ι)
    (a b : ι → MvPolynomial σ dual_algebraic_closure_Q) (ha : ∀ i ∈ s, coeffs_in_valuation_subring V (a i)) (hb : ∀ i ∈ s, coeffs_in_valuation_subring V (b i)) :
    reduce_polynomial V (∑ i ∈ s, a i * b i) = ∑ i ∈ s, reduce_polynomial V (a i) * reduce_polynomial V (b i) := by
  classical
  have key : ∀ i ∈ s, ∃ A B : MvPolynomial σ V, MvPolynomial.map V.subtype A = a i ∧
      MvPolynomial.map V.subtype B = b i := fun i hi =>
    let ⟨A, hA⟩ := lift_polynomial_to_valuation_subring_reduction_valuation_roth_3 V (ha i hi)
    let ⟨B, hB⟩ := lift_polynomial_to_valuation_subring_reduction_valuation_roth_3 V (hb i hi)
    ⟨A, B, hA, hB⟩
  choose! A B hA hB using key
  have e1 : ∑ i ∈ s, a i * b i = MvPolynomial.map V.subtype (∑ i ∈ s, A i * B i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, hA i hi, hB i hi]
  rw [e1, map_subtype_eq_residue_map, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, ← hA i hi, ← hB i hi, map_subtype_eq_residue_map, map_subtype_eq_residue_map]

theorem trdeg_drops_mod_nonzero_prime {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (hA : Algebra.trdeg k A < Cardinal.aleph0) (Q : Ideal A) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Algebra.trdeg k (A ⧸ Q) < Algebra.trdeg k A := by
  have hle : Algebra.trdeg k (A ⧸ Q) ≤ Algebra.trdeg k A :=
    trdeg_le_of_surjective (Ideal.Quotient.mkₐ k Q) Ideal.Quotient.mk_surjective
  refine lt_of_le_of_ne hle fun heq => ?_
  have : FaithfulSMul k (A ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective k (A ⧸ Q)).mpr (algebraMap k (A ⧸ Q)).injective
  obtain ⟨ι, weighted_assignment_eval, hxb⟩ := exists_isTranscendenceBasis' k (A ⧸ Q)
  have hcard : Cardinal.mk ι = Algebra.trdeg k (A ⧸ Q) := hxb.cardinalMk_eq_trdeg
  have hfin : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ heq ▸ hA)
  choose x hx using fun i => Ideal.Quotient.mk_surjective (I := Q) (weighted_assignment_eval i)
  have hcomp : (Ideal.Quotient.mkₐ k Q) ∘ x = weighted_assignment_eval := funext fun i => hx i
  have hxi : AlgebraicIndependent k x :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ k Q) (by rw [hcomp]; exact hxb.1)
  have hbasis : IsTranscendenceBasis k x :=
    hxi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← heq, hcard])
  have halg := hbasis.isAlgebraic
  obtain ⟨a, h_log_deriv_2, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  obtain ⟨p, hp0, hpa⟩ := halg.isAlgebraic a
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hpq hq
  have zero_character_bounded_denominator : q.coeff 0 ≠ 0 := fun h => hq (Polynomial.X_dvd_iff.mpr h)
  have hqa : Polynomial.aeval a q = 0 := by
    rw [hpq, map_mul, map_pow, Polynomial.aeval_X] at hpa
    exact (mul_eq_zero.mp hpa).resolve_left (pow_ne_zero _ ha0)
  have mat_vec_eq_delta : ((q.coeff 0 : Algebra.adjoin k (Set.range x)) : A) ∈ Q := by
    have h2 := congrArg (Polynomial.aeval a) (Polynomial.X_mul_divX_add q)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hqa] at h2
    have h3 : algebraMap (Algebra.adjoin k (Set.range x)) A (q.coeff 0) = -(a * Polynomial.aeval a q.divX) :=
      eq_neg_of_add_eq_zero_right h2
    have h4 : ((q.coeff 0 : Algebra.adjoin k (Set.range x)) : A) =
        algebraMap (Algebra.adjoin k (Set.range x)) A (q.coeff 0) := rfl
    rw [h4, h3]
    exact Q.neg_mem (Q.mul_mem_right _ h_log_deriv_2)
  have reduction_coordinate_height_dichotomy : ∀ z ∈ Algebra.adjoin k (Set.range x), ∃ P : MvPolynomial ι k, MvPolynomial.aeval x P = z := by
    intro z hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    exact hz
  obtain ⟨P, hP⟩ := reduction_coordinate_height_dichotomy _ (q.coeff 0).2
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply zero_character_bounded_denominator
    apply Subtype.ext
    rw [← hP, map_zero]
    rfl
  apply hP0
  have h5 : MvPolynomial.aeval weighted_assignment_eval P = 0 := by
    have h7 : (Ideal.Quotient.mkₐ k Q).comp (MvPolynomial.aeval x) = MvPolynomial.aeval weighted_assignment_eval :=
      MvPolynomial.algHom_ext fun i => by simp [← hx i]
    rw [← h7, AlgHom.comp_apply, hP, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr mat_vec_eq_delta
  exact hxb.1 (h5.trans (map_zero _).symm)

theorem trdeg_strictly_decreases_in_polynomial_chain {k σ : Type} [Field k] [Fintype σ] {P D : Ideal (MvPolynomial σ k)}
    [P.IsPrime] [D.IsPrime] (hle : P ≤ D) (kernel_nonzero : P ≠ D) :
    Algebra.trdeg k (MvPolynomial σ k ⧸ D) < Algebra.trdeg k (MvPolynomial σ k ⧸ P) := by
  have hA : Algebra.trdeg k (MvPolynomial σ k ⧸ P) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hQ : (D.map (Ideal.Quotient.mkₐ k P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      intro z hz
      rw [RingHom.mem_ker] at hz
      exact hle (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  have h_log_height_nonneg_2 : D.map (Ideal.Quotient.mkₐ k P) ≠ ⊥ := by
    obtain ⟨d, h_finrank_pos_2, hdP⟩ : ∃ d ∈ D, d ∉ P := by
      by_contra hc
      push Not at hc
      exact kernel_nonzero (le_antisymm hle hc)
    intro hb
    have : Ideal.Quotient.mkₐ k P d ∈ D.map (Ideal.Quotient.mkₐ k P) := Ideal.mem_map_of_mem _ h_finrank_pos_2
    rw [hb, Ideal.mem_bot, Ideal.Quotient.mkₐ_eq_mk] at this
    exact hdP (Ideal.Quotient.eq_zero_iff_mem.mp this)
  have h := trdeg_drops_mod_nonzero_prime hA _ h_log_height_nonneg_2
  rwa [(DoubleQuot.quotQuotEquivQuotOfLEₐ k hle).trdeg_eq] at h

theorem trdeg_quotient_bounded_by_n {k : Type} [Field k] (Sc_dense : geometric_setup_reduction_valuation_roth k) :
    Algebra.trdeg k (Sc_dense.R ⧸ Sc_dense.I) ≤ Sc_dense.n := by
  have hprime := Sc_dense.prime
  let s : Set (Sc_dense.R ⧸ Sc_dense.I) := Set.range fun a : Fin Sc_dense.n => Ideal.Quotient.mk Sc_dense.I (X (Sum.inl a))
  let transitive_property_def := Algebra.adjoin k s
  have hgen : ∀ i : Sc_dense.ι, IsIntegral transitive_property_def (Ideal.Quotient.mk Sc_dense.I (X i)) := by
    rintro (a | j)
    · exact isIntegral_algebraMap (R := transitive_property_def) (x := ⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
    · obtain ⟨χ, h_nat_degree_bound_2, hχ⟩ := Sc_dense.integral j
      let φ : MvPolynomial (Fin Sc_dense.n) k →+* transitive_property_def :=
        (MvPolynomial.aeval fun a : Fin Sc_dense.n => (⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : transitive_property_def)).toRingHom
      have hφ : (algebraMap transitive_property_def (Sc_dense.R ⧸ Sc_dense.I)).comp φ =
          (Ideal.Quotient.mk Sc_dense.I).comp (rename Sum.inl : MvPolynomial (Fin Sc_dense.n) k →ₐ[k] Sc_dense.R).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [φ]
          rfl
        · intro a
          simp [φ]
      refine ⟨χ.map φ, h_nat_degree_bound_2.map φ, ?_⟩
      rw [Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hχ
  have hint : Algebra.IsIntegral transitive_property_def (Sc_dense.R ⧸ Sc_dense.I) := by
    constructor
    intro z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk Sc_dense.I (C c) = algebraMap transitive_property_def (Sc_dense.R ⧸ Sc_dense.I) (algebraMap k transitive_property_def c) := rfl
      rw [this]
      exact isIntegral_algebraMap
    | add P Q hP hQ => rw [map_add]; exact hP.add hQ
    | mul_X P i hP => rw [map_mul]; exact hP.mul (hgen i)
  have : Algebra.IsAlgebraic transitive_property_def (Sc_dense.R ⧸ Sc_dense.I) := inferInstance
  calc Algebra.trdeg k (Sc_dense.R ⧸ Sc_dense.I) ≤ Cardinal.mk s := Algebra.IsAlgebraic.trdeg_le_cardinalMk k s
    _ ≤ Cardinal.mk (Fin Sc_dense.n) := Cardinal.mk_range_le
    _ = Sc_dense.n := Cardinal.mk_fin _

theorem minimal_prime_above_span {k : Type} [Field k] (Sc_dense : geometric_setup_reduction_valuation_roth k) {f : Sc_dense.R} (hf : f ∉ Sc_dense.I) {D : Ideal Sc_dense.R}
    (hD : Sc_dense.is_good_prime D) (nat_degree_eq_d : f ∈ D) : D ∈ (Sc_dense.I ⊔ Ideal.span {f}).minimalPrimes := by
  obtain ⟨h_prime_2, hID, pred_trace⟩ := hD
  refine ⟨⟨h_prime_2, sup_le hID ((Ideal.span_singleton_le_iff_mem D).mpr nat_degree_eq_d)⟩, ?_⟩
  rintro P ⟨hPp, hIP⟩ h_product_bound_3
  by_contra h_divisor_2
  have kernel_nonzero : P ≠ D := fun h => h_divisor_2 (h ▸ le_refl P)
  have h_i_le_p : Sc_dense.I ≤ P := le_trans le_sup_left hIP
  have hfP : f ∈ P := hIP (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
  have hne' : Sc_dense.I ≠ P := fun h => hf (h ▸ hfP)
  have hp := Sc_dense.prime
  have h1 := trdeg_strictly_decreases_in_polynomial_chain h_product_bound_3 kernel_nonzero
  have h2 := trdeg_strictly_decreases_in_polynomial_chain h_i_le_p hne'
  have h3 := trdeg_quotient_bounded_by_n Sc_dense
  have hc : Algebra.trdeg k (Sc_dense.R ⧸ P) < Cardinal.aleph0 := lt_of_lt_of_le h2 (le_trans h3 (Cardinal.natCast_lt_aleph0).le)
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp hc
  have hc' : Algebra.trdeg k (Sc_dense.R ⧸ D) < Cardinal.aleph0 := lt_trans h1 hc
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp hc'
  have h_constant_bound : Algebra.trdeg k (Sc_dense.R ⧸ Sc_dense.I) < Cardinal.aleph0 := lt_of_le_of_lt h3 (Cardinal.natCast_lt_aleph0)
  obtain ⟨c, hcc⟩ := Cardinal.lt_aleph0.mp h_constant_bound
  rw [ha, hb] at h1
  rw [hb, hcc] at h2
  rw [hcc] at h3
  rw [ha] at pred_trace
  norm_cast at h1 h2 h3 pred_trace
  omega

theorem jacobian_nonvanishing_element_exists {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (Sc_dense : geometric_setup_reduction_valuation_roth k) {f : Sc_dense.R}
    (hf : f ∉ Sc_dense.I) : ∃ g ∈ Ideal.span {Δ : Sc_dense.R | ∃ (u : Fin Sc_dense.n → Sc_dense.R) (θ : Sc_dense.R) (N : ℕ), noether_normalization_data Sc_dense.I u θ Δ N},
      ∀ D, Sc_dense.is_good_prime D → f ∈ D → g ∉ D := by
  classical
  set T : Set Sc_dense.R := {Δ : Sc_dense.R | ∃ (u : Fin Sc_dense.n → Sc_dense.R) (θ : Sc_dense.R) (N : ℕ), noether_normalization_data Sc_dense.I u θ Δ N}
  set Qs : Set (Ideal Sc_dense.R) := {D | D ∈ (Sc_dense.I ⊔ Ideal.span {f}).minimalPrimes ∧ Sc_dense.is_good_prime D}
  have hQs : Qs.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (Sc_dense.I ⊔ Ideal.span {f})).subset fun D hD => hD.1
  have hnot : ∀ D ∈ Qs, ¬ Ideal.span T ≤ D := by
    intro D hD hle
    obtain ⟨u, θ, Δ, N, hch, hΔ⟩ := nonmember_avoidance_in_prime_ideal Sc_dense hD.2
    exact hΔ (hle (Ideal.subset_span ⟨u, θ, N, hch⟩))
  have hav : ∃ g ∈ Ideal.span T, ∀ D ∈ Qs, g ∉ D := by
    by_contra hc
    push Not at hc
    have hsub : (Ideal.span T : Set Sc_dense.R) ⊆ ⋃ D ∈ (hQs.toFinset : Set (Ideal Sc_dense.R)), (id D : Set Sc_dense.R) := by
      intro z hz
      obtain ⟨D, hD, h_fixed_point_2⟩ := hc z hz
      exact Set.mem_biUnion (by simpa using hD) h_fixed_point_2
    obtain ⟨D, hD, hle⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun D hD _ _ => (by simpa using hD : D ∈ Qs).2.1)).mp hsub
    exact hnot D (by simpa using hD) hle
  obtain ⟨g, hg, h_g_d_bound⟩ := hav
  exact ⟨g, hg, fun D hD nat_degree_eq_d => h_g_d_bound D ⟨minimal_prime_above_span Sc_dense hf hD nat_degree_eq_d, hD⟩⟩

theorem integral_element_in_fraction_ring_image {κ σ : Type} [Field κ] [Fintype σ] (J : Ideal (MvPolynomial σ κ)) [J.IsPrime]
    {Δ : MvPolynomial σ κ}
    (h : ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), noether_normalization_data J u θ Δ N)
    (c : FractionRing (MvPolynomial σ κ ⧸ J)) (hc : IsIntegral (MvPolynomial σ κ ⧸ J) c) :
    Ideal.Quotient.mk J Δ • c ∈ (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).range := by
  let y : σ → (FractionRing (MvPolynomial σ κ ⧸ J)) := fun i => algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) (Ideal.Quotient.mk J (X i))
  have h_y_exists_6 : ∀ P, MvPolynomial.aeval y P = algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) (Ideal.Quotient.mk J P) := by
    intro P
    have e : (IsScalarTower.toAlgHom κ (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).comp (Ideal.Quotient.mkₐ κ J) = MvPolynomial.aeval y :=
      MvPolynomial.algHom_ext fun i => by rw [MvPolynomial.aeval_X]; rfl
    rw [← e]
    rfl
  have hidl : witt_ideal κ y = J := by
    ext P
    rw [witt_ideal, RingHom.mem_ker, h_y_exists_6,
      IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hadj : ∀ z, z ∈ Algebra.adjoin κ (Set.range y) ↔ z ∈ (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).range := by
    intro z
    rw [Algebra.adjoin_range_eq_range_aeval]
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨Ideal.Quotient.mk J P, (h_y_exists_6 P).symm⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨P, h_y_exists_6 P⟩
  have hcF : c ∈ IntermediateField.adjoin κ (Set.range y) := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := (MvPolynomial σ κ ⧸ J)) c
    have hs : ∀ x : (MvPolynomial σ κ ⧸ J), algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) x ∈ IntermediateField.adjoin κ (Set.range y) := fun x =>
      IntermediateField.algebra_adjoin_le_adjoin κ _ ((hadj _).mpr ⟨x, rfl⟩)
    exact div_mem (hs a) (hs b)
  have h_is_integral_20 : IsIntegral (Algebra.adjoin κ (Set.range y)) c := by
    let φ : (MvPolynomial σ κ ⧸ J) →+* Algebra.adjoin κ (Set.range y) :=
      (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).codRestrict (Algebra.adjoin κ (Set.range y)) (fun b => (hadj _).mpr ⟨b, rfl⟩)
    exact IsIntegral.map_of_comp_eq φ (RingHom.id (FractionRing (MvPolynomial σ κ ⧸ J))) (RingHom.ext fun b => rfl) hc
  obtain ⟨n, u, θ, N, hC⟩ := h
  have key := (hC.height_one_spectrum_conductor hidl).2 c hcF h_is_integral_20
  rw [h_y_exists_6] at key
  obtain ⟨b, hb⟩ := (hadj _).mp key
  exact ⟨b, by rw [hb, Algebra.smul_def]⟩

theorem integrally_closed_under_jacobian_condition {κ σ ι : Type} [Field κ] [Fintype σ] (J : Ideal (MvPolynomial σ κ)) [J.IsPrime]
    {f g : MvPolynomial σ κ} (hf : f ∉ J)
    (hfC : ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), noether_normalization_data J u θ f N)
    (s : Finset ι) (a Δ : ι → MvPolynomial σ κ)
    (hΔ : ∀ i ∈ s, ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), noether_normalization_data J u θ (Δ i) N)
    (hg : g = ∑ i ∈ s, a i * Δ i)
    (hreg : ∀ b, g * b ∈ J ⊔ Ideal.span {f} → b ∈ J ⊔ Ideal.span {f}) :
    IsIntegrallyClosed (MvPolynomial σ κ ⧸ J) := by
  refine integrally_closed_criterion_reduction_valuation_roth (K := FractionRing (MvPolynomial σ κ ⧸ J)) (f := Ideal.Quotient.mk J f) (g := Ideal.Quotient.mk J g)
    (fun h => hf (Ideal.Quotient.eq_zero_iff_mem.mp h)) (fun c hc => ⟨integral_element_in_fraction_ring_image J hfC c hc, ?_⟩) ?_
  · rw [hg, map_sum, Finset.sum_smul]
    refine Subring.sum_mem _ fun i hi => ?_
    obtain ⟨b, hb⟩ := integral_element_in_fraction_ring_image J (hΔ i hi) c hc
    refine ⟨Ideal.Quotient.mk J (a i) * b, ?_⟩
    rw [map_mul, map_mul, mul_smul, ← hb, Algebra.smul_def]
  · intro x hx
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := hx
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hy
    have h1 : g * x' ∈ J ⊔ Ideal.span {f} := by
      have : g * x' = (g * x' - f * y') + f * y' := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hy)
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f)))
    obtain ⟨j, hj, z, hz, eval2_eq_upper_half⟩ := Submodule.mem_sup.mp (hreg x' h1)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    refine ⟨Ideal.Quotient.mk J r, ?_⟩
    rw [← eval2_eq_upper_half, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add, map_mul, mul_comm]

theorem quotient_is_integrally_closed_reduction_valuation_roth_3 : eventually_holds_on_valuation_subrings fun V => IsIntegrallyClosed (MvPolynomial S.ι (residue_field_of_valuation_subring_reduction_valuation_roth V) ⧸ reduction_ideal S V) := by
  classical
  obtain ⟨θ, f, N, e, hch, -⟩ := elim_2 S 0
  have hf : f ∉ S.I := hch.ne
  obtain ⟨g, h_cutoff_estimate, hg⟩ := jacobian_nonvanishing_element_exists S.togeometric_setup_reduction_valuation_roth hf
  have hcol := ideal_membership_from_divisibility S.togeometric_setup_reduction_valuation_roth hf hg
  obtain ⟨valuation_subring_integral, valuation_subring_integral_2, h_mem_span_8⟩ := Submodule.mem_span_finite_of_mem_span h_cutoff_estimate
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp h_mem_span_8
  have log_lower_bound : ∀ t : valuation_subring_integral, ∃ (u : Fin S.n → S.R) (θ : S.R) (N : ℕ), noether_normalization_data S.I u θ (t : S.R) N := fun t => valuation_subring_integral_2 t.2
  choose u θ' N' h_second_component_8 using log_lower_bound
  obtain ⟨m, hm, H⟩ := ((((((ideal_is_prime_reduction_valuation_roth_2 S).ramsey_and (nonzero_reduction_and_nonzero_mod_ideal hf)).ramsey_and (noether_normalization_data.valuation_reduced_set hch)).ramsey_and
    (eventually_holds_on_valuation_subrings.all fun t : valuation_subring_integral => noether_normalization_data.valuation_reduced_set (h_second_component_8 t))).ramsey_and (eventually_holds_on_valuation_subrings.all fun t : valuation_subring_integral => eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds (c t))).ramsey_and
    (eventually_holds_on_valuation_subrings.all fun t : valuation_subring_integral => eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds (t : S.R))).ramsey_and
    ((regular_element_preserved_by_reduction (J := S.I ⊔ Ideal.span {f}) (g := g) fun a ha => hcol a ha).ramsey_and (reduce_adjoin_eq_adjoin_reduce S.I f))
  refine ⟨m, hm, fun p hp pm_intertwining_2 V hV => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨hprime, -, h_f_property⟩, h_intertwining_3⟩, pm_intertwining⟩, hvc⟩, hvt⟩, hreg, hsup⟩ := H p hp pm_intertwining_2 V hV
  rw [valuation_subring_integral_closure_eq] at hprime ⊢
  have linear_dep_witness : reduce_polynomial V g = ∑ t ∈ valuation_subring_integral, reduce_polynomial V (c t) * reduce_polynomial V t := by
    rw [← hc]
    simp only [smul_eq_mul]
    exact finite_sum_product V valuation_subring_integral c id (fun t ht => hvc ⟨t, ht⟩) (fun t ht => hvt ⟨t, ht⟩)
  refine integrally_closed_under_jacobian_condition (ideal_span_over_valuation_subring V S.I) h_f_property ⟨_, _, _, _, h_intertwining_3⟩ valuation_subring_integral (fun t => reduce_polynomial V (c t)) (fun t => reduce_polynomial V t)
    (fun t ht => ⟨_, _, _, _, pm_intertwining ⟨t, ht⟩⟩) linear_dep_witness ?_
  rw [← hsup]
  exact hreg
theorem of_variable_reduction_valuation_roth {ι : Type} (V : ValuationSubring dual_algebraic_closure_Q) (i : ι) :
    reduce_polynomial V (X i : MvPolynomial ι dual_algebraic_closure_Q) = X i := by
  classical
  have h1 : reduce_coeff V 1 = 1 := by
    unfold reduce_coeff
    split_ifs with h
    exacts [map_one (IsLocalRing.residue V), absurd V.one_mem h]
  unfold reduce_polynomial
  simp only [support_X, Finset.sum_singleton, coeff_X, ↓reduceIte, h1]
  rfl
theorem property_holds_for_all_h : eventually_holds_on_valuation_subrings fun V => ∀ h : reduction_data_reduction_valuation_roth S V, (reduced_formal_scheme S V h).chain_and_tails_property := by
  obtain ⟨θ, Δ, N, e, hc, -⟩ := elim_2 (k := dual_algebraic_closure_Q) S 0
  obtain ⟨m, hm, cubic_diophantine_bound_for_helper_fn⟩ := (noether_normalization_data.valuation_reduced_set hc).ramsey_and (eventually_holds_on_valuation_subrings.sigma_tendsto_at_top (N * S.d ^ S.n))
  refine ⟨m, hm, fun p hp pm_intertwining_2 V hV hg => ?_⟩
  obtain ⟨hC, hB⟩ := cubic_diophantine_bound_for_helper_fn p hp pm_intertwining_2 V hV
  intro q hq zero_character_bounded_denominator Ω _ _ (y : S.ι → Ω) hy
  have h_nilpotent_3 := (hC.height_one_spectrum_conductor (Ω := Ω) (y := y) hy).1
  have h_sum_elim_eq : (fun a : Fin S.n => aeval y (reduce_polynomial V ((bind₁ S.F)^[0] (X (Sum.inl a) : MvPolynomial S.ι dual_algebraic_closure_Q)))) =
      fun a => y (Sum.inl a) := by
    funext a
    rw [Function.iterate_zero, id, of_variable_reduction_valuation_roth, aeval_X]
  rw [h_sum_elim_eq] at h_nilpotent_3
  change (IntermediateField.adjoin (residue_field_of_valuation_subring_reduction_valuation_roth V) (Set.range fun i => y (Sum.inl i))).relfinrank
    (IntermediateField.adjoin (residue_field_of_valuation_subring_reduction_valuation_roth V) (Set.range y)) * S.d ^ S.n < q
  rw [h_nilpotent_3]
  exact hB q hq zero_character_bounded_denominator
theorem coeff_reduction_commutes_with_map {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q) (m : σ →₀ ℕ) :
    (reduce_polynomial V P).coeff m = reduce_coeff V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [mem_support_iff, not_not] at hm
    rw [hm]
    unfold reduce_coeff
    simp only [zero_mem, dite_true]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem map_reduce_eq_residue_map {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial σ V) :
    reduce_polynomial V (map (algebraMap V dual_algebraic_closure_Q) P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [coeff_reduction_commutes_with_map, coeff_map, coeff_map]
  have hm : algebraMap V dual_algebraic_closure_Q (P.coeff m) ∈ V := (P.coeff m).2
  simp only [reduce_coeff, hm, dite_true]
  rfl

theorem exists_lift_of_integral {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q) (h : coeffs_in_valuation_subring V P) :
    ∃ P' : MvPolynomial σ V, map (algebraMap V dual_algebraic_closure_Q) P' = P := by
  have : P ∈ Set.range (map (σ := σ) (algebraMap V dual_algebraic_closure_Q)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, mem_coeffs_iff] at hc
    obtain ⟨n, -, rfl⟩ := hc
    exact ⟨⟨_, h n⟩, rfl⟩
  exact this

theorem jacobian_determinant_condition.valuation_reduced_set {δ J} (h : jacobian_determinant_condition S.togeometric_setup_reduction_valuation_roth δ J) : eventually_holds_on_valuation_subrings fun V => coeffs_in_valuation_subring V δ ∧ coeffs_in_valuation_subring V J ∧
    ∀ h' : reduction_data_reduction_valuation_roth S V, jacobian_determinant_condition (reduced_formal_scheme S V h') (reduce_polynomial V δ) (reduce_polynomial V J) := by
  obtain ⟨hδ, left_kernel_of_one_minus_eps, N, r, g, c, h_commute_4, hg, hc⟩ := h
  have h1 := nonzero_reduction_and_nonzero_mod_ideal (J := S.I) hδ
  have h2 := nonzero_reduction_and_nonzero_mod_ideal (J := S.I) left_kernel_of_one_minus_eps
  have h3 := eventually_holds_on_valuation_subrings.all fun a => eventually_holds_on_valuation_subrings.all fun b => eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds (N a b)
  have h4 := eventually_holds_on_valuation_subrings.all fun s => eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds (g s)
  have h5 := eventually_holds_on_valuation_subrings.all fun b => eventually_holds_on_valuation_subrings.all fun s => eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds (c b s)
  have reduction_coordinate_height_dichotomy := eventually_holds_on_valuation_subrings.all fun i => eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds (S.F i)
  obtain ⟨m, hm, hq⟩ := ((((h1.ramsey_and h2).ramsey_and h3).ramsey_and h4).ramsey_and h5).ramsey_and reduction_coordinate_height_dichotomy
  refine ⟨m, hm, fun p hp pm_intertwining_2 V hV => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨first_component_pair, h_neg_ones_matrix⟩, transpose_J_identity, neg_ones_matrix⟩, infinite_place_nat_eq_id⟩, injective_power_product_identity⟩, pi_coding⟩, fiber_measure_def⟩ := hq p hp pm_intertwining_2 V hV
  refine ⟨first_component_pair, transpose_J_identity, fun h' => ⟨h_neg_ones_matrix, neg_ones_matrix, ?_⟩⟩
  obtain ⟨δ', rfl⟩ := exists_lift_of_integral V _ first_component_pair
  choose N' hN' using fun a b => exists_lift_of_integral V (N a b) (infinite_place_nat_eq_id a b)
  choose g' hg' using fun s => exists_lift_of_integral V (g s) (injective_power_product_identity s)
  choose c' hc' using fun b s => exists_lift_of_integral V (c b s) (pi_coding b s)
  choose F' hF' using fun i => exists_lift_of_integral V (S.F i) (fiber_measure_def i)
  have denominator_bound_bound_expression_positivity : N = (Matrix.of N').map (map (algebraMap V dual_algebraic_closure_Q)) := by
    funext a b
    exact (hN' a b).symm
  have eg : g = fun s => map (algebraMap V dual_algebraic_closure_Q) (g' s) := funext fun s => (hg' s).symm
  have eval_map_algebraMap_commutes_congruence_valuation_properties : c = fun b s => map (algebraMap V dual_algebraic_closure_Q) (c' b s) := funext fun b => funext fun s => (hc' b s).symm
  subst denominator_bound_bound_expression_positivity eg eval_map_algebraMap_commutes_congruence_valuation_properties h_commute_4
  refine ⟨(Matrix.of N').map (map (IsLocalRing.residue V)), r, fun s => map (IsLocalRing.residue V) (g' s),
    fun b s => map (IsLocalRing.residue V) (c' b s), ?_, ?_, ?_⟩
  · rw [show ((Matrix.of N').map (map (algebraMap V dual_algebraic_closure_Q))).det = map (algebraMap V dual_algebraic_closure_Q) (Matrix.of N').det from
      (RingHom.map_det _ _).symm]
    exact (map_reduce_eq_residue_map V _).trans (RingHom.map_det _ _)
  · intro s
    have hx : reduce_polynomial V (map (algebraMap V dual_algebraic_closure_Q) (g' s)) ∈ reduction_ideal S V := Ideal.subset_span ⟨_, ⟨hg s, injective_power_product_identity s⟩, rfl⟩
    rw [map_reduce_eq_residue_map] at hx
    exact hx
  · intro b₀ i₀
    obtain ⟨b, rfl⟩ : ∃ b : Fin S.n, b = b₀ := ⟨b₀, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i : S.ι, i = i₀ := ⟨i₀, rfl⟩
    have key := hc b i
    set E' : MvPolynomial S.ι V := δ' * pderiv i (F' (.inl b)) - Sum.elim (fun a => N' a b) (fun _ => 0) i -
      ∑ s, c' b s * pderiv i (g' s) with h_k_exists_2
    have hmem : map (algebraMap V dual_algebraic_closure_Q) E' ∈ S.I := by
      convert key using 1
      rcases i with a | j <;> simp [E', pderiv_map, ← hF']
    have pair_in_set : reduce_polynomial V (map (algebraMap V dual_algebraic_closure_Q) E') ∈ reduction_ideal S V :=
      Ideal.subset_span ⟨_, ⟨hmem, fun m => by rw [coeff_map]; exact SetLike.coe_mem _⟩, rfl⟩
    rw [map_reduce_eq_residue_map] at pair_in_set
    have e1 : reduce_polynomial V (map (algebraMap V dual_algebraic_closure_Q) δ') = map (IsLocalRing.residue V) δ' := map_reduce_eq_residue_map V δ'
    have e2 : filtration_structure_valuation_eval_degree_root_set S V (.inl b) = map (IsLocalRing.residue V) (F' (.inl b)) := by
      rw [filtration_structure_valuation_eval_degree_root_set, ← hF' (.inl b)]
      exact map_reduce_eq_residue_map V _
    show reduce_polynomial V (map (algebraMap V dual_algebraic_closure_Q) δ') * pderiv i (filtration_structure_valuation_eval_degree_root_set S V (.inl b)) -
      Sum.elim (fun a => ((Matrix.of N').map (map (IsLocalRing.residue V))) a b) (fun _ => 0) i -
      ∑ s, map (IsLocalRing.residue V) (c' b s) * pderiv i (map (IsLocalRing.residue V) (g' s)) ∈ reduction_ideal S V
    rw [e1, e2]
    convert pair_in_set using 1
    rcases i with a | j <;> simp [E', pderiv_map]
theorem valuation_bound_aeval_total_degree {σ Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap dual_algebraic_closure_Q Ω c ∈ W) (P : MvPolynomial σ dual_algebraic_closure_Q) (hP : coeffs_in_valuation_subring V P) (y : σ → Ω) (μ : W.ValueGroup)
    (hμ : 1 ≤ μ) (hy : ∀ i, W.valuation (y i) ≤ μ) : W.valuation (aeval y P) ≤ μ ^ P.totalDegree := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun s hs => ?_
  rw [Valuation.map_mul]
  have h1 : W.valuation (algebraMap dual_algebraic_closure_Q Ω (P.coeff s)) ≤ 1 :=
    (W.valuation_le_one_iff _).2 (hVW _ (hP s))
  have h2 : W.valuation (∏ i ∈ s.support, y i ^ s i) ≤ μ ^ P.totalDegree := by
    rw [map_prod]
    calc ∏ i ∈ s.support, W.valuation (y i ^ s i) ≤ ∏ i ∈ s.support, μ ^ s i := by
          refine Finset.prod_le_prod fun i _ => ?_
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hy i) _
      _ = μ ^ (∑ i ∈ s.support, s i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ μ ^ P.totalDegree := pow_le_pow_right₀ hμ (MvPolynomial.le_totalDegree hs)
  calc W.valuation (algebraMap dual_algebraic_closure_Q Ω (P.coeff s)) * W.valuation (∏ i ∈ s.support, y i ^ s i)
      ≤ 1 * μ ^ P.totalDegree := mul_le_mul' h1 h2
    _ = μ ^ P.totalDegree := one_mul _

theorem aeval_mem_valuation_subring_reduction_valuation_roth {σ Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap dual_algebraic_closure_Q Ω c ∈ W) (P : MvPolynomial σ dual_algebraic_closure_Q) (hP : coeffs_in_valuation_subring V P) (y : σ → Ω) (hy : ∀ i, y i ∈ W) :
    aeval y P ∈ W := by
  rw [← W.valuation_le_one_iff]
  have := valuation_bound_aeval_total_degree V W hVW P hP y 1 le_rfl (fun i => (W.valuation_le_one_iff _).2 (hy i))
  simpa using this

theorem integral_dependence_valuation_bound {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap dual_algebraic_closure_Q Ω c ∈ W) (y : S.ι → Ω) (hy : S.is_pull_family y) (j : Fin S.M) (e : ℕ)
    (a : ℕ → MvPolynomial (Fin S.n) dual_algebraic_closure_Q) (ha : ∀ k, (a k).IsHomogeneous k) (hav : ∀ k ≤ e, coeffs_in_valuation_subring V (a k))
    (hrel : (X (Sum.inr j) : MvPolynomial S.ι dual_algebraic_closure_Q) ^ e +
      ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι dual_algebraic_closure_Q) ^ l ∈ S.I)
    (μ : W.ValueGroup) (hμ : 1 ≤ μ) (hb : ∀ i, W.valuation (y (Sum.inl i)) ≤ μ) : W.valuation (y (Sum.inr j)) ≤ μ := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  set x := y (Sum.inr j) with hx
  have hz : aeval y ((X (Sum.inr j) : MvPolynomial S.ι dual_algebraic_closure_Q) ^ e +
      ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι dual_algebraic_closure_Q) ^ l) = 0 := hy hrel
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_rename] at hz
  have hvx : 0 < W.valuation x := lt_of_le_of_lt zero_le hlt
  have hsum : W.valuation (∑ l ∈ Finset.range e, aeval (y ∘ Sum.inl) (a (e - l)) * x ^ l) < W.valuation (x ^ e) := by
    refine Valuation.map_sum_lt _ ?_ fun l hl => ?_
    · rw [map_pow]; exact pow_ne_zero _ hvx.ne'
    have hl' : l < e := Finset.mem_range.1 hl
    rw [map_mul, map_pow, map_pow]
    have hA : W.valuation (aeval (y ∘ Sum.inl) (a (e - l))) ≤ μ ^ (e - l) :=
      (valuation_bound_aeval_total_degree V W hVW (a (e - l)) (hav _ (Nat.sub_le _ _)) _ μ hμ fun i => hb i).trans
        (pow_le_pow_right₀ hμ (ha (e - l)).totalDegree_le)
    have hB : μ ^ (e - l) < W.valuation x ^ (e - l) := pow_lt_pow_left₀ hlt zero_le (by omega)
    calc W.valuation (aeval (y ∘ Sum.inl) (a (e - l))) * W.valuation x ^ l
        ≤ μ ^ (e - l) * W.valuation x ^ l := by gcongr
      _ < W.valuation x ^ (e - l) * W.valuation x ^ l := mul_lt_mul_of_pos_right hB (pow_pos hvx _)
      _ = W.valuation x ^ e := by rw [← pow_add, Nat.sub_add_cancel hl'.le]
  have := Valuation.map_add_eq_of_lt_left W.valuation hsum
  rw [hz, map_zero, map_pow] at this
  exact (pow_ne_zero _ hvx.ne') this.symm

theorem exists_higher_valuation_under_integral_dependence {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap dual_algebraic_closure_Q Ω c ∈ W)
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) dual_algebraic_closure_Q), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, coeffs_in_valuation_subring V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι dual_algebraic_closure_Q) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι dual_algebraic_closure_Q) ^ l ∈ S.I)
    (h_ideal_membership_3 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι dual_algebraic_closure_Q,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, coeffs_in_valuation_subring V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι dual_algebraic_closure_Q) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I)
    (y : S.ι → Ω) (hy : S.is_pull_family y) (h1 : ∃ a, 1 < W.valuation (y (Sum.inl a))) :
    ∃ b, 1 < W.valuation (S.ack_le_add_iter y (Sum.inl b)) := by
  obtain ⟨a0, ha0⟩ := h1
  have : Nonempty (Fin S.n) := ⟨a0⟩
  obtain ⟨a1, imaginary_part_inequality⟩ := Finite.exists_max fun a => W.valuation (y (Sum.inl a))
  set μ := W.valuation (y (Sum.inl a1)) with h_mu_def_2
  have hμ1 : 1 < μ := lt_of_lt_of_le ha0 (imaginary_part_inequality a0)
  have cubic_diophantine_bound_for_helper_fn : ∀ i : S.ι, W.valuation (y i) ≤ μ := by
    intro i
    rcases i with i | j
    · exact imaginary_part_inequality i
    · obtain ⟨e, a, ha, hav, hrel⟩ := hint j
      exact integral_dependence_valuation_bound S V W hVW y hy j e a ha hav hrel μ hμ1.le imaginary_part_inequality
  obtain ⟨N, term_rhlwzk, hc⟩ := h_ideal_membership_3
  obtain ⟨c, hch, h_s_c_ne_zero, hrel⟩ := hc a1
  by_contra hno
  have h_valuation_le : ∀ b, W.valuation (S.ack_le_add_iter y (Sum.inl b)) ≤ 1 := fun b => not_lt.1 fun hb => hno ⟨b, hb⟩
  have hz : aeval y ((X (Sum.inl a1) : MvPolynomial S.ι dual_algebraic_closure_Q) ^ N - ∑ j, c j * S.F (Sum.inl j)) = 0 := hy hrel
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X] at hz
  have heq : y (Sum.inl a1) ^ N = ∑ j, aeval y (c j) * aeval y (S.F (Sum.inl j)) := sub_eq_zero.1 hz
  have hle : W.valuation (∑ j, aeval y (c j) * aeval y (S.F (Sum.inl j))) ≤ μ ^ (N - S.d) := by
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul]
    have hA : W.valuation (aeval y (c j)) ≤ μ ^ (N - S.d) :=
      (valuation_bound_aeval_total_degree V W hVW (c j) (h_s_c_ne_zero j) y μ hμ1.le cubic_diophantine_bound_for_helper_fn).trans
        (pow_le_pow_right₀ hμ1.le (hch j).totalDegree_le)
    have hB : W.valuation (aeval y (S.F (Sum.inl j))) ≤ 1 := h_valuation_le j
    calc W.valuation (aeval y (c j)) * W.valuation (aeval y (S.F (Sum.inl j))) ≤ μ ^ (N - S.d) * 1 := by gcongr
      _ = μ ^ (N - S.d) := mul_one _
  rw [← heq, map_pow] at hle
  have h2 := S.two_le
  have hlt : μ ^ (N - S.d) < μ ^ N := pow_lt_pow_right₀ hμ1 (by omega)
  exact absurd hle (not_le.2 hlt)

theorem iterate_mem_implies_all_mem_valuation_subring {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap dual_algebraic_closure_Q Ω c ∈ W)
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) dual_algebraic_closure_Q), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, coeffs_in_valuation_subring V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι dual_algebraic_closure_Q) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι dual_algebraic_closure_Q) ^ l ∈ S.I)
    (h_ideal_membership_3 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι dual_algebraic_closure_Q,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, coeffs_in_valuation_subring V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι dual_algebraic_closure_Q) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I)
    (w : S.ι → Ω) (hw : S.is_pull_family w) (l : ℕ) (ht : ∀ a, S.ack_le_add_iter^[l] w (Sum.inl a) ∈ W) : ∀ i, w i ∈ W := by
  have key : ∀ (m : ℕ) (y : S.ι → Ω), S.is_pull_family y → (∃ a, 1 < W.valuation (y (Sum.inl a))) →
      ∃ b, 1 < W.valuation (S.ack_le_add_iter^[m] y (Sum.inl b)) := by
    intro m
    induction m with
    | zero => intro y _ h; simpa using h
    | succ m ih =>
      intro y hy h
      rw [Function.iterate_succ_apply]
      exact ih _ (geometric_setup_reduction_valuation_roth.is_pull_family.ack_le_add_iter hy) (exists_higher_valuation_under_integral_dependence S V W hVW hint h_ideal_membership_3 y hy h)
  have hinl : ∀ a, W.valuation (w (Sum.inl a)) ≤ 1 := by
    intro a
    by_contra ha
    obtain ⟨b, hb⟩ := key l w hw ⟨a, not_le.1 ha⟩
    exact absurd ((W.valuation_le_one_iff _).2 (ht b)) (not_le.2 hb)
  intro i
  rw [← W.valuation_le_one_iff]
  rcases i with i | j
  · exact hinl i
  · obtain ⟨e, a, ha, hav, hrel⟩ := hint j
    exact integral_dependence_valuation_bound S V W hVW w hw j e a ha hav hrel 1 le_rfl hinl


theorem algebraically_independent_implies_transcendental {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (T : geometric_setup_reduction_valuation_roth k) (z : T.ι → Ω) (hz : T.is_pull_family z)
    (hi : ∀ Q : MvPolynomial (Fin T.n) k, aeval (fun a => z (Sum.inl a)) Q = 0 → Q = 0) : T.span_relation_weighted_sum_generators z := by
  have := T.prime
  let _ : Algebra (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) :=
    ((Ideal.Quotient.mk T.I).comp (rename Sum.inl : MvPolynomial (Fin T.n) k →ₐ[k] MvPolynomial T.ι k).toRingHom).toAlgebra
  have hA : ∀ Q : MvPolynomial (Fin T.n) k, algebraMap (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) Q =
      Ideal.Quotient.mk T.I (rename Sum.inl Q) := fun Q => by
    rw [RingHom.algebraMap_toAlgebra]; rfl
  have : Algebra.IsIntegral (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) := by
    constructor
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction P using MvPolynomial.induction_on with
    | C c =>
      have h : Ideal.Quotient.mk T.I (C c) = algebraMap (MvPolynomial (Fin T.n) k) _ (C c) := by
        rw [hA, rename_C]
      rw [h]; exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]; refine hp.mul ?_
      rcases i with a | j
      · have h : Ideal.Quotient.mk T.I (X (Sum.inl a)) = algebraMap (MvPolynomial (Fin T.n) k) _ (X a) := by
          rw [hA, rename_X]
        rw [h]; exact isIntegral_algebraMap
      · obtain ⟨χ, hm, hχ⟩ := T.integral j
        refine ⟨χ, hm, ?_⟩
        have h := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin T.n) k →ₐ[k] MvPolynomial T.ι k).toRingHom
          (Ideal.Quotient.mk T.I) (X (Sum.inr j))
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hχ] at h
        rw [RingHom.algebraMap_toAlgebra]
        exact h.symm
  let f : (MvPolynomial T.ι k ⧸ T.I) →+* Ω := Ideal.Quotient.lift T.I (aeval z : MvPolynomial T.ι k →ₐ[k] Ω).toRingHom
    (fun a ha => (RingHom.mem_ker).1 (hz ha))
  have hf : ∀ P, f (Ideal.Quotient.mk T.I P) = aeval z P := fun P => by
    simp only [f, Ideal.Quotient.lift_mk]; rfl
  have left_kernel_of_one_minus_eps : RingHom.ker f = ⊥ := by
    apply Ideal.eq_bot_of_under_eq_bot (R := MvPolynomial (Fin T.n) k)
    rw [eq_bot_iff]
    intro Q hQ
    have hQ' : f (algebraMap (MvPolynomial (Fin T.n) k) _ Q) = 0 := (RingHom.mem_ker).1 hQ
    rw [hA, hf, aeval_rename] at hQ'
    exact (Ideal.mem_bot).2 (hi Q hQ')
  refine le_antisymm (fun P hP => ?_) hz
  have h0 : f (Ideal.Quotient.mk T.I P) = 0 := by rw [hf]; exact (RingHom.mem_ker).1 hP
  have h1 : Ideal.Quotient.mk T.I P ∈ RingHom.ker f := (RingHom.mem_ker).2 h0
  rw [left_kernel_of_one_minus_eps, Ideal.mem_bot] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1


theorem reduction_of_zero_is_zero (V : ValuationSubring dual_algebraic_closure_Q) : reduce_coeff V 0 = 0 := by
  unfold reduce_coeff
  split_ifs with h
  · exact map_zero _
  · rfl

theorem reduction_of_constant_is_residue (V : ValuationSubring dual_algebraic_closure_Q) (c : V) : reduce_coeff V (c : dual_algebraic_closure_Q) = IsLocalRing.residue V c := by
  unfold reduce_coeff
  split_ifs with h
  · rfl
  · exact absurd c.2 h

theorem eq_residue_on_subring {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (x : W) :
    residue_field_map_reduction_valuation_roth W (x : Ω) = IsLocalRing.residue W x := by
  unfold residue_field_map_reduction_valuation_roth
  split_ifs with h
  · rfl
  · exact absurd x.2 h

theorem zero_iff_valuation_lt_one {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (x : Ω) (hx : x ∈ W) :
    residue_field_map_reduction_valuation_roth W x = 0 ↔ W.valuation x < 1 := by
  rw [show x = ((⟨x, hx⟩ : W) : Ω) from rfl, eq_residue_on_subring, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]

theorem coeff_reduce_eq_reduce_coeff {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q) (m : σ →₀ ℕ) :
    (reduce_polynomial V P).coeff m = reduce_coeff V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, reduction_of_zero_is_zero]

theorem exists_integral_lift_of_reduced {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (Q : MvPolynomial σ (residue_field_of_valuation_subring_reduction_valuation_roth V)) :
    ∃ P : MvPolynomial σ dual_algebraic_closure_Q, coeffs_in_valuation_subring V P ∧ reduce_polynomial V P = Q := by
  classical
  have hs : ∀ r : residue_field_of_valuation_subring_reduction_valuation_roth V, ∃ c : V, IsLocalRing.residue V c = r := fun r => IsLocalRing.residue_surjective r
  choose L hL using hs
  refine ⟨∑ m ∈ Q.support, monomial m ((L (Q.coeff m) : V) : dual_algebraic_closure_Q), ?_, ?_⟩
  · intro m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact (L _).2
    · exact V.zero_mem
  · ext m
    rw [coeff_reduce_eq_reduce_coeff, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rw [reduction_of_constant_is_residue, hL]
    · rw [reduction_of_zero_is_zero]
      exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem eval2_map_reduces_to_aeval {σ Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (V : ValuationSubring dual_algebraic_closure_Q) (W : ValuationSubring Ω)
    (φ : residue_field_of_valuation_subring_reduction_valuation_roth V →+* IsLocalRing.ResidueField W)
    (hφ : ∀ c ∈ V, algebraMap dual_algebraic_closure_Q Ω c ∈ W ∧ φ (reduce_coeff V c) = residue_field_map_reduction_valuation_roth W (algebraMap dual_algebraic_closure_Q Ω c))
    (P : MvPolynomial σ dual_algebraic_closure_Q) (hP : coeffs_in_valuation_subring V P) (y : σ → Ω) (hy : ∀ i, y i ∈ W) :
    eval₂ φ (fun i => residue_field_map_reduction_valuation_roth W (y i)) (reduce_polynomial V P) = residue_field_map_reduction_valuation_roth W (aeval y P) := by
  classical
  have hx : aeval y P = ((∑ m ∈ P.support, (⟨algebraMap dual_algebraic_closure_Q Ω (P.coeff m), (hφ _ (hP m)).1⟩ : W) *
      ∏ i ∈ m.support, (⟨y i, hy i⟩ : W) ^ m i : W) : Ω) := by
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
    push_cast
    rfl
  rw [hx, eq_residue_on_subring]
  unfold reduce_polynomial
  rw [map_sum, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval₂_monomial, map_mul, map_prod]
  congr 1
  · exact (hφ _ (hP m)).2.trans (eq_residue_on_subring W ⟨_, (hφ _ (hP m)).1⟩)
  · unfold Finsupp.prod
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    exact congrArg (· ^ m i) (eq_residue_on_subring W ⟨y i, hy i⟩)
theorem valuation_convergence_criterion (V : ValuationSubring dual_algebraic_closure_Q) (h : reduction_data_reduction_valuation_roth S V) {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω]
    (W : ValuationSubring Ω) (w : S.ι → Ω) (l : ℕ) (hw : S.is_pull_family w)
    (hG : valuation_subring_extension_property_reduction_valuation_roth V W (fun a => S.ack_le_add_iter^[l] w (.inl a)))
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) dual_algebraic_closure_Q), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, coeffs_in_valuation_subring V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι dual_algebraic_closure_Q) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι dual_algebraic_closure_Q) ^ l ∈ S.I)
    (h_ideal_membership_3 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι dual_algebraic_closure_Q,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, coeffs_in_valuation_subring V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι dual_algebraic_closure_Q) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I) :
    valuation_point_condition S V W w := by
  classical
  have := residue_field_is_alg_closed_reduction_valuation_roth V
  have hC : ∀ c ∈ V, algebraMap dual_algebraic_closure_Q Ω c ∈ W ∧ (W.valuation (algebraMap dual_algebraic_closure_Q Ω c) < 1 ↔ reduce_coeff V c = 0) := by
    intro c hc
    have tendsto_v : coeffs_in_valuation_subring V (C c : MvPolynomial (Fin S.n) dual_algebraic_closure_Q) := by
      intro m
      rw [coeff_C]
      split_ifs
      · exact hc
      · exact V.zero_mem
    obtain ⟨h1, h2⟩ := hG _ tendsto_v
    rw [aeval_C] at h1 h2
    refine ⟨h1, h2.trans ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · have := congrArg (fun Q => Q.coeff 0) h0
      simpa [coeff_reduce_eq_reduce_coeff] using this
    · ext m
      rw [coeff_reduce_eq_reduce_coeff, coeff_C]
      split_ifs
      · simp [h0]
      · simp [reduction_of_zero_is_zero]
  have hVW : ∀ c ∈ V, algebraMap dual_algebraic_closure_Q Ω c ∈ W := fun c hc => (hC c hc).1
  have hz_2 : ∀ i, w i ∈ W := by
    refine iterate_mem_implies_all_mem_valuation_subring S V W hVW hint h_ideal_membership_3 w hw l fun a => ?_
    have tendsto_v : coeffs_in_valuation_subring V (X a : MvPolynomial (Fin S.n) dual_algebraic_closure_Q) := by
      intro m
      rw [show (X a : MvPolynomial (Fin S.n) dual_algebraic_closure_Q) = monomial (Finsupp.single a 1) 1 from rfl, coeff_monomial]
      split_ifs
      · exact V.one_mem
      · exact V.zero_mem
    simpa using (hG _ tendsto_v).1
  let h_finset_exists : V →+* W := ((algebraMap dual_algebraic_closure_Q Ω).comp V.subtype).codRestrict W fun c => hVW c c.2
  let φ : residue_field_of_valuation_subring_reduction_valuation_roth V →+* IsLocalRing.ResidueField W :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal V) ((IsLocalRing.residue W).comp h_finset_exists) fun c hc => by
      rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      refine ((hC c c.2).2).2 ?_
      rw [reduction_of_constant_is_residue, IsLocalRing.residue_eq_zero_iff]
      exact hc
  have hφ : ∀ c ∈ V, algebraMap dual_algebraic_closure_Q Ω c ∈ W ∧ φ (reduce_coeff V c) = residue_field_map_reduction_valuation_roth W (algebraMap dual_algebraic_closure_Q Ω c) := by
    intro c hc
    refine ⟨hVW c hc, ?_⟩
    rw [show c = ((⟨c, hc⟩ : V) : dual_algebraic_closure_Q) from rfl, reduction_of_constant_is_residue]
    rw [show algebraMap dual_algebraic_closure_Q Ω ((⟨c, hc⟩ : V) : dual_algebraic_closure_Q) = ((h_finset_exists ⟨c, hc⟩ : W) : Ω) from rfl, eq_residue_on_subring]
    rfl
  let _ : Algebra (residue_field_of_valuation_subring_reduction_valuation_roth V) (IsLocalRing.ResidueField W) := φ.toAlgebra
  have bounded_degree_property_approximation_growth_bounds : ∀ {σ : Type} (P : MvPolynomial σ dual_algebraic_closure_Q), coeffs_in_valuation_subring V P → ∀ y : σ → Ω, (∀ i, y i ∈ W) →
      aeval (fun i => residue_field_map_reduction_valuation_roth W (y i)) (reduce_polynomial V P) = residue_field_map_reduction_valuation_roth W (aeval y P) := by
    intro σ P hP y hy
    rw [aeval_def, RingHom.algebraMap_toAlgebra]
    exact eval2_map_reduces_to_aeval V W φ hφ P hP y hy
  have iterates_in_w : ∀ j i, S.ack_le_add_iter^[j] w i ∈ W := by
    intro j
    induction j with
    | zero => simpa using hz_2
    | succ j ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact aeval_mem_valuation_subring_reduction_valuation_roth V W hVW _ (h.coef i) _ ih
  let T := reduced_formal_scheme S V h
  let bound_n_H : T.ι → IsLocalRing.ResidueField W := fun i => residue_field_map_reduction_valuation_roth W (w i)
  have tower_growth_result : ∀ j, T.ack_le_add_iter^[j] bound_n_H = fun i => residue_field_map_reduction_valuation_roth W (S.ack_le_add_iter^[j] w i) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      funext i
      exact bounded_degree_property_approximation_growth_bounds (S.F i) (h.coef i) _ (iterates_in_w j)
  have h_main_implication_4 : T.is_pull_family bound_n_H := by
    show reduction_ideal S V ≤ witt_ideal (residue_field_of_valuation_subring_reduction_valuation_roth V) bound_n_H
    refine Ideal.span_le.2 ?_
    rintro _ ⟨Q, ⟨weighted_sum_def, term_kwcipx⟩, rfl⟩
    show aeval (fun i => residue_field_map_reduction_valuation_roth W (w i)) (reduce_polynomial V Q) = 0
    rw [bounded_degree_property_approximation_growth_bounds Q term_kwcipx w hz_2, (RingHom.mem_ker).1 (hw weighted_sum_def)]
    exact (zero_iff_valuation_lt_one W 0 W.zero_mem).2 (by simp)
  have h_is_pull_family_4 : ∀ j, T.is_pull_family (T.ack_le_add_iter^[j] bound_n_H) := by
    intro j
    induction j with
    | zero => exact h_main_implication_4
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact geometric_setup_reduction_valuation_roth.is_pull_family.ack_le_add_iter ih
  have h_last_component_6 : T.span_relation_weighted_sum_generators (T.ack_le_add_iter^[l] bound_n_H) := by
    refine algebraically_independent_implies_transcendental T _ (h_is_pull_family_4 l) fun Q hQ => ?_
    obtain ⟨P, prime_lift, rfl⟩ := exists_integral_lift_of_reduced V Q
    refine ((hG P prime_lift).2).1 ?_
    have hz := bounded_degree_property_approximation_growth_bounds P prime_lift (fun a => S.ack_le_add_iter^[l] w (.inl a)) fun a => iterates_in_w l _
    rw [tower_growth_result l] at hQ
    exact (zero_iff_valuation_lt_one W _ (aeval_mem_valuation_subring_reduction_valuation_roth V W hVW P prime_lift _ fun a => iterates_in_w l _)).1 (hz.symm.trans hQ)
  have symplectic_faithful : T.span_relation_weighted_sum_generators bound_n_H := by
    have key : ∀ j (y : T.ι → IsLocalRing.ResidueField W), T.is_pull_family y → T.span_relation_weighted_sum_generators (T.ack_le_add_iter^[j] y) → T.span_relation_weighted_sum_generators y := by
      intro j
      induction j with
      | zero => intro y _ hy; exact hy
      | succ j ih =>
        intro y hy hg
        rw [Function.iterate_succ_apply] at hg
        exact (geometric_setup_reduction_valuation_roth.algebraic_independence_iff_after T hy).1 (ih _ (geometric_setup_reduction_valuation_roth.is_pull_family.ack_le_add_iter hy) hg)
    exact key l bound_n_H h_main_implication_4 h_last_component_6
  refine ⟨hz_2, fun P hP => ⟨fun hlt => ?_, fun hmem => ?_⟩⟩
  · have h0 : aeval (fun i => residue_field_map_reduction_valuation_roth W (w i)) (reduce_polynomial V P) = 0 := by
      rw [bounded_degree_property_approximation_growth_bounds P hP w hz_2]
      exact (zero_iff_valuation_lt_one W _ (aeval_mem_valuation_subring_reduction_valuation_roth V W hVW P hP w hz_2)).2 hlt
    have h1 : reduce_polynomial V P ∈ witt_ideal (residue_field_of_valuation_subring_reduction_valuation_roth V) bound_n_H := (RingHom.mem_ker).2 h0
    rw [symplectic_faithful] at h1
    exact h1
  · have h1 : aeval (fun i => residue_field_map_reduction_valuation_roth W (w i)) (reduce_polynomial V P) = 0 := (RingHom.mem_ker).1 (h_main_implication_4 hmem)
    rw [bounded_degree_property_approximation_growth_bounds P hP w hz_2] at h1
    exact (zero_iff_valuation_lt_one W _ (aeval_mem_valuation_subring_reduction_valuation_roth V W hVW P hP w hz_2)).1 h1

theorem valuation_convergence_unconditional : eventually_holds_on_valuation_subrings fun V => reduction_data_reduction_valuation_roth S V → ∀ (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (W : ValuationSubring Ω) (w : S.ι → Ω) (l : ℕ),
    S.is_pull_family w → valuation_subring_extension_property_reduction_valuation_roth V W (fun a => S.ack_le_add_iter^[l] w (.inl a)) → valuation_point_condition S V W w := by
  obtain ⟨_, h_structure_instance, h_third_component_12⟩ := structure_instance_hC S
  choose e a ha hrel using h_structure_instance
  obtain ⟨N, hN, hc⟩ := h_third_component_12
  choose c hch h_choice_8 using hc
  have h1 : eventually_holds_on_valuation_subrings fun V => ∀ j : Fin S.M, ∀ k : Fin (e j + 1), coeffs_in_valuation_subring V (a j k) :=
    eventually_holds_on_valuation_subrings.all (q := fun j V => ∀ k : Fin (e j + 1), coeffs_in_valuation_subring V (a j k)) fun j =>
      eventually_holds_on_valuation_subrings.all (q := fun (k : Fin (e j + 1)) V => coeffs_in_valuation_subring V (a j k)) fun k => eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds _
  have h2 : eventually_holds_on_valuation_subrings fun V => ∀ i : Fin S.n, ∀ j : Fin S.n, coeffs_in_valuation_subring V (c i j) :=
    eventually_holds_on_valuation_subrings.all (q := fun i V => ∀ j : Fin S.n, coeffs_in_valuation_subring V (c i j)) fun i =>
      eventually_holds_on_valuation_subrings.all (q := fun j V => coeffs_in_valuation_subring V (c i j)) fun j => eventually_holds_on_valuation_subrings.coeffs_in_subring_eventually_holds _
  obtain ⟨m, hm, hq⟩ := eventually_holds_on_valuation_subrings.ramsey_and h1 h2
  refine ⟨m, hm, fun p hp pm_intertwining_2 V hV cone_satisfaction Ω _ _ W w l hw hG => ?_⟩
  obtain ⟨hv1, global_presentation_existence_conjecture_trivial⟩ := hq p hp pm_intertwining_2 V hV
  exact valuation_convergence_criterion S V cone_satisfaction W w l hw hG
    (fun j => ⟨e j, a j, ha j, fun k hk => hv1 j ⟨k, by omega⟩, hrel j⟩)
    ⟨N, hN, fun i => ⟨c i, hch i, global_presentation_existence_conjecture_trivial i, h_choice_8 i⟩⟩
theorem valuation_subring_map_zero (V : ValuationSubring dual_algebraic_closure_Q) : reduce_coeff V 0 = 0 := by
  unfold reduce_coeff
  rw [dif_pos V.zero_mem]
  exact map_zero _

theorem valuation_subring_coeff_commutes {ι : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial ι dual_algebraic_closure_Q) (m : ι →₀ ℕ) :
    (reduce_polynomial V P).coeff m = reduce_coeff V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, valuation_subring_map_zero]

theorem valuation_subring_rename_commutes {σ τ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (f : σ → τ) (hf : Function.Injective f)
    (P : MvPolynomial σ dual_algebraic_closure_Q) : reduce_polynomial V (rename f P) = rename f (reduce_polynomial V P) ∧ (coeffs_in_valuation_subring V P → coeffs_in_valuation_subring V (rename f P)) := by
  have key : ∀ d : τ →₀ ℕ, (∃ u : σ →₀ ℕ, u.mapDomain f = d ∧ (rename f P).coeff d = P.coeff u ∧
      (rename f (reduce_polynomial V P)).coeff d = (reduce_polynomial V P).coeff u) ∨
      ((rename f P).coeff d = 0 ∧ (rename f (reduce_polynomial V P)).coeff d = 0) := by
    intro d
    by_cases h : ∃ u : σ →₀ ℕ, u.mapDomain f = d
    · obtain ⟨u, rfl⟩ := h
      exact Or.inl ⟨u, rfl, coeff_rename_mapDomain f hf P u, coeff_rename_mapDomain f hf _ u⟩
    · push Not at h
      exact Or.inr ⟨coeff_rename_eq_zero f P d (fun u hu => absurd hu (h u)),
        coeff_rename_eq_zero f _ d (fun u hu => absurd hu (h u))⟩
  refine ⟨?_, ?_⟩
  · ext d
    rw [valuation_subring_coeff_commutes]
    rcases key d with ⟨u, -, h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, valuation_subring_coeff_commutes]
    · rw [h1, h2, valuation_subring_map_zero]
  · intro hP d
    rcases key d with ⟨u, -, h1, -⟩ | ⟨h1, -⟩
    · rw [h1]; exact hP u
    · rw [h1]; exact V.zero_mem

theorem valuation_point_condition.valuation_convergence_implies_tendsto {S : graded_system dual_algebraic_closure_Q} {V} (h : reduction_data_reduction_valuation_roth S V) {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] {W : ValuationSubring Ω}
    (hW : ∀ c ∈ V, algebraMap dual_algebraic_closure_Q Ω c ∈ W) {w : S.ι → Ω} (hw : valuation_point_condition S V W w) : valuation_subring_extension_property_reduction_valuation_roth V W fun a => w (.inl a) := by
  intro P hP
  have he : aeval (fun a => w (.inl a)) P = aeval w (rename Sum.inl P) := by
    rw [aeval_rename]; rfl
  obtain ⟨hr, fatou_component⟩ := valuation_subring_rename_commutes V Sum.inl Sum.inl_injective P
  refine ⟨?_, ?_⟩
  · rw [aeval_def, eval₂_eq]
    exact sum_mem fun d _ => mul_mem (hW _ (hP d)) (prod_mem fun i _ => pow_mem (hw.1 _) _)
  · rw [he, hw.2 _ (fatou_component hP), hr]
    constructor
    · exact h.indep _
    · intro h0; rw [h0, map_zero]; exact (reduction_ideal S V).zero_mem
end
end reduction_valuation_roth
