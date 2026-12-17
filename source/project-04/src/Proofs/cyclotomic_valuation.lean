module
public import Proofs.torsion_bound_weierstrass
public import Proofs.modular_construction_holds
import all Proofs.sl2z_mod_p_eta_ratio
import Proofs.modular_approximation
import Proofs.power_series_subring_coeffs
import Proofs.power_series_multidiff
import Proofs.eisenstein_series_identities
import Proofs.eisenstein_j_invariant
import Proofs.j_invariant_surjectivity

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open UpperHalfPlane Matrix
open scoped NNReal MatrixGroups Manifold

private lemma integral_element_has_bounded_valuation {K : Subfield ℂ} {v' : Valuation K ℝ≥0} (x : K)
    (hx : IsIntegral (v'.integer.map K.subtype) (x : ℂ)) : v' x ≤ 1 := by
  obtain ⟨q, hqm, hq⟩ := hx
  let e := Subring.equivMapOfInjective v'.integer K.subtype K.subtype_injective
  have he : ∀ s, (((e.symm s : v'.integer) : K) : ℂ) = s := fun s => by
    conv_rhs => rw [← e.apply_symm_apply s]
    rfl
  refine (Valuation.integer.integers v').mem_of_integral ⟨q.map e.symm.toRingHom, hqm.map _, ?_⟩
  apply K.subtype_injective
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, ← hq]
  congr 1
  ext s
  exact he s

private lemma with_zero_mult_eq_one_imp_eq_one {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 :=
  le_antisymm ha (by
    calc 1 = a * b := h.symm
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hb zero_le
      _ = a := mul_one a)

private lemma valuation_of_naturals_bounded {K : Subfield ℂ} (v' : Valuation K ℝ≥0) (n : ℕ) :
    v' (n : K) ≤ 1 :=
  (Valuation.mem_integer_iff _ _).1 (natCast_mem _ n)

private lemma valuation_six_p_eq_one_factors {K : Subfield ℂ} {v' : Valuation K ℝ≥0} {p : ℕ}
    (h_not_in_ideal_3 : v' ((6 * p : ℕ) : K) = 1) : v' (2 : K) = 1 ∧ v' (p : K) = 1 := by
  have h2 : v' (2 : K) ≤ 1 := by simpa using valuation_of_naturals_bounded v' 2
  have h_positivity_bound : v' ((3 * p : ℕ) : K) ≤ 1 := valuation_of_naturals_bounded v' _
  have reduction_coordinate_height_dichotomy : v' (6 : K) ≤ 1 := by simpa using valuation_of_naturals_bounded v' 6
  refine ⟨with_zero_mult_eq_one_imp_eq_one h2 h_positivity_bound ?_,
    with_zero_mult_eq_one_imp_eq_one (valuation_of_naturals_bounded v' p) reduction_coordinate_height_dichotomy ?_⟩ <;>
  · rw [← map_mul, ← h_not_in_ideal_3]
    congr 1
    push_cast
    ring

private lemma valuation_le_one_implies_integral {K : Subfield ℂ} {v' : Valuation K ℝ≥0} (x : K) (hx : v' x ≤ 1) :
    (x : ℂ) ∈ v'.integer.map K.subtype :=
  ⟨x, hx, rfl⟩

private lemma cyclotomic_in_valuation_ring {p : ℕ} [Fact p.Prime] {K : Subfield ℂ}
    {v' : Valuation K ℝ≥0} (hcyc : ∀ x ∈ cyclotomic_subring p, x ∈ K) :
    cyclotomic_subring p ≤ v'.integer.map K.subtype := by
  refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
  have hz : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K := hcyc _ (Subring.subset_closure rfl)
  refine valuation_le_one_implies_integral ⟨_, hz⟩ ?_
  have house_pow_le_pow_house : (⟨_, hz⟩ : K) ^ p = 1 := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have h := congrArg v' house_pow_le_pow_house
  rw [map_pow, v'.map_one] at h
  exact ((pow_eq_one_iff_of_nonneg (by positivity) (Fact.out : p.Prime).ne_zero).1 h).le

private lemma eisenstein_series_zero_index_vanishes (k : Fin 3) (p : ℕ) (τ : ℍ) : scaled_weierstrass_triple k p 0 τ = 0 := by
  fin_cases k <;> simp [scaled_weierstrass_triple, weierstrass_p_at_lattice_point, combined_index_map, PeriodPair.weierstrassP_zero]

private lemma eisenstein_series_integral_over_subring {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : cyclotomic_subring p ≤ S) {ι : Type} [Fintype ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ)
    (M : ℕ) (hf : ∀ a, ∃ β : ℕ → ℂ, (∀ k, β k ∈ cyclotomic_subring p) ∧ qexp_weakly_holomorphic p M (f a) β)
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) (τ : ℍ) (hj : modular_j_invariant_ratio τ ∈ S) (a : ι) :
    IsIntegral S (f a τ) := by
  classical
  obtain ⟨H, hH⟩ := symmetric_function_factorization_holds (cyclotomic_subring p) ι p M f (Fact.out : p.Prime).pos hf hinv
  let φ : MvPolynomial (Option ι) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval fun o => Option.elim o Polynomial.X fun b => if b = a then 1 else 0
  let Q := MvPolynomial.map (Polynomial.eval₂RingHom (cyclotomic_subring p).subtype (modular_j_invariant_ratio τ)) H
  have hQ : φ Q = ∏ e ∈ Finset.univ.filter
      (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
      (Polynomial.X - Polynomial.C (f (e a) τ)) := by
    rw [show Q = _ from (hH τ).symm, map_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [φ, map_sub, map_sum, map_mul, MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
  have hcoeff : ∀ m, Q.coeff m ∈ S := by
    intro m
    rw [MvPolynomial.coeff_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    exact S.sum_mem fun i _ => S.mul_mem (hRS ((H.coeff m).coeff i).2) (S.pow_mem hj _)
  have hmem : φ Q ∈ Polynomial.lifts S.subtype := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Subsemiring.sum_mem _ fun d _ => Subsemiring.mul_mem _ ?_ ?_
    · exact ⟨Polynomial.C ⟨_, hcoeff d⟩, by simp⟩
    · refine Subsemiring.prod_mem _ fun o _ => Subsemiring.pow_mem _ ?_ _
      cases o with
      | none => exact Polynomial.X_mem_lifts _
      | some b =>
        by_cases hb : b = a
        · simp only [Option.elim, hb, ite_true]; exact Subsemiring.one_mem _
        · simp only [Option.elim, hb, ite_false]; exact Subsemiring.zero_mem _
  have h_nat_degree_bound_2 : (φ Q).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hmem h_nat_degree_bound_2
  refine ⟨q, hqm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map]
  change (q.map S.subtype).eval (f a τ) = 0
  rw [hq, hQ, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := 1) ?_ (by simp)
  simpa using ⟨1, fun b => one_smul _ b⟩

theorem eisenstein_value_valuation_le_one {p : ℕ} [Fact p.Prime] (K : Subfield ℂ) (v' : Valuation K ℝ≥0)
    (hcyc : ∀ x ∈ cyclotomic_subring p, x ∈ K) (h_not_in_ideal_3 : v' ((6 * p : ℕ) : K) = 1) (τ : ℍ)
    (hj : modular_j_invariant_ratio τ ∈ K) (index_bound : v' ⟨_, hj⟩ ≤ 1) (k : Fin 3) (a : Fin 2 → ZMod p)
    (ha : scaled_weierstrass_triple k p a τ ∈ K) : v' ⟨_, ha⟩ ≤ 1 := by
  classical
  let _ := sl2_zmod_p_action p
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p x.1 σ
  have exp_nilpotent_intertiner : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomic_subring p) ∧
      qexp_weakly_holomorphic p p (f x) β := by
    intro x
    by_cases hx : x.1 = 0
    · have e : f x = fun _ => 0 := funext fun σ => by simp [f, hx, eisenstein_series_zero_index_vanishes]
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
    · exact seven_theta_modular_properties_conjunction.2.2.1 k p x.1 hx
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    change (power_of_twelve_p k p : ℂ) *
      scaled_weierstrass_triple k p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1) (g • σ) = _
    rw [seven_theta_modular_properties_conjunction.2.1]
  have hI := eisenstein_series_integral_over_subring _ (cyclotomic_in_valuation_ring (v' := v') hcyc) f p exp_nilpotent_intertiner hinv
    τ (valuation_le_one_implies_integral ⟨_, hj⟩ index_bound) (a, a)
  have hm : v' ((power_of_twelve_p k p : ℕ) : K) = 1 := by
    have e : ((power_of_twelve_p k p : ℕ) : K) = (2 * ((6 * p : ℕ) : K)) ^ (k.val + 1) := by
      simp only [power_of_twelve_p]
      push_cast
      ring
    rw [e, map_pow, map_mul, (valuation_six_p_eq_one_factors h_not_in_ideal_3).1, h_not_in_ideal_3, one_mul, one_pow]
  have hle : v' (((power_of_twelve_p k p : ℕ) : K) * ⟨_, ha⟩) ≤ 1 :=
    integral_element_has_bounded_valuation _ (by simpa [f] using hI)
  rwa [map_mul, hm, one_mul] at hle

private lemma eisenstein_difference_twelve_power (p : ℕ) (a b : Fin 2 → ZMod p) (τ : ℍ) :
    (scaled_weierstrass_triple 0 p a τ - scaled_weierstrass_triple 0 p b τ) ^ 12 =
      modular_j_invariant_ratio τ ^ 4 * (modular_j_invariant_ratio τ - 1728) ^ 6 * eta_quotient_ratio p a b τ := by
  have hΔ := discriminant_nonzero_valuation_height_bounds_5_3 τ
  have hj : modular_j_invariant_ratio τ = eisenstein_g2_scaled τ ^ 3 / discriminant_j_invariant τ := (j_invariant_two_definitions_agree τ).symm
  have delta_def : discriminant_j_invariant τ = (eisenstein_g2_scaled τ ^ 3 - eisenstein_g3_scaled τ ^ 2) / 1728 := rfl
  have hj' : modular_j_invariant_ratio τ - 1728 = eisenstein_g3_scaled τ ^ 2 / discriminant_j_invariant τ := by
    rw [hj, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    rw [delta_def]
    ring
  rw [hj', hj]
  simp only [scaled_weierstrass_triple, eta_quotient_ratio]
  field_simp

private lemma p24_times_w_integral {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : cyclotomic_subring p ≤ S) {τ : ℍ} (hj : modular_j_invariant_ratio τ ∈ S) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    IsIntegral S ((p : ℂ) ^ 24 * eta_quotient_ratio p a b τ) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let _ := sl2_zmod_p_action p
  let good : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → Prop :=
    fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧ x.1 ≠ -x.2
  let f : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x σ => if good x then (p : ℂ) ^ 24 * eta_quotient_ratio p x.1 x.2 σ else 0
  have exp_nilpotent_intertiner : ∀ x, ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomic_subring p) ∧
      qexp_weakly_holomorphic p (2 * p) (f x) β := by
    intro x
    by_cases hx : good x
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
      obtain ⟨β, -, -, -, hβ, h_admissible_representability, -⟩ := power_series_pth_power_existence p x.1 x.2 h₁ h₂ h₃ h₄
      have e : f x = fun σ => (p : ℂ) ^ 24 * eta_quotient_ratio p x.1 x.2 σ :=
        funext fun σ => ite_eq_left (⟨h₁, h₂, h₃, h₄⟩)
      rw [e]
      exact ⟨fun n => PowerSeries.coeff n β, hβ, h_admissible_representability.mdiff_from hp, h_admissible_representability⟩
    · have e : f x = fun _ => 0 := funext fun σ => ite_eq_right hx
      rw [e]
      exact ⟨0, fun _ => zero_mem _, mdifferentiable_const, fun σ => by simp [hasSum_zero]⟩
  have cone_satisfaction : ∀ (g : SL(2, ℤ)) x, good (g • x) ↔ good x := by
    intro g x
    set G := g.1.map ((↑) : ℤ → ZMod p) with hG
    have hi : Function.Injective (G *ᵥ ·) := sl2_int_mulVec_injective p g
    have h0 : ∀ u, G *ᵥ u = 0 ↔ u = 0 := fun u =>
      ⟨fun h => hi (h.trans (mulVec_zero _).symm), fun h => by rw [h, mulVec_zero]⟩
    have h1 : ∀ u u', G *ᵥ u = G *ᵥ u' ↔ u = u' := fun u u' => hi.eq_iff
    have h2 : ∀ u u', G *ᵥ u = -(G *ᵥ u') ↔ u = -u' := fun u u' => by
      rw [← mulVec_neg]
      exact hi.eq_iff
    change good (G *ᵥ x.1, G *ᵥ x.2) ↔ _
    simp only [good, ne_eq, h0, h1, h2]
  have hinv : ∀ (g : SL(2, ℤ)) x σ, f (g • x) (g • σ) = f x σ := by
    intro g x σ
    by_cases hx : good x
    · simp only [f]
      rw [ite_eq_left ((cone_satisfaction g x).2 hx), ite_eq_left hx]
      change (p : ℂ) ^ 24 * eta_quotient_ratio p ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.1)
        ((g.1.map ((↑) : ℤ → ZMod p)) *ᵥ x.2) (g • σ) = _
      rw [eta_quotient_ratio_sl2_invariance_mod_p]
    · simp only [f]
      rw [ite_eq_right (mt (cone_satisfaction g x).1 hx), ite_eq_right hx]
  have h := eisenstein_series_integral_over_subring S hRS f (2 * p) exp_nilpotent_intertiner hinv τ hj (a, b)
  have hfx : f (a, b) τ = (p : ℂ) ^ 24 * eta_quotient_ratio p a b τ :=
    ite_eq_left (⟨ha, hb, hab, hab'⟩)
  rwa [hfx] at h

private lemma inverse_w_integral_power {p : ℕ} [Fact p.Prime] (S : Subring ℂ)
    (hRS : cyclotomic_subring p ≤ S) {τ : ℍ} (hj : modular_j_invariant_ratio τ ∈ S) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ m : ℕ, IsIntegral S ((p : ℂ) ^ m / eta_quotient_ratio p a b τ) := by
  classical
  obtain ⟨s, k, m, c, y, map_4, hk, hs, hc0, hy, h_smul_eq, H_product_rule⟩ :=
    existence_of_modular_approximation symmetric_function_factorization_holds j_invariant_surjectivity p a b ha hb hab hab'
  set t : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℂ :=
    fun x => (p : ℂ) ^ 24 * eta_quotient_ratio p x.1 x.2 τ with ht
  have hpτ : (∏ x ∈ s, t x) ^ k = c := H_product_rule τ
  have hint : ∀ x ∈ s, IsIntegral S (t x) := fun x hx => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs x hx
    exact p24_times_w_integral S hRS hj h₁ h₂ h₃ h₄
  have hsplit : ∏ x ∈ s, t x = t (a, b) * ∏ x ∈ s.erase (a, b), t x :=
    (Finset.mul_prod_erase s t map_4).symm
  have h_log_height_4 : t (a, b) ≠ 0 := by
    intro h0
    apply hc0
    rw [← hpτ, hsplit, h0, zero_mul, zero_pow hk.ne']
  have v_le_bound_expr : (p : ℂ) ^ m / t (a, b) ^ k = y * (∏ x ∈ s.erase (a, b), t x) ^ k := by
    rw [div_eq_iff (pow_ne_zero _ h_log_height_4), ← h_smul_eq, ← hpτ, hsplit, mul_pow]
    ring
  have hyI : IsIntegral S y := isIntegral_algebraMap (x := (⟨y, hRS hy⟩ : S))
  have hpI : ∀ n : ℕ, IsIntegral S ((p : ℂ) ^ n) := fun n => by
    exact_mod_cast isIntegral_natCast (R := S) (B := ℂ) (p ^ n)
  have hI1 : IsIntegral S ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [v_le_bound_expr]
    exact hyI.mul ((IsIntegral.prod _ fun x hx => hint x (Finset.mem_of_mem_erase hx)).pow k)
  have house_pow_le_pow_house : ((p : ℂ) ^ m / t (a, b)) ^ k =
      ((p : ℂ) ^ m) ^ (k - 1) * ((p : ℂ) ^ m / t (a, b) ^ k) := by
    rw [div_pow, mul_div_assoc', ← pow_succ, Nat.sub_add_cancel hk]
  have hz : IsIntegral S ((p : ℂ) ^ m / t (a, b)) := by
    refine IsIntegral.of_pow hk ?_
    rw [house_pow_le_pow_house, ← pow_mul]
    exact (hpI _).mul hI1
  have hU : eta_quotient_ratio p a b τ ≠ 0 := fun h => h_log_height_4 (by simp [ht, h])
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨m, ?_⟩
  have e : (p : ℂ) ^ m / eta_quotient_ratio p a b τ = (p : ℂ) ^ 24 * ((p : ℂ) ^ m / t (a, b)) := by
    simp only [ht]
    field_simp
  rw [e]
  exact (hpI 24).mul hz

theorem eisenstein_difference_valuation_eq_one {p : ℕ} [Fact p.Prime] (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ cyclotomic_subring p, x ∈ K) (h_not_in_ideal_3 : v' ((6 * p : ℕ) : K) = 1)
    (τ : ℍ) (hj : modular_j_invariant_ratio τ ∈ K) (h_j_comp_u : v' ⟨_, hj⟩ = 1) (height_bound_5 : v' (⟨_, hj⟩ - 1728) = 1)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b)
    (hxa : scaled_weierstrass_triple 0 p a τ ∈ K) (hxb : scaled_weierstrass_triple 0 p b τ ∈ K) :
    v' (⟨_, hxa⟩ - ⟨_, hxb⟩) = 1 := by
  have hRS := cyclotomic_in_valuation_ring (v' := v') hcyc
  have h_mem_filter_10 : modular_j_invariant_ratio τ ∈ v'.integer.map K.subtype := valuation_le_one_implies_integral ⟨_, hj⟩ h_j_comp_u.le
  have hp1 := (valuation_six_p_eq_one_factors h_not_in_ideal_3).2
  have j_squared_eq_neg_one : (⟨_, hj⟩ : K) ≠ 0 := fun h => by simp [h] at h_j_comp_u
  have hJ1 : (⟨_, hj⟩ : K) - 1728 ≠ 0 := fun h => by simp [h] at height_bound_5
  have wronskian_nonzero : modular_j_invariant_ratio τ ≠ 0 := fun h => j_squared_eq_neg_one (Subtype.ext h)
  have h_j_minus_1728_ne_zero : modular_j_invariant_ratio τ - 1728 ≠ 0 := fun h => hJ1 (Subtype.ext (by push_cast; exact h))
  set u : K := (⟨_, hxa⟩ - ⟨_, hxb⟩) ^ 12 / ((⟨_, hj⟩ : K) ^ 4 * ((⟨_, hj⟩ : K) - 1728) ^ 6)
    with hu
  have map_cast_mul : (u : ℂ) = eta_quotient_ratio p a b τ := by
    rw [hu]
    push_cast
    rw [eisenstein_difference_twelve_power, show ((1728 : K) : ℂ) = 1728 from map_ofNat K.subtype 1728]
    field_simp
  have h_bound_39 : eta_quotient_ratio p a b τ ≠ 0 := by
    have hx := (seven_theta_modular_properties_conjunction.2.2.2.2.2.1 p a b ha hb hab hab').1 τ
    simp only [eta_quotient_ratio]
    exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hx)) (pow_ne_zero _ (discriminant_nonzero_valuation_height_bounds_5_3 τ))
  have hu0 : u ≠ 0 := fun h => h_bound_39 (by rw [← map_cast_mul, h]; rfl)
  have padic_val_bound : v' ((p : K) ^ 24 * u) ≤ 1 := by
    refine integral_element_has_bounded_valuation _ ?_
    push_cast
    rw [map_cast_mul]
    exact p24_times_w_integral _ hRS h_mem_filter_10 ha hb hab hab'
  obtain ⟨m, hI⟩ := inverse_w_integral_power _ hRS h_mem_filter_10 ha hb hab hab'
  have h_card_sum : v' ((p : K) ^ m / u) ≤ 1 := by
    refine integral_element_has_bounded_valuation _ ?_
    push_cast
    rw [map_cast_mul]
    exact hI
  rw [map_mul, map_pow, hp1, one_pow, one_mul] at padic_val_bound
  have independent_on_Z : 1 ≤ v' u := by
    have e : u * ((p : K) ^ m / u) = (p : K) ^ m := by field_simp
    have h := congrArg v' e
    rw [map_mul, map_pow, hp1, one_pow] at h
    calc 1 = v' u * v' ((p : K) ^ m / u) := h.symm
      _ ≤ v' u * 1 := mul_le_mul_of_nonneg_left h_card_sum zero_le
      _ = v' u := mul_one _
  have hD : (⟨_, hxa⟩ - ⟨_, hxb⟩ : K) ^ 12 =
      u * ((⟨_, hj⟩ : K) ^ 4 * ((⟨_, hj⟩ : K) - 1728) ^ 6) := by
    rw [hu]
    field_simp
  have h := congrArg v' hD
  rw [map_pow, map_mul, map_mul, map_pow, map_pow, le_antisymm padic_val_bound independent_on_Z, h_j_comp_u, height_bound_5] at h
  simp only [one_pow, mul_one] at h
  exact (pow_eq_one_iff_of_nonneg (by positivity) (by norm_num)).1 h

end valuation_height_bounds_4.entropy_structure
