module
public import Proofs.dual_valuation_props
public import Proofs.valuation_subring_extension_3
public import Proofs.valuation_subring_ideal
public import Proofs.valuation_subring_residue_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual.dual_valuation_subring_extension
open scoped NNReal

private lemma valuation_power_ratio_dual_valuation_subring_extension {E F Γ₀ : Type*} [Field E] [Field F] [Algebra E F] [LinearOrderedCommGroupWithZero Γ₀]
    (ν : Valuation F Γ₀) {x : F} {a b : E} {i j : ℕ} (hij : i < j)
    (h : ν (algebraMap E F a * x ^ i) = ν (algebraMap E F b * x ^ j)) (h0 : ν (algebraMap E F a * x ^ i) ≠ 0) :
    ν (x ^ (j - i)) = ν (algebraMap E F (a / b)) := by
  have hb : ν (algebraMap E F b) ≠ 0 := by
    intro hb
    rw [map_mul ν (algebraMap E F b), hb, zero_mul] at h
    exact h0 h
  have hxi : ν (x ^ i) ≠ 0 := by
    intro hx
    rw [map_mul, hx, mul_zero] at h0
    exact h0 rfl
  rw [map_div₀ (algebraMap E F), map_div₀ ν]
  refine (eq_div_iff hb).2 (mul_right_cancel₀ hxi ?_)
  calc ν (x ^ (j - i)) * ν (algebraMap E F b) * ν (x ^ i)
      = ν (algebraMap E F b) * (ν (x ^ (j - i)) * ν (x ^ i)) := by rw [mul_right_comm, mul_comm]
    _ = ν (algebraMap E F b * x ^ j) := by rw [← pow_sub_mul_pow x hij.le, map_mul, map_mul]
    _ = ν (algebraMap E F a) * ν (x ^ i) := by rw [← h, map_mul]

theorem algebraic_element_valuation_power_dual_valuation_subring_extension {E F Γ₀ : Type*} [Field E] [Field F] [Algebra E F]
    [LinearOrderedCommGroupWithZero Γ₀] (ν : Valuation F Γ₀) {x : F} (hx : IsAlgebraic E x) :
    ∃ n : ℕ, 0 < n ∧ ∃ e : E, ν (x ^ n) = ν (algebraMap E F e) := by
  classical
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨1, one_pos, 0, by simp⟩
  have hint : IsIntegral E x := hx.isIntegral
  set p := minpoly E x with hp
  have h_nat_degree_bound_3 : p.Monic := minpoly.monic hint
  have hd : 0 < p.natDegree := minpoly.natDegree_pos hint
  let f : ℕ → F := fun i => algebraMap E F (p.coeff i) * x ^ i
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), f i = 0 := by
    have := minpoly.aeval E x
    rw [← hp, Polynomial.aeval_eq_sum_range] at this
    simpa [f, Algebra.smul_def] using this
  obtain ⟨i, hi, h_max_image⟩ := Finset.exists_max_image (Finset.range (p.natDegree + 1)) (fun i => ν (f i))
    ⟨p.natDegree, by simp⟩
  have hfd : ν (f p.natDegree) ≠ 0 := by
    simp [f, h_nat_degree_bound_3.coeff_natDegree, hx0]
  have hfi : ν (f i) ≠ 0 := fun h => hfd (le_antisymm (h ▸ h_max_image _ (by simp)) zero_le')
  obtain ⟨j, hj, hji, hle⟩ : ∃ j ∈ Finset.range (p.natDegree + 1), j ≠ i ∧ ν (f i) ≤ ν (f j) := by
    by_contra hcon
    push_neg at hcon
    have := Valuation.map_sum_eq_of_lt ν hi fun j hj =>
      hcon j (Finset.mem_sdiff.1 hj).1 (by simpa using (Finset.mem_sdiff.1 hj).2)
    rw [hsum, map_zero] at this
    exact hfi this.symm
  have heq : ν (f i) = ν (f j) := le_antisymm hle (h_max_image j hj)
  rcases lt_or_gt_of_ne hji with hlt | hlt
  · exact ⟨i - j, Nat.sub_pos_of_lt hlt, _, valuation_power_ratio_dual_valuation_subring_extension ν hlt heq.symm (heq ▸ hfi)⟩
  · exact ⟨j - i, Nat.sub_pos_of_lt hlt, _, valuation_power_ratio_dual_valuation_subring_extension ν hlt heq hfi⟩

theorem valuation_extension_uniqueness_dual_valuation_subring_extension {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {v₁ v₂ : Valuation L ℝ≥0} (h : v₁.IsEquiv v₂)
    (hK : ∀ k, v₁ (algebraMap K L k) = v₂ (algebraMap K L k)) : v₁ = v₂ := by
  refine Valuation.ext fun x => ?_
  obtain ⟨n, hn, e, he⟩ := algebraic_element_valuation_power_dual_valuation_subring_extension (E := K) v₁ (Algebra.IsAlgebraic.isAlgebraic x)
  have e2_intertwining : v₂ (x ^ n) = v₂ (algebraMap K L e) :=
    le_antisymm (h.le_iff_le.1 he.le) (h.le_iff_le.1 he.ge)
  have : v₁ x ^ n = v₂ x ^ n := by rw [← map_pow, ← map_pow, he, e2_intertwining, hK]
  exact (pow_left_inj₀ zero_le zero_le hn.ne').1 this

theorem restatement_of_valuation_extension_to_subring : valuation_extension_to_subring := by
  intro E F _ _ _ _ w O hO
  classical
  set ν := O.valuation with hν
  have hequiv : (ν.comap (algebraMap E F)).IsEquiv w := by
    refine Valuation.isEquiv_iff_val_le_one.2 fun {x} => ?_
    rw [Valuation.comap_apply, hν, O.valuation_le_one_iff]
    exact hO x
  have hle : ∀ a b : E, ν (algebraMap E F a) ≤ ν (algebraMap E F b) ↔ w a ≤ w b := fun a b =>
    hequiv.le_iff_le
  have house_pow_le_pow_house : ∀ x : F, ∃ n : ℕ, 0 < n ∧ ∃ e : E, ν (x ^ n) = ν (algebraMap E F e) := fun x =>
    algebraic_element_valuation_power_dual_valuation_subring_extension ν (Algebra.IsAlgebraic.isAlgebraic x)
  choose n hn e he using house_pow_le_pow_house
  have coroot_commutes_with_other_e : ∀ x, ν x ^ n x = ν (algebraMap E F (e x)) := fun x => by rw [← map_pow]; exact he x
  let f : F → ℝ≥0 := fun x => w (e x) ^ ((n x : ℝ)⁻¹)
  have bilinear_form_neg_left : ∀ x, f x ^ n x = w (e x) := fun x => NNReal.rpow_inv_natCast_pow _ (hn x).ne'
  have key : ∀ x (m : ℕ) (d : E), 0 < m → ν (x ^ m) = ν (algebraMap E F d) → f x ^ m = w d := by
    intro x m d hm hd
    have h1 : ν (algebraMap E F (e x ^ m)) = ν (algebraMap E F (d ^ n x)) := by
      have hd' := hd
      simp only [map_pow] at hd' ⊢
      rw [← coroot_commutes_with_other_e, ← hd', ← pow_mul, ← pow_mul, mul_comm]
    have h2 : w (e x ^ m) = w (d ^ n x) := le_antisymm ((hle _ _).1 h1.le) ((hle _ _).1 h1.ge)
    refine (pow_left_inj₀ zero_le zero_le (hn x).ne').1 ?_
    rw [← pow_mul, mul_comm, pow_mul, bilinear_form_neg_left, ← map_pow, h2, map_pow]
  have common : ∀ x y : F, ∃ N : ℕ, 0 < N ∧ ∃ a b : E,
      ν (x ^ N) = ν (algebraMap E F a) ∧ ν (y ^ N) = ν (algebraMap E F b) := by
    intro x y
    refine ⟨n x * n y, Nat.mul_pos (hn x) (hn y), e x ^ n y, e y ^ n x, ?_, ?_⟩
    · simp only [pow_mul, map_pow, coroot_commutes_with_other_e]
    · simp only [pow_mul', map_pow, coroot_commutes_with_other_e]
  have mono : ∀ x y, ν x ≤ ν y → f x ≤ f y := by
    intro x y hxy
    obtain ⟨N, hN, a, b, ha, hb⟩ := common x y
    have h1 : w a ≤ w b := (hle a b).1 (by rw [← ha, ← hb, map_pow, map_pow]; exact pow_le_pow_left' hxy N)
    refine (pow_le_pow_iff_left₀ zero_le zero_le hN.ne').1 ?_
    rw [key x N a hN ha, key y N b hN hb]
    exact h1
  have pair_zero_eq_encode_decode_state : f 0 = 0 := by simpa using key 0 1 0 one_pos (by simp)
  have f1 : f 1 = 1 := by simpa using key 1 1 1 one_pos (by simp)
  let v : Valuation F ℝ≥0 :=
    { toFun := f
      map_zero' := pair_zero_eq_encode_decode_state
      map_one' := f1
      map_mul' := fun x y => by
        obtain ⟨N, hN, a, b, ha, hb⟩ := common x y
        have hab : ν ((x * y) ^ N) = ν (algebraMap E F (a * b)) := by
          rw [mul_pow, map_mul, ha, hb, map_mul, map_mul]
        refine (pow_left_inj₀ zero_le zero_le hN.ne').1 ?_
        rw [mul_pow, key _ N _ hN hab, key x N a hN ha, key y N b hN hb, map_mul]
      map_add_le_max' := fun x y => by
        rcases le_total (ν x) (ν y) with h | h
        · exact (mono _ _ ((ν.map_add x y).trans (max_eq_right h).le)).trans (le_max_right _ _)
        · exact (mono _ _ ((ν.map_add x y).trans (max_eq_left h).le)).trans (le_max_left _ _) }
  refine ⟨v, fun x => ?_, fun x => ?_⟩
  · show f (algebraMap E F x) = w x
    simpa using key (algebraMap E F x) 1 x one_pos (by simp)
  · show f x ≤ 1 ↔ x ∈ O
    rw [← O.valuation_le_one_iff, ← hν]
    constructor
    · intro hx
      have hw : w (e x) ≤ w 1 := by rw [map_one, ← bilinear_form_neg_left]; exact pow_le_one' hx _
      have h_pow_le_one : ν x ^ n x ≤ 1 := by
        rw [coroot_commutes_with_other_e, ← map_one ν, ← map_one (algebraMap E F)]
        exact (hle _ _).2 hw
      by_contra hc
      push_neg at hc
      have : ν x ≤ ν x ^ n x := by
        calc ν x = ν x ^ 1 := (pow_one _).symm
          _ ≤ ν x ^ n x := pow_le_pow_right' hc.le (hn x)
      exact absurd (this.trans h_pow_le_one) (not_le.2 hc)
    · intro hx
      have := mono x 1 (by rw [map_one]; exact hx)
      rwa [f1] at this

theorem dual_section_main_result (hR : valuation_subring_extension_property_dual_valuation_subring_extension) : dual_valuation_subring_extension := by
  intro K L E F _ _ _ _ a b c ψ u w hcomp halg h_log_height_bound_16
  obtain ⟨O, valuation_char, h_result_14⟩ := hR K L E F a b c ψ u w hcomp halg h_log_height_bound_16
  letI : Algebra K L := a.toAlgebra
  haveI h_algebraic_independence : Algebra.IsAlgebraic K L := halg
  letI : Algebra E F := ψ.toAlgebra
  have algebraic_element_ring_hom : ∀ y, IsAlgebraic E (c y) := by
    intro y
    obtain ⟨p, hp0, hpy⟩ := (h_algebraic_independence.isAlgebraic y : IsAlgebraic K y)
    refine ⟨p.map b, (Polynomial.map_ne_zero_iff b.injective).2 hp0, ?_⟩
    rw [Polynomial.aeval_def] at hpy
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have h_sum_bound_3 : (algebraMap E F).comp b = c.comp a := hcomp.1
    rw [h_sum_bound_3, ← Polynomial.hom_eval₂]
    exact (congrArg c hpy).trans (map_zero c)
  haveI is_algebraic_instance : Algebra.IsAlgebraic E F := by
    have hsub : Subfield.closure (Set.range c ∪ Set.range ψ) ≤ (algebraicClosure E F).toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨y, rfl⟩ | ⟨e, rfl⟩)
      · exact mem_algebraicClosure_iff.2 (algebraic_element_ring_hom y)
      · exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (R := E) e)
    rw [hcomp.2.2] at hsub
    exact ⟨fun x => mem_algebraicClosure_iff.1 (hsub (Subfield.mem_top x))⟩
  obtain ⟨v, hvw, h_val_psi_iff⟩ := restatement_of_valuation_extension_to_subring E F w O h_result_14
  refine ⟨v, fun y => ?_, hvw⟩
  have hequiv : (v.comap c).IsEquiv u := by
    refine Valuation.isEquiv_iff_val_le_one.2 fun {y} => ?_
    rw [Valuation.comap_apply, h_val_psi_iff]
    exact valuation_char y
  have hK : ∀ k, (v.comap c) (algebraMap K L k) = u (algebraMap K L k) := by
    intro k
    have h_pair_elim : c (a k) = ψ (b k) := (RingHom.congr_fun hcomp.1 k).symm
    rw [Valuation.comap_apply]
    exact (congrArg v h_pair_elim).trans ((hvw (b k)).trans (h_log_height_bound_16 k).symm)
  have := valuation_extension_uniqueness_dual_valuation_subring_extension (K := K) hequiv hK
  exact congrArg (fun v' : Valuation L ℝ≥0 => v' y) this

end bounded_height_framework.gaussian_theta_transformations.Dual.dual_valuation_subring_extension

namespace bounded_height_framework.gaussian_theta_transformations.Dual

public theorem public_dual_theorem : dual_prop_e_dual_space_heights_2 := fun _ =>
  dual_valuation_subring_extension.dual_section_main_result (dual_valuation_subring_extension.approximation_implies_valuation_subring_extension dual_valuation_subring_extension.approximation_property_no_contractive_sum)

end bounded_height_framework.gaussian_theta_transformations.Dual
