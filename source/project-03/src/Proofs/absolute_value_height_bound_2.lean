module
public import Proofs.cone_height_bounds
import Proofs.height_degree_formula

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial NumberField Height Module

section Local

variable {K : Type*} [Field K] {σ : Type*}

private lemma abs_val_int_le_abs (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ |(c : ℝ)| := by
  have hn : ∀ m : ℕ, v (m : K) ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      calc v ((m : K) + 1) ≤ v (m : K) + v 1 := v.add_le _ _
        _ ≤ m + 1 := by rw [v.map_one]; linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using hn m

private lemma abs_val_monoid_prod_bound [Fintype σ] (v : AbsoluteValue K ℝ) {x : σ → K} {ρ : σ → ℝ}
    (hρ : ∀ i, v (x i) ≤ ρ i) (d : σ →₀ ℕ) :
    v (∏ i ∈ d.support, x i ^ d i) ≤ ∏ i, ρ i ^ d i := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i ∈ d.support, v (x i) ^ d i ≤ ∏ i ∈ d.support, ρ i ^ d i := by
        gcongr with i hi
        exact hρ i
    _ = ∏ i, ρ i ^ d i := Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])

private lemma abs_val_poly_eval_bound (v : AbsoluteValue K ℝ) (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ}
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) :
    v (aeval x G) ≤ (∑ d ∈ G.support, |(G.coeff d : ℝ)|) * β := by
  rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  exact mul_le_mul (abs_val_int_le_abs v _) (h d hd) (v.nonneg _) (abs_nonneg _)

private lemma abs_val_poly_eval_nonarch_bound {v : AbsoluteValue K ℝ} (boolean_component_weight : IsNonarchimedean v)
    (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) : v (aeval x G) ≤ β := by
  rw [aeval_def, eval₂_eq]
  refine boolean_component_weight.apply_sum_le.trans (Real.iSup_le (fun d => ?_) hβ)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  have h1 : v ((G.coeff d : ℤ) : K) ≤ 1 :=
    boolean_component_weight.apply_intCast_le_one (by simp) (by simp) (fun a => v.map_neg a)
  exact (mul_le_mul h1 (h d d.prop) (v.nonneg _) zero_le_one).trans_eq (one_mul β)

end Local

section uniform_derivation_witness

open AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

private lemma sup_abs_val_finite_mul_support {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| Function.ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := K) ↦
      ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert this using 2 with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  exact Function.HasFiniteMulSupport.iSup fun j => hasFiniteMulSupport j.prop

private lemma mul_height_bound_via_power {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → K}
    (hx : x ≠ 0) (z : ι' → K) (k : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (gauss_theta_result : ∀ v ∈ archAbsVal (K := K), ∀ j, v (z j) ≤ B * (⨆ i, v (x i)) ^ k)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ j, v (z j) ≤ (⨆ i, v (x i)) ^ k) :
    mulHeight z ≤ B ^ totalWeight K * mulHeight x ^ k := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ (one_le_mulHeight x))
  have := (Function.ne_iff.mp hz).nonempty
  have is_fourier_type := sup_abs_val_finite_mul_support hx
  have normalized_ratio_power := sup_abs_val_finite_mul_support hz
  rw [Height.mulHeight_eq hz, Height.mulHeight_eq hx, mul_pow, ← mul_assoc]
  have e1 : B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k =
      ((archAbsVal (K := K)).map fun v => B * (⨆ i, v (x i)) ^ k).prod := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const', Multiset.prod_replicate]
    rfl
  have hA : ((archAbsVal (K := K)).map fun v => ⨆ j, v (z j)).prod ≤
      B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k := by
    rw [e1]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v boolean_component_weight => Real.iSup_le (gauss_theta_result v boolean_component_weight) (mul_nonneg (zero_le_one.trans hB)
        (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _))
  have hN : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ j, v.val (z j) ≤
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)) ^ k := by
    rw [finprod_pow is_fourier_type]
    exact finprod_le_finprod₀ normalized_ratio_power (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (is_fourier_type.pow k)
      fun v => Real.iSup_le (hnon v.val v.prop) (pow_nonneg
        (Real.iSup_nonneg_of_nonnegHomClass v.val _) _)
  exact mul_le_mul hA hN (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (pow_nonneg
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) _))

end uniform_derivation_witness

section Cone

variable (𝒞 : Cone)

private lemma finsupp_weight_sum_decomposition (d : 𝒞.θ ⊕ 𝒞.η →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ => 1) 𝒞.wt) d =
      ∑ a, d (.inl a) + ∑ b, d (.inr b) * 𝒞.wt b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [smul_eq_mul]

private lemma exists_weighted_homogeneous_decomposition (b : 𝒞.η) :
    ∃ (n : ℕ) (R : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ), X (.inr b) ^ n + R ∈ 𝒞.I ∧
      R.IsWeightedHomogeneous (Sum.elim (fun _ => 1) 𝒞.wt) (n * 𝒞.wt b) ∧
      ∀ d ∈ R.support, d (.inr b) < n ∧ ∀ b', b' ≠ b → d (.inr b') = 0 := by
  classical
  obtain ⟨q, hq, h_q_bound_2⟩ := 𝒞.integral b
  set ω : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt with hω
  set n := q.natDegree
  set E := q.eval₂ (rename Sum.inl).toRingHom (X (.inr b) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)
  have h_span_bound : (X (.inr b) ^ n : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ).IsWeightedHomogeneous ω
      (n * 𝒞.wt b) := by
    rw [X_pow_eq_monomial]
    apply isWeightedHomogeneous_monomial
    simp [ω, Finsupp.weight_apply, Finsupp.sum_single_index]
  have hE : E - X (.inr b) ^ n =
      ∑ i ∈ Finset.range n, rename Sum.inl (q.coeff i) * X (.inr b) ^ i := by
    have h := congrArg
      (Polynomial.eval₂ (rename Sum.inl).toRingHom (X (.inr b) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
      hq.as_sum
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at h
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at h
    rw [show E = _ from h, add_sub_cancel_left]
    rfl
  refine ⟨n, weightedHomogeneousComponent ω (n * 𝒞.wt b) (E - X (.inr b) ^ n), ?_,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  · have := 𝒞.cohomology_at_zero E h_q_bound_2 (n * 𝒞.wt b)
    rwa [show E = (E - X (.inr b) ^ n) + X (.inr b) ^ n by ring, map_add,
      h_span_bound.weightedHomogeneousComponent_same, add_comm] at this
  · intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_weightedHomogeneousComponent] at hd
    split_ifs at hd with hw
    · rw [hE, coeff_sum] at hd
      obtain ⟨i, hi, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [X_pow_eq_monomial, coeff_mul_monomial'] at kernel_nonzero
      split_ifs at kernel_nonzero with hle
      · have hmem : d - Finsupp.single (Sum.inr b) i ∈ (rename Sum.inl (q.coeff i)).support :=
          MvPolynomial.mem_support_iff.mpr (by simpa using kernel_nonzero)
        rw [support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hmem
        obtain ⟨u, -, hu⟩ := hmem
        have key : ∀ b', d (.inr b') - Finsupp.single (Sum.inr b) i (.inr b') = 0 := fun b' => by
          rw [← Finsupp.tsub_apply, ← hu, Finsupp.mapDomain_of_notMem_range]
          simp
        have hib : i ≤ d (.inr b) := by simpa using hle (Sum.inr b)
        have opaque_X_property_from_group_data : i < n := Finset.mem_range.mp hi
        refine ⟨?_, fun b' hb' => ?_⟩
        · have := key b
          simp at this
          omega
        · have := key b'
          simpa [Finsupp.single_apply, Ne.symm hb'] using this
      · exact absurd rfl kernel_nonzero
    · exact absurd rfl hd

end Cone

section Bounds

variable (𝒞 : Cone) {K : Type*} [Field K]

private lemma aeval_bound_single_eta (v : AbsoluteValue K ℝ) {κ : ℝ} (x : 𝒞.θ ⊕ 𝒞.η → K) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ : ∀ a, v (x (.inl a)) ≤ μ) (b : 𝒞.η) (n : ℕ)
    (R : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (r_nonneg : aeval x (X (.inr b) ^ n + R) = 0)
    (h_choose_r : R.IsWeightedHomogeneous (Sum.elim (fun _ => 1) 𝒞.wt) (n * 𝒞.wt b))
    (hRs : ∀ d ∈ R.support, d (.inr b) < n ∧ ∀ b', b' ≠ b → d (.inr b') = 0)
    (hsum : ∀ β, 0 ≤ β → (∀ d ∈ R.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) →
      v (aeval x R) ≤ κ * β) :
    v (x (.inr b)) ≤ max 1 κ * μ ^ 𝒞.wt b := by
  set w := 𝒞.wt b
  set evaluate_y_over_D := v (x (.inr b)) with hyv
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exfalso
    have hR : R = 0 := by
      rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro d hd
      have := (hRs d hd).1
      omega
    simp [hR, hn] at r_nonneg
  have hy : evaluate_y_over_D ^ n = v (aeval x R) := by
    rw [map_add, map_pow, aeval_X, add_eq_zero_iff_eq_neg] at r_nonneg
    rw [hyv, ← map_pow, r_nonneg, AbsoluteValue.map_neg]
  by_cases hle : evaluate_y_over_D ≤ μ ^ w
  · exact hle.trans (le_mul_of_one_le_left (pow_nonneg hμ0 _) (le_max_left _ _))
  rw [not_le] at hle
  have hy0 : 0 < evaluate_y_over_D := lt_of_le_of_lt (pow_nonneg hμ0 _) hle
  have log_height_bound_2 : ∀ d ∈ R.support, v (∏ i ∈ d.support, x i ^ d i) ≤ μ ^ w * evaluate_y_over_D ^ (n - 1) := by
    intro d hd
    obtain ⟨hk, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := hRs d hd
    have hwt : ∑ a, d (.inl a) + d (.inr b) * w = n * w := by
      have := h_choose_r (MvPolynomial.mem_support_iff.mp hd)
      rw [finsupp_weight_sum_decomposition] at this
      rw [← this, Fintype.sum_eq_single b (fun b' hb' => by rw [house_zero_eq_zero_house_function_and_theta_polynomials b' hb', zero_mul])]
    let ρ : 𝒞.θ ⊕ 𝒞.η → ℝ := Sum.elim (fun _ => μ) (fun b' => v (x (.inr b')))
    refine (abs_val_monoid_prod_bound v (ρ := ρ) (fun i => ?_) d).trans ?_
    · cases i with
      | inl a => exact hμ a
      | inr b' => exact le_rfl
    rw [Fintype.prod_sum_type, Fintype.prod_eq_single b (fun b' hb' => by simp [house_zero_eq_zero_house_function_and_theta_polynomials b' hb'])]
    simp only [ρ, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_pow_eq_pow_sum]
    set k := d (.inr b)
    have hs : ∑ a, d (.inl a) = w * (n - k) := by
      rw [Nat.mul_sub, mul_comm w n, mul_comm w k]
      omega
    obtain ⟨j, hj⟩ : ∃ j, n - k = j + 1 := ⟨n - k - 1, by omega⟩
    rw [hs, pow_mul, hj, pow_succ', mul_assoc]
    gcongr
    calc (μ ^ w) ^ j * evaluate_y_over_D ^ k ≤ evaluate_y_over_D ^ j * evaluate_y_over_D ^ k := by gcongr
      _ = evaluate_y_over_D ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have h1 := hsum _ (mul_nonneg (pow_nonneg hμ0 _) (pow_nonneg hy0.le _)) log_height_bound_2
  rw [← hy] at h1
  have h2 : evaluate_y_over_D * evaluate_y_over_D ^ (n - 1) ≤ (κ * μ ^ w) * evaluate_y_over_D ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
    linarith
  have h3 := le_of_mul_le_mul_right h2 (pow_pos hy0 _)
  exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hμ0 _))

private lemma aeval_bound_W_f (v : AbsoluteValue K ℝ) {κ c μ : ℝ} (hc : 1 ≤ c) (hμ0 : 0 ≤ μ)
    (x : 𝒞.θ ⊕ 𝒞.η → K) (hμ : ∀ a, v (x (.inl a)) ≤ μ)
    (hy : ∀ b, v (x (.inr b)) ≤ c * μ ^ 𝒞.wt b) (f : 𝒞.Φ)
    (hsum : ∀ β, 0 ≤ β → (∀ d ∈ (𝒞.W f).support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) →
      v (aeval x (𝒞.W f)) ≤ κ * β) :
    v (aeval x (𝒞.W f)) ≤ κ * (c ^ (𝒞.W f).totalDegree * μ ^ 𝒞.k₁) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine hsum _ (by positivity) fun d hd => ?_
  let ρ : 𝒞.θ ⊕ 𝒞.η → ℝ := Sum.elim (fun _ => μ) (fun b => c * μ ^ 𝒞.wt b)
  refine (abs_val_monoid_prod_bound v (ρ := ρ) (fun i => ?_) d).trans ?_
  · cases i with
    | inl a => exact hμ a
    | inr b => exact hy b
  have hwt := (𝒞.is_weighted_homogeneous_2 f) (MvPolynomial.mem_support_iff.mp hd)
  rw [finsupp_weight_sum_decomposition] at hwt
  have total_coeff_degree := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at total_coeff_degree
  rw [Fintype.prod_sum_type]
  simp only [ρ, Sum.elim_inl, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← pow_mul]
  have e : ∑ b, 𝒞.wt b * d (.inr b) = ∑ b, d (.inr b) * 𝒞.wt b :=
    Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [e]
  calc μ ^ (∑ a, d (.inl a)) * (c ^ (∑ b, d (.inr b)) * μ ^ (∑ b, d (.inr b) * 𝒞.wt b))
      = c ^ (∑ b, d (.inr b)) * μ ^ 𝒞.k₁ := by rw [← hwt, pow_add]; ring
    _ ≤ c ^ (𝒞.W f).totalDegree * μ ^ 𝒞.k₁ := by
      gcongr
      omega

end Bounds

private lemma mulHeight_algebraMap_pow_finrank {L L' ι : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] [Finite ι] (t : ι → L) :
    mulHeight (fun a => algebraMap L L' (t a)) = mulHeight t ^ finrank L L' := by
  let e := Finite.equivFin ι
  have h1 : (fun a => algebraMap L L' (t a)) =
      (fun i => algebraMap L L' ((t ∘ e.symm) i)) ∘ e := by
    funext a
    simp
  rw [h1, mulHeight_comp_equiv, bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.mul_height_degree, mulHeight_comp_equiv]

public theorem cone_log_height_bound : cone_height_bound_gaussian_theta_transformations_2 := by
  intro 𝒞
  choose n R hRI h_choose_r hRs using exists_weighted_homogeneous_decomposition 𝒞
  let A : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → ℝ := fun G => ∑ d ∈ G.support, |(G.coeff d : ℝ)|
  have hA : ∀ G, 0 ≤ A G := fun G => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let c : ℝ := 1 + ∑ b, A (R b)
  have hc : 1 ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => hA _)
  let B : ℝ := 1 + ∑ f, A (𝒞.W f) * c ^ (𝒞.W f).totalDegree
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun f _ =>
    mul_nonneg (hA _) (pow_nonneg (zero_le_one.trans hc) _))
  refine ⟨Real.log B, fun L L' _ _ _ _ _ t y hI => ?_⟩
  set x := 𝒞.cone_combined_map t y with hx
  set t' : 𝒞.θ → L' := fun a => algebraMap L L' (t a) with ht'
  set z : 𝒞.Φ → L' := fun f => aeval x (𝒞.W f) with hz
  have hloc : ∀ (v : AbsoluteValue L' ℝ) (κ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → ℝ) (c' : ℝ),
      1 ≤ c' → (∀ b, κ (R b) ≤ c') →
      (∀ G β, 0 ≤ β → (∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) →
        v (aeval x G) ≤ κ G * β) →
      ∀ f, v (z f) ≤ κ (𝒞.W f) * (c' ^ (𝒞.W f).totalDegree * (⨆ a, v (t' a)) ^ 𝒞.k₁) := by
    intro v κ c' hc' h_coeff_5 hsum f
    have hμ0 : 0 ≤ ⨆ a, v (t' a) := Real.iSup_nonneg_of_nonnegHomClass v _
    have hμ : ∀ a, v (x (.inl a)) ≤ ⨆ a, v (t' a) := fun a => Finite.le_ciSup (fun a => v (t' a)) a
    have hy : ∀ b, v (x (.inr b)) ≤ c' * (⨆ a, v (t' a)) ^ 𝒞.wt b := fun b =>
      (aeval_bound_single_eta 𝒞 v x hμ0 hμ b (n b) (R b) (hI _ (hRI b)) (h_choose_r b) (hRs b) (hsum (R b))).trans
        (mul_le_mul_of_nonneg_right (max_le hc' (h_coeff_5 b)) (pow_nonneg hμ0 _))
    exact aeval_bound_W_f 𝒞 v hc' hμ0 x hμ hy f (hsum (𝒞.W f))
  have gauss_theta_result : ∀ v : AbsoluteValue L' ℝ, ∀ f, v (z f) ≤ B * (⨆ a, v (t' a)) ^ 𝒞.k₁ := by
    intro v f
    have h_coeff_bounded_2 : ∀ b, A (R b) ≤ c := fun b =>
      (Finset.single_le_sum (fun b _ => hA (R b)) (Finset.mem_univ b)).trans
        (le_add_of_nonneg_left zero_le_one)
    have h := hloc v A c hc h_coeff_bounded_2 (fun G β _ h => abs_val_poly_eval_bound v G x h) f
    have coeff_sum_bounded : A (𝒞.W f) * c ^ (𝒞.W f).totalDegree ≤ B :=
      (Finset.single_le_sum (f := fun f => A (𝒞.W f) * c ^ (𝒞.W f).totalDegree)
        (fun f _ => mul_nonneg (hA _) (pow_nonneg (zero_le_one.trans hc) _))
        (Finset.mem_univ f)).trans (le_add_of_nonneg_left zero_le_one)
    have hμ0 : 0 ≤ ⨆ a, v (t' a) := Real.iSup_nonneg_of_nonnegHomClass v _
    calc v (z f) ≤ A (𝒞.W f) * (c ^ (𝒞.W f).totalDegree * (⨆ a, v (t' a)) ^ 𝒞.k₁) := h
      _ = (A (𝒞.W f) * c ^ (𝒞.W f).totalDegree) * (⨆ a, v (t' a)) ^ 𝒞.k₁ := by ring
      _ ≤ B * (⨆ a, v (t' a)) ^ 𝒞.k₁ := by gcongr
  have hnon : ∀ v : AbsoluteValue L' ℝ, IsNonarchimedean v → ∀ f,
      v (z f) ≤ (⨆ a, v (t' a)) ^ 𝒞.k₁ := by
    intro v boolean_component_weight f
    have h := hloc v (fun _ => 1) 1 le_rfl (fun _ => le_rfl)
      (fun G β hβ h => by rw [one_mul]; exact abs_val_poly_eval_nonarch_bound boolean_component_weight G x hβ h) f
    simpa using h
  have tower_degree_lower_bound : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_finrank_pos_6 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ L L').symm
  have log_b_nonneg : 0 ≤ Real.log B := Real.log_nonneg hB
  by_cases ht : t = 0
  · have h0 : ∀ v : AbsoluteValue L' ℝ, (⨆ a, v (t' a)) ^ 𝒞.k₁ ≤ 1 := by
      intro v
      have : ∀ a, v (t' a) = 0 := fun a => by simp [ht', ht]
      simp only [this, Real.iSup_const_zero]
      exact pow_le_one₀ le_rfl zero_le_one
    have h := mul_height_bound_via_power (x := fun _ : Unit => (1 : L'))
      (fun h => one_ne_zero (congr_fun h ())) z 0 hB
      (fun v _ f => by simpa using (gauss_theta_result v f).trans (mul_le_of_le_one_right (by linarith) (h0 v)))
      (fun v boolean_component_weight f => by
        simpa using (hnon v (AdmissibleAbsValues.isNonarchimedean v boolean_component_weight) f).trans (h0 v))
    rw [pow_zero, mul_one, totalWeight_eq_finrank] at h
    have h_eval_vanishes : logHeight z ≤ finrank ℚ L' * Real.log B := by
      rw [logHeight_eq_log_mulHeight, ← Real.log_pow]
      exact Real.log_le_log (mulHeight_pos _) h
    rw [ht, logHeight_zero, mul_zero, zero_div, zero_add, div_le_iff₀ h_finrank_pos_6]
    linarith
  · have h_t_prime_ne_zero : t' ≠ 0 := fun h => ht (funext fun a =>
      (algebraMap L L').injective (by simpa [ht'] using congr_fun h a))
    have h := mul_height_bound_via_power h_t_prime_ne_zero z 𝒞.k₁ hB (fun v _ f => gauss_theta_result v f)
      (fun v boolean_component_weight f => hnon v (AdmissibleAbsValues.isNonarchimedean v boolean_component_weight) f)
    rw [totalWeight_eq_finrank, ht', mulHeight_algebraMap_pow_finrank] at h
    have h_eval_vanishes : logHeight z ≤
        finrank ℚ L' * Real.log B + 𝒞.k₁ * (finrank L L' * logHeight t) := by
      rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
      calc _ ≤ Real.log (B ^ finrank ℚ L' * (mulHeight t ^ finrank L L') ^ 𝒞.k₁) :=
            Real.log_le_log (mulHeight_pos _) h
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            Real.log_pow]
    rw [div_le_iff₀ h_finrank_pos_6]
    have e : (𝒞.k₁ * logHeight t / finrank ℚ L + Real.log B) * finrank ℚ L' =
        finrank ℚ L' * Real.log B + 𝒞.k₁ * (finrank L L' * logHeight t) := by
      rw [hfin]
      field_simp
      ring
    linarith

end bounded_height_framework.gaussian_theta_transformations
