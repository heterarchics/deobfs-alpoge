module
public import Proofs.system_height_dichotomy

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence
open elimination_height_bounds diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

namespace regularity_lift_condition

variable {K F : Type} [Field K] [Field F]

def maps_to_approximation_maps (z : pointed_stalk_hom K F) (y : K) (y' : F) : Prop := ∃ h : y ∈ z.A, z.φ ⟨y, h⟩ = y'

variable {z : pointed_stalk_hom K F}

theorem maps_to_approximation_maps.is_unit_of_finite_step_cover (a : z.A) : maps_to_approximation_maps z a (z.φ a) := ⟨a.2, rfl⟩

theorem maps_to_approximation_maps.val_one_eq {y : K} {y' : F} (h : maps_to_approximation_maps z y y') : z.val y = y' := by
  obtain ⟨hy, rfl⟩ := h
  unfold pointed_stalk_hom.val
  simp [hy]

theorem maps_to_approximation_maps.maps_to_congr {y : K} {y' y'' : F} (h : maps_to_approximation_maps z y y') (e : y' = y'') : maps_to_approximation_maps z y y'' :=
  e ▸ h

theorem maps_to_approximation_maps.maps_to_zero {y' : F} (h : maps_to_approximation_maps z 0 y') : y' = 0 := by
  obtain ⟨h0, rfl⟩ := h
  have e : (⟨0, h0⟩ : z.A) = 0 := rfl
  rw [e, map_zero]

theorem maps_to_approximation_maps.add {a b : K} {a' b' : F} (ha : maps_to_approximation_maps z a a') (hb : maps_to_approximation_maps z b b') :
    maps_to_approximation_maps z (a + b) (a' + b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.add_mem ha hb, map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem maps_to_approximation_maps.sub_2 {a b : K} {a' b' : F} (ha : maps_to_approximation_maps z a a') (hb : maps_to_approximation_maps z b b') :
    maps_to_approximation_maps z (a - b) (a' - b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.sub_mem ha hb, map_sub z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem maps_to_approximation_maps.mul {a b : K} {a' b' : F} (ha : maps_to_approximation_maps z a a') (hb : maps_to_approximation_maps z b b') :
    maps_to_approximation_maps z (a * b) (a' * b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.mul_mem ha hb, map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem maps_to_approximation_maps.map_intCast_2 (n : ℤ) : maps_to_approximation_maps z (n : K) (n : F) := by
  simpa using maps_to_approximation_maps.is_unit_of_finite_step_cover (z := z) (n : z.A)

theorem maps_to_approximation_maps.natCast (n : ℕ) : maps_to_approximation_maps z (n : K) (n : F) := by
  simpa using maps_to_approximation_maps.is_unit_of_finite_step_cover (z := z) (n : z.A)

theorem maps_to_approximation_maps.one_inv_x {a : K} {a' : F} (ha : maps_to_approximation_maps z a a') (hi : a⁻¹ ∈ z.A) : maps_to_approximation_maps z a⁻¹ a'⁻¹ := by
  refine ⟨hi, ?_⟩
  obtain ⟨ha, rfl⟩ := ha
  by_cases h0 : a = 0
  · have e1 : (⟨a, ha⟩ : z.A) = 0 := Subtype.ext h0
    have e2 : (⟨a⁻¹, hi⟩ : z.A) = 0 := Subtype.ext (by simp [h0])
    rw [e1, e2, map_zero, inv_zero]
  · have e : (⟨a⁻¹, hi⟩ : z.A) * ⟨a, ha⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h0)
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, e, map_one])

theorem maps_to_approximation_maps.growth_bound_finset_sum {ι : Type} (s : Finset ι) {a : ι → K} {a' : ι → F} (h : ∀ i, maps_to_approximation_maps z (a i) (a' i)) :
    maps_to_approximation_maps z (∑ i ∈ s, a i) (∑ i ∈ s, a' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using maps_to_approximation_maps.is_unit_of_finite_step_cover (z := z) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

theorem maps_to_approximation_maps.det {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n K} {M' : Matrix n n F}
    (h : ∀ i j, maps_to_approximation_maps z (M i j) (M' i j)) : maps_to_approximation_maps z M.det M'.det := by
  choose hm frame_derivative_formula using h
  let N : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hm i j⟩
  have e1 : ((N.det : z.A) : K) = M.det := by
    rw [show ((N.det : z.A) : K) = z.A.subtype N.det from rfl, RingHom.map_det]
    congr 1
  have e2 : z.φ N.det = M'.det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact frame_derivative_formula i j
  have h := maps_to_approximation_maps.is_unit_of_finite_step_cover (z := z) N.det
  rwa [e2, e1] at h

theorem maps_to_approximation_maps.aeval {ι : Type} {X : ι → K} {x : ι → F} (hX : ∀ l, maps_to_approximation_maps z (X l) (x l))
    (p : MvPolynomial ι ℤ) : maps_to_approximation_maps z (aeval X p) (aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using maps_to_approximation_maps.map_intCast_2 (z := z) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (hX l)

theorem derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation ℚ K K) (Y : ι → K)
    (p : MvPolynomial ι ℤ) : D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) = aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) = Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_congr rfl fun l _ => by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

theorem approx_log_derivative_quotient [CharZero K] (D : Derivation ℚ K K) (c : ℕ) {p q : K} {p' q' dp dq : F} (hp : maps_to_approximation_maps z p p')
    (hq : maps_to_approximation_maps z q q') (h_inv_ge_one : q⁻¹ ∈ z.A) (factorial_smul_divided_power : maps_to_approximation_maps z (D p) dp) (h_q_in_omega_set : maps_to_approximation_maps z (D q) dq)
    (hu : (p / q + c)⁻¹ ∈ z.A) :
    maps_to_approximation_maps z (D (p / q + c) / (p / q + c)) ((dp * q' - p' * dq) / q' ^ 2 / (p' / q' + c)) := by
  have hu' : maps_to_approximation_maps z (p / q + c) (p' / q' + c) := by
    simp only [div_eq_mul_inv]
    exact (hp.mul (hq.one_inv_x h_inv_ge_one)).add (maps_to_approximation_maps.natCast c)
  have e : D (p / q + c) / (p / q + c) = q⁻¹ * q⁻¹ * (q * D p - p * D q) * (p / q + c)⁻¹ := by
    rw [map_add, D.leibniz_div, D.map_natCast, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [e]
  exact ((((hq.one_inv_x h_inv_ge_one).mul (hq.one_inv_x h_inv_ge_one)).mul ((hq.mul factorial_smul_divided_power).sub_2 (hp.mul h_q_in_omega_set))).mul (hu'.one_inv_x hu)).maps_to_congr
    (by ring)

theorem jacobian_uniqueness (S : System) {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hx : S.valid_induction_hypothesis x v) (s : S.σ)
    (w : S.σ ⊕ S.ν → F) (h1 : ∀ t, w (.inl t) = if s = t then 1 else 0)
    (h2 : ∀ i, ∑ l, w l * aeval x (pderiv l (S.ρ i)) = 0) : w = v s := by
  obtain ⟨-, det_bound_divisibility, hv1, global_presentation_existence_conjecture_trivial⟩ := hx
  set δ : S.ν → F := fun j => w (.inr j) - v s (.inr j) with hδ
  have hmul : (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).mulVec δ = 0 := by
    funext i
    have e1 := h2 i
    have e2 := global_presentation_existence_conjecture_trivial s i
    rw [Fintype.sum_sum_type] at e1 e2
    simp only [h1] at e1
    simp only [hv1] at e2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, hδ]
    rw [Finset.sum_congr rfl fun j _ => (by ring : aeval x (pderiv (.inr j) (S.ρ i)) * (w (.inr j) - v s (.inr j)) =
      w (.inr j) * aeval x (pderiv (.inr j) (S.ρ i)) - v s (.inr j) * aeval x (pderiv (.inr j) (S.ρ i))),
      Finset.sum_sub_distrib]
    linear_combination e1 - e2
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility hmul
  funext l
  cases l with
  | inl t => rw [h1, hv1]
  | inr j => exact sub_eq_zero.1 (congrFun h0 j)

def pad_with_one {S : System} {lead : S.B → S.σ} (M : S.auxiliary_polynomial_system_height_bound_transcendence lead) (k : S.Frame) (i : Fin M.P.n) : M.P.K :=
  S.frame_ratio lead M.X k (M.free i)

end regularity_lift_condition

open regularity_lift_condition

theorem frames_property_linear_growth_main : frames_property_with_linear_growth := by
  intro h_height_bound_33 S lead M ε hε
  classical
  obtain ⟨G₀, hG₀⟩ := h_height_bound_33 M.P
    {k : S.Frame // (∀ i, pad_with_one M k i ≠ 0) ∧ M.P.determinant_ratio (pad_with_one M k) ≠ 0} (fun k => pad_with_one M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.shift_deriv p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (pad_with_one M p.1 p.2)⁻¹), fun d => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d (Set.mem_univ d)
  refine ⟨C, ?_⟩
  intro F _ _ hd x v z hx _ hG hq hX a b ha hb
  have maps_to_approx : ∀ l, maps_to_approximation_maps z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have shift_deriv_mem_2 : ∀ j l, M.P.shift_deriv j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.shift_deriv p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (pad_with_one M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (pad_with_one M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have homogeneous_poly_deriv_at_zero : ∀ j l, maps_to_approximation_maps z (M.P.shift_deriv j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, shift_deriv_mem_2 j l⟩) = v (M.free j).1 := by
      refine jacobian_uniqueness S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, shift_deriv_mem_2 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, shift_deriv_mem_2 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have frame_derivative_formula := maps_to_approximation_maps.growth_bound_finset_sum Finset.univ fun l =>
          (maps_to_approximation_maps.aeval maps_to_approx (pderiv l (S.ρ i))).mul (maps_to_approximation_maps.is_unit_of_finite_step_cover (z := z) ⟨_, shift_deriv_mem_2 j l⟩)
        rw [← derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations, M.zero i, map_zero] at frame_derivative_formula
        rw [← frame_derivative_formula.maps_to_zero]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨shift_deriv_mem_2 j l, congrFun hw l⟩
  have hU : ∀ k i, maps_to_approximation_maps z (pad_with_one M k i) (S.frame_ratio lead x k (M.free i)) := by
    intro k i
    simp only [pad_with_one, System.frame_ratio, div_eq_mul_inv]
    exact ((maps_to_approx _).mul ((maps_to_approx _).one_inv_x (hinv _))).add (maps_to_approximation_maps.natCast _)
  have left_kernel_of_one_minus_eps : ∀ k, maps_to_approximation_maps z (M.P.determinant_ratio (pad_with_one M k)) (S.regulator_determinant lead x v k) := by
    intro k
    have h := maps_to_approximation_maps.det (z := z) (M := Matrix.of fun i j => M.P.shift_deriv j (pad_with_one M k i) / pad_with_one M k i)
      fun i j => approx_log_derivative_quotient (M.P.shift_deriv j) (k.2.2 (M.free i) : ℕ) (maps_to_approx _) (maps_to_approx _) (hinv _) (homogeneous_poly_deriv_at_zero j _)
        (homogeneous_poly_deriv_at_zero j _) (hUinv k i)
    refine h.maps_to_congr ?_
    rw [System.regulator_determinant, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have h_frame_cond : ∀ k, (S.regulator_determinant lead x v k ≠ 0 ∧ ∀ t, S.frame_ratio lead x k t ≠ 0) →
      (∀ i, pad_with_one M k i ≠ 0) ∧ M.P.determinant_ratio (pad_with_one M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.maps_to_zero
    · have h := left_kernel_of_one_minus_eps k
      rw [h0] at h
      exact h.maps_to_zero
  have key := hC F hd z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, h_frame_cond _ (ha w)⟩) (fun w => ⟨b w, h_frame_cond _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold height_sum_diophantine_approximation_framework_2_2
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(left_kernel_of_one_minus_eps (a w)).val_one_eq]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.frame_ratio lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (pad_with_one M (b w) i)) ≠ 1 := by
      have frame_derivative_formula : ∀ i, z.val (pad_with_one M (b w) i) = S.frame_ratio lead x (b w) (M.free i) := fun i => (hU (b w) i).val_one_eq
      simp only [frame_derivative_formula]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(left_kernel_of_one_minus_eps (b w)).val_one_eq]
    by_cases h : ∃ t, w (S.frame_ratio lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

end bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence
