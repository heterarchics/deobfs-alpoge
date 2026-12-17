import Proofs.witt_poly_reindex_coeff
import Auxiliary.witt_vector_teichmuller
import Auxiliary.witt_teichmuller_twist

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open valuation_weight_filtration bounded_height_framework.height_bound_implications.Core

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem coeff_sub_zmod_vanishes {n : ℕ} (a x : WittVector p S) (hx : witt_verschiebung_teichmuller.Z n x) {j : ℕ}
    (hj : j < n) :
    (a - x).coeff j = a.coeff j := by
  have ht : WittVector.truncate n (a - x) = WittVector.truncate n a := by
    have h0 : WittVector.truncate n x = 0 := by
      ext i
      rw [WittVector.coeff_truncate, hx i i.2, TruncatedWittVector.coeff_zero]
    rw [map_sub, h0, sub_zero]
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) ht
  simpa only [WittVector.coeff_truncate] using this

theorem power_of_vanishing_zeroth_coeff [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0) (k : ℕ) :
    witt_verschiebung_teichmuller.Z k (E ^ k) := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    exact witt_verschiebung_teichmuller.Z.mul ih fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hE

private theorem teichmuller_power_decomposition (n : ℕ) (D : WittVector p S) :
    D * witt_vector_char_poly_partial_sum n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have hinv : witt_vector_char_poly_partial_sum n D = ∑ k ∈ Finset.range n,
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
      WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) := by
    unfold witt_vector_char_poly_partial_sum
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
    ring
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0)))
      (WittVector.teichmuller p (D.coeff 0)) n
  rw [hinv]
  generalize WittVector.teichmuller p (D.coeff 0) = T at h ⊢
  generalize ∑ k ∈ Finset.range n, (-(D - T)) ^ k * T ^ (n - 1 - k) = s at h ⊢
  generalize hE : D - T = E at h ⊢
  linear_combination (-1 : WittVector p S) * h + s * hE

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring

open bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring in
theorem bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.teichmuller_power_congruence_result : bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.teichmuller_power_congruence := by
  intro p _ S _ _ n D j hj
  rw [teichmuller_power_decomposition, neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
  refine coeff_sub_zmod_vanishes _ _ ?_ hj
  have hE : (D - WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0 := by
    change WittVector.constantCoeff (D - WittVector.teichmuller p (D.coeff 0)) = 0
    rw [map_sub]
    change D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  simpa using valuation_weight_filtration.witt_verschiebung_teichmuller.Z.mul (i := 0) (fun i hi => absurd hi (Nat.not_lt_zero i))
      (power_of_vanishing_zeroth_coeff hE n)

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.height_bound_implications.Core

def witt_vector_subgroup_from_scaled (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (witt_mv_polynomial K n ι) where
  F x := (weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : witt_mv_polynomial K n ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hb

theorem witt_vector_truncation_shift {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m D) : valuation_weight_filtration.coeff_in_filter_scaled Φ ((n : ℤ) - 1) m (witt_vector_char_poly_partial_sum n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := valuation_weight_filtration.coeff_in_filter_scaled.norm_bound_teichmuller h0
  have hs : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.tag_negate
  have hneg : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (-1 : WittVector p S) := (valuation_weight_filtration.coeff_in_filter_scaled.one_2 (Φ := Φ) (m := m)).tag_negate
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).approx_eq_gamma (by omega)

theorem frobenius_coefficient_bound_witt_vector_filtration_and_weighted_graded_3 : verschiebung_norm_bound := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have h_mem_ideal_3 : valuation_weight_filtration.coeff_in_filter_scaled (witt_vector_subgroup_from_scaled p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := witt_vector_truncation_shift n h_mem_ideal_3
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (witt_vector_char_poly_partial_sum n D).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.tag_negate j (by omega)
    change (-witt_vector_char_poly_partial_sum n D).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.height_bound_implications.Core

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

theorem filter_monotone_in_gamma {ι : Type} (ω : ι → ℝ) {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω γ' := by
  intro P hP
  exact mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hP a ha).trans h

theorem C_mem {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (r : K) :
    (C r : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_C] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (if_neg (Ne.symm h))
  subst h0
  simp [degree_2]

def scaled_filter_def {ι : Type} (τ : ι → ℝ) (u : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (witt_mv_polynomial K n ι) where
  F x := (weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : witt_mv_polynomial K n ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact C_mem p K τ 1
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hb

theorem scaled_filter_monotone {ι : Type} (τ : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (scaled_filter_def p K n τ u).F := by
  intro x y hxy P hP
  exact filter_monotone_in_gamma p K n τ (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hP

theorem algebra_map_in_scaled_filter_zero {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (witt_mv_polynomial K n ι) r ∈ (scaled_filter_def p K n τ u).F 0 := by
  show algebraMap K (witt_mv_polynomial K n ι) r ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (((0 : ℤ) : ℝ) * u)
  rw [Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact C_mem p K τ r

theorem bounded_tau_implies_condition {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀) (l : ι)
    {m : ℕ} (hm : m < n) :
    valuation_weight_filtration.coeff_in_filter_scaled (scaled_filter_def p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m (teichm_ller_lift p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := lt_of_le_of_lt hj hm
  show (teichm_ller_lift p (fun _ : ι => n) K l).coeff j ∈
    weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n))
  rw [show (teichm_ller_lift p (fun _ : ι => n) K l).coeff j =
      MvPolynomial.X (⟨(l, j), hjn⟩ : tree_node_tree_pullback_submodule fun _ : ι => n) by simp [teichm_ller_lift, hjn]; rfl]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  classical
  have hs : a ∈ ({Finsupp.single (⟨(l, j), hjn⟩ : tree_node_tree_pullback_submodule fun _ : ι => n) 1} : Finset _) := by
    rw [← MvPolynomial.support_X (R := K)]
    exact ha
  have h0 : a = Finsupp.single (⟨(l, j), hjn⟩ : tree_node_tree_pullback_submodule fun _ : ι => n) 1 := Finset.mem_singleton.1 hs
  subst h0
  show Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => n => τ v.1.1 * monomial_weight p v)
    (Finsupp.single (⟨(l, j), hjn⟩ : tree_node_tree_pullback_submodule fun _ : ι => n) 1) ≤ _
  refine (Finsupp.weight_single ..).trans_le ?_
  show (1 : ℕ) • (τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ≤ _
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  rw [one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) hp
    _ = (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

theorem valuation_poly_eval_mul_bound {σ S : Type} [CommRing S] [Algebra K S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S}
    (hm : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ}
    {x : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hx : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (x i)) {P : MvPolynomial σ (WittVector p K)} {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ (e * γ) m (eval₂Hom (WittVector.map (algebraMap K S)) x P) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun a ha => ?_
  have H_product_rule : ∀ s : Finset σ, valuation_weight_filtration.coeff_in_filter_scaled Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, x i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using valuation_weight_filtration.coeff_in_filter_scaled.one_2
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hx i).pow (a i)).mul ih).approx_eq_gamma (by push_cast; ring)
  refine ((valuation_weight_filtration.coeff_in_filter_scaled.card_le_pow_self hK (P.coeff a)).mul (H_product_rule a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

end

theorem rational_function_norm_bound_result : homogeneous_degree_bounds_2 := by
  intro p _ K _ _ n α β den num c τ t₀ hden hnum ht₀ hτ j hj
  have hu : 0 ≤ t₀ * p / (p : ℝ) ^ n := by positivity
  have hm := scaled_filter_monotone p K n (ι := α ⊕ β) τ hu
  have hK := algebra_map_in_scaled_filter_zero p K n (ι := α ⊕ β) τ (t₀ * p / (p : ℝ) ^ n)
  have huni : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (scaled_filter_def p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (teichm_ller_lift p (fun _ : α ⊕ β => n) K l) :=
    fun l => bounded_tau_implies_condition p K n (fun l => (hτ l).2) l hj
  have hD : valuation_weight_filtration.coeff_in_filter_scaled (scaled_filter_def p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (witt_vector_inl_embedding p K n (β := β) den) :=
    valuation_poly_eval_mul_bound p K hm hK zero_le_one (fun a => huni (.inl a)) hden
  have hW : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (scaled_filter_def p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (witt_vector_eval_hom p K (fun a => teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)) (num l)) :=
    fun l => valuation_poly_eval_mul_bound p K hm hK zero_le_one (fun a => huni (.inl a)) (hnum l)
  refine ⟨?_, fun l => ?_⟩
  · have h : (witt_vector_inl_embedding p K n (β := β) den).coeff j ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hD j le_rfl
    have e : ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h
  · have hrel : valuation_weight_filtration.coeff_in_filter_scaled (scaled_filter_def p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
        (rel p K n den num l) := by
      show valuation_weight_filtration.coeff_in_filter_scaled _ _ j (witt_vector_eval_hom p K (fun a => teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)) den *
        teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inr l) -
        witt_vector_eval_hom p K (fun a => teichm_ller_lift p (fun _ : α ⊕ β => n) K (.inl a)) (num l))
      rw [sub_eq_add_neg]
      exact valuation_weight_filtration.coeff_in_filter_scaled.add ((hD.mul (huni (.inr l))).approx_eq_gamma (by ring)) ((hW l).tag_negate.mono hm (by omega))
    have h : (rel p K n den num l).coeff j ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) :=
                                                              hrel j le_rfl
    have e : (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring

end

end
