module
public import Proofs.transcendental_height_valuations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds
open Height AdmissibleAbsValues

section Local
variable {F : Type} [Field F] {ι : Type} [Fintype ι]

private def lift_monotone_x (x : ι → F) (v : AbsoluteValue F ℝ) : ℝ := ∏ i, max (v (x i)) 1

private lemma max_prod_absolute_value_ge_one (x : ι → F) (v : AbsoluteValue F ℝ) : 1 ≤ lift_monotone_x x v := by
  have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : ι => (1 : ℝ))
    (g := fun i => max (v (x i)) 1) (fun _ _ => zero_le_one) (fun _ _ => le_max_right _ _)
  simpa [lift_monotone_x] using h

private lemma max_prod_absolute_value_upper_bound (x : ι → F) (v : AbsoluteValue F ℝ) (i : ι) : v (x i) ≤ lift_monotone_x x v := by
  classical
  have h1 : 1 ≤ ∏ j ∈ Finset.univ.erase i, max (v (x j)) 1 := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ.erase i) (f := fun _ : ι => (1 : ℝ))
      (g := fun j => max (v (x j)) 1) (fun _ _ => zero_le_one) (fun _ _ => le_max_right _ _)
  rw [lift_monotone_x, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact (le_max_left _ _).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) h1)

private def bounded_by_power_heights_valuations_kahler (x : ι → F) (n : ℕ) (C : ℝ) (z : F) : Prop :=
  ∀ v : AbsoluteValue F ℝ, v z ≤ C * lift_monotone_x x v ^ n ∧ (IsNonarchimedean v → v z ≤ lift_monotone_x x v ^ n)

private lemma bounded_by_power_mono_heights_valuations_kahler {x : ι → F} {n n' : ℕ} {C C' : ℝ} {z : F} (h : bounded_by_power_heights_valuations_kahler x n C z)
    (hn : n ≤ n') (hC : C ≤ C') (valuation_compat_3 : 0 ≤ C) : bounded_by_power_heights_valuations_kahler x n' C' z := by
  intro v
  have hg := max_prod_absolute_value_ge_one x v
  have hp : lift_monotone_x x v ^ n ≤ lift_monotone_x x v ^ n' := pow_le_pow_right₀ hg hn
  have hp0 : 0 ≤ lift_monotone_x x v ^ n := by positivity
  refine ⟨(h v).1.trans ?_, fun boolean_component_weight => ((h v).2 boolean_component_weight).trans hp⟩
  calc C * lift_monotone_x x v ^ n ≤ C * lift_monotone_x x v ^ n' := mul_le_mul_of_nonneg_left hp valuation_compat_3
    _ ≤ C' * lift_monotone_x x v ^ n' := mul_le_mul_of_nonneg_right hC (by positivity)

private lemma bounded_by_power_zero (x : ι → F) (n : ℕ) {C : ℝ} (hC : 0 ≤ C) : bounded_by_power_heights_valuations_kahler x n C 0 :=
  fun v => by simpa using ⟨mul_nonneg hC (pow_nonneg (zero_le_one.trans (max_prod_absolute_value_ge_one x v)) n),
    fun _ => pow_nonneg (zero_le_one.trans (max_prod_absolute_value_ge_one x v)) n⟩

private lemma bounded_by_power_one (x : ι → F) (n : ℕ) : bounded_by_power_heights_valuations_kahler x n 1 1 :=
  fun v => by simpa using ⟨one_le_pow₀ (max_prod_absolute_value_ge_one x v), fun _ => one_le_pow₀ (max_prod_absolute_value_ge_one x v)⟩

private lemma bounded_by_power_coord (x : ι → F) (i : ι) : bounded_by_power_heights_valuations_kahler x 1 1 (x i) :=
  fun v => by simpa using ⟨max_prod_absolute_value_upper_bound x v i, fun _ => max_prod_absolute_value_upper_bound x v i⟩

private lemma bounded_by_power_neg {x : ι → F} {n : ℕ} {C : ℝ} {z : F} (h : bounded_by_power_heights_valuations_kahler x n C z) :
    bounded_by_power_heights_valuations_kahler x n C (-z) := fun v => by rw [map_neg_eq_map]; exact h v

private lemma bounded_by_power_mul_heights_valuations_kahler {x : ι → F} {n n' : ℕ} {C C' : ℝ} {a b : F} (ha : bounded_by_power_heights_valuations_kahler x n C a)
    (hb : bounded_by_power_heights_valuations_kahler x n' C' b) (hC : 0 ≤ C) : bounded_by_power_heights_valuations_kahler x (n + n') (C * C') (a * b) := by
  intro v
  have hg0 : 0 ≤ lift_monotone_x x v := zero_le_one.trans (max_prod_absolute_value_ge_one x v)
  rw [map_mul, pow_add]
  refine ⟨?_, fun boolean_component_weight => ?_⟩
  · calc v a * v b ≤ (C * lift_monotone_x x v ^ n) * (C' * lift_monotone_x x v ^ n') :=
          mul_le_mul (ha v).1 (hb v).1 (v.nonneg b) (mul_nonneg hC (pow_nonneg hg0 _))
      _ = C * C' * (lift_monotone_x x v ^ n * lift_monotone_x x v ^ n') := by ring
  · exact mul_le_mul ((ha v).2 boolean_component_weight) ((hb v).2 boolean_component_weight) (v.nonneg b) (pow_nonneg hg0 _)

private lemma bounded_by_power_sum {α : Type} {x : ι → F} {n : ℕ} {C : ℝ} (s : Finset α) (f : α → F)
    (h : ∀ a ∈ s, bounded_by_power_heights_valuations_kahler x n C (f a)) : bounded_by_power_heights_valuations_kahler x n (s.card * C) (∑ a ∈ s, f a) := by
  intro v
  have hg0 : 0 ≤ lift_monotone_x x v ^ n := pow_nonneg (zero_le_one.trans (max_prod_absolute_value_ge_one x v)) n
  refine ⟨?_, fun boolean_component_weight => ?_⟩
  · calc v (∑ a ∈ s, f a) ≤ ∑ a ∈ s, v (f a) := AbsoluteValue.sum_le v s f
      _ ≤ ∑ _a ∈ s, C * lift_monotone_x x v ^ n := Finset.sum_le_sum fun a ha => (h a ha v).1
      _ = s.card * C * lift_monotone_x x v ^ n := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · exact (boolean_component_weight.apply_sum_le).trans (Real.iSup_le (fun a => (h a.1 a.2 v).2 boolean_component_weight) hg0)

end Local

section Poly
variable {F : Type} [Field F] {ι : Type} [Fintype ι]

private def poly_bounded_by_power (x : ι → F) (d n : ℕ) (C : ℝ) (p : F[X]) : Prop :=
  p.natDegree ≤ d ∧ ∀ j, bounded_by_power_heights_valuations_kahler x n C (p.coeff j)

private lemma poly_bounded_by_power.mono {x : ι → F} {d d' n n' : ℕ} {C C' : ℝ} {p : F[X]}
    (h : poly_bounded_by_power x d n C p) (hd : d ≤ d') (hn : n ≤ n') (hC : C ≤ C') (valuation_compat_3 : 0 ≤ C) :
    poly_bounded_by_power x d' n' C' p :=
  ⟨h.1.trans hd, fun j => bounded_by_power_mono_heights_valuations_kahler (h.2 j) hn hC valuation_compat_3⟩

private lemma poly_bounded_by_power_mul {x : ι → F} {d d' n n' : ℕ} {C C' : ℝ} {p q : F[X]}
    (hp : poly_bounded_by_power x d n C p) (hq : poly_bounded_by_power x d' n' C' q) (hC : 0 ≤ C) (hC' : 0 ≤ C') :
    poly_bounded_by_power x (d + d') (n + n') ((d + d' + 1) * (C * C')) (p * q) := by
  have total_coeff_degree : (p * q).natDegree ≤ d + d' := natDegree_mul_le.trans (add_le_add hp.1 hq.1)
  refine ⟨total_coeff_degree, fun k => ?_⟩
  have h0 : (0 : ℝ) ≤ (d + d' + 1) * (C * C') := mul_nonneg (by positivity) (mul_nonneg hC hC')
  by_cases hk : d + d' < k
  · rw [coeff_eq_zero_of_natDegree_lt (total_coeff_degree.trans_lt hk)]
    exact bounded_by_power_zero x _ h0
  · rw [coeff_mul]
    have hs := bounded_by_power_sum (Finset.HasAntidiagonal.antidiagonal k)
      (fun z : ℕ × ℕ => p.coeff z.1 * q.coeff z.2)
      (fun z _ => bounded_by_power_mul_heights_valuations_kahler (hp.2 z.1) (hq.2 z.2) hC)
    refine bounded_by_power_mono_heights_valuations_kahler hs le_rfl ?_ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC hC'))
    rw [Finset.Nat.card_antidiagonal]
    have : ((k + 1 : ℕ) : ℝ) ≤ d + d' + 1 := by exact_mod_cast (by omega : k + 1 ≤ d + d' + 1)
    exact mul_le_mul_of_nonneg_right this (mul_nonneg hC hC')

private lemma poly_bounded_by_power_sum {α : Type} {x : ι → F} {d n : ℕ} {C : ℝ} (s : Finset α)
    (f : α → F[X]) (h : ∀ a ∈ s, poly_bounded_by_power x d n C (f a)) :
    poly_bounded_by_power x d n (s.card * C) (∑ a ∈ s, f a) :=
  ⟨natDegree_sum_le_of_forall_le _ _ fun a ha => (h a ha).1, fun j => by
    rw [finsetSum_coeff]; exact bounded_by_power_sum s _ fun a ha => (h a ha).2 j⟩

private lemma poly_bounded_by_power_smul_unit {x : ι → F} {d n : ℕ} {C : ℝ} {p : F[X]}
    (h : poly_bounded_by_power x d n C p) (u : ℤˣ) : poly_bounded_by_power x d n C (u • p) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · exact ⟨by rw [Units.neg_smul, one_smul, natDegree_neg]; exact h.1,
      fun j => by rw [Units.neg_smul, one_smul, coeff_neg]; exact bounded_by_power_neg (h.2 j)⟩

private lemma poly_bounded_by_power_one (x : ι → F) (d n : ℕ) : poly_bounded_by_power x d n 1 1 :=
  ⟨by simp, fun j => by
    rw [coeff_one]; split_ifs; exacts [bounded_by_power_one x n, bounded_by_power_zero x n zero_le_one]⟩

private lemma poly_bounded_by_power_prod {α : Type} {x : ι → F} {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (s : Finset α) (f : α → F[X]) (h : ∀ a ∈ s, poly_bounded_by_power x d 1 C (f a)) :
    poly_bounded_by_power x (s.card * d) s.card (((s.card * d + 1 : ℕ) * C) ^ s.card) (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using poly_bounded_by_power_one x 0 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have ih' := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have hB : (0 : ℝ) ≤ ((s.card * d + 1 : ℕ) * C) ^ s.card :=
      pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) _
    have hm := poly_bounded_by_power_mul (h a (Finset.mem_insert_self a s)) ih' hC hB
    refine hm.mono (le_of_eq (by ring)) (le_of_eq (by ring)) ?_
      (mul_nonneg (by positivity) (mul_nonneg hC hB))
    have hAB : ((s.card * d + 1 : ℕ) : ℝ) * C ≤ (((s.card + 1) * d + 1 : ℕ) : ℝ) * C :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by nlinarith : s.card * d + 1 ≤
        (s.card + 1) * d + 1)) hC
    have hA : (0 : ℝ) ≤ ((s.card * d + 1 : ℕ) : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) hC
    calc ((d : ℝ) + (s.card * d : ℕ) + 1) * (C * (((s.card * d + 1 : ℕ) : ℝ) * C) ^ s.card)
        = ((((s.card + 1) * d + 1 : ℕ) : ℝ) * C) * (((s.card * d + 1 : ℕ) : ℝ) * C) ^ s.card := by
          push_cast; ring
      _ ≤ ((((s.card + 1) * d + 1 : ℕ) : ℝ) * C) * ((((s.card + 1) * d + 1 : ℕ) : ℝ) * C) ^
          s.card := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hAB _) (hA.trans hAB)
      _ = _ := by rw [← pow_succ']

private lemma poly_bounded_by_power_det {x : ι → F} {s d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (M : Matrix (Fin s) (Fin s) F[X]) (h : ∀ i j, poly_bounded_by_power x d 1 C (M i j)) :
    poly_bounded_by_power x (s * d) s (s.factorial * (((s * d + 1 : ℕ) * C) ^ s)) M.det := by
  rw [Matrix.det_apply]
  have := poly_bounded_by_power_sum (Finset.univ : Finset (Equiv.Perm (Fin s))) _ (fun σ _ =>
    poly_bounded_by_power_smul_unit (poly_bounded_by_power_prod hC Finset.univ (fun i => M (σ i) i)
      (fun i _ => h _ _)) (Equiv.Perm.sign σ))
  simpa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using this


private lemma approximation_base_case_heights_valuations_kahler (x : ι → F) (d n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    poly_bounded_by_power x d n C 0 :=
  ⟨by simp, fun j => by rw [coeff_zero]; exact bounded_by_power_zero x n hC⟩

private lemma approximation_from_polynomial_heights_valuations_kahler {x : ι → F} {g : ℕ} {p : F[X]} (hp : p.natDegree ≤ g)
    (h : ∀ j : Fin (g + 1), ∃ c, x c = p.coeff j) : poly_bounded_by_power x g 1 1 p := by
  refine ⟨hp, fun j => ?_⟩
  by_cases hj : j ≤ g
  · obtain ⟨c, hc⟩ := h ⟨j, by omega⟩
    have hc' : x c = p.coeff j := hc
    rw [← hc']
    exact bounded_by_power_coord x c
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact bounded_by_power_zero x 1 zero_le_one

end Poly

section Height
variable {F : Type} [Field F] {ι : Type} [Fintype ι]
open Function

private lemma max_absval_has_finite_support [AdmissibleAbsValues F] (y : F) :
    (fun v : nonarchAbsVal (K := F) ↦ max (v.val y) 1).HasFiniteMulSupport := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [HasFiniteMulSupport]
  · exact (hasFiniteMulSupport hy).max hasFiniteMulSupport_one

private lemma mulHeight_bound_from_approximation [AdmissibleAbsValues F] (x : ι → F) {n : ℕ} {C : ℝ}
    (hC : 1 ≤ C) {z : F} (hz : bounded_by_power_heights_valuations_kahler x n C z) :
    mulHeight₁ z ≤ C ^ totalWeight F * ∏ i, mulHeight₁ (x i) ^ n := by
  have hg1 := max_prod_absolute_value_ge_one x
  have gauss_theta_result : (archAbsVal.map fun v ↦ max (v z) 1).prod ≤
      C ^ totalWeight F * (archAbsVal.map fun v ↦ lift_monotone_x x v ^ n).prod := by
    calc _ ≤ (archAbsVal.map fun v ↦ C * lift_monotone_x x v ^ n).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => zero_le_one.trans (le_max_right _ _))
            (fun v _ => max_le (hz v).1 (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (hg1 v))))
      _ = _ := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, totalWeight]
  have hfin := max_absval_has_finite_support (F := F)
  have h_support_finite_6 : (fun v : nonarchAbsVal (K := F) ↦ lift_monotone_x x v.val ^ n).HasFiniteMulSupport :=
    (HasFiniteMulSupport.prod (fun i => hfin (x i)) Finset.univ).pow n
  have hna : ∏ᶠ v : nonarchAbsVal (K := F), max (v.val z) 1 ≤
      ∏ᶠ v : nonarchAbsVal (K := F), lift_monotone_x x v.val ^ n :=
    finprod_le_finprod₀ (hfin z) (fun v => zero_le_one.trans (le_max_right _ _)) h_support_finite_6
      (fun v => max_le ((hz v.val).2 (isNonarchimedean v.val v.2)) (one_le_pow₀ (hg1 v.val)))
  have e1 : (archAbsVal.map fun v ↦ lift_monotone_x x v ^ n).prod =
      ∏ i, (archAbsVal.map fun v ↦ max (v (x i)) 1).prod ^ n := by
    calc (archAbsVal.map fun v ↦ lift_monotone_x x v ^ n).prod
        = (archAbsVal.map fun v ↦ ∏ i, max (v (x i)) 1 ^ n).prod := by
          simp only [lift_monotone_x, Finset.prod_pow]
      _ = ∏ i, (archAbsVal.map fun v ↦ max (v (x i)) 1 ^ n).prod :=
          Multiset.prod_map_prod_map _ _
      _ = _ := by simp only [Multiset.prod_map_pow]
  have e2 : ∏ᶠ v : nonarchAbsVal (K := F), lift_monotone_x x v.val ^ n =
      ∏ i, (∏ᶠ v : nonarchAbsVal (K := F), max (v.val (x i)) 1) ^ n := by
    calc ∏ᶠ v : nonarchAbsVal (K := F), lift_monotone_x x v.val ^ n
        = ∏ᶠ v : nonarchAbsVal (K := F), ∏ i ∈ Finset.univ, max (v.val (x i)) 1 ^ n := by
          simp only [lift_monotone_x, Finset.prod_pow]
      _ = ∏ i ∈ Finset.univ, ∏ᶠ v : nonarchAbsVal (K := F), max (v.val (x i)) 1 ^ n :=
          finprod_prod_comm _ _ fun i _ => (hfin (x i)).pow n
      _ = _ := Finset.prod_congr rfl fun i _ => (finprod_pow (hfin (x i)) n).symm
  have eval_rename_sum_inr_eq_aeval_map : ∏ i, mulHeight₁ (x i) ^ n = (archAbsVal.map fun v ↦ lift_monotone_x x v ^ n).prod *
      ∏ᶠ v : nonarchAbsVal (K := F), lift_monotone_x x v.val ^ n := by
    rw [e1, e2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Height.mulHeight₁_eq, mul_pow]
  rw [Height.mulHeight₁_eq, eval_rename_sum_inr_eq_aeval_map, ← mul_assoc]
  exact mul_le_mul gauss_theta_result hna (finprod_nonneg fun v => zero_le_one.trans (le_max_right _ _))
    (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _)
      (Multiset.prod_nonneg fun a ha => by
        obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 ha
        exact pow_nonneg (zero_le_one.trans (hg1 v)) _))

private lemma logHeight_bound_from_approximation [NumberField F] (x : ι → F) {n : ℕ} {C : ℝ} (hC : 1 ≤ C) {z : F}
    (hz : bounded_by_power_heights_valuations_kahler x n C z) : ht z ≤ Real.log C + n * ∑ i, ht (x i) := by
  have h := mulHeight_bound_from_approximation x hC hz
  have hw : (totalWeight F : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hP : (∏ i, mulHeight₁ (x i) ^ n) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (mulHeight₁_ne_zero _)
  have nonvanishing_log_representation : logHeight₁ z ≤ totalWeight F * Real.log C + n * ∑ i, logHeight₁ (x i) := by
    rw [logHeight₁_eq_log_mulHeight₁]
    calc Real.log (mulHeight₁ z) ≤ Real.log (C ^ totalWeight F * ∏ i, mulHeight₁ (x i) ^ n) :=
          Real.log_le_log (mulHeight₁_pos z) h
      _ = _ := by
          rw [Real.log_mul (pow_ne_zero _ (by linarith)) hP, Real.log_pow,
            Real.log_prod (fun i _ => pow_ne_zero _ (mulHeight₁_ne_zero _)), Finset.mul_sum]
          simp only [Real.log_pow, logHeight₁_eq_log_mulHeight₁]
  have e : ∀ y : F, ht y = logHeight₁ y / finrank ℚ F := fun y => rfl
  simp only [e]
  rw [← Finset.sum_div, div_le_iff₀ hd]
  have : (Real.log C + n * ((∑ i, logHeight₁ (x i)) / finrank ℚ F)) * finrank ℚ F =
      finrank ℚ F * Real.log C + n * ∑ i, logHeight₁ (x i) := by
    field_simp
  rw [this, ← hw]
  exact nonvanishing_log_representation

end Height

section Model
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def eval_poly_in_poly (t y : K) (A : F[X][X]) : K := A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

private lemma resultant_nonzero_from_nonvanishing_heights_valuations_kahler {P A : F[X][X]} {t y : K} (hM : entropy_axioms_full P t y)
    (h_poly_coeff_nonneg : eval_poly_in_poly t y A ≠ 0) : P.resultant A ≠ 0 := by
  classical
  let s : F⟮t⟯ := IntermediateField.AdjoinSimple.gen F t
  let ψ : F[X] →+* F⟮t⟯ := (aeval s).toRingHom
  have h1 : ∀ r : F[X], algebraMap F⟮t⟯ K (ψ r) = aeval t r := fun r => by
    simp [ψ, s]
  have hcomp : (algebraMap F⟮t⟯ K).comp ψ = (aeval t : F[X] →ₐ[F] K).toRingHom :=
    RingHom.ext fun r => h1 r
  have hψ : Function.Injective ψ := by
    intro p q hpq
    have : aeval t p = aeval t q := by rw [← h1, ← h1, hpq]
    exact (transcendental_iff_injective.mp hM.transcendental) this
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ B : F[X][X], aeval y (B.map ψ) = eval_poly_in_poly t y B := fun B => by
    rw [aeval_def, eval₂_map, hcomp]
    rfl
  have hpos : 0 < finrank F⟮t⟯ K := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := F),
      IntermediateField.adjoin_simple_adjoin_simple]
    exact hM.adjoin_eq
  have m_le_nat_degree : (minpoly F⟮t⟯ y).natDegree = (P.map ψ).natDegree := by
    rw [natDegree_map_eq_of_injective hψ, hM.natDegree_eq, ← IntermediateField.adjoin.finrank hint,
      htop, IntermediateField.finrank_top']
  have bounded_integral_power_and_root : aeval y (P.map ψ) = 0 := by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact hM.root
  obtain ⟨u, hu⟩ := minpoly.dvd F⟮t⟯ y bounded_integral_power_and_root
  have hP0 : P.map ψ ≠ 0 := by
    intro h0
    have := hM.natDegree_pos
    rw [← natDegree_map_eq_of_injective hψ, h0, natDegree_zero] at this
    exact lt_irrefl 0 this
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu; exact hP0 hu
  have hm0 : minpoly F⟮t⟯ y ≠ 0 := minpoly.ne_zero hint
  have u_nat_deg_zero : u.natDegree = 0 := by
    have := congrArg natDegree hu
    rw [natDegree_mul hm0 hu0, ← m_le_nat_degree] at this
    omega
  have hcu : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero u_nat_deg_zero
  have hc0 : u.coeff 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hcu; exact hu0 hcu
  have h_is_coprime : IsCoprime (minpoly F⟮t⟯ y) (A.map ψ) := by
    rw [(minpoly.irreducible hint).coprime_iff_not_dvd]
    rintro ⟨w, hw⟩
    apply h_poly_coeff_nonneg
    rw [← homogeneous_form_eval_diophantine_approximation_main_2, hw, map_mul, minpoly.aeval, zero_mul]
  have h_is_coprime_2 : IsCoprime u (A.map ψ) := by
    rw [hcu]
    exact isCoprime_one_left.of_isCoprime_of_dvd_left (isUnit_C.mpr hc0.isUnit).dvd
  have hcop : IsCoprime (P.map ψ) (A.map ψ) := by
    rw [hu]; exact h_is_coprime.mul_left h_is_coprime_2
  have hres := resultant_ne_zero _ _ hcop
  rw [natDegree_map_eq_of_injective hψ, natDegree_map_eq_of_injective hψ, resultant_map_map] at hres
  intro h0
  exact hres (by rw [h0, map_zero])

end Model

private lemma adj_sylvester_first_component_heights_valuations_kahler {R : Type*} [CommRing R] (f g : R[X]) {m n : ℕ}
    (h1 : (1 : R[X]) ∈ degreeLT R (m + n)) (hmn : 0 < m + n) :
    ((adjSylvester f g ⟨1, h1⟩).1 : R[X]) =
      ∑ i : Fin m, C ((sylvester f g m n).adjugate (Fin.castAdd n i) ⟨0, hmn⟩) * X ^ (i : ℕ) := by
  have boolean_component_weight : (⟨1, h1⟩ : degreeLT R (m + n)) = degreeLT.basis R (m + n) ⟨0, hmn⟩ :=
    Subtype.ext (by simp)
  rw [boolean_component_weight, adjSylvester, Matrix.toLin_self]
  change ((∑ j, _ • degreeLT.basisProd R m n j).1 : R[X]) = _
  rw [Fin.sum_univ_add]
  simp [Prod.fst_sum, Polynomial.smul_eq_C_mul]

section Bounds
variable {F : Type} [Field F] [NumberField F]

private lemma ht_nonneg_heights_valuations_kahler_3 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma ht_zero_heights_valuations_kahler_2 : ht (0 : F) = 0 := by
  simp [diophantine_approximation_height_bounds.ht]

private lemma coeff_height_le_bound (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ max_coeff_nat_abs P := by
  have h0 : 0 ≤ max_coeff_nat_abs P :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_heights_valuations_kahler_3 _
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
              (fun _ _ => ht_nonneg_heights_valuations_kahler_3 _) hj
        _ ≤ max_coeff_nat_abs P :=
            Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support,
              ht ((P.coeff i).coeff j)) (fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_heights_valuations_kahler_3 _) hi
    · rw [Polynomial.notMem_support_iff.mp hj, ht_zero_heights_valuations_kahler_2]
      exact h0
  · rw [Polynomial.notMem_support_iff.mp hi, coeff_zero, ht_zero_heights_valuations_kahler_2]
    exact h0

private lemma factorial_power_ineq {g m s : ℕ} (hm : m ≤ g) (hg : 1 ≤ g) :
    (g + s * g + 1) * (m * (s.factorial * (s * g + 1) ^ s)) ≤ (s * g + g + 1) ^ (2 * s + 2) := by
  have hT : s ≤ s * g + g + 1 := by nlinarith
  have h1 : s.factorial ≤ (s * g + g + 1) ^ s :=
    (Nat.factorial_le_pow s).trans (Nat.pow_le_pow_left hT s)
  have h2 : (s * g + 1) ^ s ≤ (s * g + g + 1) ^ s := Nat.pow_le_pow_left (by omega) s
  calc (g + s * g + 1) * (m * (s.factorial * (s * g + 1) ^ s))
      ≤ (s * g + g + 1) * ((s * g + g + 1) * ((s * g + g + 1) ^ s * (s * g + g + 1) ^ s)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul h1 h2))
    _ = (s * g + g + 1) ^ (2 * s + 2) := by ring

private lemma card_bound_via_parameters {g s : ℕ} {H S : ℝ} (hs : s ≤ 2 * g) (hH : 0 ≤ H)
    (hS : S ≤ 3 * (g + 1) * (g + 1) * H) :
    Real.log (((s * g + g + 1 : ℕ) : ℝ) ^ (2 * s + 2)) + ((1 + s : ℕ) : ℝ) * S ≤
      gen_bound_four_g_plus_one_pow_four g * (1 + H) := by
  rw [Real.log_pow]
  have hT : Real.log ((s * g + g + 1 : ℕ) : ℝ) ≤ ((s * g + g + 1 : ℕ) : ℝ) :=
    Real.log_le_self (Nat.cast_nonneg _)
  have n1 : (2 * s + 2) * (s * g + g + 1) ≤ gen_bound_four_g_plus_one_pow_four g := by
    unfold gen_bound_four_g_plus_one_pow_four
    have : (2 * s + 2) * (s * g + g + 1) ≤ (4 * g + 2) * (2 * g * g + g + 1) :=
      Nat.mul_le_mul (by omega) (by nlinarith)
    refine this.trans ?_
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g), Nat.zero_le (g * g * g * g)]
  have shift_two : (1 + s) * (3 * (g + 1) * (g + 1)) ≤ gen_bound_four_g_plus_one_pow_four g := by
    unfold gen_bound_four_g_plus_one_pow_four
    have : (1 + s) * (3 * (g + 1) * (g + 1)) ≤ (2 * g + 1) * (3 * (g + 1) * (g + 1)) :=
      Nat.mul_le_mul (by omega) le_rfl
    refine this.trans ?_
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g), Nat.zero_le (g * g * g * g)]
  have h_self_of_nhds : ((2 * s + 2 : ℕ) : ℝ) * ((s * g + g + 1 : ℕ) : ℝ) ≤ gen_bound_four_g_plus_one_pow_four g := by
    exact_mod_cast n1
  have degree_bound_lower : ((1 + s : ℕ) : ℝ) * (3 * (g + 1) * (g + 1)) ≤ gen_bound_four_g_plus_one_pow_four g := by exact_mod_cast shift_two
  have e1 := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) (2 * s + 2))
  have e2 := mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg (α := ℝ) (1 + s))
  have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_right degree_bound_lower hH
  rw [mul_assoc] at eval_rename_sum_inr_eq_aeval_map
  push_cast at e1 e2 eval_rename_sum_inr_eq_aeval_map h_self_of_nhds ⊢
  nlinarith

end Bounds


theorem main_theorem_heights_valuations_kahler_5 : height_pred_closed_under_inverse := by
  intro F K _ _ _ _ P t y g H a hM hP h_height_bound_15 ha
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := ha
  have hH : 0 ≤ H := (ht_nonneg_heights_valuations_kahler_3 (B.coeff 0)).trans (h_m_bound 0)
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ gen_bound_four_g_plus_one_pow_four g * (1 + H) := by positivity
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp, fun i j => ?_, fun j => ?_,
      by simp⟩
    · simpa [ht_zero_heights_valuations_kahler_2] using valuation_bound_submodule_2
    · rw [coeff_one]; split_ifs <;> simpa [diophantine_approximation_height_bounds.ht] using valuation_bound_submodule_2
  classical
  have hBt : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
  have h_poly_coeff_nonneg : eval_poly_in_poly t y A ≠ 0 := by
    rw [eval_poly_in_poly, ← he]
    exact mul_ne_zero hBt ha0
  have hm1 : 1 ≤ P.natDegree := hM.natDegree_pos
  have filter_eval_clear_denominator : P.natDegree ≤ g := hP.1
  have hng : A.natDegree ≤ g := hA.1
  have hg1 : 1 ≤ g := hm1.trans filter_eval_clear_denominator
  have hmn : 0 < P.natDegree + A.natDegree := by omega
  set s := P.natDegree + A.natDegree with hs
  let x : Fin 3 × Fin (g + 1) × Fin (g + 1) → F := fun c =>
    if c.1 = 0 then (P.coeff c.2.1).coeff c.2.2
    else if c.1 = 1 then (A.coeff c.2.1).coeff c.2.2 else B.coeff c.2.2
  have h_divides : ∀ k, poly_bounded_by_power x g 1 1 (P.coeff k) := fun k => by
    by_cases hk : k ≤ g
    · exact approximation_from_polynomial_heights_valuations_kahler (hP.2 k) fun j => ⟨(0, ⟨k, by omega⟩, j), by simp [x]⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact approximation_base_case_heights_valuations_kahler x g 1 zero_le_one
  have normalized_cross_term : ∀ k, poly_bounded_by_power x g 1 1 (A.coeff k) := fun k => by
    by_cases hk : k ≤ g
    · exact approximation_from_polynomial_heights_valuations_kahler (hA.2 k) fun j => ⟨(1, ⟨k, by omega⟩, j), by simp [x]⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact approximation_base_case_heights_valuations_kahler x g 1 zero_le_one
  have h_poly_bounded : poly_bounded_by_power x g 1 1 B :=
    approximation_from_polynomial_heights_valuations_kahler h_l1_norm_height fun j => ⟨(2, 0, j), by simp [x]⟩
  have hsum : ∑ c, ht (x c) ≤ 3 * (g + 1) * (g + 1) * H := by
    calc ∑ c, ht (x c) ≤ ∑ _c : Fin 3 × Fin (g + 1) × Fin (g + 1), H :=
          Finset.sum_le_sum fun c _ => by
            simp only [x]
            split_ifs
            · exact (coeff_height_le_bound P _ _).trans h_height_bound_15
            · exact h_remaining_5 _ _
            · exact h_m_bound _
      _ = 3 * (g + 1) * (g + 1) * H := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  let S := sylvester P A P.natDegree A.natDegree
  have hS : ∀ i j, poly_bounded_by_power x g 1 1 (S i j) := by
    intro i j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [S, sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact normalized_cross_term _
      · exact approximation_base_case_heights_valuations_kahler x g 1 zero_le_one
    · simp only [S, sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact h_divides _
      · exact approximation_base_case_heights_valuations_kahler x g 1 zero_le_one
  have hU : ∀ r i i' j', poly_bounded_by_power x g 1 1 ((S.updateRow r (Pi.single i 1)) i' j') := by
    intro r i i' j'
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact poly_bounded_by_power_one x g 1
      · exact approximation_base_case_heights_valuations_kahler x g 1 zero_le_one
    · exact hS _ _
  obtain ⟨evaluation_construction_data, h_finrank_bound_3⟩ : ∃ evaluation_construction_data : ℝ, evaluation_construction_data = (s.factorial : ℝ) * (((s * g + 1 : ℕ) : ℝ) * 1) ^ s :=
    ⟨_, rfl⟩
  have nonneg_interpolation : 0 ≤ evaluation_construction_data := by rw [h_finrank_bound_3]; positivity
  have hadj : ∀ i j, poly_bounded_by_power x (s * g) s evaluation_construction_data (S.adjugate i j) := by
    intro i j
    rw [Matrix.adjugate_apply, h_finrank_bound_3]
    exact poly_bounded_by_power_det zero_le_one _ (hU j i)
  have hR : poly_bounded_by_power x (s * g) s evaluation_construction_data (P.resultant A) := by
    rw [h_finrank_bound_3]
    change poly_bounded_by_power x (s * g) s _ S.det
    exact poly_bounded_by_power_det zero_le_one S hS
  have h1 : (1 : F[X][X]) ∈ degreeLT F[X] s := by
    rw [mem_degreeLT, degree_one]
    exact_mod_cast hmn
  let adj_sylvester := adjSylvester (m := P.natDegree) (n := A.natDegree) P A ⟨1, h1⟩
  let V : F[X][X] := adj_sylvester.1
  have fiber_product_construction : P * (adj_sylvester.2 : F[X][X]) + A * V = C (P.resultant A) := by
    have : ((sylvesterMap P A (le_refl P.natDegree) (le_refl A.natDegree) adj_sylvester)).1 = _ :=
      congr(($(sylveserMap_comp_adjSylvester P A (le_refl P.natDegree) (le_refl A.natDegree))
        ⟨1, h1⟩).1)
    simpa [Algebra.smul_def] using this
  have h_diff_on_entries : V = ∑ i : Fin P.natDegree, C (S.adjugate (Fin.castAdd A.natDegree i) ⟨0, hmn⟩) *
      X ^ (i : ℕ) := adj_sylvester_first_component_heights_valuations_kahler P A h1 hmn
  have hV : ∀ k, poly_bounded_by_power x (s * g) s (P.natDegree * evaluation_construction_data) (V.coeff k) := by
    intro k
    rw [h_diff_on_entries, finsetSum_coeff]
    have := poly_bounded_by_power_sum (Finset.univ : Finset (Fin P.natDegree))
      (fun i => (C (S.adjugate (Fin.castAdd A.natDegree i) ⟨0, hmn⟩) * X ^ (i : ℕ)).coeff k)
      (fun i _ => by
        rw [coeff_C_mul_X_pow]
        split_ifs
        · exact hadj _ _
        · exact approximation_base_case_heights_valuations_kahler x _ _ nonneg_interpolation)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have h_total_degree_le : V.natDegree ≤ P.natDegree :=
    natDegree_le_of_degree_le (le_of_lt (mem_degreeLT.mp adj_sylvester.1.2))
  have dvr_unique : eval_poly_in_poly t y V * eval_poly_in_poly t y A = aeval t (P.resultant A) := by
    have := congrArg (fun Q : F[X][X] => eval_poly_in_poly t y Q) fiber_product_construction
    simp only [eval_poly_in_poly, eval₂_add, eval₂_mul, hM.root, zero_mul, zero_add, eval₂_C] at this
    rw [mul_comm]
    exact this
  obtain ⟨galois_orbit_finiteness_2, hCf⟩ : ∃ galois_orbit_finiteness_2 : ℝ, galois_orbit_finiteness_2 = (((s * g + g + 1 : ℕ) : ℝ)) ^ (2 * s + 2) := ⟨_, rfl⟩
  have poly_degree_ge_one : 1 ≤ galois_orbit_finiteness_2 := by
    rw [hCf]; exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ s * g + g + 1))
  have hconst : ((g : ℝ) + ((s * g : ℕ) : ℝ) + 1) * (1 * (P.natDegree * evaluation_construction_data)) ≤ galois_orbit_finiteness_2 := by
    have := factorial_power_ineq (s := s) filter_eval_clear_denominator hg1
    calc ((g : ℝ) + ((s * g : ℕ) : ℝ) + 1) * (1 * (P.natDegree * evaluation_construction_data))
        = (((g + s * g + 1) * (P.natDegree * (s.factorial * (s * g + 1) ^ s)) : ℕ) : ℝ) := by
          rw [h_finrank_bound_3]; push_cast; ring
      _ ≤ galois_orbit_finiteness_2 := by rw [hCf]; exact_mod_cast this
  have h_degree_bound_4 : evaluation_construction_data ≤ ((g : ℝ) + ((s * g : ℕ) : ℝ) + 1) * (1 * (P.natDegree * evaluation_construction_data)) := by
    have h_mul_le_mul_3 : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast hm1
    have : (0 : ℝ) ≤ (g : ℝ) + ((s * g : ℕ) : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_mul_le_mul_3 nonneg_interpolation]
  have h_prod_eq_one : ∀ k, poly_bounded_by_power x (g + s * g) (1 + s) galois_orbit_finiteness_2 (B * V.coeff k) := fun k =>
    (poly_bounded_by_power_mul h_poly_bounded (hV k) zero_le_one (mul_nonneg (Nat.cast_nonneg _) nonneg_interpolation)).mono
      le_rfl le_rfl hconst (mul_nonneg (by positivity) (mul_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg _) nonneg_interpolation)))
  have h_mem_span : poly_bounded_by_power x (g + s * g) (1 + s) galois_orbit_finiteness_2 (P.resultant A) :=
    hR.mono (by omega) (by omega) (h_degree_bound_4.trans hconst) nonneg_interpolation
  have h_approx_bound_10 : ∀ z, bounded_by_power_heights_valuations_kahler x (1 + s) galois_orbit_finiteness_2 z → ht z ≤ gen_bound_four_g_plus_one_pow_four g * (1 + H) := fun z hz =>
    (logHeight_bound_from_approximation x poly_degree_ge_one hz).trans (by rw [hCf]; exact card_bound_via_parameters (by omega) hH hsum)
  have h_param_bound_5 : g + s * g ≤ gen_bound_four_g_plus_one_pow_four g := by
    unfold gen_bound_four_g_plus_one_pow_four
    have : g + s * g ≤ g + 2 * g * g := by nlinarith
    refine this.trans ?_
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g), Nat.zero_le (g * g * g * g)]
  refine ⟨C B * V, P.resultant A, resultant_nonzero_from_nonvanishing_heights_valuations_kahler hM h_poly_coeff_nonneg,
    ⟨(natDegree_C_mul_le _ _).trans (h_total_degree_le.trans (filter_eval_clear_denominator.trans (le_trans (by omega) h_param_bound_5))),
      fun i => ?_⟩, h_mem_span.1.trans h_param_bound_5, fun i j => ?_, fun j => h_approx_bound_10 _ (h_mem_span.2 j), ?_⟩
  · rw [coeff_C_mul]
    exact (h_prod_eq_one i).1.trans h_param_bound_5
  · rw [coeff_C_mul]
    exact h_approx_bound_10 _ ((h_prod_eq_one i).2 j)
  · have h_eval_resultant_eq : eval_poly_in_poly t y V * (aeval t B * a) = aeval t (P.resultant A) := by
      rw [he]; exact dvr_unique
    rw [eval₂_mul, eval₂_C]
    change aeval t (P.resultant A) * a⁻¹ = aeval t B * eval_poly_in_poly t y V
    rw [← h_eval_resultant_eq]
    field_simp

end valuation_height_bounds_4.heights_valuations_kahler
