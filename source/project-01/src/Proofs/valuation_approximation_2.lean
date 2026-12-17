import Proofs.valuation_pullback_scaling
import Proofs.homogeneous_polynomial_grading

namespace E291425
open MvPolynomial IntermediateField
noncomputable section
variable {k : Type} [Field k]

section
variable {Φ : Type} [Field Φ] [Algebra k Φ] {ι : Type} [Fintype ι]
def surjective_valuation_structure.norm (v : surjective_valuation_structure k Φ) (y : ι → Φ) : ι → Φ := v.bool_generator ^ (-v.neg_log_sup_val y) • y
def surjective_valuation_structure.divisibility_at_point (v : surjective_valuation_structure k Φ) (y : ι → Φ) (A : MvPolynomial ι k) (n : ℤ) : Prop := v.valuation_bound_by_exp (aeval (v.norm y) A) n
def surjective_valuation_structure.special_inverse_set (v : surjective_valuation_structure k Φ) (y : ι → Φ) (x : ι → k) : Prop :=
  x ≠ 0 ∧ ∃ c : Φ, ∀ i, v.valuation_bound_by_exp (c * y i - algebraMap k Φ (x i)) 1

variable {v : surjective_valuation_structure k Φ} {y : ι → Φ} {A B : MvPolynomial ι k} {m n : ℤ}
theorem surjective_valuation_structure.val_mul_shift {c u : Φ} (hc : c ≠ 0) : v.valuation_bound_by_exp (c * u) n ↔ v.valuation_bound_by_exp u (n - v.to_fin_conversion c) := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [v.le_valuation_iff_int (mul_ne_zero hc hu), v.le_valuation_iff_int hu, v.valuation_mul_valuation_padic_norm_relations hc hu]; omega
theorem surjective_valuation_structure.val_exact_at_index {i : ι} (h : ∀ j, v.valuation_bound_by_exp (y j) n) (hi : ¬ v.valuation_bound_by_exp (y i) (n + 1)) : v.neg_log_sup_val y = n := by
  obtain ⟨j, h1, h2⟩ := v.exists_max_val_eq_eval (y := y) fun e => hi (by simp [e])
  have := (v.le_valuation_iff_int h1).1 (h j)
  have : ¬ n + 1 ≤ v.neg_log_sup_val y := fun e => hi ((v.val_of_apply_le_val_of y i).mono e)
  omega
theorem surjective_valuation_structure.val_norm_nonneg_derivation_conductor_valuation (v : surjective_valuation_structure k Φ) (y : ι → Φ) (i : ι) : v.valuation_bound_by_exp (v.norm y i) 0 :=
  (surjective_valuation_structure.val_mul_shift (zpow_ne_zero _ v.preimage_of_exp_neg_one_ne_zero)).2 (by simpa using v.val_of_apply_le_val_of y i)
omit [Fintype ι] in
theorem surjective_valuation_structure.val_aeval_approx {x : ι → k} (h : ∀ i, v.valuation_bound_by_exp (y i - algebraMap k Φ (x i)) 1) (A : MvPolynomial ι k) :
    v.valuation_bound_by_exp (aeval y A - algebraMap k Φ (eval x A)) 1 := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa [add_sub_add_comm] using hp.add hq
  | mul_X p i hp =>
    have h0 : v.valuation_bound_by_exp (y i) 0 := by simpa using ((h i).mono zero_le_one).add (v.algebraMap_val_nonneg (x i))
    have h1 := ((hp.mul h0).mono (m := 1) (by norm_num)).add ((h i).smul (eval x p))
    convert h1 using 1
    simp only [map_mul, aeval_X, eval_X, Algebra.smul_def]
    ring
omit [Fintype ι] in
theorem homogeneous_vanishing_implies_scalar_multiple_derivation_conductor_valuation {x x' : ι → k} (hx : x ≠ 0)
    (h : ∀ A : MvPolynomial ι k, A.IsHomogeneous 1 → eval x A = 0 → eval x' A = 0) : ∃ c : k, x' = c • x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine ⟨x' i / x i, funext fun j => ?_⟩
  have h1 := h (C (x i) * X j - C (x j) * X i) ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _))
    (by simp [mul_comm])
  simp only [map_sub, map_mul, eval_C, eval_X] at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination h1
omit [Fintype ι] in
theorem algHom_commutes_aeval_derivation_conductor_valuation {L : Type} [CommRing L] [Algebra k L] (φ : Φ →ₐ[k] L) (y : ι → Φ) (A : MvPolynomial ι k) :
    φ (aeval y A) = aeval (fun i => φ (y i)) A := comp_aeval_apply y φ A
omit [Fintype ι] in
theorem exists_homogeneous_agreeing_at_unit (G : MvPolynomial ι k) (b : ι) {D : ℕ} (hD : G.totalDegree ≤ D) : ∃ A : MvPolynomial ι k,
    A.IsHomogeneous D ∧ ∀ (L : Type) [CommRing L] [Algebra k L] (y : ι → L), y b = 1 → aeval y A = aeval y G :=
  ⟨∑ n ∈ Finset.range (G.totalDegree + 1), X b ^ (D - n) * homogeneousComponent n G,
    IsHomogeneous.sum _ _ _ fun n hn => by
      have := (isHomogeneous_X_pow (R := k) b (D - n)).mul (homogeneousComponent_isHomogeneous n G)
      rwa [Nat.sub_add_cancel (by have := Finset.mem_range.1 hn; omega)] at this, fun L _ _ y hy => by
    conv_rhs => rw [← sum_homogeneousComponent G]
    simp [hy]⟩
omit [Fintype ι] in
theorem trdeg_quotient_chain_inequality (y : ι → Φ) (A : MvPolynomial ι k) (h0 : A ≠ 0) (h : aeval y A = 0) :
    ∃ H, Prime H ∧ H ∣ A ∧ aeval y H = 0 := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl h0
  | h₂ x hx => exact absurd h (hx.map _).ne_zero
  | h₃ a p ha hp ih =>
    rw [map_mul, mul_eq_zero] at h
    exact h.elim (fun h => ⟨p, hp, dvd_mul_right _ _, h⟩) fun h =>
      (ih ha h).imp fun _ h => ⟨h.1, h.2.1.mul_left _, h.2.2⟩
theorem surjective_valuation_structure.valuation_ge_zero_of_zero_poly (v : surjective_valuation_structure k Φ) (y : ι → Φ) (A : MvPolynomial ι k) : v.divisibility_at_point y A 0 := surjective_valuation_structure.valuation_bound_by_exp.aeval (v.val_norm_nonneg_derivation_conductor_valuation y) A
theorem surjective_valuation_structure.divisibility_at_point.mono (h : v.divisibility_at_point y A n) (hm : m ≤ n) : v.divisibility_at_point y A m := surjective_valuation_structure.valuation_bound_by_exp.mono h hm
theorem surjective_valuation_structure.divisibility_at_point.mul (hA : v.divisibility_at_point y A m) (hB : v.divisibility_at_point y B n) : v.divisibility_at_point y (A * B) (m + n) := by
  simpa only [surjective_valuation_structure.divisibility_at_point, map_mul] using surjective_valuation_structure.valuation_bound_by_exp.mul hA hB
theorem surjective_valuation_structure.divisibility_at_point.val_aeval_dvd (hA : v.divisibility_at_point y A n) (h : A ∣ B) : v.divisibility_at_point y B n := by
  obtain ⟨D, rfl⟩ := h
  simpa using hA.mul (v.valuation_ge_zero_of_zero_poly y D)
theorem surjective_valuation_structure.divisibility_at_point.val_mul_cancel (h : v.divisibility_at_point y (A * B) (m + n)) (hA : ¬ v.divisibility_at_point y A (m + 1)) : v.divisibility_at_point y B n := by
  rw [surjective_valuation_structure.divisibility_at_point, map_mul] at h
  exact h.val_mul_cancel hA
theorem surjective_valuation_structure.divisibility_at_point.val_aeval_pow_base {r : ℕ} (h : v.divisibility_at_point y (A ^ r) 1) : v.divisibility_at_point y A 1 := by
  by_contra h0
  induction r with
  | zero => simp [surjective_valuation_structure.divisibility_at_point, surjective_valuation_structure.le_valuation_iff_general] at h
  | succ r ih => exact ih (surjective_valuation_structure.divisibility_at_point.val_mul_cancel (m := 0) (by rwa [← pow_succ', zero_add]) (by rwa [zero_add]))
theorem surjective_valuation_structure.valuation_pull_scaled {r : ℕ} (hA : A.IsHomogeneous r) : v.divisibility_at_point y A n ↔ v.valuation_bound_by_exp (aeval y A) (r * v.neg_log_sup_val y + n) := by
  rw [surjective_valuation_structure.divisibility_at_point, surjective_valuation_structure.norm, aeval_smul_homogeneous_valuation_ring_hom_properties_8 hA, surjective_valuation_structure.val_mul_shift (pow_ne_zero _ (zpow_ne_zero _ v.preimage_of_exp_neg_one_ne_zero)),
    show n - _ = r * v.neg_log_sup_val y + n by simp; ring]
theorem surjective_valuation_structure.special_inverse_set.valuation_pull_scaled {x : ι → k} (h : v.special_inverse_set y x) {r : ℕ} (hA : A.IsHomogeneous r) :
    v.divisibility_at_point y A 1 ↔ eval x A = 0 := by
  obtain ⟨hx, c, hc⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h1 : ∀ j, v.valuation_bound_by_exp ((c • y) j) 0 := fun j => by simpa using ((hc j).mono zero_le_one).add (v.algebraMap_val_nonneg (x j))
  have h2 : ¬ v.valuation_bound_by_exp ((c • y) i) (0 + 1) := fun h =>
    hi (v.algebraMap_val_ge_one_iff_eq_zero.1 (by simpa using surjective_valuation_structure.valuation_bound_by_exp.sub_2 (n := 1) h (hc i)))
  have h3 : c ≠ 0 := by rintro rfl; simp at h2
  have h4 : y ≠ 0 := by rintro rfl; simp at h2
  have h5 := (v.eval_smul_eq_val_add_eval h4 h3).symm.trans (surjective_valuation_structure.val_exact_at_index h1 h2)
  have reduction_coordinate_height_dichotomy := surjective_valuation_structure.val_aeval_approx (y := c • y) hc A
  rw [surjective_valuation_structure.valuation_pull_scaled hA, show r * v.neg_log_sup_val y + 1 = 1 - v.to_fin_conversion (c ^ r) by rw [surjective_valuation_structure.order_of_power_lower_bound]; linear_combination r * h5,
    ← surjective_valuation_structure.val_mul_shift (pow_ne_zero _ h3), ← aeval_smul_homogeneous_valuation_ring_hom_properties_8 hA, ← v.algebraMap_val_ge_one_iff_eq_zero]
  exact ⟨fun h => by simpa using h.sub_2 reduction_coordinate_height_dichotomy, fun h => by simpa using reduction_coordinate_height_dichotomy.add h⟩
theorem surjective_valuation_structure.special_inverse_set.unique_2 {x x' : ι → k} (h : v.special_inverse_set y x) (h' : v.special_inverse_set y x') : ∃ c : k, x' = c • x := homogeneous_vanishing_implies_scalar_multiple_derivation_conductor_valuation h.1 fun _ hA h0 => (h'.valuation_pull_scaled hA).1 ((h.valuation_pull_scaled hA).2 h0)
variable [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ]
theorem surjective_valuation_structure.kernel_nonempty (v : surjective_valuation_structure k Φ) (hy : y ≠ 0) : ∃ x, v.special_inverse_set y x := by
  choose x hx using fun i => v.lattice_shift_surjection (v.val_norm_nonneg_derivation_conductor_valuation y i)
  refine ⟨x, ?_, _, hx⟩
  rintro rfl
  obtain ⟨i, h1, h2⟩ := v.exists_max_val_eq_eval hy
  have h3 := hx i
  rw [Pi.zero_apply, map_zero, sub_zero, surjective_valuation_structure.norm, Pi.smul_apply, smul_eq_mul,
    surjective_valuation_structure.val_mul_shift (zpow_ne_zero _ v.preimage_of_exp_neg_one_ne_zero), v.le_valuation_iff_int h1, h2] at h3
  simp at h3
theorem support_neg_degree_finite (y : ι → Φ) : (Function.support fun v : surjective_valuation_structure k Φ => -v.neg_log_sup_val y).Finite :=
  (nonzero_eval_set_finite y).subset fun _ ratio_le_sum_cross => neg_ne_zero.1 ratio_le_sum_cross
theorem weighted_degree_sum_bound {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) (S : Finset (surjective_valuation_structure k Φ)) (n : surjective_valuation_structure k Φ → ℤ)
    (hS : ∀ v ∈ S, v.divisibility_at_point y A (n v)) : ∑ v ∈ S, n v ≤ r * ht k y := by
  classical
  have h1 : ∀ (v : surjective_valuation_structure k Φ) (m : ℤ), v.divisibility_at_point y A m → m ≤ v.to_fin_conversion (aeval y A) + r * -v.neg_log_sup_val y := fun v m h => by
    linarith [(v.le_valuation_iff_int h0).1 ((surjective_valuation_structure.valuation_pull_scaled hA).1 h)]
  have e1 := finsum_val_eq_zero (k := k) (aeval y A)
  set T := S ∪ ((nonzero_valuation_set_finite (k := k) (aeval y A)).toFinset ∪ (support_neg_degree_finite (k := k) y).toFinset) with hT
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v ratio_le_sum_cross => Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 ratio_le_sum_cross)))] at e1
  rw [ht, finsum_eq_sum_of_support_subset (s := T) _ fun v ratio_le_sum_cross => Finset.mem_coe.2 (Finset.mem_union_right _
    (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ratio_le_sum_cross))), Finset.mul_sum]
  refine ((Finset.sum_le_sum fun v ratio_le_sum_cross => h1 v _ (hS v ratio_le_sum_cross)).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (t := T) Finset.subset_union_left fun v _ _ => h1 v 0 (v.valuation_ge_zero_of_zero_poly y A))).trans_eq ?_
  rw [Finset.sum_add_distrib, e1, zero_add]
theorem degree_under_map {N : ℕ} (f : homogeneous_injective_system k N) {y : Fin (N + 1) → Φ} (hy : y ≠ 0) (v : surjective_valuation_structure k Φ) :
    v.neg_log_sup_val (f.primrec_fst_of_tuple y) = f.d * v.neg_log_sup_val y := by
  obtain ⟨x, hx⟩ := v.kernel_nonempty hy
  obtain ⟨i, hi⟩ := not_forall.1 fun h => hx.1 (f.factorial_from_nonvanishing x h)
  exact surjective_valuation_structure.val_exact_at_index (i := i) (fun j => ((surjective_valuation_structure.valuation_pull_scaled (f.hom j)).1 (v.valuation_ge_zero_of_zero_poly y _)).mono (add_zero _).ge)
    fun h => hi ((hx.valuation_pull_scaled (f.hom i)).1 ((surjective_valuation_structure.valuation_pull_scaled (f.hom i)).2 h))
theorem degree_under_alg_hom {L : Type} [Field L] [Algebra k L] [transcendental_extension_class_derivation_conductor_valuation k L] (φ : Φ →ₐ[k] L) (w : surjective_valuation_structure k L) (hy : y ≠ 0) :
    w.neg_log_sup_val (fun i => φ (y i)) = top_index φ w * (project_x φ w).neg_log_sup_val y := by
  obtain ⟨i, h1, h2⟩ := (project_x φ w).exists_max_val_eq_eval hy
  refine surjective_valuation_structure.val_exact_at_index (i := i) (fun j => (valuation_divisibility_equiv φ w _ _).2 (surjective_valuation_structure.val_of_apply_le_val_of _ y j)) fun h => ?_
  rw [w.le_valuation_iff_int ((map_ne_zero φ).2 h1), valuation_pullback_formula, h2] at h
  omega
theorem cardinality_bound_by_height {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) (S : Finset (surjective_valuation_structure k Φ))
    (hS : ∀ v ∈ S, v.divisibility_at_point y A 1) : (S.card : ℤ) ≤ r * ht k y := by
  simpa using weighted_degree_sum_bound hA h0 S (fun _ => 1) hS
theorem kernel_level_one_finite {r : ℕ} (hA : A.IsHomogeneous r) (h0 : aeval y A ≠ 0) : {v : surjective_valuation_structure k Φ | v.divisibility_at_point y A 1}.Finite := by
  by_contra h
  obtain ⟨S, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h ((r * ht k y).toNat + 1)
  have := cardinality_bound_by_height hA h0 S fun v ratio_le_sum_cross => h1 ratio_le_sum_cross
  omega
end

structure valuation_ring_structure (k : Type) [Field k] (N : ℕ) : Type 1 where
  Φ : Type
  [field : Field Φ]
  [algebra : Algebra k Φ]
  [def_X : transcendental_extension_class_derivation_conductor_valuation k Φ]
  y : Fin (N + 1) → Φ
  b : Fin (N + 1)
  one : y b = 1
  gen : adjoin k (Set.range y) = ⊤

attribute [instance] valuation_ring_structure.field valuation_ring_structure.algebra valuation_ring_structure.def_X

theorem valuation_ring_structure.generating_tuple_nonzero {N : ℕ} (P : valuation_ring_structure k N) : P.y ≠ 0 := fun h => one_ne_zero (P.one.symm.trans (congrFun h _))
structure Over {N : ℕ} (f : homogeneous_injective_system k N) (P' P : valuation_ring_structure k N) where
  φ : P.Φ →ₐ[k] P'.Φ
  c : P'.Φ
  eq : ∀ i, φ (P.y i) = c * f.primrec_fst_of_tuple P'.y i

variable [IsAlgClosed k] [CharZero k]

namespace Over
variable {N : ℕ} {f g : homogeneous_injective_system k N} {P'' P' P : valuation_ring_structure k N}
def comp (o' : Over f P'' P') (o : Over g P' P) : Over (f.compose_morphism_pullback_composition g) P'' P where
  φ := o'.φ.comp o.φ
  c := o'.φ o.c * o'.c ^ g.d
  eq := fun i => by
    have h : (fun j => o'.φ (P'.y j)) = o'.c • f.primrec_fst_of_tuple P''.y := funext o'.eq
    rw [AlgHom.comp_apply, o.eq, map_mul, homogeneous_injective_system.primrec_fst_of_tuple, algHom_commutes_aeval_derivation_conductor_valuation, h, aeval_smul_homogeneous_valuation_ring_hom_properties_8 (g.hom i), homogeneous_injective_system.compose_eval_morphism_pullback_composition, mul_assoc]
    rfl
variable (o : Over f P' P)
omit [IsAlgClosed k] [CharZero k] in
theorem over_eq_scalar_multiple : (fun i => o.φ (P.y i)) = o.c • f.primrec_fst_of_tuple P'.y := funext o.eq
omit [IsAlgClosed k] [CharZero k] in
theorem over_scalar_nonzero : o.c ≠ 0 := fun h => by simpa [P.one, h] using o.eq P.b
theorem eval_pull_equiv_norm {A : hermitian_complex_structure k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : surjective_valuation_structure k P'.Φ) (n : ℤ) :
    w.divisibility_at_point P'.y (f.pull A) n ↔ w.valuation_bound_by_exp (o.φ (aeval ((project_x o.φ w).norm P.y) A)) n := by
  have h1 := degree_under_alg_hom o.φ w P.generating_tuple_nonzero
  rw [o.over_eq_scalar_multiple, w.eval_smul_eq_val_add_eval (f.eval_nonzero P'.generating_tuple_nonzero) o.over_scalar_nonzero, degree_under_map f P'.generating_tuple_nonzero] at h1
  rw [surjective_valuation_structure.valuation_pull_scaled (f.pull_preserves_homogeneity hA), f.pull_aeval_commute, surjective_valuation_structure.norm, aeval_smul_homogeneous_valuation_ring_hom_properties_8 hA, map_mul,
    surjective_valuation_structure.val_mul_shift ((map_ne_zero _).2 (pow_ne_zero _ (zpow_ne_zero _ (surjective_valuation_structure.preimage_of_exp_neg_one_ne_zero _)))), algHom_commutes_aeval_derivation_conductor_valuation, o.over_eq_scalar_multiple,
    aeval_smul_homogeneous_valuation_ring_hom_properties_8 hA, surjective_valuation_structure.val_mul_shift (pow_ne_zero _ o.over_scalar_nonzero), valuation_pullback_formula]
  refine iff_of_eq (congrArg _ ?_)
  simp only [surjective_valuation_structure.order_of_power_lower_bound, surjective_valuation_structure.valuation_pow_int_valuation_log_properties, surjective_valuation_structure.log_valuation_of_preimage_eq_one, Nat.cast_mul]
  linear_combination r * h1
theorem height_of_unit_vector : rank_in_subset o.φ * ht k P.y = f.d * ht k P'.y := by
  rw [← height_map_algebra_equiv, o.over_eq_scalar_multiple, ht_smul_eq_ht _ o.over_scalar_nonzero, ht, ht]
  simp only [degree_under_map f P'.generating_tuple_nonzero, ← mul_neg]
  exact ((AddMonoidHom.mulLeft (f.d : ℤ)).map_finsum (support_neg_degree_finite P'.y)).symm
include o in
theorem aeval_pull_iff {A : hermitian_complex_structure k N} {r : ℕ} (hA : A.IsHomogeneous r) :
    aeval P'.y (f.pull A) = 0 ↔ aeval P.y A = 0 := by
  rw [← map_eq_zero o.φ, algHom_commutes_aeval_derivation_conductor_valuation, o.over_eq_scalar_multiple, aeval_smul_homogeneous_valuation_ring_hom_properties_8 hA, f.pull_aeval_commute,
    mul_eq_zero_iff_left (pow_ne_zero _ o.over_scalar_nonzero)]
theorem valuation_pull_scaled {A : hermitian_complex_structure k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : surjective_valuation_structure k P'.Φ) (n : ℤ) :
    w.divisibility_at_point P'.y (f.pull A) (top_index o.φ w * n) ↔ (project_x o.φ w).divisibility_at_point P.y A n := (o.eval_pull_equiv_norm hA w _).trans (valuation_divisibility_equiv _ _ _ _)
theorem valuation_pull_at_one {A : hermitian_complex_structure k N} {r : ℕ} (hA : A.IsHomogeneous r) (w : surjective_valuation_structure k P'.Φ) :
    w.divisibility_at_point P'.y (f.pull A) 1 ↔ (project_x o.φ w).divisibility_at_point P.y A 1 := (o.eval_pull_equiv_norm hA w _).trans (valuation_unit_equiv _ _ _)
theorem sequence_term {w : surjective_valuation_structure k P'.Φ} {x : Fin (N + 1) → k} (h : w.special_inverse_set P'.y x) :
    (project_x o.φ w).special_inverse_set P.y (f.primrec_fst_of_tuple x) := by
  obtain ⟨z, hz⟩ := (project_x o.φ w).kernel_nonempty P.generating_tuple_nonzero
  obtain ⟨c, hc⟩ := homogeneous_vanishing_implies_scalar_multiple_derivation_conductor_valuation (x' := f.primrec_fst_of_tuple x) hz.1 fun A hA h0 => (f.pull_aeval_commute x A).symm.trans
    ((h.valuation_pull_scaled (f.pull_preserves_homogeneity hA)).1 ((o.valuation_pull_at_one hA w).2 ((hz.valuation_pull_scaled hA).2 h0)))
  obtain ⟨-, a, ha⟩ := hz
  refine ⟨f.eval_nonzero h.1, c • a, fun i => ?_⟩
  simpa [hc, Algebra.smul_def, mul_sub, mul_assoc] using (ha i).smul c
end Over

namespace valuation_ring_structure
theorem exists_transcendental_coordinate {N : ℕ} (P : valuation_ring_structure k N) : ∃ i, Transcendental k (P.y i) := by
  by_contra h
  obtain ⟨t, ht, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := P.Φ)
  have h1 : adjoin k (Set.range P.y) ≤ ⊥ := adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => by
    by_contra h2
    exact h ⟨i, E291425.transcendental_iff_not_in_k.2 fun c hc => h2 (IntermediateField.mem_bot.2 ⟨c, hc.symm⟩)⟩)
  rw [P.gen] at h1
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h1 (IntermediateField.mem_top (x := t)))
  exact E291425.transcendental_iff_not_in_k.1 ht c hc.symm
variable (P : valuation_ring_structure k 2)
theorem exists_nondivisible_vanishing_poly {β : hermitian_complex_structure k 2} {e : ℕ} (he : ht k P.y = e) (hβ : complex_structure_matrix β) (h : e < β.totalDegree) :
    ∃ (A : hermitian_complex_structure k 2) (r : ℕ), A.IsHomogeneous r ∧ aeval P.y A = 0 ∧ ¬ β ∣ A := by
  obtain ⟨v⟩ : Nonempty (surjective_valuation_structure k P.Φ) := by
    obtain ⟨i, hi⟩ := P.exists_transcendental_coordinate
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 := finsupp_sum_valuation_equals_degree (k := k) (P.y i)
    rw [finsum_of_isEmpty] at h1
    exact (transcendence_degree_positive_derivation_conductor_valuation hi).ne (by exact_mod_cast h1)
  obtain ⟨A, a1, a2⟩ := independent_homogeneous_system_v2 hβ (β.totalDegree * e + 2)
  obtain ⟨c, c0, hc⟩ := valuation_linear_combination_nonzero (fun i => aeval (v.norm P.y) (A i)) {v}
    ((β.totalDegree * e + 2 + β.totalDegree) * e + 1) (fun w hw i => by
      rw [Finset.mem_singleton.1 hw]; exact v.valuation_ge_zero_of_zero_poly _ _) (by
      rw [Finset.card_singleton, Fintype.card_fin]
      have := Nat.mul_le_mul_right (β.totalDegree * e + 2) (show e + 1 ≤ _ from h)
      linarith)
  have hA := IsHomogeneous.sum Finset.univ (fun i => c i • A i) _ fun i _ =>
    (homogeneousSubmodule _ k _).smul_mem (c i) (a1 i)
  refine ⟨_, _, hA, by_contra fun h0 => ?_, fun h => c0 (a2 c h)⟩
  have h1 := weighted_degree_sum_bound hA h0 {v} (fun _ => ((β.totalDegree * e + 2 + β.totalDegree) * e + 1 : ℕ)) fun w hw => by
    rw [Finset.mem_singleton.1 hw]
    simpa only [surjective_valuation_structure.divisibility_at_point, map_sum, map_smul] using hc v (Finset.mem_singleton_self v)
  rw [Finset.sum_singleton, he] at h1
  push_cast at h1
  linarith
theorem real_or_imag_part_norm_leq {H : hermitian_complex_structure k 2} (hH : complex_structure_matrix H) (h0 : aeval P.y H = 0) : ht k P.y ≤ H.totalDegree := by
  classical
  obtain ⟨c, -, hc⟩ := height_achieved_by_linear_combination (k := k) P.y P.one
  have hT : (∑ i, C (c i) * X i : hermitian_complex_structure k 2).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have eT : aeval P.y (∑ i, C (c i) * X i : hermitian_complex_structure k 2) = ∑ i, c i • P.y i := by simp [Algebra.smul_def]
  generalize (∑ i, C (c i) * X i : hermitian_complex_structure k 2) = T at hT eT
  generalize ∑ i, c i • P.y i = t at hc eT
  rw [← hc, Nat.cast_le]
  by_contra hlt
  have ht : Transcendental k t := E291425.transcendental_iff_not_in_k.2 fun a ha => by
    have h1 := finsupp_sum_valuation_equals_degree (k := k) t
    conv_lhs at h1 => simp [ha]
    omega
  obtain ⟨ω, -, hω⟩ := linear_independent_integral_basis ht
  have h1 : ∀ j, ∃ a b : hermitian_complex_structure k 2, aeval P.y b ≠ 0 ∧ aeval P.y a = ω j * aeval P.y b := fun j => by
    obtain ⟨a, b, h⟩ := (mem_adjoin_range_iff k P.y (ω j)).1 (P.gen ▸ IntermediateField.mem_top)
    by_cases hb : aeval P.y b = 0
    · exact ⟨0, 1, by simp, by simp [h, hb]⟩
    · exact ⟨a, b, hb, by rw [h, div_mul_cancel₀ _ hb]⟩
  choose a b index_three hab using h1
  choose A a1 a2 using fun j => exists_homogeneous_agreeing_at_unit (a j * ∏ l ∈ Finset.univ.erase j, b l) P.b
    (Finset.le_sup (f := fun j => (a j * ∏ l ∈ Finset.univ.erase j, b l).totalDegree) (Finset.mem_univ j))
  generalize Finset.univ.sup (fun j => (a j * ∏ l ∈ Finset.univ.erase j, b l).totalDegree) = D at a1
  have eA : ∀ j, aeval P.y (A j) = ω j * ∏ l, aeval P.y (b l) := fun j => by
    rw [a2 j _ _ P.one, map_mul, hab, map_prod, mul_assoc,
      Finset.mul_prod_erase _ (fun l => aeval P.y (b l)) (Finset.mem_univ j)]
  obtain ⟨n, hn⟩ : ∃ n, n = H.totalDegree * (D + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨z, z0, U, hU⟩ := linear_dependence_homogeneous_v2 hH (n + D)
    (fun p : Fin n × Fin (degree_2 k t) => T ^ (p.1 : ℕ) * X P.b ^ (n - p.1) * A p.2) (fun p => by
      have := ((hT.pow p.1).mul (isHomogeneous_X_pow P.b (n - p.1))).mul (a1 p.2)
      rwa [one_mul, Nat.add_sub_cancel' p.1.2.le] at this) (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have := Nat.mul_le_mul_left n (show H.totalDegree + 1 ≤ degree_2 k t by omega)
      linarith)
  have h2 := congrArg (aeval P.y) hU
  simp only [map_sum, map_smul, map_mul, map_pow, aeval_X, P.one, one_pow, mul_one, eT, eA, h0, zero_mul] at h2
  refine z0 (funext (Fintype.linearIndependent_iff.1 (hω.comp (Prod.map (Fin.val : Fin n → ℕ) id)
    (Fin.val_injective.prodMap Function.injective_id)) z (mul_right_cancel₀
      (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => index_three l) ?_)))
  rw [Finset.sum_mul, zero_mul, ← h2]
  exact Finset.sum_congr rfl fun p _ => by simp [mul_assoc]
theorem exists_prime_minimal_vanishing : ∃ H : hermitian_complex_structure k 2, complex_structure_matrix H ∧ Prime H ∧ (H.totalDegree : ℤ) = ht k P.y ∧
    ∀ (A : hermitian_complex_structure k 2) (r : ℕ), A.IsHomogeneous r → (aeval P.y A = 0 ↔ H ∣ A) := by
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (ht_nonneg_height_degree_bounds_3 (k := k) P.y)
  obtain ⟨box_power, box_scalar_multiple⟩ := complex_structure_matrix.is_nonzero_homogeneous_intro (isHomogeneous_X_pow (R := k) (0 : Fin 3) (e + 1))
    (pow_ne_zero _ (X_ne_zero _))
  obtain ⟨A, r, a1, a2, a3⟩ := P.exists_nondivisible_vanishing_poly he box_power (by omega)
  have a0 : A ≠ 0 := fun h => a3 (h ▸ dvd_zero _)
  obtain ⟨H, h1, h2, h3⟩ := trdeg_quotient_chain_inequality P.y A a0 a2
  have hH := (complex_structure_matrix.is_nonzero_homogeneous_intro a1 a0).1.val_aeval_dvd h2
  have key : ∀ (A : hermitian_complex_structure k 2) (r : ℕ), A.IsHomogeneous r → (aeval P.y A = 0 ↔ H ∣ A) := fun A r hA =>
    ⟨fun h => by_contra fun hn => by
      obtain ⟨j, hj⟩ := P.exists_transcendental_coordinate
      obtain ⟨ρ, U, V, g1, g2⟩ := elim hH (complex_structure_matrix.is_nonzero_homogeneous_intro hA fun h => hn (h ▸ dvd_zero _)).1
        (h1.irreducible.isRelPrime_iff_not_dvd.2 hn) P.b j fun e => hj (by rw [← e, P.one]; exact isAlgebraic_one)
      exact hj ⟨ρ, g1, by rw [g2 _ P.y P.one, h3, h]; simp⟩, by rintro ⟨D, rfl⟩; simp [h3]⟩
  refine ⟨H, hH, h1, le_antisymm ?_ (P.real_or_imag_part_norm_leq hH h3), key⟩
  by_contra hlt
  obtain ⟨A, r, a1, a2, a3⟩ := P.exists_nondivisible_vanishing_poly he hH (by omega)
  exact a3 ((key A r a1).1 a2)
def H : hermitian_complex_structure k 2 := P.exists_prime_minimal_vanishing.choose
def e : ℕ := P.H.totalDegree
theorem minimal_poly_irreducible : complex_structure_matrix P.H := P.exists_prime_minimal_vanishing.choose_spec.1
theorem minimal_poly_prime : Prime P.H := P.exists_prime_minimal_vanishing.choose_spec.2.1
theorem frechet_deriv_expansion : (P.e : ℤ) = ht k P.y := P.exists_prime_minimal_vanishing.choose_spec.2.2.1
theorem aeval_pull_iff {A : hermitian_complex_structure k 2} {r : ℕ} (hA : A.IsHomogeneous r) : aeval P.y A = 0 ↔ P.H ∣ A :=
  P.exists_prime_minimal_vanishing.choose_spec.2.2.2 A r hA
theorem polynomial_e_positive : 0 < P.e := Nat.pos_of_ne_zero fun h => by
  have h1 := totalDegree_eq_zero_iff_eq_C.1 h
  have h2 := P.minimal_poly_prime
  rw [h1] at h2
  exact h2.not_unit ((isUnit_iff_ne_zero.2 fun h0 => h2.ne_zero (by rw [h0, map_zero])).map C)
theorem aeval_nonzero_below_degree {A : hermitian_complex_structure k 2} (hA : complex_structure_matrix A) (h : A.totalDegree < P.e) : aeval P.y A ≠ 0 := fun h0 =>
  h.not_ge (totalDegree_le_of_dvd_of_isDomain ((P.aeval_pull_iff hA.2).1 h0) hA.1)
theorem root_yields_valid_vector {x : Fin 3 → k} (hx : x ≠ 0) (h : eval x P.H = 0) : ∃ v : surjective_valuation_structure k P.Φ, v.special_inverse_set P.y x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  replace hi : x i ≠ 0 := hi
  have hz : ∀ (A : hermitian_complex_structure k 2) (r : ℕ), A.IsHomogeneous r → aeval P.y A = 0 → aeval x A = 0 := fun A r hA h0 => by
    obtain ⟨D, rfl⟩ := (P.aeval_pull_iff hA).1 h0
    rw [map_mul, show aeval x P.H = 0 from h, zero_mul]
  have hy : P.y i ≠ 0 := fun h0 => hi (by simpa using hz (X i) 1 (isHomogeneous_X k i) (by simpa using h0))
  obtain ⟨v, ratio_le_sum_cross⟩ := multivariate_valuation_existence ((P.y i)⁻¹ • P.y) ((x i)⁻¹ • x) (by
    by_contra hc
    have h1 : ∀ j, IsAlgebraic k ((P.y i)⁻¹ * P.y j) := fun j => by_contra fun h => hc ⟨j, h⟩
    obtain ⟨j, hj⟩ := P.exists_transcendental_coordinate
    have h2 := (h1 P.b).inv.mul (h1 j)
    rw [P.one, mul_one, inv_inv, mul_inv_cancel_left₀ hy] at h2
    exact hj h2) fun G hG => by
      obtain ⟨A, a1, a2⟩ := exists_homogeneous_agreeing_at_unit G i le_rfl
      rw [← a2 _ _ (inv_mul_cancel₀ hy), aeval_smul_homogeneous_valuation_ring_hom_properties_8 a1, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hy))] at hG
      exact (a2 k ((x i)⁻¹ • x) (inv_mul_cancel₀ hi)).symm.trans (by rw [aeval_smul_homogeneous_valuation_ring_hom_properties_8 a1, hz A _ a1 hG, mul_zero])
  refine ⟨v, hx, x i • (P.y i)⁻¹, fun j => ?_⟩
  have h1 := (ratio_le_sum_cross j).smul (x i)
  rwa [smul_sub, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← smul_mul_assoc,
    Algebra.smul_def (x i) (algebraMap _ _ _), ← map_mul, mul_inv_cancel_left₀ hi] at h1
end valuation_ring_structure

namespace Over
variable {f : homogeneous_injective_system k 2} {P' P : valuation_ring_structure k 2} (o : Over f P' P)
include o
theorem prime_H_divides_pullback : P'.H ∣ f.pull P.H := (P'.aeval_pull_iff (f.pull_preserves_homogeneity P.minimal_poly_irreducible.2)).1
  ((o.aeval_pull_iff P.minimal_poly_irreducible.2).2 ((P.aeval_pull_iff P.minimal_poly_irreducible.2).2 dvd_rfl))
theorem degree_bound_under_map_over_morphism : P'.e ≤ f.d * P.e := (totalDegree_le_of_dvd_of_isDomain o.prime_H_divides_pullback (f.pull_preserves_irreducibility_and_degree P.minimal_poly_irreducible).1.1).trans_eq (f.pull_preserves_irreducibility_and_degree P.minimal_poly_irreducible).2
theorem degree_identity_under_map : rank_in_subset o.φ * P.e = f.d * P'.e := by
  have h := o.height_of_unit_vector
  rw [← P.frechet_deriv_expansion, ← P'.frechet_deriv_expansion] at h
  exact_mod_cast h
theorem alg_indep_rank_monotone : rank_in_subset o.φ ≤ f.d ^ 2 := Nat.le_of_mul_le_mul_right
  (o.degree_identity_under_map.trans_le ((Nat.mul_le_mul_left _ o.degree_bound_under_map_over_morphism).trans_eq (by ring))) P.polynomial_e_positive
end Over

end
end E291425
