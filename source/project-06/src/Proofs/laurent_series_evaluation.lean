module
public import Proofs.fourier_weierstrass_lemma
public import Proofs.qshift_modular_property
public import Proofs.laurent_series_approx
public import Proofs.fourier_coefficient_vanishing

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem laurent_series_coeff_mul_has_sum (f g : LaurentSeries ℚ) (n : ℤ) :
    HasSum (fun i : ℤ => (f.coeff i : ℂ) * (g.coeff (n - i) : ℂ)) ((f * g).coeff n : ℂ) := by
  classical
  set s := Finset.antidiagonal f.isPWO_support g.isPWO_support n with hs
  have hmem : ∀ nat_log_eval ∈ s, nat_log_eval.2 = n - nat_log_eval.1 := fun nat_log_eval hij => by
    simp only [hs, Finset.mem_antidiagonal] at hij
    omega
  have hinj : Set.InjOn Prod.fst (s : Set (ℤ × ℤ)) := fun x hx y hy hxy =>
    Prod.ext hxy (by rw [hmem x hx, hmem y hy, hxy])
  have hsum : ((f * g).coeff n : ℂ) =
      ∑ i ∈ s.image Prod.fst, (f.coeff i : ℂ) * (g.coeff (n - i) : ℂ) := by
    rw [Finset.sum_image hinj, HahnSeries.coeff_mul]
    push_cast
    exact Finset.sum_congr rfl fun nat_log_eval hij => by rw [hmem nat_log_eval hij]
  rw [hsum]
  refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
  by_contra h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  refine hi (Finset.mem_image.2 ⟨(i, n - i), ?_, rfl⟩)
  simp only [hs, Finset.mem_antidiagonal, HahnSeries.mem_support]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by ring⟩

private def laurent_series_eval_at (z : ℂ) (f : LaurentSeries ℚ) (s : ℂ) : Prop :=
  HasSum (fun n : ℤ => (f.coeff n : ℂ) * z ^ n) s

private theorem laurent_series_eval_at.mul {z : ℂ} (hz : z ≠ 0) {f g : LaurentSeries ℚ} {s t : ℂ}
    (hf : laurent_series_eval_at z f s) (hg : laurent_series_eval_at z g t) : laurent_series_eval_at z (f * g) (s * t) := by
  have h := HasSum.mul hf hg
    (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun x => (x.2, x.1 - x.2)
      invFun := fun x => (x.1 + x.2, x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  refine HasSum.prod_fiberwise (e.hasSum_iff.2 h) fun n => ?_
  convert (laurent_series_coeff_mul_has_sum f g n).mul_right (z ^ n) using 2 with i
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
  rw [show z ^ n = z ^ i * z ^ (n - i) by rw [← zpow_add₀ hz]; congr 1; ring]
  ring

private theorem laurent_series_const_eval (z : ℂ) (r : ℚ) : laurent_series_eval_at z (HahnSeries.C r) r := by
  have h := hasSum_single (f := fun n : ℤ => ((HahnSeries.C r : LaurentSeries ℚ).coeff n : ℂ) * z ^ n)
    0 fun n hn => by
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn, Rat.cast_zero, zero_mul]
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_same, zpow_zero, mul_one] at h
  exact h

private noncomputable def laurent_series_eval_subring {z : ℂ} (hz : z ≠ 0) : Subring (LaurentSeries ℚ × ℂ) where
  carrier := {x | laurent_series_eval_at z x.1 x.2}
  mul_mem' hx hy := laurent_series_eval_at.mul hz hx hy
  one_mem' := by simpa using laurent_series_const_eval z 1
  add_mem' {x y} hx hy := by
    simpa [laurent_series_eval_at, add_mul] using HasSum.add hx hy
  zero_mem' := by simpa using laurent_series_const_eval z 0
  neg_mem' {x} hx := by
    simpa [laurent_series_eval_at] using HasSum.neg hx

private theorem matrix_det_nonzero_of_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {z : ℂ} (hz : z ≠ 0)
    {Φ : Matrix ι ι (LaurentSeries ℚ)} {V : Matrix ι ι ℂ} (h : ∀ l i, laurent_series_eval_at z (Φ l i) (V l i))
    (hV : V.det ≠ 0) : Φ.det ≠ 0 := by
  intro h0
  let W : Matrix ι ι (laurent_series_eval_subring hz) := Matrix.of fun l i => ⟨(Φ l i, V l i), h l i⟩
  have h1 : (W.det : LaurentSeries ℚ × ℂ).1 = Φ.det :=
    ((RingHom.fst _ _).comp (laurent_series_eval_subring hz).subtype).map_det W
  have h2 : (W.det : LaurentSeries ℚ × ℂ).2 = V.det :=
    ((RingHom.snd _ _).comp (laurent_series_eval_subring hz).subtype).map_det W
  have h3 : laurent_series_eval_at z _ _ := W.det.2
  rw [h1, h2, h0] at h3
  exact hV (h3.unique (by simp))

private theorem exists_invertible_matrix_from_spanning_set {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Set (ι → ℂ)} (hT : Submodule.span ℂ T = ⊤) :
    ∃ V : Matrix ι ι ℂ, (∀ l, V l ∈ T) ∧ V.det ≠ 0 := by
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ T
  have hcard : Fintype.card ι = Module.finrank ℂ (Submodule.span ℂ T) := by
    rw [hT, finrank_top, Module.finrank_fintype_fun_eq_card]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨Matrix.of fun l => f (e l), fun l => hf _, ?_⟩
  have h : LinearIndependent ℂ (Matrix.of fun l => f (e l)).row := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h)).ne_zero

private theorem laurent_series_coefficient_bound {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι (LaurentSeries K)) (hΦ : Φ.det ≠ 0) {J : LaurentSeries K}
    (left_kernel_of_one_minus_eps : J.coeff (-1) = 1) (hJ' : ∀ n < -1, J.coeff n = 0) (N : Submodule K (ι → ℤ → K))
    (hN : ∀ l (k : ℕ), (fun i => (J ^ k * Φ l i).coeff) ∈ N) :
    ∃ B : ℕ, ∀ v : ι → LaurentSeries K, ∃ u ∈ N, ∀ i (n : ℤ), n < -(B : ℤ) → (v i).coeff n = u i n := by
  let e := Fintype.equivFin ι
  obtain ⟨B, hB⟩ := matrix_laurent_series_approximation (Φ.submatrix e.symm e.symm)
    (by rwa [Matrix.det_submatrix_equiv_self]) left_kernel_of_one_minus_eps hJ'
  refine ⟨B, fun v => ?_⟩
  obtain ⟨P, hP⟩ := hB (v ∘ e.symm)
  refine ⟨∑ l, ∑ k ∈ Finset.range ((P l).natDegree + 1),
    (P l).coeff k • fun i => (J ^ k * Φ (e.symm l) i).coeff,
    N.sum_mem fun l _ => N.sum_mem fun k _ => N.smul_mem _ (hN _ k), fun i n hn => ?_⟩
  have h := hP (e i) n hn
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Matrix.submatrix_apply,
    HahnSeries.coeff_sub, sub_eq_zero, HahnSeries.coeff_sum] at h
  simp only [h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mul_assoc, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

private def neg_det_val (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℕ := (-X.det).val

private theorem neg_det_val_neg_invariant (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : neg_det_val (-X) = neg_det_val X := by
  simp [neg_det_val, Matrix.det_neg]

private theorem det_congruence_decomposition {m : ℤ} {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hm : (m : ZMod p) = -X.det) : ∃ n : ℤ, m = p * n + neg_det_val X := by
  have h : ((m - neg_det_val X : ℤ) : ZMod p) = 0 := by simp [neg_det_val, hm]
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h
  exact ⟨n, by omega⟩

variable (p) in
private noncomputable def modular_coefficient_submodule : Submodule ℚ (Matrix (Fin 2) (Fin 2) (ZMod p) → ℤ → ℚ) where
  carrier := {u | ∃ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p,
    ∀ (m : ℕ) X (n : ℤ), -(m : ℤ) = p * n + neg_det_val X → P (m, X) = u X n}
  add_mem' := by
    rintro u v ⟨P, hP, hu⟩ ⟨Q, hQ, boolean_component_weight⟩
    exact ⟨P + Q, add_mem hP hQ, fun m X n h => by simp [hu m X n h, boolean_component_weight m X n h]⟩
  zero_mem' := ⟨0, zero_mem _, fun _ _ _ _ => rfl⟩
  smul_mem' := by
    rintro r u ⟨P, hP, hu⟩
    exact ⟨r • P, Submodule.smul_mem _ r hP, fun m X n h => by simp [hu m X n h]⟩

private theorem finitely_supported_from_bounded (c : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℚ) (B : ℕ)
    (hc : ∀ m X, B < m → c m X = 0) :
    ∃ P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ, ∀ m X, P (m, X) = c m X := by
  classical
  refine ⟨Finsupp.onFinset (Finset.range (B + 1) ×ˢ Finset.univ) (fun x => c x.1 x.2) ?_,
    fun _ _ => rfl⟩
  rintro ⟨m, X⟩ h
  simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
  by_contra h'
  exact h (hc m X (by omega))

private theorem odd_finsupp_in_submodule {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∀ m X, P (m, -X) = -P (m, X)) : P ∈ determinant_relation_submodule p := by
  classical
  have h : P = ∑ x ∈ P.support, (P x / 2) •
      (Finsupp.single x (1 : ℚ) - Finsupp.single (x.1, -x.2) 1) := by
    ext ⟨m, X⟩
    have hneg : ∀ x : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p), ((x.1, -x.2) = (m, X)) ↔ x = (m, -X) := by
      rintro ⟨m', X'⟩
      simp [neg_eq_iff_eq_neg]
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul,
      Finsupp.single_apply, hneg, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finsupp.mem_support_iff, hP]
    by_cases h0 : P (m, X) = 0
    · simp [h0]
    · simp only [ne_eq, h0, not_false_eq_true, neg_eq_zero, ite_true]
      ring
  rw [h]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Or.inr ⟨x.1, x.2, rfl⟩))

private theorem odd_laurent_coeff_in_modular_submodule {w : Matrix (Fin 2) (Fin 2) (ZMod p) → LaurentSeries ℚ}
    (hw : ∀ X, w (-X) = -w X) : (fun X => (w X).coeff) ∈ modular_coefficient_submodule p := by
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨P, hP⟩ := finitely_supported_from_bounded (fun m X => (w X).coeff ((-(m : ℤ) - neg_det_val X) / p))
    (p * ∑ X, (w X).order.natAbs) fun m X hm => by
      refine HahnSeries.coeff_eq_zero_of_lt_order ((Int.ediv_lt_iff_lt_mul hp).2 ?_)
      have hle : (w X).order.natAbs ≤ ∑ X, (w X).order.natAbs :=
        Finset.single_le_sum (f := fun X => (w X).order.natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ X)
      generalize ∑ X, (w X).order.natAbs = S at hm hle
      have h1 : (p : ℤ) * S < m := by exact_mod_cast hm
      have h2 : -(S : ℤ) ≤ (w X).order := by omega
      nlinarith [Int.natCast_nonneg (neg_det_val X)]
  refine ⟨P, Submodule.mem_sup_right (odd_finsupp_in_submodule fun m X => ?_), fun m X n h => ?_⟩
  · simp [hP, hw, neg_det_val_neg_invariant]
  · rw [hP, h, add_sub_cancel_right, Int.mul_ediv_cancel_left _ hp.ne']

private def modular_correspondence (w : Matrix (Fin 2) (Fin 2) (ZMod p) → LaurentSeries ℚ)
    (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) : Prop :=
  ∃ A c, coefficient_structure_def F A c ∧ ∀ (n : ℤ) X, c (p * n + neg_det_val X) X = ((w X).coeff n : ℂ)

private theorem rational_weak_modular_form.modular_form_gives_laurent_series {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (hF : rational_weak_modular_form F) : ∃ w, modular_correspondence w F := by
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨-, A, d, c, hd, hc, hz⟩ := hF
  choose z hz using hz
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨fun X => HahnSeries.ofSuppBddBelow (fun n : ℤ => (z (p * n + neg_det_val X) X : ℚ) / d)
    ⟨-(A + neg_det_val X : ℤ), fun n hn => ?_⟩, A, c, hc, fun n X => by
      change _ = (((z (p * n + neg_det_val X) X : ℚ) / d : ℚ) : ℂ)
      simp [hz]⟩
  by_contra hlt
  have h0 := (hc X).2.1 (p * n + neg_det_val X) (by
    nlinarith [Int.natCast_nonneg (neg_det_val X), Int.natCast_nonneg A])
  rw [hz, div_eq_zero_iff, or_iff_left hd', Int.cast_eq_zero] at h0
  exact hn (by simp [h0])

private theorem modular_correspondence.modular_correspondence_implies_submodule_membership {w : Matrix (Fin 2) (Fin 2) (ZMod p) → LaurentSeries ℚ}
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hw : modular_correspondence w F) (hF : rational_weak_modular_form F) :
    (fun X => (w X).coeff) ∈ modular_coefficient_submodule p := by
  obtain ⟨A, c, hc, hw⟩ := hw
  obtain ⟨-, A', d, c', hd, hc', hz⟩ := id hF
  obtain rfl := hc.coefficient_function_unique hc'
  choose z hz using hz
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨P, hP⟩ := finitely_supported_from_bounded (fun m X => (z (-(m : ℤ)) X : ℚ) / d) A fun m X hm => by
    have h0 := (hc X).2.1 (-(m : ℤ)) (by omega)
    rw [hz, div_eq_zero_iff, or_iff_left hd', Int.cast_eq_zero] at h0
    simp [h0]
  have hPc : ∀ (m : ℕ) X, c (-(m : ℤ)) X = (P (m, X) : ℂ) := fun m X => by simp [hP, hz]
  refine ⟨P, Submodule.mem_sup_left (Submodule.subset_span ⟨F, hF, A, c, hc, hPc⟩),
    fun m X n h => ?_⟩
  have h1 := hPc m X
  rw [h, hw] at h1
  exact_mod_cast h1.symm

private noncomputable def integer_sequence_to_power_series (a : ℕ → ℤ) : LaurentSeries ℚ :=
  HahnSeries.ofSuppBddBelow (fun n : ℤ => if -1 ≤ n then (a (n + 1).toNat : ℚ) else 0)
    ⟨-1, fun n hn => by
      by_contra h
      exact hn (ite_eq_right h)⟩

private theorem laurent_series_from_seq_coeff (a : ℕ → ℤ) (n : ℤ) :
    (integer_sequence_to_power_series a).coeff n = if -1 ≤ n then (a (n + 1).toNat : ℚ) else 0 := rfl

private theorem modular_correspondence.qshift_preserves_modular_property {a : ℕ → ℤ} (ha : qparam_expansion_property 1 1 modular_j_invariant_ratio (fun k => (a k : ℂ)))
    {w : Matrix (Fin 2) (Fin 2) (ZMod p) → LaurentSeries ℚ} {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (hw : modular_correspondence w F) :
    modular_correspondence (fun X => integer_sequence_to_power_series a * w X) (fun X τ => modular_j_invariant_ratio τ * F X τ) := by
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨A, c, hc, hw⟩ := hw
  refine ⟨_, _, hc.qshift_preserves_modular_property ha, fun n X => ?_⟩
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - 1 := fun k l h => by
    simpa using h
  have h1 := (hinj.hasSum_iff fun i hi => by
    have : ¬ -1 ≤ i := fun h => hi ⟨(i + 1).toNat, by simp only; omega⟩
    simp [laurent_series_from_seq_coeff, this]).2 (laurent_series_coeff_mul_has_sum (integer_sequence_to_power_series a) (w X) n)
  refine HasSum.unique (L := SummationFilter.unconditional ℕ)
    (hasSum_sum_of_ne_finset_zero fun k hk => ?_) ?_
  · simp only [Finset.mem_range, not_lt] at hk
    have hk' : p * n + neg_det_val X + A + p < (k : ℤ) := by omega
    rw [(hc X).2.1 _ (by nlinarith [Int.natCast_nonneg k]), mul_zero]
  · convert h1 using 2 with k
    have hk : (-1 : ℤ) ≤ k - 1 := by omega
    simp only [Function.comp_apply, laurent_series_from_seq_coeff, hk, ite_true, sub_add_cancel, Int.toNat_natCast,
      Rat.cast_intCast, ← hw]
    congr 2
    ring

private theorem modular_correspondence.qparam_powers_identity {w : Matrix (Fin 2) (Fin 2) (ZMod p) → LaurentSeries ℚ}
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hw : modular_correspondence w F) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    laurent_series_eval_at (Function.Periodic.qParam p τ ^ p) (w X)
      ((Function.Periodic.qParam p τ ^ neg_det_val X)⁻¹ * F X τ) := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨A, c, hc, hw⟩ := hw
  obtain ⟨⟨-, hs⟩, ideal_restriction_norm_bound, hcong⟩ := hc X
  set T := Function.Periodic.qParam p τ
  have hT : T ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - A := fun k l h => by
    simpa using h
  have h1 : HasSum (fun m : ℤ => c m X * T ^ m) (F X τ) := by
    refine (hinj.hasSum_iff fun i hi => ?_).1 ?_
    · rw [ideal_restriction_norm_bound i (by
        by_contra h
        exact hi ⟨(i + A).toNat, by simp only; omega⟩), zero_mul]
    · convert (hs τ).mul_left (T ^ A)⁻¹ using 1
      · funext k
        simp only [Function.comp_apply, zpow_sub₀ hT, zpow_natCast]
        ring
      · exact (inv_mul_cancel_left₀ (pow_ne_zero _ hT) _).symm
  have coeff_zero_injective : Function.Injective fun n : ℤ => p * n + neg_det_val X := fun k l h =>
    mul_left_cancel₀ hp (add_right_cancel h)
  have h2 := (coeff_zero_injective.hasSum_iff fun m hm => by
    rw [hcong m fun h => hm (by
      obtain ⟨n, hn⟩ := det_congruence_decomposition h
      exact ⟨n, hn.symm⟩), zero_mul]).2 h1
  convert h2.mul_left (T ^ neg_det_val X)⁻¹ using 1
  unfold laurent_series_eval_at
  congr! 2 with n
  simp only [Function.comp_apply, hw, zpow_add₀ hT, _root_.zpow_mul, zpow_natCast]
  field_simp

private theorem existence_of_nonsingular_matrix_for_powers (hW : theta_modular_covariance) (hE : existence_of_beta_sequence_valuation_height_bounds_5) (hG : galois_compatibility_of_beta_valuation_height_bounds_5)
    (hS : distinct_j_invariants_and_beta_pair) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (h_gen_membership : j_invariant_surjective_equiv) {a : ℕ → ℤ}
    (ha : qparam_expansion_property 1 1 modular_j_invariant_ratio (fun k => (a k : ℂ))) :
    ∃ Φ : Matrix (Matrix (Fin 2) (Fin 2) (ZMod p)) (Matrix (Fin 2) (Fin 2) (ZMod p)) (LaurentSeries ℚ),
      Φ.det ≠ 0 ∧ ∀ l (k : ℕ), (fun X => (integer_sequence_to_power_series a ^ k * Φ l X).coeff) ∈ modular_coefficient_submodule p := by
  classical
  obtain ⟨τ, hτ⟩ := h_gen_membership.1 1
  set T := Function.Periodic.qParam p τ with ht_def
  have hT : T ≠ 0 := Function.Periodic.qParam_ne_zero _
  let S : Set (Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) := {v | ∃ w : Matrix (Fin 2) (Fin 2) (ZMod p) → LaurentSeries ℚ,
    (∀ k : ℕ, (fun X => (integer_sequence_to_power_series a ^ k * w X).coeff) ∈ modular_coefficient_submodule p) ∧
      ∀ X, laurent_series_eval_at (T ^ p) (w X) (v X)}
  have group_convolution_form : ∀ F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ, rational_weak_modular_form F →
      (fun X => (T ^ neg_det_val X)⁻¹ * F X τ) ∈ S := fun F hF => by
    obtain ⟨w, hw⟩ := hF.modular_form_gives_laurent_series
    refine ⟨w, fun k => ?_, fun X => hw.qparam_powers_identity X τ⟩
    suffices h : ∃ G, rational_weak_modular_form G ∧ modular_correspondence (fun X => integer_sequence_to_power_series a ^ k * w X) G from
      h.elim fun G hG => hG.2.modular_correspondence_implies_submodule_membership hG.1
    induction k with
    | zero => exact ⟨F, hF, by simpa using hw⟩
    | succ k ih =>
      obtain ⟨G, wronskian_valuation_bounds_2, term_chslfo⟩ := ih
      exact ⟨_, wronskian_valuation_bounds_2.qshift_preserves_modular_property h_gen_membership ha, by simpa only [pow_succ', mul_assoc] using term_chslfo.qshift_preserves_modular_property ha⟩
  have h_deformation : Submodule.span ℂ S = ⊤ := by
    refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℂ _)).2 fun Y => ?_
    let r : Matrix (Fin 2) (Fin 2) (ZMod p) → ℚ := fun X => if X = Y then 1 else 0
    have hodd : (fun X => ((r X - r (-X) : ℚ) : ℂ)) ∈ S :=
      ⟨fun X => HahnSeries.C (r X - r (-X)), fun k => odd_laurent_coeff_in_modular_submodule fun X => by
        simp only [neg_neg, ← mul_neg, ← map_neg, neg_sub], fun X => laurent_series_const_eval _ _⟩
    obtain ⟨n, F, b, hF, hb⟩ := even_function_modular_decomposition hW hE hG hS left_kernel_of_one_minus_eps (τ₁ := τ)
      (by rw [hτ]; norm_num) (by rw [hτ]; norm_num)
      (fun X => T ^ neg_det_val X * ((r X + r (-X) : ℚ) : ℂ)) fun X => by
        rw [neg_det_val_neg_invariant, neg_neg, add_comm]
    have he : Pi.basisFun ℂ _ Y = (1 / 2 : ℂ) • ((fun X => ((r X - r (-X) : ℚ) : ℂ)) +
        ∑ i, b i • fun X => (T ^ neg_det_val X)⁻¹ * F i X τ) := by
      funext X
      have h1 : ∑ i, b i * ((T ^ neg_det_val X)⁻¹ * F i X τ) = ((r X + r (-X) : ℚ) : ℂ) := by
        rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hT)).2 (hb X), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [Pi.basisFun_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, h1,
        Pi.single_apply]
      push_cast
      by_cases h : X = Y <;> simp [r, h, one_add_one_eq_two]
    rw [he]
    exact Submodule.smul_mem _ _ (add_mem (Submodule.subset_span hodd) (Submodule.sum_mem _
      fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (group_convolution_form _ (hF i)))))
  obtain ⟨V, hV, det_bound_divisibility⟩ := exists_invertible_matrix_from_spanning_set h_deformation
  choose w hw complex_sign_to_zmod2 using hV
  exact ⟨Matrix.of w, matrix_det_nonzero_of_eval (pow_ne_zero _ hT) complex_sign_to_zmod2 det_bound_divisibility, hw⟩

theorem finite_dimensional_alg_closure (hW : theta_modular_covariance) (hE : existence_of_beta_sequence_valuation_height_bounds_5) (hG : galois_compatibility_of_beta_valuation_height_bounds_5) (hS : distinct_j_invariants_and_beta_pair)
    (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (h_gen_membership : j_invariant_surjective_equiv) {a : ℕ → ℤ} (ha : qparam_expansion_property 1 1 modular_j_invariant_ratio (fun k => (a k : ℂ))) (ha0 : a 0 = 1) : FiniteDimensional ℚ (quotient_space p) := by
  classical
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨Φ, hΦ, hN⟩ := existence_of_nonsingular_matrix_for_powers (p := p) hW hE hG hS left_kernel_of_one_minus_eps h_gen_membership ha
  obtain ⟨B, hB⟩ := laurent_series_coefficient_bound Φ hΦ (J := integer_sequence_to_power_series a) (by simp [laurent_series_from_seq_coeff, ha0])
    (fun n hn => by simp [laurent_series_from_seq_coeff, not_le.2 hn]) _ hN
  let s : Finset (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) :=
    (Finset.range (p * B + 1) ×ˢ Finset.univ).image fun x => Finsupp.single x 1
  let U := (weak_form_relation_submodule p ⊔ determinant_relation_submodule p) ⊔ Submodule.span ℚ (s : Set (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ))
  have ideal_restriction_norm_bound : ∀ (m : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), (m : ZMod p) ≠ X.det ∨ m ≤ p * B →
      Finsupp.single (m, X) (1 : ℚ) ∈ U := by
    rintro m X (h | h)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))
    · exact Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_image_of_mem _
        (by simpa using Nat.lt_succ_of_le h)))
  have hU : U = ⊤ := by
    refine (Submodule.eq_top_iff_forall_basis_mem Finsupp.basisSingleOne).2 fun ⟨m, X⟩ => ?_
    rw [Finsupp.coe_basisSingleOne]
    by_cases hm : (m : ZMod p) = X.det
    swap
    · exact ideal_restriction_norm_bound m X (Or.inl hm)
    obtain ⟨n, hn⟩ := det_congruence_decomposition (m := -(m : ℤ)) (X := X) (by simp [hm])
    obtain ⟨u, ⟨P, hP, surj_witness⟩, hu⟩ := hB (Pi.single X (HahnSeries.single n 1))
    set D := Finsupp.single (m, X) (1 : ℚ) - P with hD
    have h_mul_le_10 : D ∈ U := by
      rw [← D.sum_single]
      refine Submodule.sum_mem _ fun ⟨m', X'⟩ hx => ?_
      rw [← Finsupp.smul_single_one]
      refine Submodule.smul_mem _ _ (ideal_restriction_norm_bound m' X' ?_)
      by_contra hcon
      push Not at hcon
      obtain ⟨n', hn'⟩ := det_congruence_decomposition (m := -(m' : ℤ)) (X := X') (by simp [hcon.1])
      have hlt : n' < -(B : ℤ) := by
        have h1 : (p : ℤ) * B < m' := by exact_mod_cast hcon.2
        nlinarith [Int.natCast_nonneg (neg_det_val X')]
      refine Finsupp.mem_support_iff.1 hx ?_
      rw [hD, Finsupp.sub_apply, surj_witness m' X' n' hn', ← hu X' n' hlt, sub_eq_zero]
      by_cases hX : X' = X
      · subst hX
        have hiff : m = m' ↔ n' = n := by
          constructor
          · rintro rfl
            exact mul_left_cancel₀ hp.ne' (by omega)
          · rintro rfl
            omega
        simp [Finsupp.single_apply, HahnSeries.coeff_single, hiff]
      · simp [hX]
    have := add_mem h_mul_le_10 (Submodule.mem_sup_left hP)
    simpa [hD] using this
  refine ⟨?_⟩
  rw [← (Submodule.map_mkQ_eq_top _ _).2 hU]
  exact (Submodule.fg_span s.finite_toSet).map _

end valuation_height_bounds_3
