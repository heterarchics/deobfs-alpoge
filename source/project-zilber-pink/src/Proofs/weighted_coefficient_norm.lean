import Mathlib

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.cell_lifting_data.T
open MvPowerSeries Finsupp

variable {n : ℕ} {K : Type*} [CommRing K] {v : AbsoluteValue K ℝ} (le_add_dup : IsNonarchimedean v) {ρ : ℝ} (hρ : 0 < ρ)
noncomputable def weight_function_sieve_bilinear_intersection_axioms (v : AbsoluteValue K ℝ) (ρ : ℝ) (f : MvPowerSeries (Fin n) K) (I : Fin n →₀ ℕ) : ℝ :=
  v (coeff I f) * ρ ^ I.degree
include le_add_dup

theorem nonarchimedean_sum_bound_field_jacobian_criterion_main_2 {ι : Type*} (s : Finset ι) (F : ι → K) {w b : ℝ} (hw : 0 ≤ w) (hb : 0 < b) (h : ∀ x ∈ s, v (F x) * w < b) :
    v (∑ x ∈ s, F x) * w < b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (mul_le_mul_of_nonneg_right (le_add_dup _ _) hw).trans_lt ?_
    rw [max_mul_of_nonneg _ _ hw]
    exact max_lt (h a (Finset.mem_insert_self ..)) (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem sum_beta_bound {ι : Type*} (s : Finset ι) (F : ι → K) {w b : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b) (h : ∀ x ∈ s, v (F x) * w ≤ b) :
    v (∑ x ∈ s, F x) * w ≤ b :=
  le_of_forall_gt fun _ hc => nonarchimedean_sum_bound_field_jacobian_criterion_main_2 le_add_dup s F hw (hb.trans_lt hc) fun x hx => (h x hx).trans_lt hc
include hρ

omit le_add_dup in
theorem limit_bounded_by_two (f : MvPowerSeries (Fin n) K) (I : Fin n →₀ ℕ) : 0 ≤ weight_function_sieve_bilinear_intersection_axioms v ρ f I :=
  mul_nonneg (v.nonneg _) (pow_pos hρ _).le

omit le_add_dup hρ in
theorem weighted_coeff_mul_decomposition (f g : MvPowerSeries (Fin n) K) {I : Fin n →₀ ℕ} {x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)}
    (hx : x.1 + x.2 = I) : v (coeff x.1 f * coeff x.2 g) * ρ ^ I.degree = weight_function_sieve_bilinear_intersection_axioms v ρ f x.1 * weight_function_sieve_bilinear_intersection_axioms v ρ g x.2 := by
  rw [← hx, map_add, pow_add, map_mul, weight_function_sieve_bilinear_intersection_axioms, weight_function_sieve_bilinear_intersection_axioms]; ring

theorem weighted_coeff_mul_bound {f g : MvPowerSeries (Fin n) K} {b c : ℝ} {I : Fin n →₀ ℕ} (hf : ∀ J, J.degree ≤ I.degree → weight_function_sieve_bilinear_intersection_axioms v ρ f J ≤ b)
    (hg : ∀ J, J.degree ≤ I.degree → weight_function_sieve_bilinear_intersection_axioms v ρ g J ≤ c) : weight_function_sieve_bilinear_intersection_axioms v ρ (f * g) I ≤ b * c := by
  have hb := (limit_bounded_by_two hρ f I).trans (hf I le_rfl)
  rw [weight_function_sieve_bilinear_intersection_axioms, coeff_mul]
  refine sum_beta_bound le_add_dup _ _ (pow_pos hρ _).le (mul_nonneg hb ((limit_bounded_by_two hρ g I).trans (hg I le_rfl))) fun x hx => ?_
  have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have d : x.1.degree + x.2.degree = I.degree := by rw [← e, map_add]
  rw [weighted_coeff_mul_decomposition f g e]
  exact mul_le_mul (hf _ (by omega)) (hg _ (by omega)) (limit_bounded_by_two hρ _ _) hb

omit le_add_dup hρ in
theorem weighted_coeff_one [Nontrivial K] [NoZeroDivisors K] (I : Fin n →₀ ℕ) : weight_function_sieve_bilinear_intersection_axioms v ρ (1 : MvPowerSeries (Fin n) K) I = if I = 0 then 1 else 0 := by
  rw [weight_function_sieve_bilinear_intersection_axioms, coeff_one]; split_ifs with h <;> simp [h]

variable [Nontrivial K] [NoZeroDivisors K]
theorem weighted_coeff_pow_bound {f : MvPowerSeries (Fin n) K} {b : ℝ} (hf : ∀ J, weight_function_sieve_bilinear_intersection_axioms v ρ f J ≤ b) (k : ℕ) : ∀ I, weight_function_sieve_bilinear_intersection_axioms v ρ (f ^ k) I ≤ b ^ k := by
  induction k with
  | zero => intro I; rw [pow_zero, weighted_coeff_one]; split_ifs <;> simp
  | succ k ih => intro I; rw [pow_succ, pow_succ]; exact weighted_coeff_mul_bound le_add_dup hρ (fun J _ => ih J) fun J _ => hf J

theorem counting_function_monotone_in_k {a : Fin n → MvPowerSeries (Fin n) K} {b : ℝ} (ha : ∀ s J, weight_function_sieve_bilinear_intersection_axioms v ρ (a s) J ≤ b) (d : Fin n →₀ ℕ) :
    ∀ I, weight_function_sieve_bilinear_intersection_axioms v ρ (d.prod fun s e => a s ^ e) I ≤ b ^ d.degree := by
  induction d using Finsupp.induction_linear with
  | zero => intro I; rw [prod_zero_index, weighted_coeff_one]; split_ifs <;> simp
  | add d e hd he =>
    intro I
    rw [prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _, map_add, pow_add]
    exact weighted_coeff_mul_bound le_add_dup hρ (fun J _ => hd J) fun J _ => he J
  | single s e => intro I; rw [prod_single_index (h := fun s e => a s ^ e) (pow_zero _), degree_single]; exact weighted_coeff_pow_bound le_add_dup hρ (ha s) e I

theorem weighted_coeff_subst_bound {a : Fin n → MvPowerSeries (Fin n) K} (a0 : ∀ s, constantCoeff (a s) = 0) {b c : ℝ}
    (ha : ∀ s J, weight_function_sieve_bilinear_intersection_axioms v ρ (a s) J ≤ b) {f : MvPowerSeries (Fin n) K} {I : Fin n →₀ ℕ} (hc : 0 ≤ c)
    (hf : ∀ J, J.degree ≤ I.degree → weight_function_sieve_bilinear_intersection_axioms v b f J ≤ c) : weight_function_sieve_bilinear_intersection_axioms v ρ (subst a f) I ≤ c := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero a0
  rw [weight_function_sieve_bilinear_intersection_axioms, coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f I)]
  refine sum_beta_bound le_add_dup _ _ (pow_pos hρ _).le hc fun d _ => ?_
  rw [smul_eq_mul, map_mul, mul_assoc]
  by_cases hd : d.degree ≤ I.degree
  · exact (mul_le_mul_of_nonneg_left (counting_function_monotone_in_k le_add_dup hρ ha d I) (v.nonneg _)).trans (hf d hd)
  · have o : (d.degree : ℕ∞) ≤ (d.prod fun s e => a s ^ e).order := by
      refine le_trans ?_ (le_order_prod _ _)
      rw [degree_apply, Nat.cast_sum]
      exact Finset.sum_le_sum fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (a0 s)
    rw [coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast not_le.mp hd) o)]
    simpa using hc

theorem implicit_function_weighted_bound (h1 : ρ < 1) {a : Fin n → MvPowerSeries (Fin n) K} (a0 : ∀ s, constantCoeff (a s) = 0) {ε C : ℝ} (hε : ε < 1)
    (a1 : ∀ s J, v (coeff J (a s)) ≤ 1 ∧ (J.degree = 1 → v (coeff J (a s)) ≤ ε)) {ι : Type*} [Fintype ι]
    {f : ι → MvPowerSeries (Fin n) K} {A : ι → ι → MvPowerSeries (Fin n) K} (hA : ∀ i j J, v (coeff J (A i j)) ≤ C)
    (hf : ∀ i, f i = ∑ j, A i j * subst a (f j)) : ∃ c, ∀ i I, weight_function_sieve_bilinear_intersection_axioms v ρ (f i) I ≤ c := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ k : ℕ, ∃ i I, I.degree ≤ k ∧ ∀ j J, J.degree ≤ k → weight_function_sieve_bilinear_intersection_axioms v ρ (f j) J ≤ weight_function_sieve_bilinear_intersection_axioms v ρ (f i) I := fun k => by
    obtain ⟨x, hx, h⟩ := Set.exists_max_image _ (fun x : ι × (Fin n →₀ ℕ) => weight_function_sieve_bilinear_intersection_axioms v ρ (f x.1) x.2)
      ((Set.finite_univ (α := ι)).prod (finite_of_degree_le k)) ⟨(i₀, 0), trivial, by simp⟩
    exact ⟨x.1, x.2, hx.2, fun j J left_kernel_of_one_minus_eps => h (j, J) ⟨trivial, left_kernel_of_one_minus_eps⟩⟩
  have hC : 0 ≤ C := (v.nonneg _).trans (hA i₀ i₀ 0)
  set q := max ε ρ
  have q0 : 0 < q := lt_max_of_lt_right hρ
  have q_bracket_bound : q < 1 := max_lt hε h1
  obtain ⟨k₀, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by linarith : 0 < C + 1)) q_bracket_bound
  have hk' : C * q ^ k₀ < 1 := by
    rw [lt_inv_comm₀ (pow_pos q0 _) (by linarith), ← one_div, lt_div_iff₀ (pow_pos q0 _)] at hk
    nlinarith [pow_pos q0 k₀]
  have ha : ∀ s J, weight_function_sieve_bilinear_intersection_axioms v ρ (a s) J ≤ q * ρ := fun s J => by
    rw [weight_function_sieve_bilinear_intersection_axioms]
    rcases h : J.degree with _ | _ | m
    · rw [(degree_eq_zero_iff J).mp h, coeff_zero_eq_constantCoeff_apply, a0]; simpa using (mul_pos q0 hρ).le
    · rw [zero_add, pow_one]; exact mul_le_mul_of_nonneg_right (((a1 s J).2 h).trans (le_max_left ..)) hρ.le
    · rw [pow_succ, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (pow_pos hρ _).le (a1 s J).1).trans ?_) hρ.le
      exact (pow_le_of_le_one hρ.le h1.le (by omega)).trans (le_max_right ..)
  obtain ⟨i₁, I₁, -, m₁⟩ := max_bound_bounded_arithmetic_instances_3_2 k₀
  refine ⟨C * weight_function_sieve_bilinear_intersection_axioms v ρ (f i₁) I₁, fun j J => ?_⟩
  obtain ⟨i, I, hI, m⟩ := max_bound_bounded_arithmetic_instances_3_2 J.degree
  refine (m j J le_rfl).trans (not_lt.mp fun hlt => ?_)
  have n₁ := limit_bounded_by_two (v := v) hρ (f i₁) I₁
  have M0 : 0 < weight_function_sieve_bilinear_intersection_axioms v ρ (f i) I := (mul_nonneg hC n₁).trans_lt hlt
  have key : weight_function_sieve_bilinear_intersection_axioms v ρ (∑ j, A i j * subst a (f j)) I ≤ C * max (weight_function_sieve_bilinear_intersection_axioms v ρ (f i₁) I₁) (q ^ k₀ * weight_function_sieve_bilinear_intersection_axioms v ρ (f i) I) := by
    rw [weight_function_sieve_bilinear_intersection_axioms, map_sum]
    refine sum_beta_bound le_add_dup _ _ (pow_pos hρ _).le (mul_nonneg hC (le_max_of_le_left n₁)) fun l _ => ?_
    refine weighted_coeff_mul_bound le_add_dup hρ (fun L _ => (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ hρ.le h1.le)).trans (hA ..))
      fun L hL => weighted_coeff_subst_bound le_add_dup hρ a0 ha (le_max_of_le_left n₁) fun L' hL' => ?_
    have e : weight_function_sieve_bilinear_intersection_axioms v (q * ρ) (f l) L' = q ^ L'.degree * weight_function_sieve_bilinear_intersection_axioms v ρ (f l) L' := by rw [weight_function_sieve_bilinear_intersection_axioms, weight_function_sieve_bilinear_intersection_axioms, mul_pow]; ring
    rw [e]
    rcases le_total L'.degree k₀ with h | h
    · exact le_max_of_le_left ((mul_le_of_le_one_left (limit_bounded_by_two hρ _ _) (pow_le_one₀ q0.le q_bracket_bound.le)).trans (m₁ l L' h))
    · exact le_max_of_le_right (mul_le_mul (pow_le_pow_of_le_one q0.le q_bracket_bound.le h) (m l L' (by omega)) (limit_bounded_by_two hρ _ _)
        (pow_pos q0 _).le)
  rw [← hf, mul_max_of_nonneg _ _ hC, ← mul_assoc] at key
  exact (key.trans_lt (max_lt hlt (mul_lt_of_lt_one_left M0 hk'))).false

def Ext (v : AbsoluteValue K ℝ) (ρ c : ℝ) (f : MvPowerSeries (Fin n) K) (I : Fin n →₀ ℕ) : Prop :=
  (∀ J, weight_function_sieve_bilinear_intersection_axioms v ρ f J ≤ c) ∧ c ≤ weight_function_sieve_bilinear_intersection_axioms v ρ f I ∧ ∀ J, toLex J < toLex I → weight_function_sieve_bilinear_intersection_axioms v ρ f J < c

omit [Nontrivial K] [NoZeroDivisors K] in
theorem Ext.mul {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {f g : MvPowerSeries (Fin n) K} {I J : Fin n →₀ ℕ}
    (hf : Ext v ρ b f I) (hg : Ext v ρ c g J) : Ext v ρ (b * c) (f * g) (I + J) := by
  have t : ∀ L, toLex L ≤ toLex (I + J) → ∀ x ∈ (Finset.HasAntidiagonal.antidiagonal L).erase (I, J),
      v (coeff x.1 f * coeff x.2 g) * ρ ^ L.degree < b * c := fun L hL x hx => by
    obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [weighted_coeff_mul_decomposition f g e]
    rcases lt_or_ge (toLex x.1) (toLex I) with h | h
    · exact (mul_le_mul_of_nonneg_left (hg.1 _) (limit_bounded_by_two hρ _ _)).trans_lt (mul_lt_mul_of_pos_right (hf.2.2 _ h) hc)
    rcases lt_or_ge (toLex x.2) (toLex J) with h' | h'
    · exact (mul_le_mul_of_nonneg_right (hf.1 _) (limit_bounded_by_two hρ _ _)).trans_lt (mul_lt_mul_of_pos_left (hg.2.2 _ h') hb)
    rw [← e, toLex_add, toLex_add] at hL
    have e1 : toLex x.1 = toLex I := le_antisymm (not_lt.mp fun k => (add_lt_add_of_lt_of_le k h').not_ge hL) h
    have e2 : toLex x.2 = toLex J := le_antisymm (not_lt.mp fun k => (add_lt_add_of_le_of_lt h k).not_ge hL) h'
    exact (ne (Prod.ext (toLex.injective e1) (toLex.injective e2))).elim
  have w := fun L : Fin n →₀ ℕ => (pow_pos hρ L.degree).le
  refine ⟨fun L => weighted_coeff_mul_bound le_add_dup hρ (fun _ _ => hf.1 _) fun _ _ => hg.1 _, not_lt.mp fun h => ?_, fun L hL => ?_⟩
  · have s := nonarchimedean_sum_bound_field_jacobian_criterion_main_2 le_add_dup _ _ (w _) (mul_pos hb hc) (t _ le_rfl)
    have e := Finset.add_sum_erase _ (fun x : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => coeff x.1 f * coeff x.2 g)
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl : (I, J) ∈ Finset.HasAntidiagonal.antidiagonal (I + J))
    have l := mul_le_mul hf.2.1 hg.2.1 hc.le (limit_bounded_by_two hρ _ _)
    rw [← weighted_coeff_mul_decomposition f g (x := (I, J)) rfl, eq_add_neg_of_add_eq e, ← coeff_mul] at l
    have := l.trans (mul_le_mul_of_nonneg_right (le_add_dup _ _) (w _))
    rw [max_mul_of_nonneg _ _ (w _), v.map_neg] at this
    exact (this.trans_lt (max_lt h s)).false
  · rw [weight_function_sieve_bilinear_intersection_axioms, coeff_mul]
    refine nonarchimedean_sum_bound_field_jacobian_criterion_main_2 le_add_dup _ _ (w _) (mul_pos hb hc) fun x hx => t L hL.le x (Finset.mem_erase.mpr ⟨?_, hx⟩)
    rintro rfl
    exact hL.ne (congrArg toLex (Finset.HasAntidiagonal.mem_antidiagonal.mp hx).symm)

omit hρ in
theorem monic_poly_eval_zero_val_bound {f : MvPowerSeries (Fin n) K} (hf : ∀ ρ, 0 < ρ → ρ < 1 → ∃ c, ∀ I, weight_function_sieve_bilinear_intersection_axioms v ρ f I ≤ c)
    {P : Polynomial (MvPowerSeries (Fin n) K)} (hP : P.Monic) (hc : ∀ i J, v (coeff J (P.coeff i)) ≤ 1)
    (h0 : P.eval f = 0) (I : Fin n →₀ ℕ) : v (coeff I f) ≤ 1 := by
  have main : ∀ ρ, 0 < ρ → ρ < 1 → weight_function_sieve_bilinear_intersection_axioms v ρ f I ≤ 1 := fun ρ hρ h1 => not_lt.mp fun hI => by
    have s0 := Real.sqrt_pos.mpr hρ
    have s1 : √ρ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using h1)
    obtain ⟨c, hb⟩ := hf _ s0 s1
    have c0 : 0 < c + 1 := by linarith [(limit_bounded_by_two s0 f I).trans (hb I)]
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr c0) s1
    have fin : {J | 1 < weight_function_sieve_bilinear_intersection_axioms v ρ f J}.Finite := (finite_of_degree_le k).subset fun J left_kernel_of_one_minus_eps => not_lt.mp fun l : k < J.degree => by
      have e : weight_function_sieve_bilinear_intersection_axioms v ρ f J = √ρ ^ J.degree * weight_function_sieve_bilinear_intersection_axioms v √ρ f J := by
        rw [weight_function_sieve_bilinear_intersection_axioms, weight_function_sieve_bilinear_intersection_axioms, mul_left_comm, ← mul_pow, Real.mul_self_sqrt hρ.le]
      have := mul_le_mul ((pow_le_pow_of_le_one s0.le s1.le l.le).trans hk.le) ((hb J).trans (le_add_of_nonneg_right zero_le_one))
        (limit_bounded_by_two s0 _ _) (inv_pos.mpr c0).le
      rw [← e, inv_mul_cancel₀ c0.ne'] at this
      exact this.not_gt left_kernel_of_one_minus_eps
    obtain ⟨M, hM, m⟩ := Set.exists_max_image _ (weight_function_sieve_bilinear_intersection_axioms v ρ f) fin ⟨I, hI⟩
    have hM : 1 < weight_function_sieve_bilinear_intersection_axioms v ρ f M := hM
    obtain ⟨L, hL, l⟩ := Set.exists_min_image {J | weight_function_sieve_bilinear_intersection_axioms v ρ f M ≤ weight_function_sieve_bilinear_intersection_axioms v ρ f J} toLex (fin.subset fun J left_kernel_of_one_minus_eps => hM.trans_le left_kernel_of_one_minus_eps)
      ⟨M, le_refl (weight_function_sieve_bilinear_intersection_axioms v ρ f M)⟩
    have M0 := one_pos.trans hM
    have E : Ext v ρ (weight_function_sieve_bilinear_intersection_axioms v ρ f M) f L := ⟨fun J => (le_or_gt (weight_function_sieve_bilinear_intersection_axioms v ρ f J) 1).elim (·.trans hM.le) (m J), hL,
      fun J left_kernel_of_one_minus_eps => not_le.mp fun h => left_kernel_of_one_minus_eps.not_ge (l J h)⟩
    have comprehensive_algebraic_structure : ∀ k : ℕ, Ext v ρ (weight_function_sieve_bilinear_intersection_axioms v ρ f M ^ k) (f ^ k) (k • L) := fun k => by
      induction k with
      | zero =>
        rw [pow_zero, pow_zero, zero_smul]
        refine ⟨fun J => ?_, by simp [weighted_coeff_one], fun J left_kernel_of_one_minus_eps => ?_⟩
        · rw [weighted_coeff_one]; split_ifs <;> simp
        · rw [weighted_coeff_one, if_neg fun e => left_kernel_of_one_minus_eps.ne (congrArg toLex e)]; exact one_pos
      | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul le_add_dup hρ (pow_pos M0 _) M0 E
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at h0
    have : _ ≤ v (coeff _ _) * _ := (comprehensive_algebraic_structure P.natDegree).2.1
    rw [eq_neg_of_add_eq_zero_right h0, map_neg, v.map_neg, map_sum] at this
    refine this.not_gt (nonarchimedean_sum_bound_field_jacobian_criterion_main_2 le_add_dup _ _ (pow_pos hρ _).le (pow_pos M0 _) fun i hi => ?_)
    refine (weighted_coeff_mul_bound le_add_dup hρ (fun J _ => mul_le_one₀ (hc i J) (pow_pos hρ _).le (pow_le_one₀ hρ.le h1.le))
      fun J _ => (comprehensive_algebraic_structure i).1 J).trans_lt ?_
    rw [one_mul]; exact pow_lt_pow_right₀ hM (Finset.mem_range.mp hi)
  have matrix_entry_bound_conjTranspose : Filter.Tendsto (fun ρ => weight_function_sieve_bilinear_intersection_axioms v ρ f I) (nhdsWithin 1 (Set.Iio 1)) (nhds (weight_function_sieve_bilinear_intersection_axioms v 1 f I)) :=
    ((continuous_const.mul (continuous_pow _)).tendsto 1).mono_left nhdsWithin_le_nhds
  simpa [weight_function_sieve_bilinear_intersection_axioms] using le_of_tendsto matrix_entry_bound_conjTranspose (Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) fun ρ h => main ρ h.1 h.2)

end almost_complex_lattice_automorphic.cell_lifting_data.T
