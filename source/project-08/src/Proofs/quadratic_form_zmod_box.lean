import Proofs.theta_series_modular_forms
import Proofs.fiber_counting_bounds

open Finset Real

namespace valuation_height_bounds_4

open gcd_sum_cardinality_bounds
private lemma quadratic_form_2var_expansion {R : Type*} [CommRing R] (Q : QuadraticForm R (Fin 2 → R)) (x y : R) :
    Q ![x, y] = Q ![1, 0] * x ^ 2 + QuadraticMap.polar Q ![1, 0] ![0, 1] * x * y +
      Q ![0, 1] * y ^ 2 := by
  have boolean_component_weight : (![x, y] : Fin 2 → R) = x • ![1, 0] + y • ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hp : Q (x • ![1, 0] + y • ![0, 1]) = QuadraticMap.polar Q (x • ![1, 0]) (y • ![0, 1]) +
      Q (x • ![1, 0]) + Q (y • ![0, 1]) := by
    simp only [QuadraticMap.polar]; ring
  rw [boolean_component_weight, hp, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.map_smul,
    QuadraticMap.map_smul]
  simp only [smul_eq_mul]
  ring

private lemma anisotropic_2var_nonvanishing {K : Type*} [Field K] (Q : QuadraticForm K (Fin 2 → K))
    (hQ : Q.Anisotropic) (h2 : (2 : K) ≠ 0) :
    Q ![1, 0] ≠ 0 ∧ Q ![0, 1] ≠ 0 ∧
      4 * Q ![1, 0] * Q ![0, 1] - QuadraticMap.polar Q ![1, 0] ![0, 1] ^ 2 ≠ 0 := by
  have eval_sum_result : Q ![1, 0] ≠ 0 := fun h => by
    have := congrFun (hQ _ h) 0; simp at this
  refine ⟨eval_sum_result, fun h => by have := congrFun (hQ _ h) 1; simp at this, fun h => ?_⟩
  set β := QuadraticMap.polar Q ![1, 0] ![0, 1]
  have hz : Q ![β, -2 * Q ![1, 0]] = 0 := by
    rw [quadratic_form_2var_expansion]; linear_combination (Q ![1, 0]) * h
  have := congrFun (hQ _ hz) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, neg_mul, neg_eq_zero,
    mul_eq_zero] at this
  tauto

private def integer_box (a b : ℕ) : Finset (ℤ × ℤ) := Icc (-(a : ℤ)) a ×ˢ Icc (-(b : ℤ)) b

private lemma integer_box_mem_iff {a b : ℕ} {z : ℤ × ℤ} :
    z ∈ integer_box a b ↔ (-(a : ℤ) ≤ z.1 ∧ z.1 ≤ a) ∧ (-(b : ℤ) ≤ z.2 ∧ z.2 ≤ b) := by
  simp [integer_box, mem_product, mem_Icc]

private lemma integer_box_card (a b : ℕ) : (integer_box a b).card = (2 * a + 1) * (2 * b + 1) := by
  simp only [integer_box, card_product, Int.card_Icc]
  rw [show ((a : ℤ) + 1 - -(a : ℤ)).toNat = 2 * a + 1 by omega,
    show ((b : ℤ) + 1 - -(b : ℤ)).toNat = 2 * b + 1 by omega]

private def bilinear_form_eval_valuation_height_bounds_5 (p : ℕ) (α β γ : ZMod p) (s t : ℤ × ℤ) : ZMod p :=
  2 * α * s.1 * t.1 + β * (s.1 * t.2 + s.2 * t.1) + 2 * γ * s.2 * t.2

private lemma int_lt_p_ne_zero_in_zmod {p : ℕ} {n : ℤ} (hn : n ≠ 0) (h : |n| < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact fun hd => hn (Int.eq_zero_of_abs_lt_dvd hd h)

private lemma zmod_eq_of_close_integers {p : ℕ} {m n : ℤ} (h : |m - n| < p) (he : (m : ZMod p) = n) : m = n := by
  by_contra kernel_nonzero
  exact int_lt_p_ne_zero_in_zmod (sub_ne_zero.2 kernel_nonzero) h (by push_cast; rw [he, sub_self])

private lemma bilinear_root_unique_second_coord {p : ℕ} [Fact p.Prime] {α β γ : ZMod p} {b : ℕ} (hγ : 2 * γ ≠ 0)
    (hp : 2 * b < p) {s t t' : ℤ × ℤ} (hs : s.1 = 0) (pfaffian_as_determinant_of_submatrix : s.2 ≠ 0) (quadratic_form_bound_by_rank : |s.2| < p)
    (ht : -(b : ℤ) ≤ t.2 ∧ t.2 ≤ b) (ht' : -(b : ℤ) ≤ t'.2 ∧ t'.2 ≤ b) (h1 : t.1 = t'.1)
    (hP : bilinear_form_eval_valuation_height_bounds_5 p α β γ s t = 0) (hP' : bilinear_form_eval_valuation_height_bounds_5 p α β γ s t' = 0) : t.2 = t'.2 := by
  have hc := int_lt_p_ne_zero_in_zmod (p := p) pfaffian_as_determinant_of_submatrix quadratic_form_bound_by_rank
  simp only [bilinear_form_eval_valuation_height_bounds_5, hs, Int.cast_zero, h1] at hP hP'
  have e : (s.2 : ZMod p) * (2 * γ * (t.2 - t'.2)) = 0 := by linear_combination hP - hP'
  rcases mul_eq_zero.1 e with h | h
  · exact absurd h hc
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h hγ
  refine zmod_eq_of_close_integers ?_ (sub_eq_zero.1 h)
  have : (2 * b : ℤ) < p := by exact_mod_cast hp
  rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]

private lemma bilinear_form_symmetric_valuation_height_bounds_5_4 {p : ℕ} (α β γ : ZMod p) (s t : ℤ × ℤ) :
    bilinear_form_eval_valuation_height_bounds_5 p α β γ s t = bilinear_form_eval_valuation_height_bounds_5 p α β γ t s := by
  simp only [bilinear_form_eval_valuation_height_bounds_5]; ring

private lemma zero_pairs_bound {p : ℕ} [Fact p.Prime] (α β γ : ZMod p) (a b : ℕ) (hγ : 2 * γ ≠ 0)
    (hdisc : 4 * α * γ - β ^ 2 ≠ 0) (hab : a ≤ b) (hp : 2 * b < p) :
    ((integer_box a b ×ˢ integer_box a b).filter fun z => bilinear_form_eval_valuation_height_bounds_5 p α β γ z.1 z.2 = 0).card ≤
      4 * (integer_box a b).card + ((((integer_box a b).filter fun s => s.1 ≠ 0) ×ˢ
        ((integer_box a b).filter fun s => s.1 ≠ 0)).filter fun z =>
          ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card := by
  set bounded_monomial_support := integer_box a b
  set X := (bounded_monomial_support ×ˢ bounded_monomial_support).filter fun z => bilinear_form_eval_valuation_height_bounds_5 p α β γ z.1 z.2 = 0
  have hpb : (2 * b : ℤ) < p := by exact_mod_cast hp
  have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
  have norm_bound_on_support_mollifier_product_measure : ∀ z ∈ bounded_monomial_support, |z.1| < p := fun z hz => by
    rw [integer_box_mem_iff] at hz; rw [abs_lt]; constructor <;> linarith [hz.1.1, hz.1.2]
  have two_has_norm_lt_one : ∀ z ∈ bounded_monomial_support, |z.2| < p := fun z hz => by
    rw [integer_box_mem_iff] at hz; rw [abs_lt]; constructor <;> linarith [hz.2.1, hz.2.2]
  have h_pair_in_s_2 : ∀ z, z ∈ X ↔ (z.1 ∈ bounded_monomial_support ∧ z.2 ∈ bounded_monomial_support) ∧ bilinear_form_eval_valuation_height_bounds_5 p α β γ z.1 z.2 = 0 := fun z => by
    simp only [X, mem_filter, mem_product]
  set schwarz_form_and_metric_smoothness := X.filter fun z => z.1 = 0
  set matrix_modular_reduction_p_adic := X.filter fun z => z.2 = 0
  set valuation_dependent_determinant := X.filter fun z => z.1 ≠ 0 ∧ z.1.1 = 0
  set normalized_projection_continuity := X.filter fun z => z.2 ≠ 0 ∧ z.2.1 = 0
  set zeta_theta_valuation_subring := X.filter fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0
  have hcover : X ⊆ schwarz_form_and_metric_smoothness ∪ matrix_modular_reduction_p_adic ∪ valuation_dependent_determinant ∪ normalized_projection_continuity ∪ zeta_theta_valuation_subring := by
    intro z hz
    simp only [schwarz_form_and_metric_smoothness, matrix_modular_reduction_p_adic, valuation_dependent_determinant, normalized_projection_continuity, zeta_theta_valuation_subring, mem_union, mem_filter]
    by_cases h0 : z.1 = 0
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hz, h0⟩)))
    by_cases h1 : z.2 = 0
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, h1⟩)))
    by_cases h2 : z.1.1 = 0
    · exact Or.inl (Or.inl (Or.inr ⟨hz, h0, h2⟩))
    by_cases h3 : z.2.1 = 0
    · exact Or.inl (Or.inr ⟨hz, h1, h3⟩)
    exact Or.inr ⟨hz, h2, h3⟩
  have c0 : schwarz_form_and_metric_smoothness.card ≤ bounded_monomial_support.card := by
    refine card_le_card_of_injOn (fun z => z.2) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz); exact mem_coe.2 ((h_pair_in_s_2 z).1 hz.1).1.2
    · have hz := mem_filter.1 (mem_coe.1 hz); have hz' := mem_filter.1 (mem_coe.1 hz')
      exact Prod.ext (hz.2.trans hz'.2.symm) h
  have c1 : matrix_modular_reduction_p_adic.card ≤ bounded_monomial_support.card := by
    refine card_le_card_of_injOn (fun z => z.1) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz); exact mem_coe.2 ((h_pair_in_s_2 z).1 hz.1).1.1
    · have hz := mem_filter.1 (mem_coe.1 hz); have hz' := mem_filter.1 (mem_coe.1 hz')
      exact Prod.ext h (hz.2.trans hz'.2.symm)
  have c2 : valuation_dependent_determinant.card ≤ bounded_monomial_support.card := by
    refine card_le_card_of_injOn (fun z => (z.2.1, z.1.2)) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := (h_pair_in_s_2 z).1 (mem_filter.1 (mem_coe.1 hz)).1
      have h1 := integer_box_mem_iff.1 hz.1.1
      have h2 := integer_box_mem_iff.1 hz.1.2
      exact mem_coe.2 (integer_box_mem_iff.2 ⟨⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩,
        ⟨h1.2.1, h1.2.2⟩⟩)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      have hz' := mem_filter.1 (mem_coe.1 hz')
      have h_weight_eq := (h_pair_in_s_2 z).1 hz.1
      have h_z_bound := (h_pair_in_s_2 z').1 hz'.1
      simp only [Prod.mk.injEq] at h
      have hs : z.1 = z'.1 := Prod.ext (hz.2.2.trans hz'.2.2.symm) h.2
      have pfaffian_as_determinant_of_submatrix : z.1.2 ≠ 0 := fun h0 => hz.2.1 (Prod.ext hz.2.2 h0)
      have ht := bilinear_root_unique_second_coord hγ hp hz.2.2 pfaffian_as_determinant_of_submatrix (two_has_norm_lt_one _ h_weight_eq.1.1)
        (integer_box_mem_iff.1 h_weight_eq.1.2).2 (integer_box_mem_iff.1 h_z_bound.1.2).2 h.1 h_weight_eq.2 (hs ▸ h_z_bound.2)
      exact Prod.ext hs (Prod.ext h.1 ht)
  have matrix_divisibility_implies_subspace_preservation : normalized_projection_continuity.card ≤ bounded_monomial_support.card := by
    refine card_le_card_of_injOn (fun z => (z.1.1, z.2.2)) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := (h_pair_in_s_2 z).1 (mem_filter.1 (mem_coe.1 hz)).1
      have h1 := integer_box_mem_iff.1 hz.1.1
      have h2 := integer_box_mem_iff.1 hz.1.2
      exact mem_coe.2 (integer_box_mem_iff.2 ⟨h1.1, h2.2⟩)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      have hz' := mem_filter.1 (mem_coe.1 hz')
      have h_weight_eq := (h_pair_in_s_2 z).1 hz.1
      have h_z_bound := (h_pair_in_s_2 z').1 hz'.1
      simp only [Prod.mk.injEq] at h
      have ht : z.2 = z'.2 := Prod.ext (hz.2.2.trans hz'.2.2.symm) h.2
      have height_of_pair_u_one : z.2.2 ≠ 0 := fun h0 => hz.2.1 (Prod.ext hz.2.2 h0)
      have hP := h_weight_eq.2
      have hP' := h_z_bound.2
      rw [bilinear_form_symmetric_valuation_height_bounds_5_4] at hP hP'
      have hs := bilinear_root_unique_second_coord hγ hp hz.2.2 height_of_pair_u_one (two_has_norm_lt_one _ h_weight_eq.1.2)
        (integer_box_mem_iff.1 h_weight_eq.1.1).2 (integer_box_mem_iff.1 h_z_bound.1.1).2 h.1 hP (ht ▸ hP')
      exact Prod.ext (Prod.ext h.1 hs) ht
  have four_element_fin_vector : zeta_theta_valuation_subring.card ≤ ((((integer_box a b).filter fun s => s.1 ≠ 0) ×ˢ
      ((integer_box a b).filter fun s => s.1 ≠ 0)).filter fun z =>
        ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card := by
    set S := bounded_monomial_support.filter fun s => s.1 ≠ 0
    let first : ℤ × ℤ → ZMod p := fun t => 2 * α * t.1 + β * t.2
    let second : ℤ × ℤ → ZMod p := fun t => β * t.1 + 2 * γ * t.2
    set T := bounded_monomial_support.filter fun t => t.1 ≠ 0 ∧ second t ≠ 0
    let slope : ℤ × ℤ → ZMod p := fun s => (s.2 : ZMod p) / s.1
    let trace_orthogonal_complement_bilinear_form_shift_operator : ℤ × ℤ → ZMod p := fun t => -first t / second t
    have hS : ∀ s ∈ S, (s.1 : ZMod p) ≠ 0 := fun s hs => by
      have hs := mem_filter.1 hs; exact int_lt_p_ne_zero_in_zmod hs.2 (norm_bound_on_support_mollifier_product_measure _ hs.1)
    have hsub : zeta_theta_valuation_subring ⊆ (S ×ˢ T).filter fun z => slope z.1 = trace_orthogonal_complement_bilinear_form_shift_operator z.2 := by
      intro z hz
      have hz := mem_filter.1 hz
      have h_weight_eq := (h_pair_in_s_2 z).1 hz.1
      have hs1 : (z.1.1 : ZMod p) ≠ 0 := int_lt_p_ne_zero_in_zmod hz.2.1 (norm_bound_on_support_mollifier_product_measure _ h_weight_eq.1.1)
      have height_eq_one_when_in_ring : (z.2.1 : ZMod p) ≠ 0 := int_lt_p_ne_zero_in_zmod hz.2.2 (norm_bound_on_support_mollifier_product_measure _ h_weight_eq.1.2)
      have hP : first z.2 * z.1.1 + second z.2 * z.1.2 = 0 := by
        have := h_weight_eq.2; simp only [bilinear_form_eval_valuation_height_bounds_5] at this; simp only [first, second]
        linear_combination this
      have cone_witt_cond : second z.2 ≠ 0 := by
        intro h0
        rw [h0, zero_mul, add_zero] at hP
        have hf : first z.2 = 0 := (mul_eq_zero.1 hP).resolve_right hs1
        have : (4 * α * γ - β ^ 2) * z.2.1 = 0 := by
          simp only [first, second] at hf h0; linear_combination 2 * γ * hf - β * h0
        exact (mul_eq_zero.1 this).elim hdisc height_eq_one_when_in_ring
      simp only [mem_filter, mem_product, S, T]
      refine ⟨⟨⟨h_weight_eq.1.1, hz.2.1⟩, h_weight_eq.1.2, hz.2.2, cone_witt_cond⟩, ?_⟩
      simp only [slope, trace_orthogonal_complement_bilinear_form_shift_operator]
      rw [div_eq_div_iff hs1 cone_witt_cond]
      linear_combination hP
    have hT : ((T ×ˢ T).filter fun z => trace_orthogonal_complement_bilinear_form_shift_operator z.1 = trace_orthogonal_complement_bilinear_form_shift_operator z.2) ⊆
        (S ×ˢ S).filter fun z => slope z.1 = slope z.2 := by
      intro z hz
      simp only [mem_filter, mem_product, S, T] at hz ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, reduction_coordinate_height_dichotomy⟩, h⟩ := hz
      refine ⟨⟨⟨h1, h2⟩, h4, h5⟩, ?_⟩
      have h_card_bound_12 := int_lt_p_ne_zero_in_zmod (p := p) h2 (norm_bound_on_support_mollifier_product_measure _ h1)
      have s2_computable := int_lt_p_ne_zero_in_zmod (p := p) h5 (norm_bound_on_support_mollifier_product_measure _ h4)
      simp only [trace_orthogonal_complement_bilinear_form_shift_operator, slope] at h ⊢
      rw [div_eq_div_iff h3 reduction_coordinate_height_dichotomy] at h
      rw [div_eq_div_iff h_card_bound_12 s2_computable]
      have : (4 * α * γ - β ^ 2) * ((z.1.2 : ZMod p) * z.2.1 - z.2.2 * z.1.1) = 0 := by
        simp only [first, second] at h; linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdisc)
    have hD : ((S ×ˢ S).filter fun z => slope z.1 = slope z.2) =
        (S ×ˢ S).filter fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1 := by
      refine filter_congr fun z hz => ?_
      have hz := mem_product.1 hz
      simp only [slope]
      exact div_eq_div_iff (hS _ hz.1) (hS _ hz.2)
    have key := cross_fiber_bound_by_self_fibers S T slope trace_orthogonal_complement_bilinear_form_shift_operator
    have hc1 := card_le_card hsub
    have norm_inv_two_complex_le_one := card_le_card hT
    rw [hD] at key norm_inv_two_complex_le_one
    omega
  calc X.card ≤ (schwarz_form_and_metric_smoothness ∪ matrix_modular_reduction_p_adic ∪ valuation_dependent_determinant ∪ normalized_projection_continuity ∪ zeta_theta_valuation_subring).card := card_le_card hcover
    _ ≤ schwarz_form_and_metric_smoothness.card + matrix_modular_reduction_p_adic.card + valuation_dependent_determinant.card + normalized_projection_continuity.card + zeta_theta_valuation_subring.card := by
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        exact card_union_le _ _
    _ ≤ 4 * bounded_monomial_support.card + zeta_theta_valuation_subring.card := by omega
    _ ≤ _ := Nat.add_le_add_left four_element_fin_vector _
private lemma cross_ratio_count_bound {p : ℕ} [Fact p.Prime] (a b : ℕ) :
    (((((integer_box a b).filter fun s => s.1 ≠ 0) ×ˢ ((integer_box a b).filter fun s => s.1 ≠ 0)).filter
      fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card : ℝ) ≤
      (2 * (((2 * a * b : ℕ) : ℤ) / p : ℤ) + 1) *
        (2 * b * (4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2)) + (2 * a + 1) ^ 2) := by
  set K : ℤ := ((2 * a * b : ℕ) : ℤ) / p
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hK : 0 ≤ K := Int.ediv_nonneg (by positivity) hp0.le
  set valuation_embedding_lifting := (Icc (-(a : ℤ)) a).filter (· ≠ 0)
  set stable_restriction := Icc (-(b : ℤ)) b
  set T := (((valuation_embedding_lifting ×ˢ valuation_embedding_lifting) ×ˢ Icc (-K) K) ×ˢ (stable_restriction ×ˢ stable_restriction)).filter
    fun q : ((ℤ × ℤ) × ℤ) × (ℤ × ℤ) => q.1.1.1 * q.2.2 - q.1.1.2 * q.2.1 = q.1.2 * (p : ℤ)
  have h1 : ((((integer_box a b).filter fun s => s.1 ≠ 0) ×ˢ ((integer_box a b).filter fun s => s.1 ≠ 0)).filter
      fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card ≤ T.card := by
    refine card_le_card_of_injOn (fun z => (((z.1.1, z.2.1), (z.1.1 * z.2.2 - z.2.1 * z.1.2) / p),
      (z.1.2, z.2.2))) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      obtain ⟨⟨hs, hs1⟩, ht, height_eq_one_when_in_ring⟩ := And.intro (mem_filter.1 (mem_product.1 hz.1).1)
        (mem_filter.1 (mem_product.1 hz.1).2)
      rw [integer_box_mem_iff] at hs ht
      have hdvd : (p : ℤ) ∣ z.1.1 * z.2.2 - z.2.1 * z.1.2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; linear_combination -hz.2
      have hk := Int.ediv_mul_cancel hdvd
      set k := (z.1.1 * z.2.2 - z.2.1 * z.1.2) / p
      have hxv : |z.1.1 * z.2.2| ≤ a * b := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 hs.1) (abs_le.2 ht.2) (abs_nonneg _) (by positivity)
      have h_y_le_u_sq : |z.2.1 * z.1.2| ≤ a * b := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ht.1) (abs_le.2 hs.2) (abs_nonneg _) (by positivity)
      have h_norm_bound_10 := abs_le.1 hxv
      have h_action := abs_le.1 h_y_le_u_sq
      have cast_nat_mul : (((2 * a * b : ℕ) : ℤ)) = 2 * a * b := by push_cast; ring
      have from_membership : k ≤ K := Int.le_ediv_of_mul_le hp0 (by rw [hk, cast_nat_mul]; linarith)
      have transfer_prop_a : -k ≤ K := Int.le_ediv_of_mul_le hp0 (by rw [neg_mul, hk, cast_nat_mul]; linarith)
      refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
      · simp only [mem_product, mem_filter, mem_Icc, valuation_embedding_lifting, stable_restriction]
        exact ⟨⟨⟨⟨hs.1, hs1⟩, ht.1, height_eq_one_when_in_ring⟩, by linarith, from_membership⟩, hs.2, ht.2⟩
      · simp only
        rw [hk]
    · simp only [Prod.mk.injEq] at h
      obtain ⟨⟨⟨h1, h2⟩, -⟩, h3, h4⟩ := h
      exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)
  have h2 : T.card = ∑ q ∈ (valuation_embedding_lifting ×ˢ valuation_embedding_lifting) ×ˢ Icc (-K) K,
      ((stable_restriction ×ˢ stable_restriction).filter fun w => q.1.1 * w.2 - q.1.2 * w.1 = q.2 * (p : ℤ)).card :=
    filter_product_card_eq_sum _ _ (fun (q : (ℤ × ℤ) × ℤ) (w : ℤ × ℤ) => q.1.1 * w.2 - q.1.2 * w.1 = q.2 * (p : ℤ))
  have hb : (0 : ℤ) ≤ b := by positivity
  have h3 : (T.card : ℝ) ≤ ∑ q ∈ (valuation_embedding_lifting ×ˢ valuation_embedding_lifting) ×ˢ Icc (-K) K,
      (2 * (b : ℤ) * Int.gcd q.1.1 q.1.2 / |((q.1.1 : ℤ) : ℝ)| + 1 : ℝ) := by
    rw [h2, Nat.cast_sum]
    refine sum_le_sum fun q hq => ?_
    have hx : q.1.1 ≠ 0 := (mem_filter.1 (mem_product.1 (mem_product.1 hq).1).1).2
    have := card_bound_linear_diophantine_in_box q.1.1 q.1.2 (q.2 * (p : ℤ)) b hx hb
    push_cast at this ⊢
    exact this
  have h_orbit_card_eq : (((Icc (-K) K).card : ℕ) : ℝ) = 2 * K + 1 := by
    rw [Int.card_Icc]
    have : (((K + 1 - -K).toNat : ℕ) : ℤ) = 2 * K + 1 := by omega
    exact_mod_cast this
  have h_analytic_at : ((valuation_embedding_lifting.card : ℕ) : ℝ) ≤ 2 * a + 1 := by
    have : valuation_embedding_lifting.card ≤ (Icc (-(a : ℤ)) a).card := card_filter_le _ _
    rw [Int.card_Icc] at this
    have h' : valuation_embedding_lifting.card ≤ 2 * a + 1 := by omega
    exact_mod_cast h'
  have hsum : ∑ x ∈ valuation_embedding_lifting, ∑ y ∈ valuation_embedding_lifting, (Int.gcd x y : ℝ) / |(x : ℝ)| ≤
      4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2) := gcd_sum_integer_upper_bound a
  rw [sum_product, sum_product] at h3
  simp only [sum_const, h_orbit_card_eq, nsmul_eq_mul] at h3
  simp only [← mul_sum] at h3
  push_cast at h3
  have h4 : ∑ x ∈ valuation_embedding_lifting, ∑ y ∈ valuation_embedding_lifting, (2 * (b : ℝ) * Int.gcd x y / |(x : ℝ)| + 1) ≤
      2 * b * (4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2)) + (2 * a + 1) ^ 2 := by
    have e : ∑ x ∈ valuation_embedding_lifting, ∑ y ∈ valuation_embedding_lifting, (2 * (b : ℝ) * Int.gcd x y / |(x : ℝ)| + 1) =
        2 * b * ∑ x ∈ valuation_embedding_lifting, ∑ y ∈ valuation_embedding_lifting, (Int.gcd x y : ℝ) / |(x : ℝ)| + (valuation_embedding_lifting.card : ℝ) * valuation_embedding_lifting.card := by
      rw [mul_sum]
      simp only [mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      ring
    rw [e]
    have card_nonneg : (0 : ℝ) ≤ valuation_embedding_lifting.card := by positivity
    have : (valuation_embedding_lifting.card : ℝ) * valuation_embedding_lifting.card ≤ (2 * a + 1) ^ 2 := by nlinarith
    have hb' : (0 : ℝ) ≤ 2 * b := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsum hb']
  have hK' : (0 : ℝ) ≤ 2 * K + 1 := by
    have : (0 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  calc _ ≤ (T.card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hK'

private lemma equal_Q_values_injection {p : ℕ} [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (A B : ℕ) :
    ((integer_box A B ×ˢ integer_box A B).filter fun z =>
        Q ![(z.1.1 : ZMod p), z.1.2] = Q ![(z.2.1 : ZMod p), z.2.2]).card ≤
      ((integer_box (2 * A) (2 * B) ×ˢ integer_box (2 * A) (2 * B)).filter fun z =>
        bilinear_form_eval_valuation_height_bounds_5 p (Q ![1, 0]) (QuadraticMap.polar Q ![1, 0] ![0, 1]) (Q ![0, 1]) z.1 z.2 = 0).card := by
  refine card_le_card_of_injOn
    (fun z => ((z.1.1 - z.2.1, z.1.2 - z.2.2), (z.1.1 + z.2.1, z.1.2 + z.2.2)))
    (fun z hz => ?_) (fun z hz z' hz' h => ?_)
  · obtain ⟨hm, hq⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨hu, boolean_component_weight⟩ := mem_product.1 hm
    rw [integer_box_mem_iff] at hu boolean_component_weight
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨integer_box_mem_iff.2 ?_, integer_box_mem_iff.2 ?_⟩, ?_⟩)
    · push_cast; omega
    · push_cast; omega
    · rw [quadratic_form_2var_expansion Q (z.1.1 : ZMod p) (z.1.2 : ZMod p),
        quadratic_form_2var_expansion Q (z.2.1 : ZMod p) (z.2.2 : ZMod p)] at hq
      simp only [bilinear_form_eval_valuation_height_bounds_5]
      push_cast
      linear_combination 2 * hq
  · simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))

theorem quadratic_form_counting_bound_valuation_height_bounds_5_5 : quadratic_form_counting_bound_valuation_height_bounds_5_2 := by
  intro p _ Q A B s hQ hA1 hAB hp
  have hp2 : (2 : ZMod p) ≠ 0 := by
    have := int_lt_p_ne_zero_in_zmod (p := p) (n := 2) (by norm_num)
      (by rw [abs_of_pos (by norm_num)]; exact_mod_cast (by omega : 2 < p))
    exact_mod_cast this
  obtain ⟨-, hγ, hdisc⟩ := anisotropic_2var_nonvanishing Q hQ hp2
  set α := Q ![1, 0]
  set β := QuadraticMap.polar Q ![1, 0] ![0, 1]
  set γ := Q ![0, 1]
  set f : ℤ × ℤ → ZMod p := fun w => Q ![(w.1 : ZMod p), (w.2 : ZMod p)]
  have hs : ((s : ℤ) : ZMod p) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hE : ((integer_box A B ×ˢ integer_box A B).filter fun z => f z.1 = ((s : ℤ) : ZMod p) * f z.2).card ≤
      ((integer_box A B ×ˢ integer_box A B).filter fun z => f z.1 = f z.2).card := by
    have key := cross_fiber_bound_by_self_fibers (integer_box A B) (integer_box A B) f (fun w => ((s : ℤ) : ZMod p) * f w)
    have hG : ((integer_box A B ×ˢ integer_box A B).filter fun z =>
        ((s : ℤ) : ZMod p) * f z.1 = ((s : ℤ) : ZMod p) * f z.2) =
        (integer_box A B ×ˢ integer_box A B).filter fun z => f z.1 = f z.2 :=
      filter_congr fun z _ => mul_right_inj' hs
    rw [hG] at key
    omega
  have hO := zero_pairs_bound α β γ (2 * A) (2 * B) (mul_ne_zero hp2 hγ) hdisc (by omega) (by omega)
  have hC := cross_ratio_count_bound (p := p) (2 * A) (2 * B)
  have hV := equal_Q_values_injection Q A B
  set D := ((((integer_box (2 * A) (2 * B)).filter fun s => s.1 ≠ 0) ×ˢ
    ((integer_box (2 * A) (2 * B)).filter fun s => s.1 ≠ 0)).filter fun z =>
      ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card
  set K : ℤ := (((2 * (2 * A) * (2 * B) : ℕ) : ℤ) / p)
  set H := ∑ d ∈ Icc 1 (2 * A), (1 / (d : ℝ))
  have height_product_bound_height_invariance_and_dependence : ((integer_box (2 * A) (2 * B)).card : ℝ) = (4 * A + 1) * (4 * B + 1) := by
    rw [integer_box_card]; push_cast; ring
  have h_a_ge_one : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have a_le_b : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have height_log_bound : 0 ≤ log (A : ℝ) := log_nonneg h_a_ge_one
  set L := 1 + log (A : ℝ)
  have hL : 1 ≤ L := by linarith
  have h_alg_indep_apply : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  have hH : H ≤ 2 * L := by
    have h1 := harmonic_sum_bound_by_log (2 * A)
    have h2 : log ((2 * A : ℕ) : ℝ) = log 2 + log A := by
      push_cast; exact log_mul (by norm_num) (by positivity)
    have h3 := log_two_lt_d9
    rw [h2] at h1
    simp only [L]
    linarith
  have hK0 : (0 : ℝ) ≤ K := by
    have : (0 : ℤ) ≤ K := Int.ediv_nonneg (by positivity) (by positivity)
    exact_mod_cast this
  have hK : (K : ℝ) ≤ 8 * (A * B / p) := by
    have h1 : K * (p : ℤ) ≤ ((2 * (2 * A) * (2 * B) : ℕ) : ℤ) := Int.ediv_mul_le _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have h2 : (K : ℝ) * p ≤ 8 * A * B := by
      have : ((K * (p : ℤ) : ℤ) : ℝ) ≤ (((2 * (2 * A) * (2 * B) : ℕ) : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at this
      linarith
    rw [mul_div_assoc', le_div_iff₀ hp0]
    linarith
  set Y := (A : ℝ) * B / p
  have hY : 0 ≤ Y := by positivity
  set M := (A : ℝ) * B
  have hM : 1 ≤ M := by nlinarith
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have valuation_bound_3 : (4 * A + 1) * (4 * B + 1) ≤ 25 * M := by nlinarith
  have hsq : (2 * ((2 * A : ℕ) : ℝ) + 1) ^ 2 ≤ 25 * M := by push_cast; nlinarith
  have h_coeff_vanishes_3 : H ^ 2 ≤ 4 * L ^ 2 := by nlinarith
  have h_second_in_k0 : 2 * ((2 * B : ℕ) : ℝ) * (4 * ((2 * A : ℕ) * H ^ 2)) + (2 * ((2 * A : ℕ) : ℝ) + 1) ^ 2 ≤
      153 * M * L ^ 2 := by
    push_cast at hsq ⊢
    nlinarith
  have first_map_eq : 2 * (K : ℝ) + 1 ≤ 16 * (1 + Y) := by linarith
  have hD : (D : ℝ) ≤ 16 * (1 + Y) * (153 * M * L ^ 2) := by
    refine hC.trans (mul_le_mul first_map_eq h_second_in_k0 (by positivity) (by positivity))
  have hchain : ((integer_box A B ×ˢ integer_box A B).filter fun z => f z.1 = ((s : ℤ) : ZMod p) * f z.2).card ≤
      4 * (integer_box (2 * A) (2 * B)).card + D := hE.trans (hV.trans hO)
  have finrank_eq_2 : (((integer_box A B ×ˢ integer_box A B).filter fun z =>
      f z.1 = ((s : ℤ) : ZMod p) * f z.2).card : ℝ) ≤ 4 * ((4 * A + 1) * (4 * B + 1)) + D := by
    rw [← height_product_bound_height_invariance_and_dependence]; exact_mod_cast hchain
  have hfin : 4 * ((4 * A + 1) * (4 * B + 1)) + (D : ℝ) ≤ 10 ^ 5 * (1 + Y) * M * L ^ 2 := by
    have : 0 ≤ Y * M * L ^ 2 := by positivity
    nlinarith
  exact finrank_eq_2.trans hfin

end valuation_height_bounds_4
