import Proofs.jacobian_chart_compatibility
import Proofs.hahn_series_base_change_3
import Proofs.power_series_basis_span

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.weighted_degree_support

open step_function_structure_matrix_step_filtration_foundations

def neg_vanishing_bound {A : Type} [CommRing A] (p : ℕ) (x : A⸨X⸩) : Prop := ∀ n < -(p : ℤ), x.coeff n = 0

section cross_term_type

variable {A : Type} [CommRing A] {p q : ℕ} {x y : A⸨X⸩}

theorem neg_vanishing_bound.mono (h : neg_vanishing_bound p x) (hpq : p ≤ q) : neg_vanishing_bound q x :=
  fun n hn => h n (by omega)

theorem neg_vanishing_bound.add (hx : neg_vanishing_bound p x) (hy : neg_vanishing_bound p y) : neg_vanishing_bound p (x + y) :=
  fun n hn => by rw [HahnSeries.coeff_add, hx n hn, hy n hn, add_zero]

theorem neg_vanishing_bound.sub_2 (hx : neg_vanishing_bound p x) (hy : neg_vanishing_bound p y) : neg_vanishing_bound p (x - y) :=
  fun n hn => by rw [HahnSeries.coeff_sub, hx n hn, hy n hn, sub_zero]

theorem neg_vanishing_bound.growth_bound_finset_sum {α : Type} (s : Finset α) (f : α → A⸨X⸩) (h : ∀ i ∈ s, neg_vanishing_bound p (f i)) :
    neg_vanishing_bound p (∑ i ∈ s, f i) :=
  fun n hn => by rw [HahnSeries.coeff_sum]; exact Finset.sum_eq_zero fun i hi => h i hi n hn

theorem neg_vanishing_bound.mul (hx : neg_vanishing_bound p x) (hy : neg_vanishing_bound q y) : neg_vanishing_bound (p + q) (x * y) := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun nat_log_eval hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : nat_log_eval.1 < -(p : ℤ)
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by push_cast at hn; omega), mul_zero]

theorem neg_vanishing_bound_exists (x : A⸨X⸩) : ∃ p, neg_vanishing_bound p x :=
  ⟨(-x.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem neg_vanishing_bound.map {B : Type} [CommRing B] (ρ : A →+* B) (h : neg_vanishing_bound p x) : neg_vanishing_bound p (x.map ρ) :=
  fun n hn => by rw [HahnSeries.map_coeff, h n hn, map_zero]

theorem neg_vanishing_bound_div [Nontrivial A] {m : ℕ} {E : A⸨X⸩} (hE : leading_term_at_k m E)
    (h : neg_vanishing_bound (m + q) (E * y)) : neg_vanishing_bound q y := by
  intro n hn
  by_contra kernel_nonzero
  have hy0 : y ≠ 0 := fun h0 => kernel_nonzero (by rw [h0, HahnSeries.coeff_zero])
  have h_e_eq_zero : E ≠ 0 := fun h0 => by
    have := hE.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact zero_ne_one this
  have h_order_eq_4 : E.order = -(m : ℤ) := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hE.1]; exact one_ne_zero)) ?_
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr h_e_eq_zero) (hE.2 _ (lt_of_not_ge hlt))
  have hlead : E.leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq, h_order_eq_4, hE.1]
  have h_comap_mult_commutes : y.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero kernel_nonzero
  have key := HahnSeries.coeff_mul_order_add_order E y
  rw [hlead, one_mul, h _ (by rw [h_order_eq_4]; push_cast; omega)] at key
  exact HahnSeries.leadingCoeff_ne_zero.mpr hy0 key.symm

end cross_term_type

section step_function_structure_matrix_step_filtration_foundations

variable {A : Type} [CommRing A] {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations A g}

theorem coeff_f_vanishing_bound (hC : C.good_hypotheses) (k : ℕ) : neg_vanishing_bound (max k (2 * g)) (C.f k) := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [power_series_basis_span.coeff_negative_degree_of_basis hC (power_series_basis_span.not_in_basis_set_beyond_twice_g hC (by omega))]
  split_ifs with h
  · omega
  · rfl

theorem expand_in_basis_power_series_vanishing_bound (hC : C.good_hypotheses) {p : ℕ} {x : A⸨X⸩} (hx : x ∈ C.ring) (hp : neg_vanishing_bound p x) :
    x = ∑ l ∈ Finset.range (p + 1), x.coeff (-(l : ℤ)) • C.f l := by
  conv_lhs => rw [(power_series_basis_span.ring_iff_finite_sum_expansion hC x).1 hx]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  rw [Function.mem_support] at hl
  exact hl (by rw [hp _ (by omega), zero_smul])

theorem order_set_coeff_vanishing_implies_zero (hC : C.good_hypotheses) {p : ℕ} {x : A⸨X⸩} (hx : x ∈ C.ring) (hp : neg_vanishing_bound p x)
    (h0 : ∀ l ≤ p, l ∉ C.cardinality_delta_norm_bounds → x.coeff (-(l : ℤ)) = 0) : x = 0 := by
  rw [expand_in_basis_power_series_vanishing_bound hC hx hp]
  refine Finset.sum_eq_zero fun l hl => ?_
  by_cases hg : l ∈ C.cardinality_delta_norm_bounds
  · rw [hC.zero l hg, smul_zero]
  · rw [h0 l (by simp at hl; omega) hg, zero_smul]

theorem approximate_division_in_ring (hC : C.good_hypotheses) {m : ℕ} {E : A⸨X⸩} (hE : E ∈ C.ring) (hm : leading_term_at_k m E)
    {h : A⸨X⸩} (hh : h ∈ C.ring) : ∃ q ∈ C.ring, neg_vanishing_bound (m + 2 * g) (h - E * q) := by
  obtain ⟨p, hp⟩ := neg_vanishing_bound_exists h
  induction p generalizing h with
  | zero => exact ⟨0, C.ring.zero_mem, by rw [mul_zero, sub_zero]; exact hp.mono (Nat.zero_le _)⟩
  | succ p ih =>
    by_cases hle : p + 1 ≤ m + 2 * g
    · exact ⟨0, C.ring.zero_mem, by rw [mul_zero, sub_zero]; exact hp.mono hle⟩
    set j := p + 1 - m
    have h_eq_to_matrix : leading_term_at_k (p + 1) (E * C.f j) := by
      have := power_series_basis_span.weierstrass_mul hm (power_series_basis_span.f_k_weierstrass hC (j := j) (by omega))
      rwa [show m + j = p + 1 by omega] at this
    set c := h.coeff (-((p + 1 : ℕ) : ℤ))
    have hmem : h - c • (E * C.f j) ∈ C.ring :=
      C.ring.sub_mem hh (subalgebra_closed_under_smul_from_base C.ring c (C.ring.mul_mem hE (Algebra.subset_adjoin ⟨j, rfl⟩)))
    have degree_bound_eq_2 : neg_vanishing_bound p (h - c • (E * C.f j)) := by
      intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases lt_or_eq_of_le (show n ≤ -((p + 1 : ℕ) : ℤ) by push_cast; omega) with hlt | heq
      · rw [hp n hlt, h_eq_to_matrix.2 n hlt, mul_zero, sub_zero]
      · rw [heq, h_eq_to_matrix.1, mul_one, sub_self]
    obtain ⟨q, hq, hq'⟩ := ih hmem degree_bound_eq_2
    refine ⟨q + c • C.f j, C.ring.add_mem hq (subalgebra_closed_under_smul_from_base C.ring c (Algebra.subset_adjoin ⟨j, rfl⟩)), ?_⟩
    have : h - E * (q + c • C.f j) = h - c • (E * C.f j) - E * q := by
      rw [smul_eq_algebraMap_mul, smul_eq_algebraMap_mul]; ring
    rw [this]; exact hq'

end step_function_structure_matrix_step_filtration_foundations


section LinearAlgebra

theorem span_iff_det_nonzero {K J σ : Type} [Field K] [Fintype J] [DecidableEq J] [Finite σ]
    (v : σ → J → K) :
    Submodule.span K (Set.range v) = ⊤ ↔ ∃ e : J → σ, (Matrix.of fun i j => v (e j) i).det ≠ 0 := by
  constructor
  · intro htop
    obtain ⟨κ, a, ha, h_deformation, hli⟩ := exists_linearIndependent' K v
    have : Finite κ := Finite.of_injective a ha
    let _ : Fintype κ := Fintype.ofFinite κ
    rw [htop] at h_deformation
    let b := Module.Basis.mk hli h_deformation.ge
    have hcard : Fintype.card J = Fintype.card κ := by
      rw [← Module.finrank_fintype_fun_eq_card K, Module.finrank_eq_card_basis b]
    let eqv := Fintype.equivOfCardEq hcard
    refine ⟨a ∘ eqv, ?_⟩
    have h_ring_extension : LinearIndependent K (Matrix.of fun i j => v ((a ∘ eqv) j) i).col := by
      have : (Matrix.of fun i j => v ((a ∘ eqv) j) i).col = (v ∘ a) ∘ eqv := by
        funext j i; simp [Matrix.col_apply]
      rw [this]; exact hli.comp eqv eqv.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp h_ring_extension)).ne_zero
  · rintro ⟨e, he⟩
    have hli : LinearIndependent K (v ∘ e) := by
      have h := Matrix.linearIndependent_cols_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he))
      have : (Matrix.of fun i j => v (e j) i).col = v ∘ e := by funext j i; simp [Matrix.col_apply]
      rwa [this] at h
    have htop := hli.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_fintype_fun_eq_card])
    exact eq_top_iff.mpr (htop ▸ Submodule.span_mono (Set.range_comp_subset_range e v))

end LinearAlgebra

section Products

variable {A : Type} [CommRing A] {ι : Type}

def auxiliary_form (D : ι → A⸨X⸩) (f : ℕ → A⸨X⸩) (l₀ : ι) (a b : ℕ) : Fin (a + 1) ⊕ (ι × Fin (b + 1)) → A⸨X⸩ :=
  Sum.elim (fun j => D l₀ * f j) fun p => D p.1 * f p.2

def pad_with_one (S : Finset ℕ) (P : ℕ) (x : A⸨X⸩) : {i : Fin (P + 1) // (i : ℕ) ∉ S} → A :=
  fun i => x.coeff (-((i : ℕ) : ℤ))

theorem map_ring_hom_power_series_vanishing_bound {B : Type} [CommRing B] (ρ : A →+* B) (D : ι → A⸨X⸩) (f : ℕ → A⸨X⸩) (l₀ : ι)
    (a b : ℕ) (s : Fin (a + 1) ⊕ (ι × Fin (b + 1))) :
    (auxiliary_form D f l₀ a b s).map ρ = auxiliary_form (fun l => (D l).map ρ) (fun j => (f j).map ρ) l₀ a b s := by
  rcases s with j | ⟨l, k⟩ <;> exact map_mul (BaseChange.hahn_series_map_ring_hom_hahn_series_linear_maps ρ) _ _

def coeff_linear_map_power_series_vanishing_bound (K : Type) [Field K] (S : Finset ℕ) (P : ℕ) :
    K⸨X⸩ →ₗ[K] ({i : Fin (P + 1) // (i : ℕ) ∉ S} → K) where
  toFun := pad_with_one S P
  map_add' x y := by funext i; simp [pad_with_one]
  map_smul' c x := by funext i; simp [pad_with_one]

end Products

theorem span_equiv_ideal_span {K : Type} [Field K] {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations K g} (hC : C.good_hypotheses) {ι : Type}
    [Fintype ι] (D : ι → K⸨X⸩) (hD : ∀ l, D l ∈ C.ring) (l₀ : ι) {m d : ℕ} (hm : leading_term_at_k m (D l₀))
    (hd : ∀ l, neg_vanishing_bound d (D l)) :
    Submodule.span K (Set.range fun s =>
      pad_with_one C.cardinality_delta_norm_bounds (m + (d + (m + 2 * g))) (auxiliary_form D C.f l₀ (d + (m + 2 * g)) (m + 2 * g) s)) = ⊤ ↔
    Ideal.span (Set.range fun l => (⟨D l, hD l⟩ : C.ring)) = ⊤ := by
  classical
  set algebraic_closure_zmod_p_probabilistic_independence_bounds_2 := m + 2 * g with log_approx_bound
  set valuation_bounds := d + algebraic_closure_zmod_p_probabilistic_independence_bounds_2 with h_one_le_pow
  set P := m + valuation_bounds with hP
  have h_f_in_ring : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have h_frame_span_in_ring : ∀ s, auxiliary_form D C.f l₀ valuation_bounds algebraic_closure_zmod_p_probabilistic_independence_bounds_2 s ∈ C.ring := by
    rintro (j | ⟨l, k⟩)
    · exact C.ring.mul_mem (hD l₀) (h_f_in_ring _)
    · exact C.ring.mul_mem (hD l) (h_f_in_ring _)
  have neg_vanishing_bound_2 : ∀ s, neg_vanishing_bound P (auxiliary_form D C.f l₀ valuation_bounds algebraic_closure_zmod_p_probabilistic_independence_bounds_2 s) := by
    rintro (j | ⟨l, k⟩)
    · refine ((show neg_vanishing_bound m (D l₀) from hm.2).mul (coeff_f_vanishing_bound hC j)).mono ?_
      have := j.2
      have : max (j : ℕ) (2 * g) ≤ valuation_bounds := max_le (by omega) (by omega)
      omega
    · refine ((hd l).mul (coeff_f_vanishing_bound hC k)).mono ?_
      have := k.2
      have : max (k : ℕ) (2 * g) ≤ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 := max_le (by omega) (by omega)
      omega
  constructor
  · intro htop
    have h1 : coeff_linear_map_power_series_vanishing_bound K C.cardinality_delta_norm_bounds P 1 ∈ Submodule.span K
        (Set.range fun s => pad_with_one C.cardinality_delta_norm_bounds P (auxiliary_form D C.f l₀ valuation_bounds algebraic_closure_zmod_p_probabilistic_independence_bounds_2 s)) := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h1
    have hy0 : (1 : K⸨X⸩) - ∑ s, a s • auxiliary_form D C.f l₀ valuation_bounds algebraic_closure_zmod_p_probabilistic_independence_bounds_2 s = 0 := by
      refine order_set_coeff_vanishing_implies_zero hC (p := P) ?_ ?_ ?_
      · exact C.ring.sub_mem C.ring.one_mem
          (C.ring.sum_mem fun s _ => subalgebra_closed_under_smul_from_base C.ring _ (h_frame_span_in_ring s))
      · refine neg_vanishing_bound.sub_2 (fun n hn => ?_) (neg_vanishing_bound.growth_bound_finset_sum _ _ fun s _ n hn => ?_)
        · have h : n ≠ 0 := by omega
          simp [HahnSeries.coeff_one, h]
        · rw [HahnSeries.coeff_smul, neg_vanishing_bound_2 s n hn, smul_zero]
      · intro l hl hg
        have := congrFun ha ⟨⟨l, by omega⟩, hg⟩
        simp only [Finset.sum_apply, Pi.smul_apply, coeff_linear_map_power_series_vanishing_bound, LinearMap.coe_mk, AddHom.coe_mk, pad_with_one,
          smul_eq_mul] at this
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
        simp only [HahnSeries.coeff_smul, smul_eq_mul]
        rw [this, sub_self]
    have house_one_le_one_house_function_and_theta_polynomials : (1 : C.ring) = ∑ s, algebraMap K C.ring (a s) * ⟨_, h_frame_span_in_ring s⟩ := by
      apply Subtype.ext
      rw [Subalgebra.coe_one, AddSubmonoidClass.coe_finsetSum]
      refine (sub_eq_zero.mp hy0).trans (Finset.sum_congr rfl fun s _ => ?_)
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, smul_eq_algebraMap_mul]
    rw [Ideal.eq_top_iff_one, house_one_le_one_house_function_and_theta_polynomials]
    refine Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ ?_
    rcases s with j | ⟨l, k⟩
    · have : (⟨auxiliary_form D C.f l₀ valuation_bounds algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (Sum.inl j), h_frame_span_in_ring _⟩ : C.ring) =
          ⟨D l₀, hD l₀⟩ * ⟨C.f j, h_f_in_ring j⟩ := Subtype.ext rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l₀, rfl⟩)
    · have : (⟨auxiliary_form D C.f l₀ valuation_bounds algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (Sum.inr (l, k)), h_frame_span_in_ring _⟩ : C.ring) =
          ⟨D l, hD l⟩ * ⟨C.f k, h_f_in_ring k⟩ := Subtype.ext rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
  · intro htop
    have h_deformation : ∀ x ∈ C.ring, neg_vanishing_bound P x →
        x ∈ Submodule.span K (Set.range (auxiliary_form D C.f l₀ valuation_bounds algebraic_closure_zmod_p_probabilistic_independence_bounds_2)) := by
      intro x hx hxp
      have hxI : (⟨x, hx⟩ : C.ring) ∈ Ideal.span (Set.range fun l => (⟨D l, hD l⟩ : C.ring)) :=
        by rw [htop]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hxI
      have hc' : x = ∑ l, (c l : K⸨X⸩) * D l := by
        have := congrArg Subtype.val hc
        rw [AddSubmonoidClass.coe_finsetSum] at this
        exact this.symm
      choose q hq hqp using fun l => approximate_division_in_ring hC (hD l₀) hm (c l).2
      set Q := ∑ l, q l * D l with q_zero_eq
      have theta_diff_eq : x = D l₀ * Q + ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l := by
        rw [hc', q_zero_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      have h_aux_result_6 : ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l ∈
          Submodule.span K (Set.range (auxiliary_form D C.f l₀ valuation_bounds algebraic_closure_zmod_p_probabilistic_independence_bounds_2)) := by
        refine Submodule.sum_mem _ fun l _ => ?_
        have hr := expand_in_basis_power_series_vanishing_bound hC (C.ring.sub_mem (c l).2 (C.ring.mul_mem (hD l₀) (hq l))) (hqp l)
        rw [hr, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
        refine Submodule.sum_mem _ fun k _ => ?_
        have : ((c l : K⸨X⸩) - D l₀ * q l).coeff (-((k : ℕ) : ℤ)) • C.f k * D l =
            ((c l : K⸨X⸩) - D l₀ * q l).coeff (-((k : ℕ) : ℤ)) • auxiliary_form D C.f l₀ valuation_bounds algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (Sum.inr (l, k)) := by
          simp only [auxiliary_form, Sum.elim_inr]
          rw [smul_eq_algebraMap_mul, smul_eq_algebraMap_mul]; ring
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      have h_neg_vanishing : neg_vanishing_bound (d + algebraic_closure_zmod_p_probabilistic_independence_bounds_2) (∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l) :=
        neg_vanishing_bound.growth_bound_finset_sum _ _ fun l _ => ((hqp l).mul (hd l)).mono (by omega)
      have h_comap_iff : Q ∈ C.ring := C.ring.sum_mem fun l _ => C.ring.mul_mem (hq l) (hD l)
      have neg_vanishing : neg_vanishing_bound valuation_bounds Q := by
        refine neg_vanishing_bound_div hm ?_
        have : D l₀ * Q = x - ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l := by
          rw [theta_diff_eq]; ring
        rw [this]
        exact hxp.sub_2 (h_neg_vanishing.mono (by omega))
      rw [theta_diff_eq]
      refine Submodule.add_mem _ ?_ h_aux_result_6
      rw [expand_in_basis_power_series_vanishing_bound hC h_comap_iff neg_vanishing, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Submodule.sum_mem _ fun j _ => ?_
      have : D l₀ * (Q.coeff (-((j : ℕ) : ℤ)) • C.f j) =
          Q.coeff (-((j : ℕ) : ℤ)) • auxiliary_form D C.f l₀ valuation_bounds algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (Sum.inl j) := by
        simp only [auxiliary_form, Sum.elim_inl]
        rw [smul_eq_algebraMap_mul, smul_eq_algebraMap_mul]; ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [eq_top_iff, ← (Pi.basisFun K _).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hfi := Submodule.apply_mem_span_image_of_mem_span (coeff_linear_map_power_series_vanishing_bound K C.cardinality_delta_norm_bounds P)
      (h_deformation (C.f i) (h_f_in_ring _) ((coeff_f_vanishing_bound hC i).mono (max_le (by have := i.1.2; omega) (by omega))))
    rw [← Set.range_comp] at hfi
    have co_intertwining : coeff_linear_map_power_series_vanishing_bound K C.cardinality_delta_norm_bounds P (C.f i) = Pi.basisFun K _ i := by
      funext i'
      simp only [Pi.basisFun_apply, coeff_linear_map_power_series_vanishing_bound, LinearMap.coe_mk, AddHom.coe_mk, pad_with_one]
      rw [power_series_basis_span.coeff_negative_degree_of_basis hC i'.2, Pi.single_apply]
      congr 1
      exact propext ⟨fun h => Subtype.ext (Fin.ext h), fun h => by rw [h]⟩
    rw [← co_intertwining]
    exact hfi

theorem base_change_ideal_span {R : Type} [CommRing R] {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {ι : Type}
    [Fintype ι] (D : ι → R⸨X⸩) (hD : ∀ l, D l ∈ C.ring) (l₀ : ι) {m : ℕ} (hm : leading_term_at_k m (D l₀)) :
    ∃ (r : ℕ) (δ : Fin r → R), ∀ (L : Type) [Field L] (ρ : R →+* L), (∃ k, ρ (δ k) ≠ 0) ↔
      Ideal.span (Set.range fun l =>
        (⟨(D l).map ρ, BaseChange.map_ring_membership ρ (hD l)⟩ : (C.map ρ).ring)) = ⊤ := by
  classical
  choose p hp using fun l => neg_vanishing_bound_exists (D l)
  set d := ∑ l, p l
  have hd : ∀ l, neg_vanishing_bound d (D l) := fun l =>
    (hp l).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  set algebraic_closure_zmod_p_probabilistic_independence_bounds_2 := m + 2 * g
  set valuation_bounds := d + algebraic_closure_zmod_p_probabilistic_independence_bounds_2
  set P := m + valuation_bounds
  let M : ({i : Fin (P + 1) // (i : ℕ) ∉ C.cardinality_delta_norm_bounds} → Fin (valuation_bounds + 1) ⊕ (ι × Fin (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 + 1))) →
      Matrix {i : Fin (P + 1) // (i : ℕ) ∉ C.cardinality_delta_norm_bounds} {i : Fin (P + 1) // (i : ℕ) ∉ C.cardinality_delta_norm_bounds} R :=
    fun e => Matrix.of fun i j => pad_with_one C.cardinality_delta_norm_bounds P (auxiliary_form D C.f l₀ valuation_bounds algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (e j)) i
  refine ⟨Fintype.card _, fun k => (M ((Fintype.equivFin _).symm k)).det, fun L _ ρ => ?_⟩
  have h_support_finite_12 : leading_term_at_k m ((D l₀).map ρ) :=
    ⟨by rw [HahnSeries.map_coeff, hm.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hm.2 n hn, map_zero]⟩
  rw [← span_equiv_ideal_span (BaseChange.map_preserves_surjectivity ρ hC) (fun l => (D l).map ρ) _ l₀ h_support_finite_12
    (fun l => (hd l).map ρ)]
  change (∃ k, _) ↔ Submodule.span L (Set.range fun s => pad_with_one C.cardinality_delta_norm_bounds P
    (auxiliary_form (fun l => (D l).map ρ) (fun j => (C.f j).map ρ) l₀ valuation_bounds algebraic_closure_zmod_p_probabilistic_independence_bounds_2 s)) = ⊤
  rw [span_iff_det_nonzero]
  have key : ∀ e, ρ (M e).det = (Matrix.of fun i j => pad_with_one C.cardinality_delta_norm_bounds P
      (auxiliary_form (fun l => (D l).map ρ) (fun j => (C.f j).map ρ) l₀ valuation_bounds algebraic_closure_zmod_p_probabilistic_independence_bounds_2 (e j)) i).det := by
    intro e
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, pad_with_one]
    rw [← HahnSeries.map_coeff, map_ring_hom_power_series_vanishing_bound]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, (key _) ▸ hk⟩
  · rintro ⟨e, he⟩
    refine ⟨Fintype.equivFin _ e, ?_⟩
    show ρ (M ((Fintype.equivFin _).symm (Fintype.equivFin _ e))).det ≠ 0
    rw [Equiv.symm_apply_apply, key]
    exact he

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.weighted_degree_support
