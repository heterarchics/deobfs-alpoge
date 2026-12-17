import Proofs.abelian_variety_transfer
import Proofs.mv_polynomial_l1_norm_2

namespace abelian_variety_computability

open NumberField Module MvPolynomial valuation_height_bounds_4.derivation_height_main bounded_height_framework.V.algebraic_independence_bounding

namespace primitive_element_adjoin

def size {σ : Type} (q : MvPolynomial σ ℤ) : ℕ := q.totalDegree + mv_polynomial_l1_norm_polynomial_l1_norm_height q

theorem size_bound_implies_coefficient_bound {σ : Type} {q : MvPolynomial σ ℤ} {g : ℕ} (h : size q ≤ g) : bounded_height_number_field_structure g q := by
  unfold size at h
  have := Nat.lt_two_pow_self (n := g)
  exact ⟨by omega, show mv_polynomial_l1_norm_polynomial_l1_norm_height q ≤ 2 ^ g by omega⟩

theorem adjoin_rational_clears_denominator {k : Type} [Field k] [CharZero k] (α : k) {s : k}
    (hs : s ∈ Algebra.adjoin ℚ {α}) : ∃ m : ℕ, 0 < m ∧ (m : k) * s ∈ Algebra.adjoin ℤ {α} := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨1, one_pos, by rw [Nat.cast_one, one_mul]; exact Algebra.self_mem_adjoin_singleton ℤ α⟩
  | algebraMap c =>
    refine ⟨c.den, c.den_pos, ?_⟩
    have hc : (c.den : k) * algebraMap ℚ k c = (c.num : k) := by
      rw [eq_ratCast]
      exact_mod_cast Rat.den_mul_eq_num c
    rw [hc]
    exact intCast_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hy⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    have e : ((m * n : ℕ) : k) * (x + y) = (n : k) * ((m : k) * x) + (m : k) * ((n : k) * y) := by
      push_cast
      ring
    rw [e]
    exact add_mem (mul_mem (natCast_mem _ n) hx) (mul_mem (natCast_mem _ m) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hy⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    have e : ((m * n : ℕ) : k) * (x * y) = ((m : k) * x) * ((n : k) * y) := by
      push_cast
      ring
    rw [e]
    exact mul_mem hx hy

theorem inverse_in_adjoin_integral_element {k : Type} [Field k] [CharZero k] {α : k} (hα : IsIntegral ℤ α) {N : ℕ}
    (hN : 0 < N) : (N : k)⁻¹ ∈ Algebra.adjoin ℤ {α + (N : k)⁻¹} := by
  have valuation_bound_submodule_2 : (N : k) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨f, hfm, hf⟩ := hα
  have hθ : α + (N : k)⁻¹ ∈ Algebra.adjoin ℤ {α + (N : k)⁻¹} := Algebra.self_mem_adjoin_singleton ℤ _
  have boolean_component_weight : (N : k) * α = (N : k) * (α + (N : k)⁻¹) - 1 := by
    field_simp
    ring
  have h_mem_set_4 : (N : k) * α ∈ Algebra.adjoin ℤ {α + (N : k)⁻¹} := by
    rw [boolean_component_weight]
    exact sub_mem (mul_mem (natCast_mem _ _) hθ) (one_mem _)
  have hrel : α ^ f.natDegree + ∑ i ∈ Finset.range f.natDegree, (f.coeff i : k) * α ^ i = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hfm.coeff_natDegree] at hf
    simp only [eq_intCast, Int.cast_one, one_mul] at hf
    rw [add_comm]
    exact hf
  have v_none_eq_x : ((N : k) * α) ^ f.natDegree = (N : k) * -∑ i ∈ Finset.range f.natDegree,
      (f.coeff i : k) * (N : k) ^ (f.natDegree - 1 - i) * ((N : k) * α) ^ i := by
    have e : ∀ i ∈ Finset.range f.natDegree, (N : k) * ((f.coeff i : k) * (N : k) ^ (f.natDegree - 1 - i) *
        ((N : k) * α) ^ i) = (N : k) ^ f.natDegree * ((f.coeff i : k) * α ^ i) := by
      intro i hi
      have hi' : f.natDegree = (f.natDegree - 1 - i) + 1 + i := by
        have := Finset.mem_range.mp hi
        omega
      conv_rhs => rw [hi', pow_add, pow_succ]
      ring
    rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl e, ← Finset.mul_sum, mul_pow,
      eq_neg_of_add_eq_zero_left hrel]
    ring
  have w_in_s : -∑ i ∈ Finset.range f.natDegree, (f.coeff i : k) * (N : k) ^ (f.natDegree - 1 - i) *
      ((N : k) * α) ^ i ∈ Algebra.adjoin ℤ {α + (N : k)⁻¹} :=
    neg_mem (sum_mem fun i _ => mul_mem (mul_mem (intCast_mem _ _) (pow_mem (natCast_mem _ _) _))
      (pow_mem h_mem_set_4 _))
  have h_aeval_in_set : ∑ i ∈ Finset.range f.natDegree, ((N : k) * α) ^ i * (-1 : k) ^ (f.natDegree - 1 - i) ∈
      Algebra.adjoin ℤ {α + (N : k)⁻¹} :=
    sum_mem fun i _ => mul_mem (pow_mem h_mem_set_4 _) (pow_mem (neg_mem (one_mem _)) _)
  have hg := geom_sum₂_mul ((N : k) * α) (-1 : k) f.natDegree
  have hsq : (-1 : k) ^ f.natDegree * (-1 : k) ^ f.natDegree = 1 := by
    rw [← mul_pow]
    norm_num
  have key : (N : k)⁻¹ = (-1 : k) ^ f.natDegree * ((-∑ i ∈ Finset.range f.natDegree, (f.coeff i : k) *
      (N : k) ^ (f.natDegree - 1 - i) * ((N : k) * α) ^ i) - (α + (N : k)⁻¹) *
      ∑ i ∈ Finset.range f.natDegree, ((N : k) * α) ^ i * (-1 : k) ^ (f.natDegree - 1 - i)) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ valuation_bound_submodule_2]
    linear_combination (-(-1 : k) ^ f.natDegree) * v_none_eq_x + (-(-1 : k) ^ f.natDegree) * hg +
      ((-1 : k) ^ f.natDegree * ∑ i ∈ Finset.range f.natDegree, ((N : k) * α) ^ i *
        (-1 : k) ^ (f.natDegree - 1 - i)) * boolean_component_weight + hsq
  have hmem := mul_mem (pow_mem (neg_mem (one_mem _)) f.natDegree) (sub_mem w_in_s (mul_mem hθ h_aeval_in_set))
  rwa [← key] at hmem

theorem primitive_element_transfer {k : Type} [Field k] [CharZero k] {β γ : k}
    (hβ : IntermediateField.adjoin ℚ {β} = ⊤) (h : β ∈ IntermediateField.adjoin ℚ {γ}) :
    IntermediateField.adjoin ℚ {γ} = ⊤ := by
  rw [eq_top_iff, ← hβ]
  exact IntermediateField.adjoin_simple_le_iff.2 h

theorem number_field_primitive_element_for_finite_set (k : Type) [Field k] [NumberField k] (S : Finset k) :
    ∃ θ : k, IntermediateField.adjoin ℚ {θ} = ⊤ ∧ ∀ s ∈ S, s ∈ Algebra.adjoin ℤ {θ} := by
  classical
  obtain ⟨lattice_height_bound_2, hθ₀⟩ := Field.exists_primitive_element ℚ k
  have halg : IsAlgebraic ℤ lattice_height_bound_2 := (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (IsAlgebraic.of_finite ℚ lattice_height_bound_2)
  obtain ⟨y, hy0, h_decomp_2⟩ := halg.exists_integral_multiple
  have h_adjoin_top_2 : IntermediateField.adjoin ℚ {y • lattice_height_bound_2} = ⊤ := by
    refine primitive_element_transfer hθ₀ ?_
    have e : lattice_height_bound_2 = algebraMap ℚ k ((y : ℚ)⁻¹) * (y • lattice_height_bound_2) := by
      rw [zsmul_eq_mul, map_inv₀, eq_ratCast, Rat.cast_intCast]
      have hy : (y : k) ≠ 0 := Int.cast_ne_zero.mpr hy0
      field_simp
    have hm' := mul_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {y • lattice_height_bound_2}) ((y : ℚ)⁻¹))
      (IntermediateField.mem_adjoin_simple_self ℚ (y • lattice_height_bound_2))
    rwa [← e] at hm'
  have hmem : ∀ s : k, s ∈ Algebra.adjoin ℚ {y • lattice_height_bound_2} := fun s => by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite ℚ (y • lattice_height_bound_2)),
      h_adjoin_top_2]
    trivial
  choose m hm hms using fun s => adjoin_rational_clears_denominator (y • lattice_height_bound_2) (hmem s)
  have hN : 0 < ∏ s ∈ S, m s := Finset.prod_pos fun s _ => hm s
  have hinv := inverse_in_adjoin_integral_element h_decomp_2 hN
  have hα : y • lattice_height_bound_2 ∈ Algebra.adjoin ℤ {y • lattice_height_bound_2 + ((∏ s ∈ S, m s : ℕ) : k)⁻¹} := by
    have e : y • lattice_height_bound_2 = (y • lattice_height_bound_2 + ((∏ s ∈ S, m s : ℕ) : k)⁻¹) - ((∏ s ∈ S, m s : ℕ) : k)⁻¹ := by ring
    have hm' := sub_mem (Algebra.self_mem_adjoin_singleton ℤ (y • lattice_height_bound_2 + ((∏ s ∈ S, m s : ℕ) : k)⁻¹)) hinv
    rwa [← e] at hm'
  refine ⟨y • lattice_height_bound_2 + ((∏ s ∈ S, m s : ℕ) : k)⁻¹, primitive_element_transfer h_adjoin_top_2 ?_, fun s hs => ?_⟩
  · have e : y • lattice_height_bound_2 = (y • lattice_height_bound_2 + ((∏ s ∈ S, m s : ℕ) : k)⁻¹) -
        algebraMap ℚ k ((∏ s ∈ S, m s : ℕ) : ℚ)⁻¹ := by
      rw [map_inv₀, map_natCast]
      ring
    have hm' := sub_mem (IntermediateField.mem_adjoin_simple_self ℚ (y • lattice_height_bound_2 + ((∏ s ∈ S, m s : ℕ) : k)⁻¹))
      (IntermediateField.algebraMap_mem
        (IntermediateField.adjoin ℚ {y • lattice_height_bound_2 + ((∏ s ∈ S, m s : ℕ) : k)⁻¹}) ((∏ s ∈ S, m s : ℕ) : ℚ)⁻¹)
    rwa [← e] at hm'
  · have h_family_bound : ((∏ t ∈ S, m t : ℕ) : k) = ((∏ t ∈ S.erase s, m t : ℕ) : k) * (m s : k) := by
      rw [← Nat.cast_mul, Finset.prod_erase_mul _ _ hs]
    have h_m_ne_zero_3 : (m s : k) ≠ 0 := Nat.cast_ne_zero.mpr (hm s).ne'
    have hP0 : ((∏ t ∈ S.erase s, m t : ℕ) : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_pos fun t _ => hm t).ne'
    have e : s = ((∏ t ∈ S.erase s, m t : ℕ) : k) * ((∏ t ∈ S, m t : ℕ) : k)⁻¹ * ((m s : k) * s) := by
      rw [h_family_bound]
      field_simp
    rw [e]
    exact mul_mem (mul_mem (natCast_mem _ _) hinv)
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hα) (hms s))

theorem coeff_in_adjoin_lifts_to_int_poly {k τ : Type} [Field k] {θ : k} {p : MvPolynomial τ k}
    (h : ∀ m, p.coeff m ∈ Algebra.adjoin ℤ {θ}) :
    ∃ q : MvPolynomial (Option τ) ℤ, aeval (fun o : Option τ => o.elim (C θ) X) q = p := by
  classical
  let φ : MvPolynomial (Option τ) ℤ →ₐ[ℤ] MvPolynomial τ k := aeval fun o : Option τ => o.elim (C θ) X
  have hC : ∀ c ∈ Algebra.adjoin ℤ {θ}, C c ∈ φ.range := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨X none, by simp [φ]⟩
    | algebraMap n => exact ⟨C n, by simp [φ]⟩
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
  have hX : ∀ i, (X i : MvPolynomial τ k) ∈ φ.range := fun i => ⟨X (some i), by simp [φ]⟩
  have hp : p ∈ φ.range := by
    rw [p.as_sum]
    refine sum_mem fun m _ => ?_
    rw [monomial_eq, Finsupp.prod]
    exact mul_mem (hC _ (h m)) (prod_mem fun i _ => pow_mem (hX i) _)
  obtain ⟨q, hq⟩ := hp
  exact ⟨q, hq⟩

theorem exists_bounded_algebraic_dependence {k : Type} [Field k] [NumberField k] (θ : k) : ∃ g, bounded_algebraic_dependence g fun _ : Unit => θ := by
  obtain ⟨p, hp0, hp⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (IsAlgebraic.of_finite ℚ θ)
  let H : MvPolynomial Unit ℤ := (MvPolynomial.pUnitAlgEquiv ℤ).symm p
  refine ⟨size H, H, (map_ne_zero_iff _ (MvPolynomial.pUnitAlgEquiv ℤ).symm.injective).2 hp0,
    size_bound_implies_coefficient_bound le_rfl, ?_⟩
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_const_pUnitAlgEquiv_symm, ← Polynomial.aeval_def, hp]

def vanishing_homogeneous_polys_set {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {r : ℕ} (c : A.chart_data_matrix_quadratic_forms (r + 1)) :
    Set (MvPolynomial (Fin (r + 1)) K) :=
  {f | (∃ e, f.IsHomogeneous e) ∧ ∀ P y, c.unit_ratio_condition P y → aeval y f = 0}

end primitive_element_adjoin

open primitive_element_adjoin in
theorem cone_existence_implies_generator_bound : primitive_element_adjoin := by
  intro hL K _ A r c n σ
  classical
  obtain ⟨T, h_quad_relation, h_deformation⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (vanishing_homogeneous_polys_set c)).1
    (IsNoetherian.noetherian (Ideal.span (vanishing_homogeneous_polys_set c)))
  let ρ : Fin T.card → MvPolynomial (Fin (r + 1)) K := fun i => (T.equivFin.symm i : MvPolynomial (Fin (r + 1)) K)
  have h_rho_in_omega : ∀ i, ρ i ∈ vanishing_homogeneous_polys_set c := fun i => h_quad_relation (T.equivFin.symm i).2
  have h_nonneg_product_8 : Set.range ρ = ↑T := by
    ext f
    constructor
    · rintro ⟨i, rfl⟩
      exact (T.equivFin.symm i).2
    · intro hf
      exact ⟨T.equivFin ⟨f, hf⟩, by simp [ρ]⟩
  obtain ⟨m', n', σ', law, -, -, analyticity_hyp⟩ := hL K A r c Set.univ isClosed_univ
  let S : Finset K := (Finset.univ.biUnion fun i => (σ i).support.image (σ i).coeff) ∪
    (Finset.univ.biUnion fun i => (ρ i).support.image (ρ i).coeff) ∪
    (Finset.univ.biUnion fun j => Finset.univ.biUnion fun l => (law j l).support.image (law j l).coeff)
  obtain ⟨θ, hθ, hS⟩ := number_field_primitive_element_for_finite_set K S
  have hcoeff : ∀ {τ : Type} (p : MvPolynomial τ K), (∀ α ∈ p.support, p.coeff α ∈ S) →
      ∀ α, p.coeff α ∈ Algebra.adjoin ℤ {θ} := fun p hp α => by
    by_cases hα : α ∈ p.support
    · exact hS _ (hp α hα)
    · rw [notMem_support_iff.1 hα]
      exact zero_mem _
  choose h_surj_map h_cov_witness using fun i => coeff_in_adjoin_lifts_to_int_poly (θ := θ) (hcoeff (σ i) fun α hα =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_image_of_mem _ hα⟩)))
  choose h_preimage_3 h_q_norm_lt_rho using fun i => coeff_in_adjoin_lifts_to_int_poly (θ := θ) (hcoeff (ρ i) fun α hα =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_image_of_mem _ hα⟩)))
  choose ql q_ne_zero_2 using fun j l => coeff_in_adjoin_lifts_to_int_poly (θ := θ) (hcoeff (law j l) fun α hα =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨l,
      Finset.mem_univ _, Finset.mem_image_of_mem _ hα⟩⟩))
  obtain ⟨small_power_threshold, bound_result⟩ := exists_bounded_algebraic_dependence θ
  let g := small_power_threshold + (T.card + n' + r) + ∑ i, size (h_surj_map i) + ∑ i, size (h_preimage_3 i) + ∑ j, ∑ l, size (ql j l)
  have h_card_mul_bound : ∀ i, size (h_surj_map i) ≤ g := fun i => by
    have := Finset.single_le_sum (f := fun i => size (h_surj_map i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [g]
    omega
  have h_extra_33 : ∀ i, size (h_preimage_3 i) ≤ g := fun i => by
    have := Finset.single_le_sum (f := fun i => size (h_preimage_3 i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [g]
    omega
  have hlg : ∀ j l, size (ql j l) ≤ g := fun j l => by
    have h1 := Finset.single_le_sum (f := fun l => size (ql j l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have h2 := Finset.single_le_sum (f := fun j => ∑ l, size (ql j l)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    simp only [g]
    omega
  refine ⟨g, θ, ⟨hθ, ?_, T.card, n', ρ, law, ?_, fun i => (h_rho_in_omega i).1, fun i => ⟨h_preimage_3 i, size_bound_implies_coefficient_bound (h_extra_33 i),
    h_q_norm_lt_rho i⟩, fun j l => ⟨ql j l, size_bound_implies_coefficient_bound (hlg j l), q_ne_zero_2 j l⟩, analyticity_hyp, ?_⟩,
    fun i => ⟨h_surj_map i, size_bound_implies_coefficient_bound (h_card_mul_bound i), h_cov_witness i⟩⟩
  · obtain ⟨H, hH, hb, hz⟩ := bound_result
    exact ⟨H, hH, ⟨hb.1.trans (by simp only [g]; omega),
      hb.2.trans (Nat.pow_le_pow_right two_pos (by simp only [g]; omega))⟩, hz⟩
  · simp only [g]
    omega
  · have h_subset_2 : Ideal.span (Set.range ρ) = Ideal.span (vanishing_homogeneous_polys_set c) := by
      rw [h_nonneg_product_8]
      exact h_deformation.symm
    intro f e hf
    constructor
    · intro h j
      refine ⟨0, ?_⟩
      rw [pow_zero, one_mul, h_subset_2]
      exact Ideal.subset_span ⟨⟨e, hf⟩, h⟩
    · intro h P y hy
      have hle : Ideal.span (vanishing_homogeneous_polys_set c) ≤
          RingHom.ker (aeval y : MvPolynomial (Fin (r + 1)) K →ₐ[K] integral_log_derivative).toRingHom :=
        Ideal.span_le.2 fun f' hf' => (RingHom.mem_ker).2 (hf'.2 P y hy)
      obtain ⟨j, -, hunit, -⟩ := hy
      obtain ⟨N, hN⟩ := h j
      rw [h_subset_2] at hN
      have h0 := RingHom.mem_ker.1 (hle hN)
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, aeval_X] at h0
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hunit.ne_zero)

end abelian_variety_computability
