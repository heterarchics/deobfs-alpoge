import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.BaseChange
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ}

def hahn_series_map_ring_hom_hahn_series_linear_maps (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (ρ : R →ₙ+* R')
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

theorem hahn_series_map_ring_hom_apply_base_change_3 (ρ : R →+* R') (y : R⸨X⸩) : hahn_series_map_ring_hom_hahn_series_linear_maps ρ y = y.map ρ := rfl

theorem hahn_series_map_smul_base_change_3 (ρ : R →+* R') (a : R) (y : R⸨X⸩) : (a • y).map ρ = ρ a • y.map ρ := by
  ext n; simp

theorem hahn_series_map_single (ρ : R →+* R') (n : ℤ) (a : R) : (single n a).map ρ = single n (ρ a) := by
  ext m; simp [HahnSeries.coeff_single]; split_ifs <;> simp

theorem hahn_series_map_derivative (ρ : R →+* R') (y : R⸨X⸩) :
    (LaurentSeries.derivative R y).map ρ = LaurentSeries.derivative R' (y.map ρ) := by
  ext n; simp

theorem map_injective_hahn_series_coefficients_and_embeddings {R₀ : Type} [CommRing R₀] {ρ : R₀ →+* R} (hρ : Function.Injective ρ) :
    Function.Injective fun y : R₀⸨X⸩ => y.map ρ := by
  intro y z h
  ext n
  exact hρ (by simpa using congrArg (fun w : R⸨X⸩ => w.coeff n) h)

theorem hahn_series_neg_coeff_finite_support (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have hl' : y.coeff (-(l : ℤ)) ≠ 0 := hl
  simp only [Set.mem_Iic]
  by_contra h
  exact hl' (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

theorem differential_operator_map_commute (ρ : R →+* R') (C : step_function_structure_matrix_step_filtration_foundations R g) (i : ℕ) (y : R⸨X⸩) :
    (C.map ρ).swap_properties i (y.map ρ) = ρ (C.swap_properties i y) := by
  simp only [step_function_structure_matrix_step_filtration_foundations.swap_properties, map_sub, HahnSeries.map_coeff, step_function_structure_matrix_step_filtration_foundations.map]
  rw [map_finsum ρ]
  · simp [map_mul]
  · exact (hahn_series_neg_coeff_finite_support y).subset fun l hl => by
      simp only [Function.mem_support] at hl
      exact left_ne_zero_of_mul hl

theorem wronskian_ring_hom_compat (ρ : R →+* R') (C : step_function_structure_matrix_step_filtration_foundations R g) : (C.map ρ).derivative_product = ρ C.derivative_product := by
  rw [step_function_structure_matrix_step_filtration_foundations.derivative_product, step_function_structure_matrix_step_filtration_foundations.derivative_product, RingHom.map_det]
  congr 1
  ext h h'
  show _ = ρ (C.swap_properties C.top _)
  rw [← differential_operator_map_commute]
  rw [← hahn_series_map_ring_hom_apply_base_change_3, map_mul, map_mul, hahn_series_map_ring_hom_apply_base_change_3, hahn_series_map_ring_hom_apply_base_change_3, hahn_series_map_ring_hom_apply_base_change_3,
    hahn_series_map_single, hahn_series_map_derivative, ρ.map_one]
  rfl

theorem map_preserves_span_valuation_power_approximation (ρ : R →+* R') {s : Set R⸨X⸩} {y : R⸨X⸩} (hy : y ∈ Submodule.span R s) :
    y.map ρ ∈ Submodule.span R' ((fun z : R⸨X⸩ => z.map ρ) '' s) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [← hahn_series_map_ring_hom_apply_base_change_3, map_zero]; exact zero_mem _
  | add x z _ _ hx hz => rw [← hahn_series_map_ring_hom_apply_base_change_3, map_add]; exact add_mem hx hz
  | smul a x _ hx => rw [hahn_series_map_smul_base_change_3]; exact Submodule.smul_mem _ _ hx

theorem map_preserves_surjectivity (ρ : R →+* R') {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) : (C.map ρ).good_hypotheses where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one, ← hahn_series_map_ring_hom_apply_base_change_3, map_one]
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj, ← hahn_series_map_ring_hom_apply_base_change_3, map_zero]
  valuation_subring_span_decomposition j hj i hi := by
    show ((C.f j).map ρ).coeff _ = _
    rw [HahnSeries.map_coeff, hC.valuation_subring_span_decomposition j hj i hi]
    split_ifs <;> simp
  mul i j := by
    have h := map_preserves_span_valuation_power_approximation ρ (hC.mul i j)
    rw [← Set.range_comp] at h
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← hahn_series_map_ring_hom_apply_base_change_3, ← hahn_series_map_ring_hom_apply_base_change_3, ← map_mul]
    exact h

theorem differential_operator_property_preserved (ρ : R →+* R') {C : step_function_structure_matrix_step_filtration_foundations R g} (h : C.sub_equiv_mapped_inductive) : (C.map ρ).sub_equiv_mapped_inductive := by
  refine ⟨?_, fun k hk h_k_le_g => ?_⟩
  · show (C.f (2 * g)).map ρ = _
    rw [h.1, hahn_series_map_single, map_one]
  · show ((C.f (C.top + 2 * g - k)).map ρ).coeff _ = 0
    rw [HahnSeries.map_coeff]
    exact (congrArg ρ (h.2 k hk h_k_le_g)).trans (map_zero ρ)

theorem map_ring_membership (ρ : R →+* R') {C : step_function_structure_matrix_step_filtration_foundations R g} {y : R⸨X⸩} (hy : y ∈ C.ring) :
    y.map ρ ∈ (C.map ρ).ring := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    rw [hahn_algebra_map_single_zero, hahn_series_map_single, ← hahn_algebra_map_single_zero]
    exact Subalgebra.algebraMap_mem _ _
  | add x z _ _ hx hz => rw [← hahn_series_map_ring_hom_apply_base_change_3, map_add]; exact add_mem hx hz
  | mul x z _ _ hx hz => rw [← hahn_series_map_ring_hom_apply_base_change_3, map_mul]; exact mul_mem hx hz

theorem equivalence_base_change (ρ : R →+* R') {C C' : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    {Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩} (h : C.matroid_isomorphism C' μ Φ) (diagonalize_cover_result : graded_automorphism (Units.map (ρ : R →* R') μ) Φ')
    (hcomm : ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) :
    (C.map ρ).matroid_isomorphism (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  refine ⟨diagonalize_cover_result, le_antisymm ?_ ?_⟩
  · rw [Subalgebra.map_le, step_function_structure_matrix_step_filtration_foundations.ring, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    show Φ' ((C.f j).map ρ) ∈ (C'.map ρ).ring
    rw [hcomm]
    apply map_ring_membership
    rw [← h.2]
    exact Subalgebra.mem_map.2 ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  · rw [step_function_structure_matrix_step_filtration_foundations.ring, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hj : C'.f j ∈ C'.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    rw [← h.2] at hj
    obtain ⟨y, hy, h_rxj_in_o⟩ := Subalgebra.mem_map.1 hj
    refine Subalgebra.mem_map.2 ⟨y.map ρ, map_ring_membership ρ hy, ?_⟩
    show Φ' (y.map ρ) = (C'.f j).map ρ
    rw [hcomm]
    exact congrArg (fun w : R⸨X⸩ => w.map ρ) h_rxj_in_o

open Classical in
def preimage_indices {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) (y : R⸨X⸩) : R₀⸨X⸩ where
  coeff n := if y.coeff n = 0 then 0 else Function.invFun ρ (y.coeff n)
  isPWO_support' := y.isPWO_support.mono fun n hn => by
    by_contra h
    have h0 : y.coeff n = 0 := by simpa using h
    exact hn (by simp [h0])

open Classical in
theorem coeff_preimage_lift_map_id {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) {y : R⸨X⸩} (hy : ∀ n, y.coeff n ∈ ρ.range) :
    (preimage_indices ρ y).map ρ = y := by
  ext n
  show ρ (if y.coeff n = 0 then 0 else Function.invFun ρ (y.coeff n)) = y.coeff n
  split_ifs with h
  · rw [map_zero, h]
  · exact Function.invFun_eq (hy n)

theorem curve_base_change_existence {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) (hρ : Function.Injective ρ)
    {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (h_frobenius_defect_eq : ∀ y, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l)
    (hc : ∀ j w, C.c j w ∈ ρ.range) :
    ∃ C₀ : step_function_structure_matrix_step_filtration_foundations R₀ g, C₀.good_hypotheses ∧ C₀.map ρ = C ∧ (C.sub_equiv_mapped_inductive → C₀.sub_equiv_mapped_inductive) ∧ (C.global_zeta_properties → C₀.global_zeta_properties) := by
  have hrange : ∀ j n, (C.f j).coeff n ∈ ρ.range := fun j n => by
    simpa [step_function_structure_matrix_step_filtration_foundations.c] using hc j (n + j)
  let C₀ : step_function_structure_matrix_step_filtration_foundations R₀ g := ⟨C.cardinality_delta_norm_bounds, fun j => preimage_indices ρ (C.f j)⟩
  have hf : ∀ j, (C₀.f j).map ρ = C.f j := fun j => coeff_preimage_lift_map_id ρ (hrange j)
  have hinj := map_injective_hahn_series_coefficients_and_embeddings hρ
  have hcoeff : ∀ j n, ρ ((C₀.f j).coeff n) = (C.f j).coeff n := fun j n => by
    rw [← HahnSeries.map_coeff, hf]
  have is_unit_preserved_under_ring_map : C₀.map ρ = C := by
    show step_function_structure_matrix_step_filtration_foundations.mk C.cardinality_delta_norm_bounds (fun j => (preimage_indices ρ (C.f j)).map ρ) = C
    simp only [coeff_preimage_lift_map_id ρ (hrange _)]
  refine ⟨C₀, ⟨hC.card, hC.range, ?_, fun j hj => ?_, fun j hj i hi => ?_, fun i j => ?_⟩, is_unit_preserved_under_ring_map, fun hN => ?_,
    fun hE j w hw => ?_⟩
  · apply hinj
    simp only [hf, hC.one]
    rw [← hahn_series_map_ring_hom_apply_base_change_3, map_one]
  · apply hinj
    simp only [hf, hC.zero j hj]
    rw [← hahn_series_map_ring_hom_apply_base_change_3, map_zero]
  · apply hρ
    rw [hcoeff, hC.valuation_subring_span_decomposition j hj i hi]
    split_ifs <;> simp
  · set P₀ := C₀.f i * C₀.f j
    have hP : P₀.map ρ = C.f i * C.f j := by
      rw [← hahn_series_map_ring_hom_apply_base_change_3, map_mul, hahn_series_map_ring_hom_apply_base_change_3, hahn_series_map_ring_hom_apply_base_change_3, hf, hf]
    have hmem : C.f i * C.f j ∈ C.ring :=
      mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩)
    have hfin : (Function.support fun l : ℕ => P₀.coeff (-(l : ℤ)) • C₀.f l).Finite :=
      (hahn_series_neg_coeff_finite_support P₀).subset fun l hl => by
        simp only [Function.mem_support] at hl
        exact fun h0 => hl (by rw [h0, zero_smul])
    have h_finite_sum_eq_2 : P₀ = ∑ᶠ l : ℕ, P₀.coeff (-(l : ℤ)) • C₀.f l := by
      apply hinj
      show P₀.map ρ = (∑ᶠ l : ℕ, P₀.coeff (-(l : ℤ)) • C₀.f l).map ρ
      rw [← hahn_series_map_ring_hom_apply_base_change_3, ← hahn_series_map_ring_hom_apply_base_change_3, map_finsum (hahn_series_map_ring_hom_hahn_series_linear_maps ρ) hfin]
      simp only [hahn_series_map_ring_hom_apply_base_change_3, hahn_series_map_smul_base_change_3, hf]
      rw [hP, (h_frobenius_defect_eq _).1 hmem]
      congr 1
      ext1 l
      rw [← HahnSeries.map_coeff, hP]
    rw [h_finite_sum_eq_2, finsum_eq_sum _ hfin]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · refine ⟨hinj ?_, fun k hk h_k_le_g => hρ ?_⟩
    · show (C₀.f (2 * g)).map ρ = (single (-(2 * g : ℕ) : ℤ) (1 : R₀)).map ρ
      rw [hf, hN.1, hahn_series_map_single, ρ.map_one]
    · show ρ ((C₀.f (C.top + 2 * g - k)).coeff (-(C.top : ℤ))) = ρ 0
      rw [hcoeff, map_zero]
      exact hN.2 k hk h_k_le_g
  · apply hρ
    show ρ ((C₀.f j).coeff (w - j)) = ρ 0
    rw [hcoeff, map_zero]
    exact hE j w hw

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.BaseChange
