import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.order_valuation.subalgebra_order_set_structure
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

variable {K : Type} [Field K]

def subalgebra_order_set (A : Subalgebra K K⸨X⸩) : Set ℕ := {k | ∃ f ∈ A, f.order = -(k : ℤ)}

def subalgebra_basis_element (A : Subalgebra K K⸨X⸩) (j : ℕ) (e : K⸨X⸩) : Prop :=
  e ∈ A ∧ (∀ n < -(j : ℤ), e.coeff n = 0) ∧ e.coeff (-(j : ℤ)) = 1 ∧
    ∀ i ∈ subalgebra_order_set A, i ≠ j → e.coeff (-(i : ℤ)) = 0

theorem hahn_series_order_eq_eventual_arithmetic_properties {x : K⸨X⸩} {m : ℤ} (ideal_restriction_norm_bound : ∀ n < m, x.coeff n = 0)
    (hm : x.coeff m ≠ 0) : x.order = m := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hm rfl
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) ?_
  by_contra h
  push Not at h
  exact (mt HahnSeries.coeff_order_eq_zero.mp hx) (ideal_restriction_norm_bound _ h)

theorem zero_in_order_set (A : Subalgebra K K⸨X⸩) : 0 ∈ subalgebra_order_set A := by
  exact ⟨1, A.one_mem, by simp⟩

theorem order_set_element_witness {A : Subalgebra K K⸨X⸩} {k : ℕ}
    (hk : k ∈ subalgebra_order_set A) : ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ) := by
  obtain ⟨f, hf, hfo⟩ := hk
  by_cases h0 : f = 0
  · subst h0
    have transition_matrix_existence : (k : ℤ) = 0 := by simpa using hfo.symm
    exact ⟨1, A.one_mem, one_ne_zero, by simp [transition_matrix_existence]⟩
  · exact ⟨f, hf, h0, hfo⟩

theorem order_set_add_closed {A : Subalgebra K K⸨X⸩} {i j : ℕ} (hi : i ∈ subalgebra_order_set A)
    (hj : j ∈ subalgebra_order_set A) : i + j ∈ subalgebra_order_set A := by
  obtain ⟨f, hf, rational_in_zmultiples_implies_zero, hfo⟩ := order_set_element_witness hi
  obtain ⟨h, hh, height_bound_with_discriminant_height_and_lattice_definitions, h_sum_nonneg⟩ := order_set_element_witness hj
  refine ⟨f * h, A.mul_mem hf hh, ?_⟩
  rw [HahnSeries.order_mul rational_in_zmultiples_implies_zero height_bound_with_discriminant_height_and_lattice_definitions, hfo, h_sum_nonneg]
  push_cast
  ring

theorem order_set_coeff_vanishing_implies_zero {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {z : K⸨X⸩} (hz : z ∈ A) (N : ℕ) (ideal_restriction_norm_bound : ∀ n < -(N : ℤ), z.coeff n = 0)
    (hmid : ∀ i ≤ N, i ∈ subalgebra_order_set A → z.coeff (-(i : ℤ)) = 0) : z = 0 := by
  by_contra h0
  have add_order_eq_n := hA z hz
  have kernel_nonzero : z.coeff z.order ≠ 0 := (mt HahnSeries.coeff_order_eq_zero.mp h0)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, z.order = -(k : ℤ) := ⟨(-z.order).toNat, by omega⟩
  have transition_bound : k ≤ N := by
    by_contra hlt
    exact kernel_nonzero (ideal_restriction_norm_bound _ (by omega))
  exact kernel_nonzero (by rw [hk]; exact hmid k transition_bound ⟨z, hz, hk⟩)

theorem order_set_has_basis_element (A : Subalgebra K K⸨X⸩) (j : ℕ) (hj : j ∈ subalgebra_order_set A) :
    ∃ e, subalgebra_basis_element A j e := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  choose! E hE using ih
  obtain ⟨h, x_minus_base, height_bound_with_discriminant_height_and_lattice_definitions, h_sum_nonneg⟩ := order_set_element_witness hj
  have hc : h.coeff (-(j : ℤ)) ≠ 0 := by rw [← h_sum_nonneg]; exact (mt HahnSeries.coeff_order_eq_zero.mp height_bound_with_discriminant_height_and_lattice_definitions)
  set c := h.coeff (-(j : ℤ))
  have h_norm_bound_22 : ∀ n < -(j : ℤ), h.coeff n = 0 := fun n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (h_sum_nonneg ▸ hn)
  set T := (Finset.range j).filter (· ∈ subalgebra_order_set A)
  have hT : ∀ i ∈ T, i < j ∧ i ∈ subalgebra_order_set A := fun i hi => by
    simp only [T, Finset.mem_filter, Finset.mem_range] at hi
    exact hi
  set e := c⁻¹ • h - ∑ i ∈ T, (c⁻¹ * h.coeff (-(i : ℤ))) • E i
  have hcoeff : ∀ n, e.coeff n = c⁻¹ * h.coeff n - ∑ i ∈ T, c⁻¹ * h.coeff (-(i : ℤ)) * (E i).coeff n := by
    intro n
    simp [e, HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul]
  have ideal_restriction_norm_bound : ∀ n < -(j : ℤ), e.coeff n = 0 := by
    intro n hn
    rw [hcoeff, h_norm_bound_22 n hn, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(hE i (hT i hi).1 (hT i hi).2).2.1 n (by have := (hT i hi).1; omega), mul_zero]
  refine ⟨e, ?_, ideal_restriction_norm_bound, ?_, ?_⟩
  · refine A.sub_mem (subalgebra_closed_under_smul_from_base A _ x_minus_base) (A.sum_mem fun i hi => ?_)
    exact subalgebra_closed_under_smul_from_base A _ (hE i (hT i hi).1 (hT i hi).2).1
  · rw [hcoeff, inv_mul_cancel₀ hc]
    rw [Finset.sum_eq_zero fun i hi => by
      rw [(hE i (hT i hi).1 (hT i hi).2).2.2.2 j hj (by have := (hT i hi).1; omega), mul_zero]]
    simp
  · intro i' hi' kernel_nonzero
    rcases lt_or_gt_of_ne kernel_nonzero with hlt | hgt
    · have mem_index_set : i' ∈ T := by simp [T, hlt, hi']
      rw [hcoeff, Finset.sum_eq_single i']
      · rw [(hE i' hlt hi').2.2.1]; ring
      · intro b hb hb'
        rw [(hE b (hT b hb).1 (hT  b hb).2).2.2.2 i' hi' (Ne.symm hb'), mul_zero]
      · intro h; exact absurd mem_index_set h
    · exact ideal_restriction_norm_bound _ (by omega)

theorem order_set_finite_linear_combination {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {E : ℕ → K⸨X⸩} (hE : ∀ j ∈ subalgebra_order_set A, subalgebra_basis_element A j (E j)) {v : K⸨X⸩} (frame_derivative_formula : v ∈ A)
    (N : ℕ) (ideal_restriction_norm_bound : ∀ n < -(N : ℤ), v.coeff n = 0) :
    v = ∑ j ∈ (Finset.range (N + 1)).filter (· ∈ subalgebra_order_set A), v.coeff (-(j : ℤ)) • E j := by
  set F := (Finset.range (N + 1)).filter (· ∈ subalgebra_order_set A)
  have hF : ∀ j ∈ F, j ≤ N ∧ j ∈ subalgebra_order_set A := fun j hj => by
    simp only [F, Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨by omega, hj.2⟩
  have hcoeff : ∀ n, (v - ∑ j ∈ F, v.coeff (-(j : ℤ)) • E j).coeff n =
      v.coeff n - ∑ j ∈ F, v.coeff (-(j : ℤ)) * (E j).coeff n := by
    intro n
    simp [HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul]
  refine (sub_eq_zero.mp (order_set_coeff_vanishing_implies_zero hA ?_ N ?_ ?_))
  · exact A.sub_mem frame_derivative_formula (A.sum_mem fun j hj => subalgebra_closed_under_smul_from_base A _ (hE j (hF j hj).2).1)
  · intro n hn
    rw [hcoeff, ideal_restriction_norm_bound n hn, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [(hE j (hF j hj).2).2.1 n (by have := (hF j hj).1; omega), mul_zero]
  · intro i hi h_compat
    have not_in_separation : i ∈ F := by simp [F, h_compat]; omega
    rw [hcoeff, Finset.sum_eq_single i]
    · rw [(hE i h_compat).2.2.1]; ring
    · intro b hb hb'
      rw [(hE b (hF b hb).2).2.2.2 i h_compat (Ne.symm hb'), mul_zero]
    · intro h; exact absurd not_in_separation h

theorem order_set_coeff_finite_support {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {v : K⸨X⸩} (frame_derivative_formula : v ∈ A) : ∃ N : ℕ, ∀ n < -(N : ℤ), v.coeff n = 0 := by
  refine ⟨(-v.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  have := hA v frame_derivative_formula
  omega

theorem large_naturals_in_order_set {A : Subalgebra K K⸨X⸩} {g : ℕ}
    (hr_intro : {k : ℕ | k ∉ subalgebra_order_set A}.encard = g) {k : ℕ} (hk : 2 * g ≤ k) :
    k ∈ subalgebra_order_set A := by
  by_contra h_mul_le_mul_20
  let φ : ℕ → ℕ := fun i => if i ∈ subalgebra_order_set A then k - i else i
  have hmaps : ∀ i ∈ Finset.range (g + 1), φ i ∈ {k : ℕ | k ∉ subalgebra_order_set A} := by
    intro i hi
    simp only [Finset.mem_range] at hi
    by_cases h : i ∈ subalgebra_order_set A
    · have hφ : φ i = k - i := by simp [φ, h]
      rw [Set.mem_ofPred_eq, hφ]
      intro hki
      apply h_mul_le_mul_20
      have := order_set_add_closed h            hki
      rwa [Nat.add_sub_cancel' (by omega)] at this
    · have hφ : φ i = i := by simp [φ, h]
      rw [Set.mem_ofPred_eq, hφ]
      exact h
  have hinj : Set.InjOn φ ↑(Finset.range (g + 1)) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_cases h1 : i ∈ subalgebra_order_set A <;> by_cases h2 : j ∈ subalgebra_order_set A <;>
      simp only [φ, h1, h2, ↓reduceIte] at hij
    · omega
    · have : i = j := by omega
      subst this
      exact absurd h1 h2
    · have : i = j := by omega
      subst this
      exact absurd h2 h1
    · exact hij
  have hcard : ((Finset.range (g + 1)).image φ).card = g + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : (↑((Finset.range (g + 1)).image φ) : Set ℕ) ⊆ {k : ℕ | k ∉ subalgebra_order_set A} := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hmaps i hi
  have := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, hcard, hr_intro] at this
  norm_cast at this
  omega

theorem exists_containment_element {A : Subalgebra K K⸨X⸩} {g : ℕ} (hA : ∀ f ∈ A, f.order ≤ 0)
    (hr_intro : {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g) :
    ∃ C : step_function_structure_matrix_step_filtration_foundations K g, C.good_hypotheses ∧ C.global_zeta_properties ∧ C.ring = A := by
  have h_set_eq_singleton : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} = {k : ℕ | k ∉ subalgebra_order_set A} := by
    ext k
    simp [subalgebra_order_set]
  rw [h_set_eq_singleton] at hr_intro
  have h_det_norm_lower_bound : ∀ k, 2 * g ≤ k → k ∈ subalgebra_order_set A := fun k hk =>
    large_naturals_in_order_set hr_intro hk
  choose! E hE using order_set_has_basis_element A
  let S : Finset ℕ := (Finset.range (2 * g)).filter (· ∉ subalgebra_order_set A)
  have hS : ∀ j, j ∈ S ↔ j ∉ subalgebra_order_set A := by
    intro j
    simp only [S, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra h'
      exact h (h_det_norm_lower_bound j (by omega))
  have image_cast_x : (↑S : Set ℕ) = {k : ℕ | k ∉ subalgebra_order_set A} := by
    ext j
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, hS]
  let C : step_function_structure_matrix_step_filtration_foundations K g := ⟨S, fun j => if j ∈ subalgebra_order_set A then E j else 0⟩
  have hfA : ∀ j, C.f j ∈ A := by
    intro j
    simp only [C]
    split_ifs with h
    exacts [(hE j h).1, A.zero_mem]
  have h_e_eq_zero : E 0 = 1 := by
    have h0 := hE 0 (zero_in_order_set A)
    refine sub_eq_zero.mp (order_set_coeff_vanishing_implies_zero hA (sub_mem h0.1 A.one_mem) 0 ?_ ?_)
    · intro n hn
      have quadratic_form_real_part_nonnegativity : n ≠ 0 := by omega
      rw [HahnSeries.coeff_sub, h0.2.1 n hn, HahnSeries.coeff_one]
      simp [quadratic_form_real_part_nonnegativity]
    · intro i hi _
      have : i = 0 := by omega
      subst this
      rw [HahnSeries.coeff_sub, h0.2.2.1, HahnSeries.coeff_one]
      simp
  have h_deformation : ∀ v ∈ A, v ∈ Submodule.span K (Set.range C.f) := by
    intro v frame_derivative_formula
    obtain ⟨N, hN⟩ := order_set_coeff_finite_support hA frame_derivative_formula
    rw [order_set_finite_linear_combination hA hE frame_derivative_formula N hN]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_⟩)
    have : j ∈ subalgebra_order_set A := (Finset.mem_filter.mp hj).2
    simp [C, this]
  have mv_poly_bounded : C.ring = A := by
    apply le_antisymm
    · exact Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hfA j)
    · intro v frame_derivative_formula
      refine Submodule.span_induction (p := fun x _ => x ∈ C.ring) (fun x hx => ?_) ?_
        (fun x y _ _ hx hy => C.ring.add_mem hx hy)
        (fun c x _ hx => subalgebra_closed_under_smul_from_base C.ring c hx) (h_deformation v frame_derivative_formula)
      · exact Algebra.subset_adjoin hx
      · exact C.ring.zero_mem
  refine ⟨C, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, mv_poly_bounded⟩
  · have := hr_intro
    rw [← image_cast_x, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  · intro i hi
    rw [hS] at hi
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        exact absurd (zero_in_order_set A) hi
      · exact h
    · by_contra h
      exact hi (h_det_norm_lower_bound i (by omega))
  · show (if 0 ∈ subalgebra_order_set A then E 0 else 0) = 1
    simp only [zero_in_order_set A, ↓reduceIte, h_e_eq_zero]
  · intro j hj
    rw [hS] at hj
    show (if j ∈ subalgebra_order_set A then E j else 0) = 0
    simp only [hj, ↓reduceIte]
  · intro j hj i hi
    rw [hS, not_not] at hj hi
    show (if j ∈ subalgebra_order_set A then E j else 0).coeff _ = _
    simp only [hj, ↓reduceIte]
    split_ifs with hij
    · subst hij
      exact (hE i hj).2.2.1
    · exact (hE j hj).2.2.2 i hi hij
  · intro i j
    exact h_deformation _ (A.mul_mem (hfA i) (hfA j))
  · intro j w hw
    show (if j ∈ subalgebra_order_set A then E j else 0).coeff (w - j) = 0
    split_ifs with h
    · exact (hE j h).2.1 _ (by omega)
    · simp

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.order_valuation.subalgebra_order_set_structure
