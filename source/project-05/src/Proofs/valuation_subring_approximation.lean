module
public import Proofs.number_field_frobenius_setup

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.valuation_subring_approximation_4
open MvPolynomial

structure filtration_data_structure_submodule_filtration_floor_decomposition (S : number_field_setup) (O : ValuationSubring S.E) : Type where
  o : Fin (S.r + 1)
  e : Fin (S.r + 1) → S.E
  rename_to_expanded_vars_extension_existence_and_growth_bounds : S.ω.base_point_condition o e
  compat_bound : (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e
  integral : ∀ l, e l ∈ O
  add : ∀ (p q : S.G.pointed_stalk_hom S.E) x y (γ γ' : O.ValueGroup), p.compatibility_condition_extension_data_boundedness x → q.compatibility_condition_extension_data_boundedness y → x o = 1 → y o = 1 → γ < 1 →
    γ' < 1 → (∀ l, O.valuation (x l - e l) ≤ γ) → (∀ l, O.valuation (y l - e l) ≤ γ') →
    ∃ z, (p + q).compatibility_condition_extension_data_boundedness z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ'

namespace filtration_data_structure_submodule_filtration_floor_decomposition
variable {S : number_field_setup} {O : ValuationSubring S.E} (C : filtration_data_structure_submodule_filtration_floor_decomposition S O)

def pad_with_one (Y : S.G.pointed_stalk_hom S.E) : Fin (S.r + 1) → S.E :=
  open Classical in if h : ∃ y, Y.compatibility_condition_extension_data_boundedness y ∧ y C.o = 1 then h.choose else C.e

def size (Y : S.G.pointed_stalk_hom S.E) : O.ValueGroup :=
  Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (C.pad_with_one Y l - C.e l)

def choice_admissibility (Y : S.G.pointed_stalk_hom S.E) : Prop :=
  ∃ y, Y.compatibility_condition_extension_data_boundedness y ∧ y C.o = 1 ∧ ∀ l, O.valuation (y l - C.e l) < 1

theorem selected_eq_witness {Y : S.G.pointed_stalk_hom S.E} {y} (hY : Y.compatibility_condition_extension_data_boundedness y) (hy : y C.o = 1) : C.pad_with_one Y = y := by
  have h : ∃ y, Y.compatibility_condition_extension_data_boundedness y ∧ y C.o = 1 := ⟨y, hY, hy⟩
  unfold pad_with_one
  rw [dif_pos h]
  obtain ⟨hz, h_cross_block⟩ := h.choose_spec
  obtain ⟨u, -, hu⟩ := hz.kernel_eq_image_pi_smul hY
  have hu1 : u = 1 := by simpa [hu, h_cross_block] using hy
  rw [hu1, one_smul] at hu
  exact hu.symm

theorem choice_admissibility.map_4 {Y : S.G.pointed_stalk_hom S.E} (h : C.choice_admissibility Y) : Y.compatibility_condition_extension_data_boundedness (C.pad_with_one Y) ∧ C.pad_with_one Y C.o = 1 := by
  obtain ⟨y, hY, hy, -⟩ := h
  rw [C.selected_eq_witness hY hy]
  exact ⟨hY, hy⟩

theorem size_le_iff_valuation_bound (Y : S.G.pointed_stalk_hom S.E) (γ : O.ValueGroup) :
    C.size Y ≤ γ ↔ ∀ l, O.valuation (C.pad_with_one Y l - C.e l) ≤ γ := by
  simp [size, Finset.sup'_le_iff]

theorem size_achieved_by_some_coordinate (Y : S.G.pointed_stalk_hom S.E) : ∃ l, C.size Y = O.valuation (C.pad_with_one Y l - C.e l) := by
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun l => O.valuation (C.pad_with_one Y l - C.e l)
  exact ⟨l, hl⟩

theorem choice_admissibility.unit_valued_implies_size_lt_one {Y : S.G.pointed_stalk_hom S.E} (h : C.choice_admissibility Y) : C.size Y < 1 := by
  obtain ⟨y, hY, hy, hl⟩ := h
  rw [size, Finset.sup'_lt_iff]
  intro l _
  rw [C.selected_eq_witness hY hy]
  exact hl l

theorem unit_valued_of_coord_and_size {Y : S.G.pointed_stalk_hom S.E} {y} (hY : Y.compatibility_condition_extension_data_boundedness y) (hy : y C.o = 1) (h : C.size Y < 1) :
    C.choice_admissibility Y := by
  refine ⟨y, hY, hy, fun l => lt_of_le_of_lt ?_ h⟩
  rw [← C.selected_eq_witness hY hy]
  exact (C.size_le_iff_valuation_bound Y _).1 le_rfl l

theorem coordinate_of_zero : C.pad_with_one 0 = C.e := C.selected_eq_witness C.compat_bound C.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1

theorem size_zero_x : C.size 0 = 0 := by
  refine le_antisymm ?_ zero_le'
  rw [size_le_iff_valuation_bound, coordinate_of_zero]
  intro l
  simp

theorem choice_admissibility.unit_valued_size_zero_implies_eq_zero {Y : S.G.pointed_stalk_hom S.E} (h : C.choice_admissibility Y) (h0 : C.size Y = 0) : Y = 0 := by
  obtain ⟨hY, -⟩ := h.map_4
  have he : C.pad_with_one Y = C.e := by
    funext l
    have hl := (C.size_le_iff_valuation_bound Y 0).1 h0.le l
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm hl zero_le'))
  rw [he] at hY
  exact hY.ext C.compat_bound

theorem torsion_element_is_unit_valued {u : S.G.pointed_stalk_hom S.E} (h : S.congruent_mod_lattice_matrix_quadratic_forms_3 O u 0) : C.choice_admissibility u := by
  obtain ⟨x, y, hx, hy, ⟨h_x_ne_zero, o', -, h_witness_exists⟩, hxy⟩ := h
  obtain ⟨c, -, rfl⟩ := C.compat_bound.kernel_eq_image_pi_smul hy
  have he : ∀ l, O.valuation (C.e l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (C.integral l)
  have hxl : ∀ l, O.valuation (x l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (h_x_ne_zero l)
  have h_place_height : C.e C.o = 1 := C.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1
  have hdiff : ∀ l, O.valuation (x l - c * C.e l) < 1 := fun l => by simpa using hxy l
  have hc : 1 ≤ O.valuation c := by
    by_contra hc
    push_neg at hc
    have h1 : O.valuation (c * C.e o') < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (he o')) hc
    have h2 : O.valuation (x o') < 1 :=
      calc O.valuation (x o') = O.valuation ((x o' - c * C.e o') + c * C.e o') := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (hdiff o') h1
    exact h2.ne h_witness_exists
  have co_intertwining : O.valuation (x C.o - c) < 1 := by simpa [h_place_height] using hdiff C.o
  have hxo : O.valuation (x C.o) = 1 := by
    have hxc : O.valuation (x C.o) = O.valuation c :=
      calc O.valuation (x C.o) = O.valuation ((x C.o - c) + c) := by congr 1; ring
        _ = O.valuation c := Valuation.map_add_eq_of_lt_right _ (lt_of_lt_of_le co_intertwining hc)
    exact le_antisymm (hxl _) (hxc ▸ hc)
  have hx0 : x C.o ≠ 0 := fun h0 => by simp [h0] at hxo
  refine ⟨(x C.o)⁻¹ • x, hx.smul (inv_ne_zero hx0), by simp [hx0], fun l => ?_⟩
  have fiber_product_construction : ((x C.o)⁻¹ • x) l - C.e l = (x C.o)⁻¹ * ((x l - c * C.e l) - (x C.o - c) * C.e l) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [fiber_product_construction, map_mul, map_inv₀, hxo, inv_one, one_mul]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hdiff l) ?_)
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (he l)) co_intertwining

theorem choice_admissibility.le_integer_shift {Q : S.G.pointed_stalk_hom S.E} (h : C.choice_admissibility Q) (m : ℕ) : C.choice_admissibility (m • Q) ∧
    ∀ l, O.valuation (C.pad_with_one (m • Q) l - C.e l - m * (C.pad_with_one Q l - C.e l)) ≤ C.size Q * C.size Q := by
  obtain ⟨hQ, ideal_le_lies_over⟩ := h.map_4
  have hs := h.unit_valued_implies_size_lt_one
  have opaque_theorem_in_namespace_Y : ∀ l, O.valuation (C.pad_with_one Q l - C.e l) ≤ C.size Q := (C.size_le_iff_valuation_bound Q _).1 le_rfl
  have hss : C.size Q * C.size Q ≤ C.size Q := mul_le_of_le_one_left' hs.le
  induction m with
  | zero =>
    rw [zero_nsmul, C.coordinate_of_zero]
    refine ⟨⟨C.e, C.compat_bound, C.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1, fun l => by simp⟩, fun l => by simp⟩
  | succ m ih =>
    obtain ⟨hm, hml⟩ := ih
    obtain ⟨hM, finite_prod_swap⟩ := hm.map_4
    have boolean_component_weight : O.valuation (m : S.E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O m)
    have hx : ∀ l, O.valuation (C.pad_with_one (m • Q) l - C.e l) ≤ C.size Q := fun l =>
      calc O.valuation (C.pad_with_one (m • Q) l - C.e l)
          = O.valuation ((C.pad_with_one (m • Q) l - C.e l - m * (C.pad_with_one Q l - C.e l)) +
              m * (C.pad_with_one Q l - C.e l)) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ C.size Q := max_le ((hml l).trans hss)
            (by rw [map_mul]; exact (mul_le_of_le_one_left' boolean_component_weight).trans (opaque_theorem_in_namespace_Y l))
    obtain ⟨z, hz, h_cross_block, h_eval_vanishes⟩ := C.add (m • Q) Q _ _ (C.size Q) (C.size Q) hM hQ finite_prod_swap ideal_le_lies_over hs hs hx opaque_theorem_in_namespace_Y
    rw [succ_nsmul, C.selected_eq_witness hz h_cross_block]
    refine ⟨⟨z, hz, h_cross_block, fun l => ?_⟩, fun l => ?_⟩
    · refine lt_of_le_of_lt ?_ hs
      calc O.valuation (z l - C.e l)
          = O.valuation ((z l - C.pad_with_one (m • Q) l - C.pad_with_one Q l + C.e l) +
              ((C.pad_with_one (m • Q) l - C.e l) + (C.pad_with_one Q l - C.e l))) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ C.size Q := max_le ((h_eval_vanishes l).trans hss)
            ((Valuation.map_add _ _ _).trans (max_le (hx l) (opaque_theorem_in_namespace_Y l)))
    · push_cast
      calc O.valuation (z l - C.e l - (m + 1) * (C.pad_with_one Q l - C.e l))
          = O.valuation ((z l - C.pad_with_one (m • Q) l - C.pad_with_one Q l + C.e l) +
              (C.pad_with_one (m • Q) l - C.e l - m * (C.pad_with_one Q l - C.e l))) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le (h_eval_vanishes l) (hml l)

theorem choice_admissibility.size_scalar_mult_bound {Q : S.G.pointed_stalk_hom S.E} (h : C.choice_admissibility Q) (m : ℕ) :
    C.size (m • Q) ≤ max (O.valuation (m : S.E)) (C.size Q) * C.size Q := by
  obtain ⟨-, hml⟩ := filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.le_integer_shift C h m
  rw [size_le_iff_valuation_bound]
  intro l
  have opaque_theorem_in_namespace_Y := (C.size_le_iff_valuation_bound Q _).1 le_rfl l
  calc O.valuation (C.pad_with_one (m • Q) l - C.e l)
      = O.valuation ((C.pad_with_one (m • Q) l - C.e l - m * (C.pad_with_one Q l - C.e l)) +
          m * (C.pad_with_one Q l - C.e l)) := by congr 1; ring
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ ≤ _ := max_le ((hml l).trans (mul_le_mul' (le_max_right _ _) le_rfl))
        (by rw [map_mul]; exact mul_le_mul' (le_max_left _ _) opaque_theorem_in_namespace_Y)

end filtration_data_structure_submodule_filtration_floor_decomposition
end valuation_height_bounds_4.derivation_height_main.valuation_subring_approximation_4
