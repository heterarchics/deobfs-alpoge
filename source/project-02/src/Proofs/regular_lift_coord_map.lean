module
public import Proofs.holomorphic_coord_bound
public import Proofs.epsilon_valuation_nonvanishing

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial witt_vector_length_two
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (witt_vector_length_two p k) A] [CharP K p] [IsAlgClosed k] [transcendence_cone_data k K]

omit [CharP K p] [IsAlgClosed k] in
structure regular_lift_structure (M : perfect_ring_data p k K A) (E : α → A) where
  lift : place_type_measure_minkowski_constructions k K → M.Lift
  isRegular : ∀ P, M.is_integral_over_adjoin E P (lift P)
  zmod_truncate_mem : (fun P => (lift P).digit_value M.coord) ∈ valuation_module k K

variable {M : perfect_ring_data p k K A} {E : α → A}

omit [CharP K p] in
theorem regular_lift_exists [Finite α] (h : ∀ P : place_type_measure_minkowski_constructions k K, ∃ φ : M.Lift, M.is_integral_over_adjoin E P φ) :
    Nonempty (regular_lift_structure M E) := by
  classical
  obtain ⟨φ₀⟩ := M.frobenius_lift_exists
  let L : place_type_measure_minkowski_constructions k K → M.Lift := fun P => if M.is_integral_over_adjoin E P φ₀ then φ₀ else (h P).choose
  have hL : ∀ P, M.is_integral_over_adjoin E P (L P) := fun P => by
    by_cases hP : M.is_integral_over_adjoin E P φ₀
    · simp [L, hP]
    · simpa only [L, hP, ite_false] using (h P).choose_spec
  have hfin : {P : place_type_measure_minkowski_constructions k K | ¬P.1 ((L P).digit_value M.coord - φ₀.digit_value M.coord) ≤ 1}.Finite := by
    refine (perfect_ring_data.bad_lifts_finite (M := M) (E := E) φ₀).subset fun P hP hreg => hP ?_
    simp [L, hreg]
  refine ⟨⟨L, hL, ?_⟩⟩
  convert add_mem (bounded_set_finite_exceedance hfin) (constant_function_bounded (φ₀.digit_value M.coord)) using 1
  funext P
  simp

namespace regular_lift_structure
variable (F : regular_lift_structure M E)

def lift_coord_map : place_type_measure_minkowski_constructions k K → K := fun P => (F.lift P).digit_value M.coord

omit [CharP K p] in
theorem lift_coord_in_set : F.lift_coord_map ∈ valuation_module k K := F.zmod_truncate_mem

def scaled_coord_function (h : K) : k := eval_finite_support_sum k M.lift_to_extended_index (h • F.lift_coord_map)

variable (hx : transcendental_separable_field_extension_valuation k M.lift_to_extended_index)
include hx

omit [CharP K p] in
theorem scaled_coord_additive (h h' : K) : F.scaled_coord_function (h + h') = F.scaled_coord_function h + F.scaled_coord_function h' := by
  unfold scaled_coord_function
  rw [add_smul, eval_additive_on_bounded hx (Submodule.smul_mem _ h F.lift_coord_in_set) (Submodule.smul_mem _ h' F.lift_coord_in_set)]

omit [CharP K p] in
theorem map_smul_linearity (c : k) (h : K) : F.scaled_coord_function (c • h) = c * F.scaled_coord_function h := by
  unfold scaled_coord_function
  rw [smul_assoc, eval_smul_on_bounded hx (Submodule.smul_mem _ h F.lift_coord_in_set)]

variable (hc : ∀ P : place_type_measure_minkowski_constructions k K, M.exponential_value_achieved E P)
include hc

theorem module_structure_instance_valuation_coord_lift : epsilon_valuation_condition k p M.lift_to_extended_index F.lift_coord_map :=
  ⟨F.zmod_truncate_mem, fun P => perfect_ring_data.is_integral_over_adjoin.bound_via_eta hx (hc P) (F.isRegular P)⟩

theorem map_agrees_on_filtered_submodule (F' : regular_lift_structure M E) {h : K} (hh : h ∈ def_zsmul_submodule k M.lift_to_extended_index (p + 1)) :
    F.scaled_coord_function h = F'.scaled_coord_function h := by
  have hmem : h • F.lift_coord_map - h • F'.lift_coord_map ∈ bounded_functional_submodule (finsupp_valuation k M.lift_to_extended_index) := fun P => by
    have h1 : P.1 h ≤ WithZero.exp ((((p + 1 : ℕ) : ℤ) • finsupp_valuation k M.lift_to_extended_index) P) := mem_bounded_iff_valuation_bound.1 hh P
    have h2 := perfect_ring_data.is_integral_over_adjoin.height_bound_sub hx (hc P) (F.isRegular P) (F'.isRegular P)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, map_mul]
    rw [Valuation.map_sub_swap]
    calc _ ≤ WithZero.exp ((((p + 1 : ℕ) : ℤ) • finsupp_valuation k M.lift_to_extended_index) P) *
          WithZero.exp (-(p * finsupp_valuation k M.lift_to_extended_index P)) := mul_le_mul' h1 h2
      _ = _ := by
        rw [← WithZero.exp_add]
        congr 1
        simp only [Finsupp.smul_apply, smul_eq_mul]
        push_cast
        ring
  unfold scaled_coord_function
  rw [← sub_eq_zero,
    ← derivation_sub_linear_recurrence_and_polynomial_bounds hx (Submodule.smul_mem _ h F.lift_coord_in_set) (Submodule.smul_mem _ h F'.lift_coord_in_set),
    derivation_vanishes_on_kernel_linear_recurrence_and_polynomial_bounds hx hmem]

theorem map_formula_via_lifts {h : K} (hh : h ∈ def_zsmul_submodule k M.lift_to_extended_index (p + 1)) {u : A} (hu : transcendental_separable_field_extension_valuation k (M.red u))
    {ψ : place_type_measure_minkowski_constructions k K → M.Lift} (hψ : ∀ P, M.is_integral_over_adjoin E P (ψ P)) (hfin : {P | (ψ P).digit_value u ≠ 0}.Finite) :
    F.scaled_coord_function h =
      eval_finite_support_sum k (M.red u) ((h / dual_derivation k M.lift_to_extended_index (M.red u) ^ (p + 1)) • fun P => (ψ P).digit_value u) := by
  have hu' : dual_derivation k M.lift_to_extended_index (M.red u) ≠ 0 := (tangent_vector_iff_differential_nonzero hx).1 hu
  have hd : dual_derivation k M.lift_to_extended_index M.lift_to_extended_index = 1 := differential_at_tangent_vector_of_unit hx
  obtain ⟨module_ext_result, h_lift_vanishing⟩ := M.exists_lift_vanishing_at_u hu'
  have key : ∀ P, (ψ P).digit_value u =
      dual_derivation k M.lift_to_extended_index (M.red u) ^ p * ((ψ P).digit_value M.coord - module_ext_result.digit_value M.coord) := fun P => by
    have := M.lift_difference_formula hd module_ext_result (ψ P) u
    rwa [h_lift_vanishing, sub_zero] at this
  have h_frobenius : {P : place_type_measure_minkowski_constructions k K | ¬P.1 ((ψ P).digit_value M.coord - module_ext_result.digit_value M.coord) ≤ 1}.Finite := by
    refine hfin.subset fun P hP h0 => hP ?_
    rw [key P, mul_eq_zero] at h0
    simp [h0.resolve_left (pow_ne_zero _ hu')]
  let G : regular_lift_structure M E := ⟨ψ, hψ, by
    convert add_mem (bounded_set_finite_exceedance h_frobenius) (constant_function_bounded (module_ext_result.digit_value M.coord)) using 1
    funext P
    simp⟩
  rw [F.map_agrees_on_filtered_submodule hx hc G hh, derivation_change_base_point hx hu]
  have h_sum_elim_eq_2 : dual_derivation k M.lift_to_extended_index (M.red u) • (h / dual_derivation k M.lift_to_extended_index (M.red u) ^ (p + 1)) •
      (fun P => (ψ P).digit_value u) = h • G.lift_coord_map - fun _ => h * module_ext_result.digit_value M.coord := by
    funext P
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, key P, lift_coord_map, G]
    field_simp
    ring
  rw [h_sum_elim_eq_2, derivation_sub_linear_recurrence_and_polynomial_bounds hx (Submodule.smul_mem _ h G.lift_coord_in_set) (constant_function_bounded _), derivation_const_zero_linear_recurrence_and_polynomial_bounds hx, sub_zero]
  rfl

end regular_lift_structure
end bounded_height_framework.linear_recurrence_and_polynomial_bounds
