module
public import Proofs.geometric_height_statements
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements
open AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

namespace ideal_sheaf_valuation_properties
variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

def zero_valuation_ideal_sheaf_valuation_properties : V.real_valued_invariant := fun _ _ _ => 0

theorem scheme_point_affine_cover (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem stalk_of_top_ideal_sheaf (x : V.X) (f : V.K) : f ∈ stalk_ideal_membership (⊤ : V.X.IdealSheafData) x ↔ formally_rational_at_point x f := by
  constructor
  · rintro ⟨U, hx, a, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨U, hxU, a, rfl⟩ := V.X.presheaf.exists_germ_eq s
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := V.X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
    refine ⟨⟨W, hW⟩, hxW, V.X.presheaf.map (CategoryTheory.homOfLE (show W ≤ U from hWU)).op a, by simp, ?_⟩
    rw [TopCat.Presheaf.germ_res_apply]

theorem unit_section_of_top_ideal_sheaf (U : V.X.affineOpens) :
    generates_ideal_on_affine_open (⊤ : V.X.IdealSheafData) U fun _ : Fin 1 => (1 : V.K) := by
  intro x _ f
  rw [stalk_of_top_ideal_sheaf]
  constructor
  · exact fun hf => ⟨fun _ => f, fun _ => hf, by simp⟩
  · rintro ⟨c, hc, rfl⟩
    simpa using hc 0

theorem ideal_sheaf_is_closed_under_extension (hPL : product_formula_axiom) (hCE : affine_open_ring_hom) :
    bounded_height_function (⊤ : V.X.IdealSheafData) (zero_valuation_ideal_sheaf_valuation_properties (V := V)) := by
  intro x
  obtain ⟨U, hxU⟩ := scheme_point_affine_cover x
  obtain ⟨s, t, ht⟩ := hCE k V U ⟨x, hxU⟩
  refine ⟨U, 1, fun _ => 1, s, t, hxU, unit_section_of_top_ideal_sheaf U, ht, fun N => ⟨N, fun F _ _ _ P w _ _ _ => ?_⟩⟩
  have boolean_component_weight : P.gen_element_of_index_schanuel_main_existence 1 = 1 := by
    rw [← map_one (algebraMap (V.X.presheaf.stalk P.pt) V.K), P.evaluation_agrees_with_map_on_stalk, map_one]
  have hn : w.norm 1 = 1 := by
    have hm := ((hPL F).1 w 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hPL F).1 w 1 1).2.2.2.1.1 h)
    rw [mul_one] at hm
    exact (mul_left_cancel₀ h0 (by rw [mul_one, ← hm])).symm
  simp only [zero_valuation_ideal_sheaf_valuation_properties, Pi.zero_apply, boolean_component_weight, hn, ciSup_const, Real.log_one, add_zero, abs_zero]
  exact Real.log_nonneg ((hPL F).2.1 w N N).1

end ideal_sheaf_valuation_properties

open ideal_sheaf_valuation_properties in
theorem implication_a_e_to_f_trivial : ideal_sheaf_valuation_properties := by
  intro hPL hCE h_cvx_f_in_m0 k _ _ V K A p Y c hK hA hY r ε hε
  obtain ⟨Z, morphism_evaluation_at_points, log_bound_2⟩ := h_cvx_f_in_m0 k V K A p Y (fun _ => ⊤) c hK hA hY r ε hε
  refine ⟨Z, morphism_evaluation_at_points, fun def_index_map lambda_slope box_nat h_main_goal inverse_in_a_prime h_extra_bound_2 => ?_⟩
  obtain ⟨C, hC⟩ := log_bound_2 def_index_map lambda_slope box_nat (fun _ => zero_valuation_ideal_sheaf_valuation_properties) h_main_goal inverse_in_a_prime h_extra_bound_2 fun _ => ideal_sheaf_is_closed_under_extension hPL hCE
  refine ⟨C, fun F _ _ _ hr P hP T j => ?_⟩
  simpa [zero_valuation_ideal_sheaf_valuation_properties] using hC F hr P hP T j

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
