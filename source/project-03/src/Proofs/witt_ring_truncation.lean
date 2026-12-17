module
public import Proofs.core_extension_construction
public import Proofs.witt_vector_coefficients_3
public import Proofs.weight_ring_hom_compat
public import Proofs.reduced_valuation_twist
public import Proofs.filtration_product_bound

@[expose] public section

noncomputable section

open entropy_decomposition_determinant valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module bounded_height_framework.linear_recurrence_and_polynomial_bounds.witt_vector_length_two
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

def witt_vector_ring_hom.wit_ring_trunc_comp (x : witt_vector_ring_hom p A) : A →+* witt_vector_length_two p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := trunc.comp x

theorem witt_vector_ring_hom.wit_ring_trunc_comp_eq (x : witt_vector_ring_hom p A) : witt_coeff_zero_ring_hom.comp x.wit_ring_trunc_comp = x.reduce_element := by
  ext a
  simp [witt_vector_ring_hom.wit_ring_trunc_comp, witt_vector_ring_hom.reduce_element, WittVector.constantCoeff_apply]

theorem wit_ring_lift_exists (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :
    ∃ g : A →+* witt_vector_length_two p (witt_vector_product_type p A), (∀ a, witt_coeff_zero_ring_hom (g a) = ghost_var_zero p a) ∧
      (∀ a, witt_coeff_one (g a) = ghost_var_one p a) ∧
      ∀ x : witt_vector_ring_hom p A, (map_data (Pi.evalRingHom (fun _ => probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x)).comp g = x.wit_ring_trunc_comp := by
  let ev : witt_vector_ring_hom p A → witt_vector_length_two p (witt_vector_product_type p A) →+* witt_vector_length_two p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
    fun x => map_data (Pi.evalRingHom (fun _ => probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x)
  have key : ∀ u v : witt_vector_length_two p (witt_vector_product_type p A), (∀ x, ev x u = ev x v) → u = v := by
    intro u v h
    refine trunc_inj (funext fun x => ?_) (funext fun x => ?_)
    · simpa [ev] using congrArg witt_coeff_zero_ring_hom (h x)
    · simpa [ev] using congrArg witt_coeff_one (h x)
  let f : A → witt_vector_length_two p (witt_vector_product_type p A) := fun a => truncated_witt_vector_mk (ghost_var_zero p a) (ghost_var_one p a)
  have hf : ∀ x a, ev x (f a) = trunc (x a) := fun x a =>
    trunc_inj (by simp [ev, f]) (by simp [ev, f, ghost_var_one])
  refine ⟨{ toFun := f
            map_one' := key _ _ fun x => by rw [hf, map_one, map_one, map_one]
            map_mul' := fun a b => key _ _ fun x => by rw [hf, map_mul, map_mul, map_mul, hf, hf]
            map_zero' := key _ _ fun x => by rw [hf, map_zero, map_zero, map_zero]
            map_add' := fun a b => key _ _ fun x => by rw [hf, map_add, map_add, map_add, hf, hf] },
    fun a => by simp [f], fun a => by simp [f], fun x => RingHom.ext fun a => hf x a⟩

structure core_data_structure (b : coefficient_data s A) (x : witt_vector_ring_hom p A) : Type 1 where
  to_multilinear_map : core_extension_data (b.pair_data_map x.reduce_element).core
  B : Type
  [commRing : CommRing B]
  [algebra : Algebra (witt_vector_length_two p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) B]
  M : perfect_ring_data p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) to_multilinear_map.K B
  z : B
  shift_base_is_origin : M.pair_def = to_multilinear_map.ξ
  prime_indexed_map_coincides : M.red z = to_multilinear_map.υ
  good_triple : hyperbolic_graph_data.good_triple_structure (b.pair_data_map x.wit_ring_trunc_comp).core M z
  family : regular_lift_structure M (hyperbolic_graph_data.evaluated_polynomial_element (b.pair_data_map x.wit_ring_trunc_comp).core M.coord z)

attribute [instance] core_data_structure.commRing core_data_structure.algebra

variable {b : coefficient_data s A} {x : witt_vector_ring_hom p A}

private theorem core_of_trunc_eq_core_of_full (x : witt_vector_ring_hom p A) :
    hyperbolic_graph_data.reduce_polynomial_coefficients (b.pair_data_map x.wit_ring_trunc_comp).core = (b.pair_data_map x.reduce_element).core :=
  funext fun l => RingHom.congr_fun x.wit_ring_trunc_comp_eq (b.core l)

theorem coefficient_data.validity_conditions_ring_homomorphism_compatibility.core_data_nonempty (hb : b.validity_conditions_ring_homomorphism_compatibility) (hp : s.σ.degree_param_map_ring_hom_group < p) (x : witt_vector_ring_hom p A) :
    Nonempty (core_data_structure b x) := by
  obtain ⟨C⟩ := (hb.map x.reduce_element).core.core_extension_nonempty (char_p_implies (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hp)
  have hA : hyperbolic_graph_data.evaluation_consistency_structure (hyperbolic_graph_data.reduce_polynomial_coefficients (b.pair_data_map x.wit_ring_trunc_comp).core) C.ξ C.υ := by
    rw [core_of_trunc_eq_core_of_full]
    exact C.core_implies_main_property_map_ring_hom_group
  obtain ⟨B, _, _, M, z, hbase, h_main_bound_3, hw⟩ := (hb.map x.wit_ring_trunc_comp).core.core_implies_good_triple_exists hA
  obtain ⟨F⟩ := hw.regular_lift_exists
  exact ⟨{ to_multilinear_map := C, B := B, M := M, z := z, shift_base_is_origin := hbase, prime_indexed_map_coincides := h_main_bound_3, good_triple := hw, family := F }⟩

namespace core_data_structure

variable (C : core_data_structure b x)

abbrev core_K_indexed (i : fiber_index_type s.σ.g) : C.to_multilinear_map.K := (b.pair_data_map x.reduce_element).basis_element_eval C.to_multilinear_map i

def core_family_coeff (i j : fiber_index_type s.σ.g) (m : ℕ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := C.family.scaled_coord_function (C.core_K_indexed i ^ m * C.core_K_indexed j)

theorem core_power_in_ideal {i j : fiber_index_type s.σ.g} {m : ℕ} (h : i.1.1 * m + j.1.1 = p + 1) :
    C.core_K_indexed i ^ m * C.core_K_indexed j ∈ def_zsmul_submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C.to_multilinear_map.ξ (p + 1) := by
  have hm := filtration_prod_mul_closed (k := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (f := fun _ : Fin m => C.core_K_indexed i)
    (fun _ => (b.pair_data_map x.reduce_element).basis_element_in_module C.to_multilinear_map i) ((b.pair_data_map x.reduce_element).basis_element_in_module C.to_multilinear_map j)
  rwa [Fin.prod_const, h] at hm

omit C in
theorem core_of_trunc_eq_core_of_full_2 : hyperbolic_graph_data.reduce_polynomial_coefficients (b.pair_data_map x.wit_ring_trunc_comp).core = (b.pair_data_map x.reduce_element).core :=
  core_of_trunc_eq_core_of_full x

omit C in
theorem branch_of_trunc_eq_branch_of_full : hyperbolic_graph_data.reduce_polynomial_coefficients (b.pair_data_map x.wit_ring_trunc_comp).branch = (b.pair_data_map x.reduce_element).branch :=
  funext fun l => RingHom.congr_fun x.wit_ring_trunc_comp_eq (b.branch l)

theorem core_family_coeff_nonzero (hb : b.validity_conditions_ring_homomorphism_compatibility) (i : fiber_index_type s.σ.g) (w : valuation_subring_structure s.σ.g) {m : ℕ}
    (hp : i.1.1 * (m + 1) + 2 ≤ p) (h : i.1.1 * m + w.1 = p + 1) : ∃ a, C.core_family_coeff i ⟨w, a⟩ m ≠ 0 := by
  have hb' := hb.map x.reduce_element
  have hx := C.good_triple.coordinate_field_transcendental_separable
  have he := (b.pair_data_map x.reduce_element).basis_element_in_module C.to_multilinear_map i
  have hη := hb'.span_contains_submodule C.to_multilinear_map w
  rw [← C.shift_base_is_origin] at he hη
  exact (C.family.module_structure_instance_valuation_coord_lift hx C.good_triple.membership_in_span).nonvanishing_span_element hx
    ((b.pair_data_map x.reduce_element).degree_at_least_two C.to_multilinear_map) hp h he (hb'.basis_element_nonzero_ring_homomorphism_compatibility C.to_multilinear_map i) hη

end core_data_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
