import Proofs.growth_function_iteration
import Proofs.triangular_det_localization

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.bounded_pseudoinverse_matrix_approx
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix tower_exp_and_integral_bounds IntermediateField Module
open almost_complex_lattice_automorphic.Top.U hiding theta_function_properties_trace_identities_and_valuation_bounds
open almost_complex_lattice_automorphic.W (integrality_conditions_main irreducibility_and_nonzero)
variable {F G : Sc} {R n m : ℕ} {D H : data_bundle_almost_complex_lattice_automorphic}

theorem map_submodule_by_linear {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix (Fin n) (Fin m) A) (x) : f ∘ (M *ᵥ x) = M.map f *ᵥ (f ∘ x) :=
  funext (f.map_mulVec M x)
theorem relation_B_unique (li : bounded_coefficient_growth F) (b : growth_param_conditions R) (l : m ≤ R) {M : Matrix (Fin n) (Fin m) ℚ} (i : Function.Injective M.mulVec) (s : theta_function_properties_trace_identities_and_valuation_bounds R M) {x}
    (t : vector_weight_support R (M *ᵥ x)) : vector_weight_support (F R) x := by
  obtain ⟨y, e, q⟩ := (li R _ _ _ _ ⊥ b ((Fintype.card_fin m).trans_le l) (s.map (Rat.castHom ℂ))
    fun j => algebraic_element_preserved_forward (Rat.castHom ℂ) (t j)).2 x (map_submodule_by_linear (Rat.castHom ℂ) M x).symm
  exact i ((Rat.castHom ℂ).injective.comp_left ((map_submodule_by_linear (Rat.castHom ℂ) M y).trans e)) ▸ q
theorem double_dual_matrix_property (g : fast_growing_structure F) {L : structure_alt_jac n} (s : bounded_by_s_class R L) : theta_function_properties_trace_identities_and_valuation_bounds (F (F R)) (transpose_relation L ℚ) := fun i j => by
  have c := (Finset.card_fin n).trans_le s.2.1
  have := height_finset_sum_basis_existence_decomposition g (f_preserves_bound g s.1) (c.trans (r_le_f_r g R)) fun x _ => height_dot_product (K := ℚ) g s.1 c (fun y => alpha_k_is_integer (s.2.2 i x y) (k_leq_R_bound s.1))
    fun y => alpha_k_is_integer (s.2.2 j y x) (k_leq_R_bound s.1)
  simpa [transpose_relation, trace, mul_apply] using this
theorem rank_in_subset {ι : Matrix (Fin n) (Fin m) ℚ} (i : LinearMap.ker ι.mulVecLin = ⊥) : ι.rank = m := by
  have := ι.mulVecLin.finrank_range_add_finrank_ker
  rwa [i, finrank_bot, finrank_fin_fun] at this

end fast_growing_bounds_algebraic.basis_existence_decomposition.bounded_pseudoinverse_matrix_approx
