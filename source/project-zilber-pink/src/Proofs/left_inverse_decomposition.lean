import Proofs.bounded_approximation
import Proofs.growth_function_iteration
import Proofs.good_pair_lie_realization

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_approximation_properties_2.inverse_square_sum_bounds
open almost_complex_lattice_automorphic Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
variable {F : ℕ → ℕ} (g : fast_growing_structure F) (lin : basis_existence_decomposition.bounded_coefficient_growth F)
include g lin

theorem main_result {σ : Type} [Fintype σ] {n R : ℕ} (b : growth_param_conditions R) (c : Fintype.card σ ≤ R) (l : n ≤ R) {M : Matrix σ (Fin n) ℚ} (a : basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds R M)
    {W : nat_le_mul_class n} (w : basis_existence_decomposition.bounded_sum_inductive R W) (i : ∀ x ∈ W, M *ᵥ x = 0 → x = 0) :
    ∃ B : Matrix (Fin n) σ ℚ, basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds (F (F R)) B ∧ ∀ x ∈ W, B *ᵥ M *ᵥ x = x := by
  classical
  obtain ⟨f, hf⟩ := (M.mulVecLin.comp W.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x u => Subtype.ext (i x x.2 u))
  have k : ∀ (y : σ → ℚ) (x : vec_2 n ℚ) (r : ℚ), ((fun p => ((M *ᵥ x) p : ℂ)) ⬝ᵥ fun p => (y p : ℂ)) = r ↔ y ⬝ᵥ M *ᵥ x = r := fun y x r => by
    rw [dotProduct_comm y]
    simp only [dotProduct]
    norm_cast
  choose y e s using fun j => (lin (F R) σ {x // x ∈ W ∧ basis_existence_decomposition.vector_weight_support R x} (of fun x p => ((M *ᵥ x.1) p : ℂ)) (fun x => (x.1 j : ℂ)) ⊥ (basis_existence_decomposition.f_preserves_bound g b)
    (c.trans (basis_existence_decomposition.r_le_f_r g R)) (fun x p => basis_existence_decomposition.algebraic_element_preserved_forward (Rat.castHom ℂ) (basis_existence_decomposition.matrix_vec_mult_preserves_integer_entries g b ((Fintype.card_fin n).trans_le l) a x.2.2 p))
    fun x => basis_existence_decomposition.algebraic_element_preserved_forward (Rat.castHom ℂ) (x.2.2.mono (basis_existence_decomposition.r_le_f_r g R) j)).2 (LinearMap.toMatrix' (W.subtype.comp f) j) (funext fun x =>
      (k _ _ _).2 (congrFun ((LinearMap.toMatrix'_mulVec _ _).trans (congrArg Subtype.val (LinearMap.congr_fun hf ⟨x.1, x.2.1⟩))) j))
  exact ⟨of y, s, fun x m => LinearMap.eqOn_span (f := (of y).mulVecLin.comp M.mulVecLin) (g := .id)
    (fun x u => funext fun j => (k _ _ _).1 (congrFun (e j) ⟨x, u⟩)) (w m)⟩

theorem pair_shift (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : almost_complex_lattice_automorphic.F.galois_gl_finite_fiber) (field_descent_valuation_3 : almost_complex_lattice_automorphic.F.field_descent_valuation) (sp : step_2_commutator_property) (on : automorphic_forms_lie_algebra.local_trivialization_exists) (dec : basis_existence_decomposition.decomposition_conjecture F) (transfer_of_property_G : basis_existence_decomposition.extension_without_nonempty_condition F) (at_5 : basis_existence_decomposition.separable_element F) :
    decomposition_existence_statement (iterate_99 F) := fun D R s => by
  classical
  obtain ⟨m, basis_product, H, π, _, d1, -, d2⟩ := dec D R s
  let p := fun j => ∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure (H j).L (H j).y₀ g m)
  choose E ι _ _ e1 e2 g_inverse_lipschitz eventually_property_c_at_top using fun j : {j // ¬ p j} => transfer_of_property_G (H j) _ (d1 j).1 (d1 j).2.1 j.2
  obtain ⟨⟨V, v1, v2, v3⟩, -⟩ := sp D
  have hm := fun j => (d1 j).2.2.2.2.1
  have c : Fintype.card {j // ¬ p j} ≤ R := (Fintype.card_subtype_le _).trans ((Fintype.card_fin m).trans_le (basis_product.trans s.2.1.1))
  have a : ∀ j, basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds (F^[3] R) (ι j * π j) := fun j => basis_existence_decomposition.strong_pred_mul_left g (basis_existence_decomposition.iterate_preserves_bound g s.1 2) ((Fintype.card_fin _).trans_le
    ((d1 j).1.2.1.1.trans (basis_existence_decomposition.up g R 1 2))) (eventually_property_c_at_top j) (basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.mono (basis_existence_decomposition.up g R 1 2) (d1 j).2.2.1)
  obtain ⟨B, bound_iterated, k_leq_R_bound⟩ := main_result g lin (σ := Σ j, Fin (E j).n) (basis_existence_decomposition.iterate_preserves_bound g s.1 3) (Fintype.card_sigma.trans_le ((Finset.sum_le_card_nsmul _ _
    (F^[2] R) fun j _ => (Fintype.card_fin _).trans_le ((e1 j).2.2.elim fun _ h => h.1.1.2.1.1)).trans ((tower_exp_and_integral_bounds.matrix_mul_span_mem (c.trans (basis_existence_decomposition.up g R 0 2))
      le_rfl).trans (basis_existence_decomposition.iterate_le_f_r g (basis_existence_decomposition.iterate_preserves_bound g s.1 2) (k := 1))))) (s.2.1.1.trans (basis_existence_decomposition.up g R 0 3)) (M := of fun q => (ι q.1 * π q.1) q.2) (fun q => a q.1 q.2)
    (W := V ⊓ ⨅ j : {j // p j}, LinearMap.ker (π j).mulVecLin) (basis_existence_decomposition.bounded_sum_inductive.mono (basis_existence_decomposition.up g R 1 3) ((at_5 D R _ ⊥ ⟨s.1, s.2.1⟩).2.1 fun x y u => ⟨by
      obtain ⟨v, h, w, k, rfl⟩ := Submodule.mem_sup.1 (v1.sup_eq_top.ge (Submodule.mem_top (x := x)))
      rw [ad_additive_adjoint_structure_constants, add_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie w, mem_iff_ad_zero.1 k y u.1, neg_zero, add_zero]
      exact (v3 _ (mem_connectedComponentIn D.mem)).1.1.2.1 v h y u.1, (Submodule.mem_iInf _).2 fun j => show π j *ᵥ _ = 0 by
        rw [mulVec_mulVec, (hm j).1, ← mulVec_mulVec, show π j *ᵥ y = 0 from (Submodule.mem_iInf _).1 u.2 j, mulVec_zero]⟩))
    fun a h u => v1.disjoint.le_bot ⟨h.1, (v2 _).2 (d2 a fun j => (em (p j)).elim (fun c => (Submodule.mem_iInf _).1 h.2 ⟨j, c⟩) fun c =>
      (Submodule.finrank_eq_zero.1 (Nat.add_eq_left.1 ((ι ⟨j, c⟩).mulVecLin.finrank_range_add_finrank_ker.trans
        ((finrank_fin_fun ℚ).trans (g_inverse_lipschitz ⟨j, c⟩).2.1.symm)))).le ((mulVec_mulVec a (ι ⟨j, c⟩) (π j)).trans
          (funext fun i => congrFun u ⟨⟨j, c⟩, i⟩)))⟩
  refine ⟨_, inferInstance, E, fun j => ι j * π j, fun j => of fun i l => B i ⟨j, l⟩, c.trans (basis_existence_decomposition.up g R 0 99), fun j =>
    ⟨hom_compose (hm j) ⟨(g_inverse_lipschitz j).2.2.1, (g_inverse_lipschitz j).2.2.2.1⟩, (e2 j).mono (basis_existence_decomposition.up g R 2 99), (a j).mono (basis_existence_decomposition.up g R 3 99), fun i l => bound_iterated.mono (basis_existence_decomposition.up g R 5 99) i ⟨j, l⟩, _,
      (e1 j).mono (basis_existence_decomposition.up g R 2 99), fun a => ⟨_, mulVec_mulVec a (ι j) (π j)⟩⟩, fun U y ex basis_product a u => Eq.trans (funext fun i =>
        (Finset.sum_apply _ _ _).trans (Fintype.sum_sigma fun q : Σ j, Fin (E j).n => B i q * ((ι q.1 * π q.1) *ᵥ a) q.2).symm)
      (k_leq_R_bound a ⟨(v3 y ex.1.1.1).2.2 U ex.1 u, (Submodule.mem_iInf _).2 fun j => (cone_element_scaling_dichotomy le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 sp (hm j) basis_product).resolve_left (fun i => ?_) a u⟩)⟩
  obtain ⟨_, _, ⟨c⟩⟩ := j.2
  have w := hom_implies_morphism_data (U := U) (hm j) ex.1.1.1
  exact (char_of.1 ex).2.2 U le_rfl basis_product.1.2 ex.1 (w.signed_sup_helper (U' := ⊤) i (fun _ _ => trivial) (top_morphism_data_lie_rep on c w.1))

end fast_growing_bounds_algebraic.bounded_approximation_properties_2.inverse_square_sum_bounds
