import Proofs.galois_stabilizer_arithmetic
import Proofs.linear_map_extension
import Proofs.standard_etale_chart

open galois_stabilizer_arithmetic axiom_bundle ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.finite_cover_structure

variable {K M : field_structure_def} {A B C : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g : ℕ} {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A}
variable {l : ℕ}

theorem tensor_product_factorization_galois_lattice_torsion {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n'} {N : ℕ} (h : structure_sigma_decomposition_and_lattice Ω Ω' φ N)
    (sym_implies : symmetric_positive_definite_imaginary Ω) (h_is_symm_3 : symmetric_positive_definite_imaginary Ω') : ∃ T : ι → V n → V n', (∀ i a, T i (replace_form a) = replace_form (φ i a)) ∧
      ∀ F, structure_differentiable_at_zero Ω' 1 F → structure_differentiable_at_zero Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w, (∀ i, sqrt_eight_lambda_eta 1 (replace_form (φ i w)) F = F) →
        sqrt_eight_lambda_eta 1 (replace_form w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => exists_continuous_linear_extension (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => embedding_dense_range_sigma_decomposition_and_lattice.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, sym_eq_inner_product]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨structure_differentiable_at_zero.prod_2 sym_implies (l := fun _ => 1) (fun _ => h_is_symm_3)
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => embedding_dense_range_sigma_decomposition_and_lattice.induction_on
      (p := fun x => affine_transform Ω' (T i x) = A i *ᵥ affine_transform Ω x) x
      (isClosed_eq (by unfold ring_automorphism_lifting.K.affine_transform cast_to_complex; fun_prop) (by unfold ring_automorphism_lifting.K.affine_transform cast_to_complex; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [ring_automorphism_lifting.K.sqrt_eight_lambda_eta, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end lattice_reindexing_linear_maps.finite_cover_structure

end
