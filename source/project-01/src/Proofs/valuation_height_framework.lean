import Proofs.valuation_height_framework_3
import Proofs.integral_dvr_criterion
import Proofs.derivation_valuation_bound_2

set_option autoImplicit false
noncomputable section
namespace valuation_height_framework
open IntermediateField E291425 reduction_valuation_roth derivation_approximation_framework GT Set
open Classical in
def sigma_fst_U (Ω : Type) {R ι : Type} [Field Ω] [Field R] [Algebra Ω R] (J : Set ι) (x : ι → R) : valuation_function_type Ω R := fun _ _ _ _ e O => if ∀ i, exists_nonvanishing_homogeneous J O.valuation (e i ∘ x) then 1 else 0
def universal_property_holds_for_all_ab (q : ∀ (Ω R ι : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι], Set ι → (ι → R) → Prop) : Prop :=
  for_all_char_zero_fields fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → derivation_system_property Ω J x → q Ω R ι J x
def derivation_equivalence_property : Prop := universal_quantifier_wrapper_height_bounds fun Ω R _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), ∀ m > 0, ∀ g, cone_bound_implication_chain D J x m ![1] g ↔ type_g D (sigma_fst_U Ω J x).one_2 m (fun _ => 1) g
def derivation_vanishing_property_valuation_height_framework : Prop := universal_property_holds_for_all_ab fun Ω R _ _ _ _ _ J x => ∀ n y (D : Fin n → Derivation Ω R R), represents y D → abelian_module_periodicity_structure D (sigma_fst_U Ω J x).one_2
def valuation_bounded_approximation_property : Prop := universal_quantifier_wrapper_height_bounds fun Ω R _ _ _ n _ D => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → ∀ m > 0, ∀ g, type_g D (sigma_fst_U Ω J x).one_2 m (fun _ => 1) g → uniform_derivation_bound D m g →
  ∃ (U : Finset (Fin n → R)) (T : Finset Ω), ∀ O : ValuationSubring R, ∃ u ∈ U, O.valuation g ≤ derivation_approximation_framework.ht (fun c : T => algebraMap Ω R c) O * O.valuation (normalized_jacobian_ratio D u) ^ m ∧
    ((∀ c ∈ T, algebraMap Ω R c ∈ O) → exists_nonvanishing_homogeneous J O.valuation x → ∀ j, O.valuation (u j) = 1)
def transcendence_basis_derivation_transfer : Prop := universal_property_holds_for_all_ab fun Ω R _ _ _ _ _ J x => ∀ [Algebra special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q Ω] [Algebra special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q R] [IsScalarTower special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q Ω R] q (t : Fin q → Ω) n y (D : Fin n → Derivation Ω R R),
  field_extension_finitely_generated special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q Ω → IsTranscendenceBasis special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q t → represents y D → algebraic_elements_in_bottom Ω R → graded_system special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q (sigma_fst_U Ω J x) t y D
def specialization_descent_property : Prop := universal_property_holds_for_all_ab fun Ω R ι _ _ _ _ J x => ∀ [Algebra special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q Ω], algebraic_elements_in_bottom Ω R → ∀ S : Finset Ω, ∃ (Ω₀ R₀ : Type) (_ : Field Ω₀) (_ : Field R₀) (_ : Algebra special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q Ω₀)
  (_ : Algebra Ω₀ Ω) (_ : Algebra Ω₀ R₀) (_ : Algebra Ω₀ R) (_ : IsScalarTower special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q Ω₀ Ω) (_ : IsScalarTower Ω₀ Ω R) (j : R₀ →ₐ[Ω₀] R) (x₀ : ι → R₀),
    field_extension_finitely_generated special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q Ω₀ ∧ (S : Set Ω) ⊆ range (algebraMap Ω₀ Ω) ∧ independent_pair_structure Ω j ∧ algebraic_elements_in_bottom Ω₀ R₀ ∧ j ∘ x₀ = x ∧ derivation_system_property Ω₀ J x₀
def valuation_inequality_transfer_property : Prop := universal_property_holds_for_all_ab fun Ω R _ _ _ _ _ J x => Nonempty (special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q →+* Ω) → algebraic_elements_in_bottom Ω R → ∀ S : Finset Ω, ∃ (r : ℕ) (ψ : Fin r → R) (m c : ℕ) (T : Finset Ω), psi_conditions Ω ψ ∧
  ∀ (Λ L : Type) [Fintype Λ] [Field L] [Algebra Ω L] (e : Λ × Fin r → R →ₐ[Ω] L), good_reduction_existence e → alg_closed_field_property fun F M _ _ _ => ∀ α : L →+* M, (∃ s ∈ S, Transcendental F (α (algebraMap Ω L s))) →
    (∀ v : surjective_valuation_structure F M, (∀ s ∈ S, v.valuation_bound_by_exp (α (algebraMap Ω L s)) 0) → ∀ i, exists_nonvanishing_homogeneous J v.val (α ∘ e i ∘ x)) → ∃ g ≠ (0 : M), ∀ (π : Equiv.Perm (Λ × Fin r)) (v : surjective_valuation_structure F M),
      v.valuation_bound_by_exp (g * α (single_element ψ (e ∘ π))) (m * v.derivation_from_valuation (shift_deriv F M) + c * ∑ t ∈ T, min (v.to_fin_conversion (α (algebraMap Ω L t))) 0)
def valuation_rank_monotonicity : Prop := alg_closed_field_property fun k E _ _ _ => alg_closed_field_property fun F M _ _ _ => ∀ j : E →+* M, (∀ c, j (algebraMap k E c) ∈ range (algebraMap F M)) → adjoin F (range j) = ⊤ →
  linear_independence_genus_bound F M ≤ linear_independence_genus_bound k E ∧ ∀ a, degree_2 F (j a) ≤ degree_2 k a
def extension_rank_statement : Prop := for_all_char_zero_fields fun k Ω _ _ _ => IsAlgClosed k → field_extension_finitely_generated k Ω → ∃ (q : ℕ) (t : Fin q → Ω) (N : Fin q → Set Ω), (⋂ i, N i) ⊆ range (algebraMap k Ω) ∧ ∀ i,
  ∃ (F E : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F) (_ : Field E) (_ : Algebra F E) (_ : transcendental_extension_class_derivation_conductor_valuation F E) (_ : Algebra Ω E),
    Transcendental F (algebraMap Ω E (t i)) ∧ range (algebraMap k Ω) ⊆ N i ∧ N i = algebraMap Ω E ⁻¹' range (algebraMap F E)
def step_case {k E ι : Type} [Field k] [Field E] [Algebra k E] [Fintype ι] (U : Submodule k E) (J : Set ι) (y : ι → E) : Prop :=
  ∀ i, ∃ a : ι → E, (∀ j, a j ∈ U ∧ (j ∉ J → a j = 0)) ∧ y i = ∑ j, a j * y j
def integral_dependence_property_height_bound_dynamical_systems : Prop := alg_closed_field_property fun k E _ _ _ => ∀ (Y : Finset E) (C : ℕ), (∃ t ∈ Y, Transcendental k t) → ∃ U : Submodule k E, U.FG ∧ (∀ a ∈ U, IsIntegral (Algebra.adjoin k (Y : Set E)) a) ∧
  (∀ w, degree_2 k w ≤ C → ratio_in_submodule U w) ∧ ∀ (ι : Type) [Fintype ι] (J : Set ι) (y : ι → E), E291425.ht k y ≤ C → (∃ j ∈ J, y j ≠ 0) →
    (∀ v : surjective_valuation_structure k E, (∀ t ∈ Y, v.valuation_bound_by_exp t 0) → exists_nonvanishing_homogeneous J v.val y) → step_case U J y
def submodule_transfer_across_embeddings : Prop := alg_closed_field_property fun k E _ _ _ => ∀ (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] [Algebra Ω E] (Y : Finset L) (U : Submodule k E) (p : Finset L → L → E),
  adjoin Ω (Y : Set L) = ⊤ → U.FG → (∀ G, valuation_ring_structure Ω G (p G) ∧ ∀ y ∈ Y, ratio_in_submodule U (p G y)) → ∃ (F M : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F) (_ : Field M) (_ : Algebra F M)
    (_ : transcendental_extension_class_derivation_conductor_valuation F M) (j : E →+* M) (α : L →+* M), j ⁻¹' range (algebraMap F M) = range (algebraMap k E) ∧ adjoin F (range j) = ⊤ ∧ (∀ c, α (algebraMap Ω L c) = j (algebraMap Ω E c)) ∧
      (∀ a, α a ∈ range (algebraMap F M) → ∃ G, p G a ∈ range (algebraMap k E)) ∧
      ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → L), (∀ G, step_case U J (p G ∘ x)) → step_case (Submodule.span F (j '' U)) J (α ∘ x)
def eval_separating_set (Ω : Type) {R κ : Type} [Field Ω] [Field R] [Algebra Ω R] (y : κ → R) (Q : (κ → Ω) → Prop) : Prop := ∀ G : Finset R, ∃ p : R → Ω, valuation_ring_structure Ω G p ∧ Q (p ∘ y)
def direct_sum_decomposition_property : Prop := holds_for_all_fields fun Ω R L I _ _ _ _ _ _ _ e => ∀ (κ : Type) [Fintype κ] (y : κ → R) Q, eval_separating_set Ω y Q → ∀ (G' : Finset L) (z : I), ∃ (q : I → R → Ω) (G : Finset R),
  (∀ i, Q (q i ∘ y)) ∧ ∀ p, valuation_ring_structure Ω G p → ∃ p' : L → Ω, valuation_ring_structure Ω G' p' ∧ ∀ i n, p' (e i (y n)) = Function.update q z p i (y n)
def ratio_polynomial_range_property (k Ω : Type) {R ι : Type} [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] (x : ι → R) (Q : (ι → Ω) → Prop) : Prop :=
  ∃ (r : ℕ) (ψ : Fin r → R), psi_conditions Ω ψ ∧ universal_embedding_property k Ω R (Fin 4 × Fin r) fun L _ _ _ _ e => ∀ π : Equiv.Perm (Fin 4 × Fin r), ∃ G : Finset L,
    ∀ p : L → Ω, valuation_ring_structure Ω G p → (∀ i, Q (p ∘ e i ∘ x)) → p (single_element ψ (e ∘ π) / single_element ψ e) ∈ range (algebraMap k Ω)
def integral_closure_ratio_property : Prop := entropy_method_data fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → field_extension_finitely_generated k Ω → algebraic_elements_in_bottom Ω R → ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω),
  (∃ j ∈ J, x j ≠ 0) → derivation_system_property Ω J x → ratio_polynomial_range_property k Ω x (Integral k b J)
def intermediate_field_existence_property : Prop := entropy_method_data fun k Ω R _ _ _ _ _ _ => field_extension_finitely_generated Ω R → ∀ (ι : Type) [Fintype ι] (x : ι → R) Q, eval_separating_set Ω x Q → algebraic_elements_in_bottom Ω R ∧ (ratio_polynomial_range_property k Ω x Q → ∃ K : IntermediateField k R,
  K.FG ∧ independent_pair_structure Ω K.val ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, valuation_ring_structure Ω G p → Q (p ∘ x) → p a ∈ range (algebraMap k Ω))
theorem main_result_combination_valuation_height_framework (neg_twice_imag_part : integral_closure_ratio_property) (const_nat_is_pred : intermediate_field_existence_property) : irreducibility_height_bounds := fun k Ω R _ _ _ _ _ _ _ _ c f ι β _ _ J x b h l d => by
  obtain ⟨g, H⟩ := const_nat_is_pred k Ω R (let ⟨_, _, _, _, _, a, _⟩ := l; a.1) ι x _ d
  obtain ⟨K, a, e, q⟩ := H (neg_twice_imag_part k Ω R c f g ι β J x b h l)
  exact ⟨K, a, by simpa using e.1, e.2, q⟩
end valuation_height_framework
