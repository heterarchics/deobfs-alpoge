import Proofs.diophantine_approximation_data
import Proofs.valuation_approximation_2
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.approximation_germ_main.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield torus_embedding_data)
open scoped Classical
theorem germ_eventually_eq_representative {X : Type} {a : Germ germ_filter X} {f : ℕ → X} (h : a = f) : ∀ᶠ n in germ_filter, germ_rep a n = f n := h ▸ germ_rep_agrees_ae f
theorem germ_set_ncard_eq {X : Type} [Nonempty X] {T : ℕ → Finset X} {e : ℕ} (h : ∀ᶠ n in germ_filter, (T n).card = e) :
    {x : Germ germ_filter X | ∀ᶠ n in germ_filter, germ_rep x n ∈ T n}.ncard = e := by
  obtain ⟨g, hg⟩ := (h.mono fun n h => show ∃ g : Fin e → X, g.Injective ∧ ∀ x, x ∈ T n ↔ ∃ i, x = g i from
    ⟨fun i => ((T n).equivFinOfCardEq h).symm i, Subtype.val_injective.comp (Equiv.injective _),
      fun x => ⟨fun m => ⟨(T n).equivFinOfCardEq h ⟨x, m⟩, by simp⟩, fun ⟨_, y⟩ => y ▸ Subtype.property _⟩⟩).choice
  have : {x : Germ germ_filter X | ∀ᶠ n in germ_filter, germ_rep x n ∈ T n} = Set.range fun i => ((fun n => g n i : ℕ → X) : Germ germ_filter X) := by
    ext x
    refine (eventually_congr (hg.mono fun n a => a.2 _)).trans (Ultrafilter.eventually_exists_iff.trans
      (exists_congr fun i => ?_))
    exact ⟨fun a => ((germ_rep_coe_eq_id x).symm.trans (Germ.coe_eq.2 a)).symm, fun a => germ_eventually_eq_representative a.symm⟩
  rw [this, Set.ncard_range_of_injective fun i j k => ((Germ.coe_eq.1 k).and hg).exists.elim fun n a => a.2.1 a.1]
  simp
theorem coeff_scalar_action_smul {x y : Fin 3 → Q} : (∃ c : Q, x = c • y) ↔ ∀ᶠ n in germ_filter, ∃ c : dual_algebraic_closure_Q, to_int_finsupp n x = c • to_int_finsupp n y := by
  refine ⟨fun ⟨c, e⟩ => (eventually_all.2 fun i => germ_mul_eventually_mul c (y i)).mono fun n h => ⟨germ_rep c n, e ▸ funext h⟩, fun h => ?_⟩
  obtain ⟨c, h⟩ := h.choice
  refine ⟨(c : Germ germ_filter dual_algebraic_closure_Q), funext fun i => germ_eq_iff_ae_rep_eq.2 ?_⟩
  filter_upwards [h, germ_mul_eventually_mul (c : Germ germ_filter dual_algebraic_closure_Q) (y i), germ_rep_agrees_ae c] with n a b d
  exact (congrFun a i).trans (b.trans (congrArg (· * _) d)).symm
theorem resultant_of_homogeneous_pair {κ : Type} [Field κ] {A B : hermitian_complex_structure κ 2} {d : ℕ} (a : A.IsHomogeneous d) (b : B.IsHomogeneous d) : adjugate_matrix_from_b A B ∈ cross_ratio_field κ := by
  have x0 : algebraMap (hermitian_complex_structure κ 2) (dual_basis_structure_galois_valuation_descent κ) (X 0) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero 0)
  have k : ∀ A : hermitian_complex_structure κ 2, A.IsHomogeneous d → ∃ y ∈ cross_ratio_field κ, algebraMap _ (dual_basis_structure_galois_valuation_descent κ) A = algebraMap (hermitian_complex_structure κ 2) _ (X 0) ^ d * y :=
    fun A h => ⟨aeval (fun i => adjugate_matrix_from_b (X i) (X 0)) A, Algebra.adjoin_le (S := (cross_ratio_field κ).toSubalgebra) (Set.range_subset_iff.2
      fun i => IntermediateField.subset_adjoin _ _ ⟨(i, 0), rfl⟩) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨A, rfl⟩),
      (DFunLike.congr_fun (aeval_unique (IsScalarTower.toAlgHom κ _ (dual_basis_structure_galois_valuation_descent κ))) A).trans ((congrArg (aeval · A)
        (funext fun i => (mul_div_cancel₀ _ x0).symm)).trans (E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 h _ _))⟩
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := k A a
  obtain ⟨z, term_one_x, total_scale⟩ := k B b
  rw [adjugate_matrix_from_b, y2, total_scale, mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  exact div_mem parameter_y_at_least_one term_one_x
theorem root_element {κ W : Type} [Field κ] [Field W] (Θ : hermitian_complex_structure κ 2 →+* W) (h : ∀ A d, A.IsHomogeneous d → Θ A = 0 → A = 0) :
    ∃ θ : dual_basis_structure_galois_valuation_descent κ →+* RatFunc W, ∀ A B d, A.IsHomogeneous d → B.IsHomogeneous d → θ (adjugate_matrix_from_b A B) = RatFunc.C (Θ A / Θ B) := by
  obtain ⟨g, g1, g2⟩ : ∃ g : hermitian_complex_structure κ 2 →+* RatFunc W, Function.Injective g ∧ ∀ A d, A.IsHomogeneous d →
      g A = RatFunc.C (Θ A) * RatFunc.X ^ d := by
    refine ⟨(algebraMap _ _).comp ((Polynomial.mapRingHom Θ).comp E291425.grading_algebra_map.toRingHom), (IsFractionRing.injective _ _).comp
      ((injective_iff_map_eq_zero _).2 fun A z => ?_), fun A d a => by simp [E291425.grading_map_homogeneous_formula a]⟩
    rw [← sum_homogeneousComponent A]
    exact Finset.sum_eq_zero fun d _ => h _ d (homogeneousComponent_isHomogeneous _ _) (by
      simpa [E291425.grading_map_coeff_equals_homogeneous_component] using congrArg (·.coeff d) z)
  refine ⟨IsFractionRing.lift g1, fun A B d a b => ?_⟩
  rw [adjugate_matrix_from_b, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, g2 A d a, g2 B d b,
    mul_div_mul_right _ _ (pow_ne_zero _ RatFunc.X_ne_zero), map_div₀]
theorem algebra_map_eq_coeff_one {κ : Type} [Field κ] (c : κ) : algebraMap κ (dual_basis_structure_galois_valuation_descent κ) c = adjugate_matrix_from_b (C c) 1 := by rw [adjugate_matrix_from_b, map_one, div_one]; rfl

end height_chain_conjectures.approximation_germ_main.U
