import Proofs.transfer_structure_congruence
import Proofs.lie_algebra_ad_stability
import Proofs.orthogonality_matrix_construction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds
open Matrix almost_complex_lattice_automorphic.L
open NormedSpace (exp)
section
variable {n n' : ℕ} {V : Submodule ℝ (vec_2 n ℝ)} {A : sq_matrix n ℝ} {y : vec_2 n ℝ}
open scoped Matrix.Norms.Operator in
theorem ex_sum_to_prod (A : sq_matrix n ℝ) (y : vec_2 n ℝ) :
    HasSum (fun k : ℕ => ((k + 1).factorial : ℝ)⁻¹ • A ^ k *ᵥ A *ᵥ y) (exp A *ᵥ y - y) := by
  have := (hasSum_nat_add_iff' 1).2 ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map (mulVec.addMonoidHomLeft y)
    (continuous_id.matrix_mulVec continuous_const))
  simp [pow_succ, smul_mulVec, mulVec.addMonoidHomLeft] at this ⊢
  exact this
variable (h : ∀ v ∈ V, A *ᵥ v ∈ V) (e : A *ᵥ y ∈ V)
include h e
theorem power_in_span (k : ℕ) : A ^ k *ᵥ A *ᵥ y ∈ V := by
  induction k with
  | zero => rwa [pow_zero, one_mulVec]
  | succ k i => rw [pow_succ', ← mulVec_mulVec]; exact h _ i
theorem ex_maps_to_ball : exp A *ᵥ y - y ∈ V := V.closed_of_finiteDimensional.mem_of_tendsto (ex_sum_to_prod A y).tendsto_sum_nat
  (.of_forall fun _ => sum_mem fun k _ => V.smul_mem _ (power_in_span h e k))
theorem ex_base_change {α : Matrix (Fin n') (Fin n) ℝ} {A' : sq_matrix n' ℝ} {y' : vec_2 n' ℝ} (a : ∀ v ∈ V, α *ᵥ A *ᵥ v = A' *ᵥ α *ᵥ v)
    (b : α *ᵥ A *ᵥ y = A' *ᵥ y') : α *ᵥ (exp A *ᵥ y - y) = exp A' *ᵥ y' - y' := by
  have k : ∀ k : ℕ, α *ᵥ A ^ k *ᵥ A *ᵥ y = A' ^ k *ᵥ A' *ᵥ y' := fun k => by
    induction k with
    | zero => rwa [pow_zero, pow_zero, one_mulVec, one_mulVec]
    | succ k i => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, a _ (power_in_span h e k), i]
  refine ((ex_sum_to_prod A y).map α.mulVecLin (continuous_const.matrix_mulVec continuous_id)).unique ?_
  simpa only [Function.comp_def, mulVecLin_apply, mulVec_smul, k] using ex_sum_to_prod A' y'
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y Y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n}
theorem exists_exponential_coordinates {V : Submodule ℝ (vec_2 D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (hV : ∀ x ∈ V, ad D.L ℝ y *ᵥ x ∈ V)
    (a : x ∈ D.X) (m : x - y ∈ V) : ∃ Y ∈ V, eigenvector_equation D.L y Y ∧ x = exp (ad D.L ℝ Y) *ᵥ y := by
  have hp := X_mem_domain_of_L h
  rw [← on_X_is_X h, (complexify_cone_eq_image hp).1] at a
  obtain ⟨b, graded_alg_hom_iterated, rfl⟩ := a
  replace m := (ad_stability_submodule_membership hp graded_alg_hom_iterated s hV).1 m
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie hp) (graded_alg_hom_iterated.1.sym hp)
  obtain ⟨t, t1, o, k⟩ := spec hp graded_alg_hom_iterated.1 c
  replace k : b = lattice_reindexing_linear_maps D.L y (fun a : t => c.E a *ᵥ y) Subtype.val := k
  have := o.mem_open_map_mul hp Subtype.val (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := eigenvalue_positive_posdef (posDef_simultaneous_diagonalization_lie hp) graded_alg_hom_iterated.2 (a := 1 - a.1) (by
      rw [sub_mulVec, one_mulVec, c.spectral_idempotent_eigenvector, sub_smul, one_smul]) (t1 _ a.2).2
    rw [Real.exp_log (div_pos (add_pos one_pos (t1 _ a.2).1) this), mul_div_cancel₀ _ this.ne']
  rw [← k] at this
  refine ⟨_, sum_mem fun a _ => V.smul_mem _ ?_, weighted_sum_satisfies_condition_simultaneous_diagonalization_lie hp _, ((cayley_transform_equation graded_alg_hom_iterated).2 this).symm⟩
  have cm : c.E a * ad D.L ℝ b = ad D.L ℝ b * c.E a := by
    have := (Commute.all (fun x => by classical exact if x = a.1 then (1 : ℝ) else 0) id).map c.F
    rwa [c.id] at this
  have e1 : c.E a *ᵥ y ∈ V := by
    rw [← V.smul_mem_iff (t1 _ a.2).1.ne', ← c.spectral_idempotent_eigenvector, mulVec_mulVec, ← cm, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie]
    exact c.lift_matrix_invariance (s b m) _ _ (neg_mem (hV b m))
  refine V.smul_mem _ (s _ e1 _ ?_)
  rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem e1 (V.smul_mem _ (hV _ (hV _ e1)))
theorem ad_apply_stays_in_module (h : D.compatible_tau_lie U y) (m : Y ∈ real_span_lie U) : ad D.L ℝ Y *ᵥ y ∈ real_span_lie U := by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem (ad_real_span_closure h.2.2 Y m)
theorem exp_ad_stays_in_coset (h : D.compatible_tau_lie U y) (m : Y ∈ real_span_lie U) : exp (ad D.L ℝ Y) *ᵥ y ∈ D.shifted_set U y :=
  ⟨exp_ad_preserves_set Y h.1, ex_maps_to_ball (sub_implies_lie_sub h.2.1 Y m) (ad_apply_stays_in_module h m)⟩
theorem is_isogeny_relation_lifting : orbit_characterization_via_exponential := fun _ _ _ h _ => ⟨fun m => let ⟨Y, a, _, b⟩ := exists_exponential_coordinates h.1 (sub_implies_lie_sub h.2.1) (ad_real_span_closure h.2.2) m.1 m.2; ⟨Y, a, b⟩,
  fun ⟨_, a, b⟩ => b ▸ exp_ad_stays_in_coset h a⟩
theorem matrix_agree_on_module {n n' : ℕ} {U : nat_le_mul_class n} {A B : Matrix (Fin n') (Fin n) ℝ} (h : ∀ x ∈ U, A *ᵥ int_to_rat_coe x = B *ᵥ int_to_rat_coe x) :
    ∀ x ∈ real_span_lie U, A *ᵥ x = B *ᵥ x := (real_span_le_iff (W := LinearMap.eqLocus A.mulVecLin B.mulVecLin)).2 h
theorem agreement_and_evaluation_property_holds_valuation_bound_substitution : compatibility_of_orbit_translations := by
  intro D D' U α y y₁ ⟨h, h₁, r⟩ x m
  obtain ⟨Y, a, rfl⟩ := (is_isogeny_relation_lifting D U y h.1 x).1 m
  rw [ex_base_change (A' := ad D'.L ℝ (map_to_real_x α *ᵥ Y)) (y' := y₁) (sub_implies_lie_sub h.1.2.1 Y a) (ad_apply_stays_in_module h.1 a) (fun v c => ?_) ?_, add_sub_cancel]
  · exact exp_ad_preserves_set _ h₁
  · rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie (map_to_real_x α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    refine congrArg _ (matrix_agree_on_module (fun w d => ?_) Y a)
    rw [← mulVec_mulVec, ← mulVec_mulVec, coe_matrix_vecMul_commute, (r w d).2]
  · rw [mulVec_mulVec, mulVec_mulVec]
    refine matrix_agree_on_module (fun z c => ?_) v c
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie (map_to_real_x α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    refine congrArg _ (matrix_agree_on_module (fun w d => ?_) Y a)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_real_mulVec_coe, coe_matrix_vecMul_commute, coe_matrix_vecMul_commute, coe_matrix_vecMul_commute, ad_real_mulVec_coe, (r z c).1 w d]

end almost_complex_lattice_automorphic.transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds
