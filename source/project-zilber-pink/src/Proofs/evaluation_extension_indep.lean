module
public import Proofs.norm_coverage_condition
public import Proofs.gluon_element_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem evaluation_independence_of_extension {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation) (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (hX : proper_analytic_action_data (fun o γ => X γ o)) (amf_construction : κ → ν)
    (hinj : Function.Injective amf_construction) (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ α, Λ.part (amf_construction α) = 0) (hft : ∀ α, K.weak_norm_condition (algebraic_closure_Q_in_C (amf_construction α)))
    (X₀ : ∀ α, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction α))) (h_x_nonneg : proper_analytic_action_data (fun o => ((fun γ => X γ o), fun α => X₀ α o))) :
    fin_sum_inclusion (w.field_map p (Λ.scaled_y0 X)) (w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (amf_construction α)) (K.weak_norm_gives_coverage hft) fun α => X (amf_construction α))) =
      fin_sum_inclusion (w.field_map p (Λ.scaled_y0 X)) (w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (amf_construction α)) (K.weak_norm_gives_coverage hft) X₀)) := by
  classical
  have card_le_bound : ∀ γ, proper_analytic_action_data (X γ) := (indep_pi_iff.1 hX).1
  let S := {γ : ν // γ ∉ Set.range amf_construction}
  let f : (∀ γ, uniform_ball w.D (algebraic_closure_Q_in_C γ)) → (∀ γ : S, uniform_ball w.D (algebraic_closure_Q_in_C γ.1)) × (∀ α, uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction α))) :=
    fun x => (fun γ => x γ.1, fun α => x (amf_construction α))
  have hcast : ∀ (b : ∀ α, uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction α))) (α α' : κ) (e : amf_construction α' = amf_construction α),
      cast (congrArg (fun γ => uniform_ball w.D (algebraic_closure_Q_in_C γ)) e) (b α') = b α := by
    intro b α α' e
    obtain rfl := hinj e
    rfl
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      funext γ
      by_cases h : γ ∈ Set.range amf_construction
      · obtain ⟨α, rfl⟩ := h
        exact congrFun (congrArg Prod.snd hxy) α
      · exact congrFun (congrArg Prod.fst hxy) ⟨γ, h⟩
    · rintro ⟨a', b⟩
      refine ⟨fun γ => if h : γ ∈ Set.range amf_construction then
          cast (congrArg (fun γ => uniform_ball w.D (algebraic_closure_Q_in_C γ)) h.choose_spec) (b h.choose) else a' ⟨γ, h⟩, ?_⟩
      refine Prod.ext (funext fun γ => ?_) (funext fun α => ?_)
      · simp only [f, dif_neg γ.2]
        rfl
      · have h : amf_construction α ∈ Set.range amf_construction := ⟨α, rfl⟩
        simp only [f, dif_pos h]
        exact hcast b α _ h.choose_spec
  let lift_upper_half_plane := Equiv.ofBijective f hf
  have hAB : proper_analytic_action_data (pair_height_add (fun o (γ : S) => X γ.1 o) (fun o α => X (amf_construction α) o)) :=
    independent_family_measure.equiv_preserves_valid_config hX lift_upper_half_plane
  let e2 := (lift_upper_half_plane.prodCongr (Equiv.refl (∀ α, uniform_ball w.D (algebraic_closure_Q_in_C (amf_construction α))))).trans
    ((Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
  have proper_analytic_data_3 : proper_analytic_action_data (pair_height_add (pair_height_add (fun o (γ : S) => X γ.1 o) (fun o α => X₀ α o)) (fun o α => X (amf_construction α) o)) :=
    independent_family_measure.equiv_preserves_valid_config h_x_nonneg e2
  obtain ⟨k, h_mul_le_mul_21, h_orthogonal_7⟩ := proper_analytic_action_data.exists_equiv_pair hAB (proper_analytic_action_data.prod_fst_x proper_analytic_data_3)
  have hoff : ∀ γ, γ ∉ Set.range amf_construction → loc_action k (X γ) = X γ := fun γ h =>
    funext fun o => congrFun (congrFun h_mul_le_mul_21 o) ⟨γ, h⟩
  have h_intro_bound_2 : ∀ α, loc_action k (X (amf_construction α)) = X₀ α := fun α => funext fun o => congrFun (congrFun h_orthogonal_7 o) α
  have existence_special_eigenvector : k • Λ.scaled_y0 X = Λ.scaled_y0 X := by
    rw [gluon_element_construction.m_smul_in_image Λ X (fun γ => loc_action k (X γ)) card_le_bound k (fun γ => rfl)]
    unfold main_construction_data_additive_combinatorics_sieve.compatible_family_truncated_gauge_approximation.scaled_y0
    congr 1
    funext γ
    by_cases h : γ ∈ Set.range amf_construction
    · obtain ⟨α, rfl⟩ := h
      simp [house_zero_eq_zero_house_function_and_theta_polynomials α]
    · exact congrArg (Λ.part γ) (hoff γ h)
  have h_combine_eq : k • K.U.combine_2 (fun α => algebraic_closure_Q_in_C (amf_construction α)) (K.weak_norm_gives_coverage hft) (fun α => X (amf_construction α)) =
      K.U.combine_2 (fun α => algebraic_closure_Q_in_C (amf_construction α)) (K.weak_norm_gives_coverage hft) X₀ := by
    unfold main_construction_data_additive_combinatorics_sieve.uniform_bound_data.combine_2
    rw [smul_finite_sum]
    congr 1
    funext α
    rw [(K.U.truncated_polynomial_derivative_eval α _ _ _).eqv k _ (card_le_bound (amf_construction α)), h_intro_bound_2 α]
  have h_main_bound_2 : ∀ y : w.W.M.F, w.field_map p (k • y) = k • w.field_map p y := fun y => masking_structure.restriction_commutes_with_map _ _ k y
  rw [← smul_preserves_distance k (w.field_map p (Λ.scaled_y0 X)), ← h_main_bound_2, ← h_main_bound_2, existence_special_eigenvector, h_combine_eq]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation
