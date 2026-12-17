module
public import Proofs.norm_coverage_conditions
public import Proofs.gluon_element_construction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem evaluation_independence_of_extension {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation) (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (hX : uniform_random_variable (fun o γ => X γ o)) (amf_construction : κ → ν)
    (hinj : Function.Injective amf_construction) (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ α, Λ.part (amf_construction α) = 0) (hft : ∀ α, K.weak_norm_condition (reindexed_Q (amf_construction α)))
    (X₀ : ∀ α, product_finite_type → vec_mod_q w.D (reindexed_Q (amf_construction α))) (h_x_nonneg : uniform_random_variable (fun o => ((fun γ => X γ o), fun α => X₀ α o))) :
    inner_product_form (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)) (w.field_map p (K.U.combine_x (fun α => reindexed_Q (amf_construction α)) (K.weak_norm_gives_coverage hft) fun α => X (amf_construction α))) =
      inner_product_form (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)) (w.field_map p (K.U.combine_x (fun α => reindexed_Q (amf_construction α)) (K.weak_norm_gives_coverage hft) X₀)) := by
  classical
  have card_le_bound_2 : ∀ γ, uniform_random_variable (X γ) := (indep_pi_iff.1 hX).1
  let S := {γ : ν // γ ∉ Set.range amf_construction}
  let f : (∀ γ, vec_mod_q w.D (reindexed_Q γ)) → (∀ γ : S, vec_mod_q w.D (reindexed_Q γ.1)) × (∀ α, vec_mod_q w.D (reindexed_Q (amf_construction α))) :=
    fun x => (fun γ => x γ.1, fun α => x (amf_construction α))
  have hcast : ∀ (b : ∀ α, vec_mod_q w.D (reindexed_Q (amf_construction α))) (α α' : κ) (e : amf_construction α' = amf_construction α),
      cast (congrArg (fun γ => vec_mod_q w.D (reindexed_Q γ)) e) (b α') = b α := by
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
          cast (congrArg (fun γ => vec_mod_q w.D (reindexed_Q γ)) h.choose_spec) (b h.choose) else a' ⟨γ, h⟩, ?_⟩
      refine Prod.ext (funext fun γ => ?_) (funext fun α => ?_)
      · simp only [f, dif_neg γ.2]
        rfl
      · have h : amf_construction α ∈ Set.range amf_construction := ⟨α, rfl⟩
        simp only [f, dif_pos h]
        exact hcast b α _ h.choose_spec
  let lift_upper_half_plane := Equiv.ofBijective f hf
  have hAB : uniform_random_variable (shifted_pair (fun o (γ : S) => X γ.1 o) (fun o α => X (amf_construction α) o)) :=
    independent_family_measure.indep_equiv_map hX lift_upper_half_plane
  let e2 := (lift_upper_half_plane.prodCongr (Equiv.refl (∀ α, vec_mod_q w.D (reindexed_Q (amf_construction α))))).trans
    ((Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
  have proper_analytic_data_15 : uniform_random_variable (shifted_pair (shifted_pair (fun o (γ : S) => X γ.1 o) (fun o α => X₀ α o)) (fun o α => X (amf_construction α) o)) :=
    independent_family_measure.indep_equiv_map h_x_nonneg e2
  obtain ⟨k, h_mul_le_mul_21, h_orthogonal_8⟩ := uniform_random_variable.conj_pair_local hAB (uniform_random_variable.fst_2 proper_analytic_data_15)
  have hoff : ∀ γ, γ ∉ Set.range amf_construction → loc_action k (X γ) = X γ := fun γ h =>
    funext fun o => congrFun (congrFun h_mul_le_mul_21 o) ⟨γ, h⟩
  have h_intro_bound : ∀ α, loc_action k (X (amf_construction α)) = X₀ α := fun α => funext fun o => congrFun (congrFun h_orthogonal_8 o) α
  have existence_special_eigenvector : k • Λ.def_height_bounds_and_constructions_3 X = Λ.def_height_bounds_and_constructions_3 X := by
    rw [gluon_element_construction.equivariance_of_gluon_element_construction Λ X (fun γ => loc_action k (X γ)) card_le_bound_2 k (fun γ => rfl)]
    unfold main_construction_data_additive_combinatorics_sieve.approximation_data_field_sieve_construction.def_height_bounds_and_constructions_3
    congr 1
    funext γ
    by_cases h : γ ∈ Set.range amf_construction
    · obtain ⟨α, rfl⟩ := h
      simp [house_zero_eq_zero_house_function_and_theta_polynomials α]
    · exact congrArg (Λ.part γ) (hoff γ h)
  have h_combine_eq : k • K.U.combine_x (fun α => reindexed_Q (amf_construction α)) (K.weak_norm_gives_coverage hft) (fun α => X (amf_construction α)) =
      K.U.combine_x (fun α => reindexed_Q (amf_construction α)) (K.weak_norm_gives_coverage hft) X₀ := by
    unfold main_construction_data_additive_combinatorics_sieve.uniform_bound_data.combine_x
    rw [smul_finite_sum]
    congr 1
    funext α
    rw [(K.U.truncated_polynomial_derivative_eval α _ _ _).eqv k _ (card_le_bound_2 (amf_construction α)), h_intro_bound α]
  have h_main_bound_3 : ∀ y : w.W.M.F, w.field_map p (k • y) = k • w.field_map p y := fun y => masking_structure.restriction_commutes_with_map _ _ k y
  rw [← smul_preserves_distance k (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)), ← h_main_bound_3, ← h_main_bound_3, existence_special_eigenvector, h_combine_eq]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.finset_update_and_approximation
