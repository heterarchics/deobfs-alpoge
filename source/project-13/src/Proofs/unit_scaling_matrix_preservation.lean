import Proofs.sieve_bilinear_implication
import Proofs.transvection_cancellation
import Proofs.group_action_invariance
import Proofs.orthogonal_pair_projection
import Proofs.normed_cone_structure_laws

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function good_polynomial_condition_approximation_framework)

private theorem unit_scaling_preserves_matrix_property {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (witt_vector_over_Zp p)) (c : σ → witt_vector_over_Zp p) (hc : ∀ α, IsUnit (c α)) :
    matrix_submodule_retraction (Matrix.of fun α l => c α * w α l) ↔ matrix_submodule_retraction w := by
  let v : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold matrix_submodule_retraction
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold matrix_submodule_retraction
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]

variable {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) (P : A.pair_type_of_A_F) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
private theorem unit_scaling_preserves (w : σ → 𝒜 → A.computable_with_exp_bound) (u : σ → A.computable_with_exp_bound)
    (hu : ∀ α, IsUnit (P.2 (u α))) : polynomial_vanishes_on_weight_matrix P (scale_weight_by_unit u w) ↔ polynomial_vanishes_on_weight_matrix P w := by
  have h := unit_scaling_preserves_matrix_property (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [polynomial_vanishes_on_weight_matrix, scale_weight_by_unit, map_mul] using h

omit [DecidableEq σ] in
private theorem unit_scaling_preserves_S_property (hP : P ∈ S.W) (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (u : σ → A.computable_with_exp_bound)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.approximation_property_sieve_approximation_properties_3 P Z (scale_weight_by_unit u w) a y e p ↔ S.approximation_property_sieve_approximation_properties_3 P Z w a y e p := by
  have existence_special_eigenvector : polynomial_vanishes_on_weight_matrix P w → ∀ E : zmod_equidistribution_main A n P 𝒜, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) Z E p →
      S.scaled_y0 (scale_weight_by_unit u w) a P E = S.scaled_y0 w a P E := by
    intro hw E hE
    have h := (S.cont P hP).construct_jacket_instance.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [algebraic_cocycle_data.scaled_y0, scale_weight_by_unit, map_mul] using h
  rw [algebraic_cocycle_data.approximation_property_sieve_approximation_properties_3, algebraic_cocycle_data.approximation_property_sieve_approximation_properties_3, unit_scaling_preserves P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← existence_special_eigenvector hw E hE]
    exact h E hE
  · rw [existence_special_eigenvector hw E hE]
    exact h E hE

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem coeff_zero_of_modified_weight (w : σ → 𝒜 → A.computable_with_exp_bound) (c : A.computable_with_exp_bound) (α γ β : σ) (l : 𝒜) :
    (P.2 (extend_weight_by_correction (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [extend_weight_by_correction, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem constant_frame_preservation [Finite σ] (w : σ → 𝒜 → A.computable_with_exp_bound) (c : A.computable_with_exp_bound) {α γ : σ} (hαγ : α ≠ γ)
    (hw : polynomial_vanishes_on_weight_matrix P w) : polynomial_vanishes_on_weight_matrix P (extend_weight_by_correction (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [polynomial_vanishes_on_weight_matrix, matrix_submodule_retraction, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, coeff_zero_of_modified_weight,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β

private theorem swap_invariance_of_relation (hPK : matrix_update_approximation) (hP : P ∈ S.W) (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.approximation_property_sieve_approximation_properties_3 P Z w a y e p) :
    S.approximation_property_sieve_approximation_properties_3 P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'

private theorem monotone_weight_modification_preserves_relation (hPK : matrix_update_approximation) (hP : P ∈ S.W) (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.computable_with_exp_bound) {α γ : σ} (hαγ : α ≠ γ)
    (h_pos_zero_two : ∀ l, tag_of (fun j => a (α, j)) l ≤ tag_of (fun j => a (γ, j)) l)
    (h : S.approximation_property_sieve_approximation_properties_3 P Z w a y e p) :
    S.approximation_property_sieve_approximation_properties_3 P Z (extend_weight_by_correction (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨constant_frame_preservation P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).shear_map _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr h_pos_zero_two]
  exact h E hE

theorem main_result_hypothesis_triple_one : hypothesis_triple_1 := by
  intro hPK term_qiztib A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => unit_scaling_preserves_S_property S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ h_intro_38 hM h_mul_vec_zero h
  have norm_times_unit : IsUnit ((N : witt_vector_over_Zp P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact h_mul_vec_zero
  have hN : IsUnit (P.2 (-(N : A.computable_with_exp_bound))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left norm_times_unit).neg
  have boolean_component_weight : IsUnit (P.2 (v : A.computable_with_exp_bound)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right norm_times_unit
  have h_pos_zero_two : ∀ l, tag_of (fun j => equiv_from_composition (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      tag_of (fun j => equiv_from_composition (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (term_qiztib S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 h_intro_38) h2
    · exact zero_le
    · exact le_rfl
  have h2 := swap_invariance_of_relation S P hPK hP Z _ _ y e p α γ h
  have h3 := (unit_scaling_preserves_S_property S P hP Z _ (Function.update 1 α (-(N : A.computable_with_exp_bound)))
    (equiv_from_composition (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := monotone_weight_modification_preserves_relation S P hPK hP Z _ _ y e p 1 hαγ h_pos_zero_two h3
  have h5 := (unit_scaling_preserves_S_property S P hP Z _ (Function.update 1 γ (v : A.computable_with_exp_bound))
    (equiv_from_composition (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using boolean_component_weight
      · simp [hβ]).2 h4
  convert h5 using 2
  have h_main_eq : ((M : ℤ) : A.computable_with_exp_bound) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [extend_weight_by_correction, scale_weight_by_unit, Finset.univ_unique, Finset.sum_singleton]
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases h_beta_eq_gamma : β = γ
    · subst h_beta_eq_gamma
      simp [hαγ, hβα, Equiv.swap_apply_right, h_main_eq]
      ring
    · simp [hβα, h_beta_eq_gamma, Ne.symm hβα, Ne.symm h_beta_eq_gamma, Equiv.swap_apply_of_ne_of_ne hβα h_beta_eq_gamma]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

namespace lift_gluing_bound

variable {𝒜 𝒜' : Type} [Fintype 𝒜']

private def shift (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : 𝒜 ⊕ 𝒜' → ℤ :=
  Sum.elim (fun l => ∑ b, v (.inr b) * F b l) 0

private theorem shift_additive_shift_operator_properties (F : 𝒜' → 𝒜 → ℤ) (v v' : 𝒜 ⊕ 𝒜' → ℤ) :
    shift F (v + v') = shift F v + shift F v' := by
  funext l
  cases l with
  | inl l => simp [shift, add_mul, Finset.sum_add_distrib]
  | inr b => simp [shift]

private theorem shift_idempotent_zero (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : shift F (shift F v) = 0 := by
  funext l
  cases l with
  | inl l => simp [shift]
  | inr b => simp [shift]

private theorem surjective_cover (F : 𝒜' → 𝒜 → ℤ) : surjective_pair_condition fun v : 𝒜 ⊕ 𝒜' → ℤ => v + shift F v := by
  refine ⟨fun v v' => ?_, fun u => ⟨u - shift F u, ?_⟩⟩
  · simp only [shift_additive_shift_operator_properties]
    abel
  · have h : shift F (u - shift F u) = shift F u := by
      have := shift_additive_shift_operator_properties F (u - shift F u) (shift F u)
      rw [sub_add_cancel, shift_idempotent_zero, add_zero] at this
      exact this.symm
    simp only [h, sub_add_cancel]

private theorem shift_depends_on_inr (F : 𝒜' → 𝒜 → ℤ) (α : 𝒜 ⊕ 𝒜') :
    DependsOn (fun v => shift F v α) (Set.range Sum.inl)ᶜ := by
  intro v v' boolean_component_weight
  cases α with
  | inl l =>
    simp only [shift, Sum.elim_inl]
    exact Finset.sum_congr rfl fun b _ => by rw [boolean_component_weight (.inr b) (by simp)]
  | inr b => rfl

private theorem shift_vanishes_on_inl (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) :
    ∀ α ∉ Set.range (Sum.inl : 𝒜 → 𝒜 ⊕ 𝒜'), shift F v α = 0 := by
  intro α hα
  cases α with
  | inl l => exact absurd ⟨l, rfl⟩ hα
  | inr b => rfl

private theorem shift_bound_step_function_components {z : 𝒜 → ℝ} {z' : 𝒜' → ℝ} {x : ℝ} (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b l, |(F b l : ℝ)| * Real.exp (z' b + 2 * x) ≤ Real.exp (z l))
    (hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp x) (v : 𝒜 ⊕ 𝒜' → ℤ)
    (boolean_component_weight : ∀ β, |(v β : ℝ)| ≤ Real.exp (Sum.elim z z' β)) (α : 𝒜 ⊕ 𝒜') :
    |(shift F v α : ℝ)| ≤ Real.exp (Sum.elim z z' α - x) := by
  cases α with
  | inr b => simpa [shift] using (Real.exp_pos _).le
  | inl l =>
    have log_height_bound : ∀ b, |((v (.inr b) * F b l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * x) := by
      intro b
      have h1 : |(v (.inr b) : ℝ)| ≤ Real.exp (z' b) := by simpa using boolean_component_weight (.inr b)
      rw [Int.cast_mul, abs_mul]
      calc |(v (.inr b) : ℝ)| * |(F b l : ℝ)| ≤ Real.exp (z' b) * |(F b l : ℝ)| := by gcongr
        _ = |(F b l : ℝ)| * Real.exp (z' b + 2 * x) * Real.exp (-(2 * x)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right, mul_comm]
        _ ≤ Real.exp (z l) * Real.exp (-(2 * x)) := by gcongr; exact hF b l
        _ = Real.exp (z l - 2 * x) := by rw [← Real.exp_add, sub_eq_add_neg]
    calc |(shift F v (.inl l) : ℝ)| = |∑ b, ((v (.inr b) * F b l : ℤ) : ℝ)| := by
          simp [shift]
      _ ≤ ∑ b, |((v (.inr b) * F b l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : 𝒜', Real.exp (z l - 2 * x) := Finset.sum_le_sum fun b _ => log_height_bound b
      _ = Fintype.card 𝒜' * Real.exp (z l - 2 * x) := by simp [Finset.card_univ]
      _ ≤ Real.exp x * Real.exp (z l - 2 * x) := by gcongr
      _ = Real.exp (Sum.elim z z' (.inl l) - x) := by
          rw [← Real.exp_add, Sum.elim_inl]
          congr 1
          ring

private theorem shift_matrix_factorization [Fintype 𝒜] {R σ σ' B : Type} [CommRing R] [DecidableEq σ] [DecidableEq σ']
    [Fintype B] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) (top : B → σ) (bot : B → σ') (N : R)
    (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b α, submodule_x w α (F b) = ∑ β, if top β = α then N * w' (bot β) b else 0) :
    compatible_weight_pair (fun v => v + shift F v) (sum_elim_weight w w')
      (extend_weight_by_correction (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => N) (sum_elim_weight w w')) := by
  refine ⟨surjective_cover F, fun α v => ?_⟩
  cases α with
  | inl a =>
    simp only [submodule_x, extend_weight_by_correction, Fintype.sum_sum_type, sum_elim_weight, Function.comp_apply, Sum.inl.injEq,
      mul_zero, ite_self, Finset.sum_const_zero, add_zero, zero_add, Pi.add_apply, shift,
      Sum.elim_inl, Sum.elim_inr, Int.cast_add, mul_add, Finset.sum_add_distrib]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, add_right_inj]
    simp_rw [← hF]
    simp only [submodule_x, Finset.sum_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | inr a =>
    simp [submodule_x, extend_weight_by_correction, Fintype.sum_sum_type, sum_elim_weight, shift]

private theorem lattice_norm_pi_bound {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.large_parameters_hypotheses) :
    (L.N : ℝ) ≤ Real.exp L.x ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨-, h_level_bound, h_norm_sq_bound, h_root_subfield, -, -⟩ := hL.normalized_squared_norm
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
  have u_squared_lower : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    calc (2 : ℝ) ≤ L.U := by linarith
      _ ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
  have hex : Real.exp (-L.x) ≤ Real.exp (n * L.S.linear_poly_t - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) h_root_subfield])
  have h2 : 2 * L.N * Real.exp (-L.x) ≤ L.π :=
    calc 2 * L.N * Real.exp (-L.x) ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.linear_poly_t - L.x) := by
          gcongr
      _ ≤ L.π := h_norm_sq_bound
  refine ⟨?_, h2⟩
  have h1 : (L.N : ℝ) * Real.exp (-L.x) ≤ 1 := by linarith
  calc (L.N : ℝ) = L.N * Real.exp (-L.x) * Real.exp L.x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp L.x := by gcongr
    _ = Real.exp L.x := one_mul _

end lift_gluing_bound

open lift_gluing_bound in
theorem hypothesis_pair_conditional_2_main_estimates_and_descent_2 : hypothesis_pair_conditional_2_main_estimates_and_descent_3 := by
  intro hB A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' B _ _ _ _ _ z z' w w' top bot Y hcard hF Z morphism_evaluation_at_points
  obtain ⟨h_descent_approx, lattice_norm_bound⟩ := lattice_norm_pi_bound hL
  have hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp L.x :=
    (Nat.cast_le.2 ((Nat.le_add_left _ _).trans hcard)).trans h_descent_approx
  have hoff : 2 * (Fintype.card (𝒜 ⊕ 𝒜') : ℝ) * Real.exp (-L.x) ≤ L.π := by
    refine le_trans ?_ lattice_norm_bound
    rw [Fintype.card_sum]
    gcongr
  have key : ∀ N : ℤ, ∃ g : exists_renaming_subgroup, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, twisted_all_steps_in_complement (transformed_process g Z) (canonical_choice φ Z) L.π ∧
      compatible_weight_pair φ (sum_elim_weight w w')
        (extend_weight_by_correction (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => (N : A.computable_with_exp_bound)) (sum_elim_weight w w')) := by
    intro N
    by_cases hN : |(N : ℝ)| ≤ Real.exp Y
    · choose F h_eval_factor h_nested_poly_bounded using hF N hN
      obtain ⟨g, hg⟩ := (hB Z (Sum.elim z z') L.x morphism_evaluation_at_points).2 (Set.range Sum.inl) (shift F)
        (shift_depends_on_inr F) (shift_vanishes_on_inl F) (shift_bound_step_function_components F h_eval_factor hc)
      exact ⟨g, fun _ => ⟨_, le_trans hg hoff, shift_matrix_factorization w w' top bot _ F h_nested_poly_bounded⟩⟩
    · exact ⟨1, fun h => absurd h hN⟩
  choose g hg using key
  exact ⟨g, hg⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

namespace lattice_swap_step
variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}
theorem lattice_invariant_bounds (h : L.large_parameters_hypotheses) : L.U ^ 13 * L.ρ ≤ L.S.quadratic_fourier_condition ∧ (L.U : ℝ) ^ 45 * L.top ≤ L.S.hensel_lift_main ∧
    16 * L.J ≤ L.μ₁ ∧
    (((L.U ^ 13 : ℕ) : ℝ) + 1) * error_term_polynomial L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) +
        (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) ^ 2 * field_degree_log_bound A.F ≤
      (L.U ^ 13 : ℕ) * L.h ∧
    ∃ a : ℝ, ((L.U ^ 13).factorial : ℝ) ≤ Real.exp a ∧ a + L.x ≤ (L.U : ℝ) ^ 15 * L.x ∧
        L.S.κ * (a + L.x) ≤ L.lift_scale_factor / 2 := by
  have un := lattice_step_insertion.lattice_invariant_bounds h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, ex, x1, h_mem_9⟩ := un.range
  obtain ⟨⟨u, -, -⟩, ⟨lam, -, k₂⟩, ⟨low, -⟩, entropy_bound_m, ⟨-, -, l₃, -⟩, -, ⟨sz, -, H1, -⟩,
      ⟨-, dl, hensel_lift_main, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have independent_set_extension_defect_element : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ independent_set_extension_defect_element hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ independent_set_extension_defect_element
  have analytic_function_properties : 1 ≤ L.J := x1.trans h_mem_9
  have lam_fst_eq_sum_smul : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have m_theorem : L.U ^ 13 * L.ρ ≤ L.S.quadratic_fourier_condition :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))).trans low
  refine ⟨m_theorem, le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ independent_set_extension_defect_element (by norm_num))
      (h0.trans hT)) hensel_lift_main, ?_, ?_,
    (L.U : ℝ) ^ 13 * L.x, ?_, ?_, ?_⟩
  · linarith [w (zero_le_one.trans analytic_function_properties) (show 0 < 15 by norm_num),
      mul_le_mul_of_nonneg_left (le_self_pow₀ analytic_function_properties two_ne_zero) (zero_le_one.trans (one 15))]
  · have h_fourier_cond : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.quadratic_fourier_condition := by exact_mod_cast m_theorem
    have lam_ge_100 : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=      one_le_mul_of_one_le_of_one_le (one 9) lam_fst_eq_sum_smul
    have product_triple_le : (1 : ℝ) ≤ L.ρ := lam_ge_100.trans (Nat.le_ceil _)
    have rho_eq_s_on_G2 : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
        (Nat.ceil_lt_add_one (by linarith)).le.trans         (by linarith)
    have reduction_lattice_bound : (1 : ℝ) ≤ L.S.quadratic_fourier_condition := by exact_mod_cast L.S.one_le
    have c0 := L.S.f_is_additive.nonneg
    have term : ∀ {a : ℝ}, a ≤ 2 * ((L.U : ℝ) ^ 26 * L.S.quadratic_fourier_condition) →
        L.S.c₀ * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * a ≤
        2 * ((L.U : ℝ) ^ 26 * (L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3)) := fun ha =>
      ((mul_le_mul_of_nonneg_left ha (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h_fourier_cond 2) c0) (by positivity))).trans_eq (by ring)
    have t₁ := term (a := (L.U : ℝ) ^ 13 * Real.log (2 * (L.U : ℝ) ^ 13))
        ((mul_le_mul_of_nonneg_left
      (Real.log_le_self (by positivity)) (by positivity)).trans (by
        linarith [le_mul_of_one_le_right (show 0 ≤ (L.U : ℝ) ^ 26 by positivity) reduction_lattice_bound]))
    have t₂ := term (a := Real.log (2 * (L.U : ℝ) ^ 13 * L.ρ))
        ((Real.log_le_self (by positivity)).trans (by
      linarith [le_mul_of_one_le_left (zero_le_one.trans reduction_lattice_bound) (one 26)]))
    have t₃ := w (show 0 ≤ L.S.c₀ * (L.S.quadratic_fourier_condition : ℝ) ^ 3 by positivity) (show 26 < 60 by norm_num)
    have left_kernel_of_one_minus_eps : L.J ≤ L.h := by
      rw [auxiliary_structure_sieve_bilinear_intersection_axioms.h, le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ independent_set_extension_defect_element (show 3 ≤ 30 by norm_num)).trans
          lam).trans
        (le_self_pow₀ lam_fst_eq_sum_smul two_ne_zero)) (by linarith)
    have err : error_term_polynomial L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ L.h / 4 := by
      rw [error_term_polynomial]
      push_cast
      linarith
    have b₂ : L.H ≤ L.J / (8 * (L.U : ℝ) ^ 34) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [w (zero_le_one.trans H1) (show 34 < 36 by norm_num),
          mul_nonneg (zero_le_one.trans (one 36))
        (zero_le_one.trans x1), mul_nonneg (zero_le_one.trans (one 34)) (zero_le_one.trans H1)]
    have t₄ : ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * field_degree_log_bound A.F ≤ (L.U : ℝ) ^ 13 * L.h / 2 := by
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left rho_eq_s_on_G2 (by positivity)) 2)
            (by positivity))).trans_eq ?_
      rw [auxiliary_structure_sieve_bilinear_intersection_axioms.h]
      field_simp
      ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left err (show 0 ≤ (L.U : ℝ) ^ 13 + 1 by positivity),
        le_mul_of_one_le_left h0 (one 13)]
  · rw [← Nat.cast_pow, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.factorial_le_pow _)
        (pow_le_pow_left₀ (by positivity) ex _)
  · linarith [w (zero_le_one.trans x1) (show 13 < 15 by norm_num),
        le_mul_of_one_le_left (zero_le_one.trans x1) (one 13)]
  · have a : (L.U : ℝ) ^ 13 * L.x + L.x ≤ L.J / L.U := by
      rw [le_div_iff₀ (by positivity)]
      have b := w (zero_le_one.trans x1) (show 1 < 36 by norm_num)
      rw [pow_one] at b
      linarith [w (zero_le_one.trans x1) (show 14 < 36 by norm_num),
        mul_nonneg (zero_le_one.trans (one 36)) (zero_le_one.trans H1)]
    exact (mul_le_mul (show _ ≤ (L.S.lam : ℝ) ^ 2 / 2 by linarith [sq_nonneg (L.S.lam : ℝ)]) a
        (by positivity)
      (by positivity)).trans_eq (by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor]; ring)
end lattice_swap_step

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

theorem distance_bound_via_decomposition_main_estimates_and_descent_3 : hypothesis_single_2 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu of_target close valuation_bound_4
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.top_val
  have poly_f : 0 ≤ r := hr ▸ norm_nonneg_normed_cone_structure_2 _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.prime_subgroup q).b (t • x) n = t * (A.prime_subgroup q).b x n :=
      fun t x n => by
    rw [← (A.prime_subgroup q).b_scalar_linearity t 0, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps]
  have realized_L_lipschitz : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.prime_subgroup q).b x ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) - (A.prime_subgroup q).b x' ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y))| ≤
          e * (m * r) := fun x x' e he => by
    have := ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds x x').2.2.2.2 _ chain_of_boxes.o
        ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds ((m : ℝ≥0) • y) x).2.1 (A.prime_subgroup q).rank_of_zero_is_zero
    rw [(A.prime_subgroup q).bilinear_form_at_zero, (A.prime_subgroup q).bilinear_form_at_zero, sub_zero, sub_zero, (A.prime_subgroup q).norm_map_distance_to_origin, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure,
        hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance hm _ _).trans he)
        (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤
      (A.prime_subgroup q).b (u i) ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) := fun i => by
    have norm : norm_from_origin (g i • y).shift_by_neg_mean = r := by
      rw [← hr, ← (A.prime_subgroup q).norm_map_distance_to_origin, ← (A.prime_subgroup q).norm_map_distance_to_origin, show (A.prime_subgroup q).scale_selection (g i • y) =
          g i • (A.prime_subgroup q).scale_selection y from
        (A.embed_equivariant q (g i) y y chain_of_boxes.o).1, ← _root_.dist_smul (g i) ((A.prime_subgroup q).scale_selection y),
            (A.degree_scalar_mult q (g i) chain_of_boxes.o).2]
    have own := ((A.prime_subgroup q).parallelogram_and_inner_product_inequality (g i • y) ((m : ℝ≥0) • g i • y)).1
    have indicator_weighted_sum_circuit_complexity_encoding := (abs_le.1 (E.global_zeta_properties.lipschitz_bound_b (A.prime_subgroup q) (g i • y) ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y))
      ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • g i • y)))).1
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, bregman_smul_right, dist_self_eq_norm_sq, norm, NNReal.coe_natCast] at own
    rw [norm] at indicator_weighted_sum_circuit_complexity_encoding
    have low : m * (r ^ 2 - δ * r) ≤ (A.prime_subgroup q).b (g i • y) ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (of_target i) poly_f]
    have := (abs_le.1 (realized_L_lipschitz _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have pair_from_finset := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at pair_from_finset
  have fibre := (abs_le.1 (realized_L_lipschitz _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.prime_subgroup q).b h ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) - ∑ i,
      (A.prime_subgroup q).b (u i) ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left valuation_bound_4 (∑ i, c i).coe_nonneg]
  simp only [masking_structure.dual_weighted_def, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
