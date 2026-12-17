module
public import Proofs.derivation_extension_schinzel
public import Proofs.derivation_evaluation_rule

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices

namespace derivation_log_ratio

variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] {s r : ℕ}
  (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r))

omit [Fintype γ] in
theorem aeval_map_eval (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (eval_at_derivation c x f) = eval_at_derivation (φ ∘ c) (φ ∘ x) f := by
  unfold eval_at_derivation
  rw [MvPolynomial.map_eval₂Hom, show φ.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom S') y f) (funext fun i => by cases i <;> rfl)

omit [Fintype γ] in
theorem map_aeval_poly_commutes (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (poly_eval_via_split_hom c x Θ a) = poly_eval_via_split_hom (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  unfold poly_eval_via_split_hom
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (aeval_map_eval φ c x)

omit [Fintype σ] [DecidableEq σ] in
theorem S_linear_map_commutes (φ : S →+* S') (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.partial_derivative_log_ratio c t ϑ z l) = 𝒮.partial_derivative_log_ratio (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp only [structure_quotient_projection_lift.partial_derivative_log_ratio, structure_quotient_projection_lift.sc_bound_coefficient, map_sub, map_div₀, map_mul, map_sum, map_aeval_poly_commutes, Function.comp_apply]

def logarithmic_derivative_expression (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  poly_eval_via_split_hom c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) - poly_eval_via_split_hom c t ϑ (Polynomial.derivative f) *
    poly_eval_via_split_hom c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) / poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype σ] [DecidableEq σ] in
theorem derivation_as_linear_combination (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.sc_bound_coefficient c t ϑ z f = ∑ k, z k * logarithmic_derivative_expression 𝒮 c t ϑ k f := by
  simp only [structure_quotient_projection_lift.sc_bound_coefficient, logarithmic_derivative_expression, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem S_linear_in_z (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.partial_derivative_log_ratio c t ϑ z l = ∑ k, z k * (logarithmic_derivative_expression 𝒮 c t ϑ k (𝒮.A l) / poly_eval_via_split_hom c t ϑ (𝒮.A l) -
      logarithmic_derivative_expression 𝒮 c t ϑ k 𝒮.B / poly_eval_via_split_hom c t ϑ 𝒮.B) := by
  simp only [structure_quotient_projection_lift.partial_derivative_log_ratio, derivation_as_linear_combination, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

omit [Fintype σ] [DecidableEq σ] in
theorem S_function_linearity {β : Type} [Fintype β] (c : γ → S) (t : Fin s → S) (ϑ : S) (a : β → S)
    (w : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.partial_derivative_log_ratio c t ϑ (∑ b, a b • w b) l = ∑ b, a b * 𝒮.partial_derivative_log_ratio c t ϑ (w b) l := by
  simp only [S_linear_in_z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

theorem derivation_logarithmic_ratio_identity (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.place_good_condition c t ϑ)
    (l : σ ⊕ Fin r) :
    D (𝒮.submodule_finite_support_basis c t ϑ l) / 𝒮.submodule_finite_support_basis c t ϑ l = 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : poly_eval_via_split_hom c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [structure_quotient_projection_lift.submodule_finite_support_basis, h0])
  have hA : poly_eval_via_split_hom c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [structure_quotient_projection_lift.submodule_finite_support_basis, h0])
  have hxl := hx l
  have key : 𝒮.submodule_finite_support_basis c t ϑ l * poly_eval_via_split_hom c t ϑ 𝒮.B = poly_eval_via_split_hom c t ϑ (𝒮.A l) := by
    simp [structure_quotient_projection_lift.submodule_finite_support_basis, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [structure_quotient_projection_lift.partial_derivative_log_ratio, ← derivation_evaluation_rule_for_multivariate_system γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

end derivation_log_ratio

theorem witt_vector_structure_instance_schinzel_height_bounds : main_implication_chain_finitely_generated_field := by
  intro dual _ γ σ Ω _ _ _ _ _ _ s r 𝒮 c t ϑ hreg hind
  classical
  set κ := IntermediateField.adjoin ℚ (Set.range c ∪ Set.range t ∪ {ϑ})
  have hc : ∀ k, c k ∈ κ := fun k => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨k, rfl⟩))
  have ht : ∀ j, t j ∈ κ := fun j => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨j, rfl⟩))
  have h_threshold_pos : ϑ ∈ κ := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hfg : κ.FG := IntermediateField.fg_adjoin_of_finite
    (((Set.finite_range c).union (Set.finite_range t)).union (Set.finite_singleton ϑ))
  let c' : γ → κ := fun k => ⟨c k, hc k⟩
  let t' : Fin s → κ := fun j => ⟨t j, ht j⟩
  let threshold_val : κ := ⟨ϑ, h_threshold_pos⟩
  let φ : κ →+* Ω := algebraMap κ Ω
  have hφc : φ ∘ c' = c := rfl
  have hφt : φ ∘ t' = t := rfl
  have phi_eq_vartheta : φ threshold_val = ϑ := rfl
  have complex_sign_to_zmod2 : ∀ f, φ (poly_eval_via_split_hom c' t' threshold_val f) = poly_eval_via_split_hom c t ϑ f := fun f => by
    rw [derivation_log_ratio.map_aeval_poly_commutes]; rfl
  have hypothesis_name : ∀ l, φ (𝒮.submodule_finite_support_basis c' t' threshold_val l) = 𝒮.submodule_finite_support_basis c t ϑ l := fun l => by
    simp only [structure_quotient_projection_lift.submodule_finite_support_basis, map_div₀, complex_sign_to_zmod2]
  obtain ⟨h1, h2, h3⟩ := hreg
  have h_level_bounds : 𝒮.place_good_condition c' t' threshold_val := by
    refine ⟨φ.injective ?_, fun h => h2 ?_, fun l h => h3 l ?_⟩
    · rw [complex_sign_to_zmod2, h1, map_zero]
    · rw [← complex_sign_to_zmod2, h, map_zero]
    · rw [← hypothesis_name, h, map_zero]
  let x : σ → κ := fun i => 𝒮.submodule_finite_support_basis c' t' threshold_val (.inl i)
  have h_alg_indep_4 : AlgebraicIndependent ℚ x :=
    AlgebraicIndependent.of_comp κ.val (by convert hind using 1; funext i; exact hypothesis_name (.inl i))
  have h_alg_indep_bot : AlgebraicIndependent (⊥ : IntermediateField ℚ κ) x := h_alg_indep_4.extendScalars _
  obtain ⟨u, hu, hbasis⟩ := exists_isTranscendenceBasis_superset h_alg_indep_bot.to_subtype_range
  obtain ⟨δ, -, hδ⟩ := dual κ ⊥ u Subtype.val hbasis
  have hxu : ∀ i, x i ∈ u := fun i => hu ⟨i, rfl⟩
  have hx0 : ∀ i, x i ≠ 0 := fun i h => h_level_bounds.2.2 (.inl i) h
  let e := Fintype.equivFin σ
  let D : Fin (Fintype.card σ) → Derivation ℚ κ κ := fun b => x (e.symm b) • δ ⟨x (e.symm b), hxu _⟩
  have hD : ∀ b i, D b (x i) = if e.symm b = i then x i else 0 := by
    intro b i
    have := hδ ⟨x (e.symm b), hxu _⟩ ⟨x i, hxu i⟩
    simp only [D, Derivation.smul_apply, smul_eq_mul]
    rw [this]
    by_cases hb : e.symm b = i
    · subst hb; simp
    · have : (⟨x (e.symm b), hxu _⟩ : u) ≠ ⟨x i, hxu i⟩ := fun h => hb (h_alg_indep_4.injective (congrArg Subtype.val h))
      simp [this, hb]
  refine ⟨κ, hc, D, hfg, fun v => ⟨fun j => ∑ b, v (e.symm b) * φ (D b (t' j)), fun b => v (e.symm b),
    fun i => ?_⟩⟩
  have hw : Sum.elim (∑ b, v (e.symm b) • fun k => (D b ⟨c k, hc k⟩ : Ω))
      (fun j => ∑ b, v (e.symm b) * φ (D b (t' j))) =
      ∑ b, v (e.symm b) • (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) := by
    funext k
    cases k <;> simp [Finset.sum_apply, φ, c']
  rw [hw, derivation_log_ratio.S_function_linearity]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ b, 𝒮.partial_derivative_log_ratio c t ϑ (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) =
      if e.symm b = i then 1 else 0 := by
    intro b
    rw [← hφc, ← hφt, ← phi_eq_vartheta, ← derivation_log_ratio.S_linear_map_commutes]
    have h := derivation_log_ratio.derivation_logarithmic_ratio_identity 𝒮 ((D b).restrictScalars ℤ) c' t' threshold_val h_level_bounds (.inl i)
    change (D b) (x i) / x i = 𝒮.partial_derivative_log_ratio c' t' threshold_val (Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) at h
    rw [← h, hD]
    split_ifs <;> simp [hx0 i]
  simp only [house_one_le_one_house_function_and_theta_polynomials, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_equiv e.symm _ (fun i' => if i' = i then v i' else 0) (fun b => by simp)]
  simp

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
