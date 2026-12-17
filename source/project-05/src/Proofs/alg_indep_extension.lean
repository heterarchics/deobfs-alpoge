module
public import Proofs.integral_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

namespace implication_to_derivation_height_main_4
variable (S : number_field_setup)

theorem algebraic_independence_extension_algebraic_dependence_and_iteration_bounds {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.pointed_stalk_hom K₀} (morphism_evaluation_at_points : S.frobenius_twisted_vector Z = Set.univ) {ζ : Fin (S.r + 1) → K₀} (hζ : Z.compatibility_condition_extension_data_boundedness ζ)
    {T₀ : Finset (Fin (S.r + 1))} (hT : AlgebraicIndependent S.E fun t : T₀ => ζ t) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra S.k K₂) (_ : Algebra S.E K₂) (_ : IsScalarTower S.k S.E K₂)
      (i i' : K₀ →ₐ[S.E] K₂) (s s' : K₂),
      AlgebraicIndependent S.E (Sum.elim (Sum.elim (fun t : T₀ => i (ζ t)) fun _ : Unit => s)
        (Sum.elim (fun t : T₀ => i' (ζ t)) fun _ : Unit => s')) ∧
      ∀ b b' : Fin (S.r + 1), ζ b ≠ 0 → ζ b' ≠ 0 →
        (∀ j, aeval (fun l => s * (i (ζ l) / i (ζ b))) (S.ρ j) = 0) ∧
        (∀ j, aeval (fun l => s' * (i' (ζ l) / i' (ζ b'))) (S.ρ j) = 0) ∧
        ∀ (p q : S.G.pointed_stalk_hom S.E) (x y : Fin (S.r + 1) → S.E), p.compatibility_condition_extension_data_boundedness x → q.compatibility_condition_extension_data_boundedness y → x b ≠ 0 → y b' ≠ 0 →
          def_specialization S.E (Sum.elim (fun l => s * (i (ζ l) / i (ζ b))) fun l => s' * (i' (ζ l) / i' (ζ b')))
            (Sum.elim x y) := by
  classical
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let true_side_finset := FractionRing (MvPolynomial Unit S.E)
  let approximation_step_ten : true_side_finset := algebraMap (MvPolynomial Unit S.E) true_side_finset (X ())
  obtain ⟨L₁, _, _, _, _, i₀, j₀, h₀⟩ := tensor_product_transcendence_degree.embed_two_extensions_into_common_field S.k S.E K₀ true_side_finset
  obtain ⟨K₂, _, _, _, _, i₁, i₁', h₁⟩ := tensor_product_transcendence_degree.embed_two_extensions_into_common_field S.k S.E L₁ L₁
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, i₁.comp i₀, i₁'.comp i₀, i₁ (j₀ approximation_step_ten),
    i₁' (j₀ approximation_step_ten), ?_, fun b b' hb hb' => ?_⟩
  · have hs : AlgebraicIndependent S.E fun _ : Unit => approximation_step_ten :=
      (MvPolynomial.algebraicIndependent_X Unit S.E).map'
        (f := IsScalarTower.toAlgHom S.E (MvPolynomial Unit S.E) true_side_finset) (IsFractionRing.injective _ _)
    have h1 := polynomial_map_valuation.alg_indep_prod_map_sum_elim i₀ j₀ h₀ hT hs
    have h2 := polynomial_map_valuation.alg_indep_prod_map_sum_elim i₁ i₁' h₁ h1 h1
    convert h2 using 1
    funext v
    rcases v with (t | u) | (t | u) <;> rfl
  have poly_sum_expr : approximation_step_ten ≠ 0 := fun h => X_ne_zero (R := S.E) () (IsFractionRing.injective _ true_side_finset (h.trans (map_zero _).symm))
  have discrete_gaussian_lattice : ∀ (f : K₀ →ₐ[S.E] K₂) (c : K₂), c ≠ 0 → ∀ (o : Fin (S.r + 1)), ζ o ≠ 0 →
      ∀ j, aeval (fun l => c * (f (ζ l) / f (ζ o))) (S.ρ j) = 0 := by
    intro f c hc o ho j
    have hm := S.G.base_change_map_ideal_hom_spec S.homogeneous (f.restrictScalars S.k) hζ
    have hfo : f (ζ o) ≠ 0 := (map_ne_zero f).2 ho
    have h := hm.smul (div_ne_zero hc hfo)
    have e : (fun l => c * (f (ζ l) / f (ζ o))) = (c / f (ζ o)) • fun l => (f.restrictScalars S.k) (ζ l) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, AlgHom.coe_restrictScalars']
      ring
    rw [e]
    exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing S.homogeneous h j
  refine ⟨discrete_gaussian_lattice _ _ ((map_ne_zero i₁).2 ((map_ne_zero j₀).2 poly_sum_expr)) b hb,
    discrete_gaussian_lattice _ _ ((map_ne_zero i₁').2 ((map_ne_zero j₀).2 poly_sum_expr)) b' hb', fun p q x y hp hq hx hy => ?_⟩
  have house_one_le_one_house_function_and_theta_polynomials : ∀ (p : S.G.pointed_stalk_hom S.E) (x : Fin (S.r + 1) → S.E) (o : Fin (S.r + 1)), p.compatibility_condition_extension_data_boundedness x → x o ≠ 0 → ζ o ≠ 0 →
      integral_specialization_exists S.E (fun l => i₀ ((ζ o)⁻¹ * ζ l) * j₀ approximation_step_ten) fun l => (x o)⁻¹ * x l * x o := by
    intro p x o hp hx ho
    have h_div_2 : Z.structure_equivalence_under_substitution S.E p := step_unconditional_bound_a.valuation_extension_universal S morphism_evaluation_at_points S.E p
    have hξ := hζ.smul (inv_ne_zero ho)
    have hx' := hp.smul (inv_ne_zero hx)
    have hs1 := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing (b := o) hξ hx' (by simp [ho]) (by simp [hx])).1 h_div_2
    have J := (implies_algebraic_dependence_and_iteration_bounds_3 hs1).shifted_pair i₀ j₀ h₀ (single_variable_base (x o))
    have J' := J.aeval (fun l : Fin (S.r + 1) => X (Sum.inl l) * X (Sum.inr ()))
    simpa using J'
  have J := (house_one_le_one_house_function_and_theta_polynomials p x b hp hx hb).shifted_pair i₁ i₁' h₁ (house_one_le_one_house_function_and_theta_polynomials q y b' hq hy hb')
  have e1 : (Sum.elim (fun l => i₁ (j₀ approximation_step_ten) * ((i₁.comp i₀) (ζ l) / (i₁.comp i₀) (ζ b)))
      fun l => i₁' (j₀ approximation_step_ten) * ((i₁'.comp i₀) (ζ l) / (i₁'.comp i₀) (ζ b'))) =
      Sum.elim (fun l => i₁ (i₀ ((ζ b)⁻¹ * ζ l) * j₀ approximation_step_ten)) fun l => i₁' (i₀ ((ζ b')⁻¹ * ζ l) * j₀ approximation_step_ten) := by
    funext v
    rcases v with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply, map_mul, map_inv₀] <;> ring
  have e2 : Sum.elim x y = Sum.elim (fun l => (x b)⁻¹ * x l * x b) fun l => (y b')⁻¹ * y l * y b' := by
    funext v
    rcases v with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> field_simp
  rw [e1, e2]
  exact J.implies_algebraic_dependence_and_iteration_bounds_2

end implication_to_derivation_height_main_4
end valuation_height_bounds_4.derivation_height_main
