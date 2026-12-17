module
public import Proofs.primitive_element_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core MvPolynomial IntermediateField

def trivial_second_component {K S : Type} [CommRing K] [CommRing S] (Γ : Subring (K × S)) : Prop := ∀ c, ((0 : K), c) ∈ Γ → c = 0

abbrev generated_subring_abbrev {s : ℕ} (Θ : integral_closure_of_poly_in_alg_closure s) : intermediate_field_algebraic_height_bounds_5 s := (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯
open Classical in
def nonzero_or_one_algebraic_height_bounds_5 {K : Type} [Field K] (a : K) : K := if a = 0 then 1 else a
section
variable {s : ℕ} {K : intermediate_field_algebraic_height_bounds_5 s}
def option_elim_evaluation_algebraic_height_bounds_5 {type_e : Type} (v : type_e → K) (β : Fin s → Option type_e) (j : Fin s) : Option (Fin s) → K := fun o => o.elim (variable_in_intermediate_field K j) (option_elim_substitution v β)
structure tree_structure_algebraic_height_bounds_5 {type_e : Type} [DecidableEq type_e] (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 K) (v : type_e → K) (X b : ℕ) (S : Finset (Fin s → Option type_e)) where
  root : S
  par : S → S
  pos : S → Fin s
  P : S → MvPolynomial (Option (Fin s)) ℤ
  option_equiv_eval_vanishes : root.1 = fun _ => none
  det_ne_zero_2 : ∀ β : S, 𝒟.det (option_elim_substitution v β) ≠ 0 ∧ choice_admissibility X b (P β)
  edge : ∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧ aeval (option_elim_evaluation_algebraic_height_bounds_5 v β (pos β)) (P β) = 0 ∧
    aeval (option_elim_evaluation_algebraic_height_bounds_5 v β (pos β)) (pderiv none (P β)) ≠ 0 ∧ aeval (option_elim_evaluation_algebraic_height_bounds_5 v β (pos β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
    𝒟.det (option_elim_substitution v (par β)) * aeval (option_elim_evaluation_algebraic_height_bounds_5 v β (pos β)) (pderiv none (P β)) =
      -(aeval (option_elim_evaluation_algebraic_height_bounds_5 v β (pos β)) (pderiv (some (pos β)) (P β)) * 𝒟.det (option_elim_substitution v β))
  full : ∀ H : Fin s → type_e, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S
variable {d : ℕ} {S : Finset (Frame d s)}
def eval_at_zeta_x (ζ : K) (x : Fin d → K) (b : branch_data d) : K := nonzero_or_one_algebraic_height_bounds_5 (b.val ζ x)
def tree_index (β : S) (i : Fin s) : frame_index_type_algebraic_height_bounds_5 d s S := (false, (β.1 i).elim (.inl i) fun b => .inr (.inl b))
def base_variable_index (i : Fin d) : frame_index_type_algebraic_height_bounds_5 d s S := (false, .inr (.inr (.inr (.inl (i, false)))))
def root_of_unity_index : frame_index_type_algebraic_height_bounds_5 d s S := (false, .inr (.inr (.inr (.inr (.inr (.inl ()))))))
def tree_triple_index (β : S) (k : Fin 3) : frame_index_type_algebraic_height_bounds_5 d s S := (false, .inr (.inr (.inr (.inr (.inr (.inr (β, k)))))))
def tree_structure_algebraic_height_bounds_5.tree_eval {𝒟 : dual_basis_derivations_algebraic_height_bounds_5 K} {ζ : K} {x : Fin d → K} {X b : ℕ} (𝒯 : tree_structure_algebraic_height_bounds_5 𝒟 (eval_at_zeta_x ζ x) X b S) (φ : frame_index_type_algebraic_height_bounds_5 d s S) : K :=
  let a : K := φ.2.elim (variable_in_intermediate_field K) <| Sum.elim (eval_at_zeta_x ζ x) <| Sum.elim (fun c => nonzero_or_one_algebraic_height_bounds_5 (c.pair_def ζ x)) <|
    Sum.elim (fun p => if p.2 then 1 - x p.1 else x p.1) <| Sum.elim (fun p => nonzero_or_one_algebraic_height_bounds_5 (𝒟.D p.2 (x p.1))) <| Sum.elim (fun _ => ζ) fun p =>
      ![nonzero_or_one_algebraic_height_bounds_5 (aeval (option_elim_evaluation_algebraic_height_bounds_5 (eval_at_zeta_x ζ x) p.1 (𝒯.pos p.1)) (pderiv none (𝒯.P p.1)))⁻¹,
        nonzero_or_one_algebraic_height_bounds_5 (aeval (option_elim_evaluation_algebraic_height_bounds_5 (eval_at_zeta_x ζ x) p.1 (𝒯.pos p.1)) (pderiv (some (𝒯.pos p.1)) (𝒯.P p.1)))⁻¹,
        (∏ i, option_elim_substitution (eval_at_zeta_x ζ x) p.1 i) / 𝒟.det (option_elim_substitution (eval_at_zeta_x ζ x) p.1)] p.2
  if φ.1 then a⁻¹ else a
end
def generator_data_structure.conj {X b s d t c} (𝔽 : generator_data_structure X b s d t c) (i : Fin d) : generated_subring_abbrev 𝔽.Θ := ⟨𝔽.y i, (𝔽.hy i).1⟩ / (𝔽.g₀ : generated_subring_abbrev 𝔽.Θ)
def generator_data_structure.field_data_zeta {X b s d t c} (𝔽 : generator_data_structure X b s d t c) : generated_subring_abbrev 𝔽.Θ := ⟨𝔽.ζ, 𝔽.hζ.1⟩
def height_bound_property_algebraic_height_bounds_5_3 (G : ℕ → ℕ) : Prop := ∀ (X b₀ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) (𝔽 : generator_data_structure X b₀ s d t c), 2 ≤ X → b₀ ≤ b → s ≤ b → d ≤ b →
  ∀ a : branch_data d, has_bounded_ratio_representation X (G b) (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj a) ∧ has_bounded_ratio_representation X (G b) (nonzero_or_one_algebraic_height_bounds_5 (a.pair_def 𝔽.field_data_zeta 𝔽.conj))
def nonvanishing_height_property (G : ℕ → ℕ) : Prop := ∀ (X b₀ b₁ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) (𝔽 : generator_data_structure X b₀ s d t c) (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 (generated_subring_abbrev 𝔽.Θ))
  (S : Finset (Frame d s)) (𝒯 : tree_structure_algebraic_height_bounds_5 𝒟 (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) X b₁ S), 2 ≤ X → b₀ ≤ b → b₁ ≤ b → s ≤ b → d ≤ b →
  (∀ i, c i ≠ 0 ∧ c i ≠ 1) → ∀ φ, 𝒯.tree_eval φ ≠ 0 ∧ has_bounded_ratio_representation X (G b) (𝒯.tree_eval φ)
structure compatibility_condition_algebraic_height_bounds_5 {X b s d : ℕ} {S : Finset (Frame d s)} {Θ : integral_closure_of_poly_in_alg_closure s} {f : frame_index_type_algebraic_height_bounds_5 d s S → generated_subring_abbrev Θ} (R : integral_lift_structure X b Θ f)
    (𝓜 : auxiliary_structure_system_frame Empty s (frame_index_type_algebraic_height_bounds_5 d s S) S) : Prop where
  dl : 𝓜.dl = rename .inr R.dl
  W : 𝓜.W = (minpoly (mv_poly_over_int s) Θ).map (rename .inr).toRingHom
  el : ∀ φ, 𝓜.el φ = (R.el φ).map (rename .inr).toRingHom
  mp : ∀ φ, 𝓜.mp φ = (minpoly (mv_poly_over_int s) (Polynomial.aeval Θ (R.el φ))).map (rename .inr).toRingHom
  index : 𝓜.fr = tree_index ∧ 𝓜.lattice_elem_from_scalars = fun β => tree_triple_index β 2
def existence_of_compatible_module : Prop := ∀ (X b₁ b₂ n s d : ℕ) (Θ : integral_closure_of_poly_in_alg_closure s) (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 (generated_subring_abbrev Θ)) (ζ : generated_subring_abbrev Θ) (x : Fin d → generated_subring_abbrev Θ) (S : Finset (Frame d s))
  (𝒯 : tree_structure_algebraic_height_bounds_5 𝒟 (eval_at_zeta_x ζ x) X b₁ S) (R : integral_lift_structure X b₂ Θ 𝒯.tree_eval), 2 ≤ X → b₁ ≤ n → b₂ ≤ n → (∀ φ, 𝒯.tree_eval φ ≠ 0) →
  ∃ 𝓜 : auxiliary_structure_system_frame Empty s (frame_index_type_algebraic_height_bounds_5 d s S) S, model_bounded_data X n 𝓜 ∧ 𝓜.representable Empty.elim ∧ compatibility_condition_algebraic_height_bounds_5 R 𝓜
def galois_construction : Prop := ∀ (X b₀ b n s d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (t : Fin s → ℚ)
  (𝔽 : generator_data_structure X b₀ s d t fun i => σ i x₀) (S : Finset (Frame d s)) (f : frame_index_type_algebraic_height_bounds_5 d s S → generated_subring_abbrev 𝔽.Θ) (R : integral_lift_structure X b 𝔽.Θ f)
  (𝓜 : auxiliary_structure_system_frame Empty s (frame_index_type_algebraic_height_bounds_5 d s S) S), Module.finrank ℚ F = d → (b₀ + d).factorial ≤ n → compatibility_condition_algebraic_height_bounds_5 R 𝓜 → 𝓜.representable Empty.elim →
  aeval t R.δ ≠ 0 → (∀ i, f (base_variable_index i) = 𝔽.conj i) → f root_of_unity_index = 𝔽.field_data_zeta →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ' : Fin d ≃ (F →ₐ[ℚ] L)) (ϑ : L) (Γ : Subring (generated_subring_abbrev 𝔽.Θ × L)),
    good_polynomial_condition_algebraic_height_bounds_5 𝓜 n t L ϑ ∧ trivial_second_component Γ ∧ (∀ φ, (f φ, 𝓜.val Empty.elim t ϑ φ) ∈ Γ) ∧
    (∀ i, 𝓜.val Empty.elim t ϑ (base_variable_index i) = σ' i x₀) ∧ IsPrimitiveRoot (𝓜.val Empty.elim t ϑ root_of_unity_index) d.factorial
def matrix_nonsingularity_property_algebraic_height_bounds_5 : Prop := ∀ (X b s d : ℕ) (K : intermediate_field_algebraic_height_bounds_5 s) (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 K) (ζ : K) (x : Fin d → K) (S : Finset (Frame d s))
  (𝒯 : tree_structure_algebraic_height_bounds_5 𝒟 (eval_at_zeta_x ζ x) X b S) (L : Type) [Field L] (Γ : Subring (K × L)) (w : frame_index_type_algebraic_height_bounds_5 d s S → L),
  trivial_second_component Γ → (∀ φ, 𝒯.tree_eval φ ≠ 0 ∧ (𝒯.tree_eval φ, w φ) ∈ Γ) → ζ ^ d.factorial = 1 → IsPrimitiveRoot (w root_of_unity_index) d.factorial →
  (∀ j, ∃ P : MvPolynomial (Fin d) ℤ, aeval x P = variable_in_intermediate_field K j) →
  ∃ (g : Fin d → Fin s → L) (A : Fin s → Fin d), good_hypothesis (w root_of_unity_index) (fun i => w (base_variable_index i)) g ∧ (Matrix.of fun a => g (A a)).det ≠ 0 ∧
    ∀ H : Fin s → branch_data d, matrix_determinant_algebraic_height_bounds_5 (w root_of_unity_index) (fun i => w (base_variable_index i)) g H ≠ 0 → ∃ (β : S) (π : Equiv.Perm (Fin s)),
      (∀ a, w (tree_index β a) = (H (π a)).val (w root_of_unity_index) fun i => w (base_variable_index i)) ∧
      (w (tree_triple_index β 2) * matrix_determinant_algebraic_height_bounds_5 (w root_of_unity_index) (fun i => w (base_variable_index i)) g H) ^ 2 = 1
def main_theorem_algebraic_height_bounds_5 : Prop := ∀ G : ℕ → ℕ, Monotone G → height_axiom_system_algebraic_height_and_house_bound → mv_polynomial_height_axioms → number_field_generator_property G → number_field_derivation_existence → tree_existence_property G → integral_lift_property_algebraic_height_bounds_5 G →
  height_bound_property_algebraic_height_bounds_5_3 G → nonvanishing_height_property G → existence_of_compatible_module → galois_construction → matrix_nonsingularity_property_algebraic_height_bounds_5 → minimal_growth_property galois_descent_property_algebraic_height_bounds_5

def prop_a_implies_b_implies_c_algebraic_height_bounds_5 : Prop :=
  height_axiom_system_algebraic_height_and_house_bound → number_field_derivation_existence → minimal_growth_property height_bound_arithmetic → minimal_growth_property polynomial_conjugate_expression_property → minimal_growth_property height_bound_property_algebraic_height_bounds_5_3

def prop_d_implies_e_implies_f : Prop :=
  mv_polynomial_height_axioms → height_axiom_system_algebraic_height_and_house_bound → minimal_growth_property height_bound_arithmetic → minimal_growth_property height_bound_property_algebraic_height_bounds_5_3 → minimal_growth_property nonvanishing_height_property

def prop_g_implies_h : Prop := splitting_field_bound_property → galois_construction

def prop_five_term_chain : Prop := laurent_series_derivative → subring_pair_closure_property_algebraic_height_bounds_5_2 → derivation_determinant_formula_algebraic_height_bounds_5_2 → matrix_invertibility_from_spanning_algebraic_height_bounds_5_2 → matrix_nonsingularity_property_algebraic_height_bounds_5

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
