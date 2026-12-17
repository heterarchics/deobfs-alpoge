module
public import Proofs.tree_structure_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core MvPolynomial IntermediateField

namespace bounding_functions_and_cardinality

def bound_b_bounding_functions_and_cardinality (b : ℕ) : ℕ := b.factorial * (3 * (b * (b.factorial * 2)))

def bound_b_plus (b : ℕ) : ℕ :=
  2 * (b + (bound_b_bounding_functions_and_cardinality b + (bound_b_bounding_functions_and_cardinality b + (b * 2 + (b * b + (1 + (bound_b_bounding_functions_and_cardinality b + 1) ^ b * 3))))))

def shift_by_G (G : ℕ → ℕ) (b : ℕ) : ℕ := b + G b

theorem card_frame_le_bound_b {d b : ℕ} (h : d ≤ b) : Fintype.card (branch_data d) ≤ bound_b_bounding_functions_and_cardinality b := by
  have inj : Function.Injective fun a : branch_data d => (a.perm, a.coord, a.start, a.normalize_coupling, a.shift) := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    rfl
  refine (Fintype.card_le_of_injective _ inj).trans ?_
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_bool, bound_b_bounding_functions_and_cardinality]
  have hf := Nat.factorial_le h
  gcongr

theorem card_subframe_le_bound_b_plus {d s b : ℕ} (hd : d ≤ b) (hs : s ≤ b) (S : Finset (Frame d s)) :
    Fintype.card (frame_index_type_algebraic_height_bounds_5 d s S) ≤ bound_b_plus b := by
  have hc := card_frame_le_bound_b hd
  have hS : Fintype.card S ≤ (bound_b_bounding_functions_and_cardinality b + 1) ^ b := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_univ S).trans ?_
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ hc) s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, bound_b_plus]
  gcongr

theorem relation_monotone_in_b (hH : height_axiom_system_algebraic_height_and_house_bound) {X a b s : ℕ} {K : intermediate_field_algebraic_height_bounds_5 s} {f : K} (hX : 2 ≤ X) (h : has_bounded_ratio_representation X a f)
    (hab : a ≤ b) : has_bounded_ratio_representation X b f := by
  obtain ⟨y, z, hy, hz, cross_term_matrix, sz, norm_nonneg_z, e⟩ := h
  exact ⟨y, z, hy, hz, (hH s X a b y y hX).1 cross_term_matrix hab, (hH s X a b z z hX).1 sz hab, norm_nonneg_z, e⟩

theorem ring_hom_commutes_aeval_bounding_functions_and_cardinality {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S] (f : R →+* S) (v : ι → R)
    (P : MvPolynomial ι ℤ) : f (aeval v P) = aeval (fun i => f (v i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ R), eq_intCast (algebraMap ℤ S), map_intCast]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP => rw [map_mul, map_mul, map_mul, hP, aeval_X, aeval_X]

theorem root_of_unity_power_bounding_functions_and_cardinality {X b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (𝔽 : generator_data_structure X b s d t c) :
    𝔽.field_data_zeta ^ d.factorial = 1 := by
  apply Subtype.ext
  have e := congrArg (fun y : integral_closure_of_poly_in_alg_closure s => (y : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)) 𝔽.hζ.2.1
  simpa [generator_data_structure.field_data_zeta] using e

theorem exists_integer_polynomial_evaluating_conjugate {X b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (𝔽 : generator_data_structure X b s d t c)
    (j : Fin s) : ∃ P : MvPolynomial (Fin d) ℤ, aeval 𝔽.conj P = variable_in_intermediate_field (generated_subring_abbrev 𝔽.Θ) j := by
  obtain ⟨P, hP⟩ := 𝔽.coords j
  refine ⟨P, (algebraMap (generated_subring_abbrev 𝔽.Θ) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).injective ?_⟩
  have hc : (fun i => algebraMap (generated_subring_abbrev 𝔽.Θ) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (𝔽.conj i)) =
      fun i => (𝔽.y i : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) / 𝔽.g₀ := by
    funext i
    rw [generator_data_structure.conj, map_div₀, map_intCast]
    rfl
  rw [ring_hom_commutes_aeval_bounding_functions_and_cardinality, hc, hP, variable_in_intermediate_field, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rfl

end bounding_functions_and_cardinality
open bounding_functions_and_cardinality

def tower_growth_bound_algebraic_height_bounds_5 (G : ℕ → ℕ) (b : ℕ) : ℕ :=
  shift_by_G G (shift_by_G G (shift_by_G G (shift_by_G G (shift_by_G G b))) + bound_b_plus b) + (G b + b).factorial

theorem height_one_spectrum_main_theorem {G G' : ℕ → ℕ} (hH : height_axiom_system_algebraic_height_and_house_bound) (hS : mv_polynomial_height_axioms) (hF : number_field_generator_property G)
    (hD : number_field_derivation_existence) (hT : tree_existence_property G) (hR : integral_lift_property_algebraic_height_bounds_5 G) (hV : height_bound_property_algebraic_height_bounds_5_3 G) (hA : nonvanishing_height_property G) (hM : existence_of_compatible_module)
    (hP : galois_construction) (hQ : matrix_nonsingularity_property_algebraic_height_bounds_5) (hG : ∀ b, tower_growth_bound_algebraic_height_bounds_5 G b ≤ G' b) : galois_descent_property_algebraic_height_bounds_5 G' := by
  intro X b s r d F _ _ x₀ S₀ hd hsr h0 h1 hX hdb hs
  have quadratic_form_bound_by_rank : s ≤ b := by omega
  have σ : Fin d ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq ((AlgHom.card ℚ F ℂ).trans hd)).symm
  obtain ⟨𝔽⟩ := hF X b s r d F x₀ S₀ σ hd hsr (by omega) hX hdb
  haveI : FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (generated_subring_abbrev 𝔽.Θ) :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨𝒟⟩ := hD s (generated_subring_abbrev 𝔽.Θ)
  have hn := hG b
  rw [tower_growth_bound_algebraic_height_bounds_5] at hn
  generalize e₁ : shift_by_G G b = b₁ at hn
  generalize e₂ : shift_by_G G b₁ = b₂ at hn
  generalize e₃ : shift_by_G G b₂ = b₃ at hn
  generalize e₄ : shift_by_G G b₃ + bound_b_plus b = b₄ at hn
  rw [shift_by_G] at e₁ e₂ e₃ e₄ hn
  have house : ∀ n, G b ≤ n → bounded_growth_embeddings X n 𝔽.Θ := fun n h => (hH s X (G b) n 𝔽.Θ 𝔽.Θ hX).1 𝔽.hΘ.1 h
  have values := hV X (G b) b₁ s d _ _ 𝔽 hX (by omega) (by omega) (by omega)
  obtain ⟨S, root, par, pos, P, bounded_integral_power_and_root, det_bound_divisibility, h_edge_surj, term_hoewre⟩ := hT X b₂ s (branch_data d) 𝔽.Θ 𝒟
    (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) hX hs (by omega) (house _ (by omega)) (𝔽.hΘ.2.trans (by omega))
    fun a => relation_monotone_in_b hH hX (values a).1 (by omega)
  let 𝒯 : tree_structure_algebraic_height_bounds_5 𝒟 (eval_at_zeta_x 𝔽.field_data_zeta 𝔽.conj) X (G b₂) S := ⟨root, par, pos, P, bounded_integral_power_and_root, det_bound_divisibility, h_edge_surj, term_hoewre⟩
  have family := hA X (G b) (G b₂) b₃ s d _ _ 𝔽 𝒟 S 𝒯 hX (by omega) (by omega) (by omega) (by omega)
    fun i => ⟨fun e => h0 ((σ i).toRingHom.injective (e.trans (map_zero _).symm)),
      fun e => h1 ((σ i).toRingHom.injective (e.trans (map_one _).symm))⟩
  obtain ⟨R⟩ := hR X b₄ s (frame_index_type_algebraic_height_bounds_5 d s S) 𝔽.Θ 𝒯.tree_eval hX (by omega)
    ((card_subframe_le_bound_b_plus hdb quadratic_form_bound_by_rank S).trans (by omega)) (house _ (by omega)) (𝔽.hΘ.2.trans (by omega))
    fun φ => relation_monotone_in_b hH hX (family φ).2 (by omega)
  by_cases hδ : aeval S₀.variable_split_embedding R.δ = 0
  · exact .inl ⟨R.δ, R.ne.1, (hS _ X (G b₄) (G' b) R.δ R.δ hX).1 R.small.2.1 (by omega), hδ⟩
  obtain ⟨𝓜, small, main_gen_properties, integral_element_in_valuation_ring_monic_poly_invertibility_enve⟩ := hM X (G b₂) (G b₄) (G' b) s d 𝔽.Θ 𝒟 𝔽.field_data_zeta 𝔽.conj S 𝒯 R hX (by omega)
    (by omega) fun φ => (family φ).1
  have hfac : (G b + d).factorial ≤ (G b + b).factorial := Nat.factorial_le (by omega)
  obtain ⟨L, _, _, _, σ', ϑ, Γ, point, func, mem, hconj, hprim⟩ := hP X (G b) (G b₄) (G' b) s d F x₀ σ S₀.variable_split_embedding 𝔽 S
    𝒯.tree_eval R 𝓜 hd (by omega) integral_element_in_valuation_ring_monic_poly_invertibility_enve main_gen_properties hδ (fun _ => rfl) rfl
  obtain ⟨g, A, gen, minor, frames⟩ := hQ X (G b₂) s d (generated_subring_abbrev 𝔽.Θ) 𝒟 𝔽.field_data_zeta 𝔽.conj S 𝒯 L Γ
    (𝓜.val Empty.elim S₀.variable_split_embedding ϑ) func (fun φ => ⟨(family φ).1, mem φ⟩) (root_of_unity_power_bounding_functions_and_cardinality 𝔽) hprim (exists_integer_polynomial_evaluating_conjugate 𝔽)
  rw [show (fun i => 𝓜.val Empty.elim S₀.variable_split_embedding ϑ (base_variable_index i)) = fun i => σ' i x₀ from funext hconj] at gen frames
  refine .inr ⟨L, inferInstance, inferInstance, inferInstance, σ', _, ϑ, g, A, S, 𝓜, small, point, gen, minor,
    fun H kernel_nonzero => ?_⟩
  obtain ⟨β, π, hfr, hph⟩ := frames H kernel_nonzero
  refine ⟨β, π, fun a => ?_, ?_⟩
  · rw [congrFun (congrFun integral_element_in_valuation_ring_monic_poly_invertibility_enve.index.1 β) a]
    exact hfr a
  · rw [congrFun integral_element_in_valuation_ring_monic_poly_invertibility_enve.index.2 β]
    exact hph

theorem main_result_instance : main_theorem_algebraic_height_bounds_5 := fun G _ hH hS hF hD hT hR hV hA hM hP hQ =>
  ⟨tower_growth_bound_algebraic_height_bounds_5 G, fun _ _ hG => height_one_spectrum_main_theorem hH hS hF hD hT hR hV hA hM hP hQ hG⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
