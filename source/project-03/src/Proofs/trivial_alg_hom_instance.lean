module
public import Proofs.dual_height_implication
public import Proofs.dual_main_theorem

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal ENNReal

private def trivial_alg_hom_instance : additive_point_functor dual_algebraic_closure_Q where
  P _ _ _ := .of PUnit
  map _ := 0
  pt _ := 0
  injective a b _ := AlgHom.ext fun c => (a.commutes c).trans (b.commutes c).symm
  map_pt _ _ := rfl
  add a _ h := ⟨a, rfl, h⟩
  neg := ⟨AlgHom.id _ _, rfl⟩

public theorem global_result_valuation_independence_main_theorems : seven_hypotheses_chain := by
  intro K₀ hB hS hP hI ⟨R, C, morphism_evaluation_at_points⟩ K _ A m hm
  obtain h₀ | hg := Nat.eq_zero_or_pos A.dim
  · obtain ⟨ψ, hψ, block_to_move_alt⟩ := dual_existence_vanishing.dual_existence_trivial_case (algebraMap K dual_algebraic_closure_Q) ((K₀.small K A).1 h₀).2 h₀
      (m.coeff : A.functionField_abelian_scheme_morphisms) (fun j => m.coord j) (by simpa using m.coeff_ne_zero)
    have r := dual_existence_vanishing.dual_vanishing_condition K₀.dual_module_height_product_formula_statement K₀.dual_ring_homomorphism_compatibility_statement hψ m hm
    exact ⟨dual_algebraic_closure_Q, _, _, ψ, trivial_alg_hom_instance, hψ, block_to_move_alt, ⟨r.1, r.2.1, fun _ _ _ a b c _ _ =>
      .inl (by rw [trivial_alg_hom_instance.injective c a rfl])⟩, fun _ _ _ _ _ => rfl⟩
  obtain ⟨_, τ, k, u, W, T, k₀, hτ, -, hu, -⟩ := morphism_evaluation_at_points 0 K A
  obtain ⟨M₀, structure_hypothesis, hω⟩ := K₀.dual_property_7
  have hM : 0 < 2 * k * M₀ A.dim := by have := structure_hypothesis A.dim; positivity
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : Even (2 * k * M₀ A.dim) := (even_two.mul_right k).mul_right _
  obtain ⟨E, _, _, x, hx⟩ := K₀.torsion_existence_scheme_instance _ _ hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ
  obtain ⟨φ₀, x₀, sp⟩ := hω _ _ hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ E x hx hg (dvd_mul_left _ _)
  obtain ⟨F, _, _, ψ, j, b⟩ := hB _ _ hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ E x hx K A _ k u hu ((dvd_mul_left k 2).mul_right _)
  obtain ⟨a⟩ := b.back
  have s := K₀.dual_property_8 E F a j _ φ₀ x₀ sp
  have r := dual_existence_vanishing.dual_vanishing_condition K₀.dual_module_height_product_formula_statement K₀.dual_ring_homomorphism_compatibility_statement b.closure m hm
  obtain ⟨c, hc⟩ := (s.2.2 _ _).1 r
  have sum := hS _ _ hM τ derivation_mul_valuation_bound_valuation_quadratic_form_bounds hτ E x hx K F A _ u ψ j hg b
  obtain ⟨G, hG⟩ := hP K F A _ ψ _ b.closure sum
  obtain ⟨⟨Φ, _, _, i₁, i₂, -, -, -, φ', x', p, -, -, -, -, derivation_expansion⟩, -⟩ := sum
  obtain ⟨w⟩ : Nonempty (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers K)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (NumberField.RingOfIntegers.not_isField K)⟩⟩
  obtain ⟨t, -⟩ := (K₀.dual_number_field_splitting_statement K (algebraMap K dual_algebraic_closure_Q)).1 w
  exact ⟨F, _, _, ψ, G, b.closure, K₀.dual_algebra_extension_and_product_statement.1 E F a _ φ₀ x₀ _ _ c sp.2.1 hc, hI F G t _ _ _ Φ i₁ i₂ φ' x' r p derivation_expansion, hG⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
