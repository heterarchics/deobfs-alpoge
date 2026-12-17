import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism
import Proofs.lattice_quotient_interpolation
import Proofs.scaling_lattice_identity

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix

namespace has_finite_rank_span_condition

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : shimura_data_matrix_quadratic_forms g k Γ)

def pair_to_additive_hom (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ pair_of_rational_vectors (Fin g) :=
  .mk' pair_to_element_conversion fun a b => by ext <;> simp [pair_to_element_conversion]

def lattice_comap_subgroup : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) := X.lattice.comap (pair_to_additive_hom g)

theorem scalar_multiple_in_comap_subgroup (l : (Fin g → ℤ) × (Fin g → ℤ)) : k • l ∈ lattice_comap_subgroup X := by
  show pair_to_element_conversion (k • l) ∈ X.lattice
  have e : pair_to_element_conversion (k • l) = k • pair_to_element_conversion l := by ext <;> simp [pair_to_element_conversion]
  rw [e]
  exact X.exponent _ (pair_maps_into_lattice l)

noncomputable def exp_linear_map : abelian_variety_data g k (V (Fin g) ⧸ (lattice_comap_subgroup X).map (lattice_to_module_homomorphism g)) ⊥ :=
  quotient_module_with_exponent_structure X.symm_implies X.ne_zero (scalar_multiple_in_comap_subgroup X)

theorem quotient_map_eq_zero_iff_x {a : V (Fin g)} : (exp_linear_map X).map a = 0 ↔ a ∈ X.lattice_from_period_matrix_abelian_variety_classification := by
  show (QuotientAddGroup.mk' _ a : V (Fin g) ⧸ (lattice_comap_subgroup X).map (lattice_to_module_homomorphism g)) = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, hl, eval_pair_to_element l⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨l, rfl⟩ := mem_lattice_iff_exists_pair.1 (X.le hb)
    exact ⟨l, hb, (eval_pair_to_element l).symm⟩

theorem scalar_16_nat_real_cast (G : V (Fin g) → ℂ) : (fun x : V (Fin g) => G (16 • x)) = fun x => G (((16 : ℕ) : ℝ) • x) :=
  funext fun x => by rw [Nat.cast_smul_eq_nsmul]

theorem scaled_function_modular_property {G : V (Fin g) → ℂ} (h : (exp_linear_map X).is_theta_compatible G) :
    is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (16 ^ 2) fun x => G (16 • x) := by
  rw [scalar_16_nat_real_cast]
  refine ⟨?_, fun l hl => ?_⟩
  · have e := growth_bound_scaling h.1 ((16 : ℕ) : ℝ)
    rwa [mul_one, ← Nat.cast_pow] at e
  · rw [operator_integer_scaling_identity, eval_smul_nat, Nat.cast_smul_eq_nsmul, h.2 (replace_form l) ((quotient_map_eq_zero_iff_x X).2 (shimura_data_matrix_quadratic_forms.membership_in_orbit_characterization.2 ⟨l, hl, rfl⟩))]

theorem decompose_modular_form {F : V (Fin g) → ℂ} (hF : F ∈ eigenvalue_eigenspace_submodule X.Ω X.lattice (16 ^ 2)) :
    ∃ G, (exp_linear_map X).is_theta_compatible G ∧ F = fun x => G (16 • x) := by
  have hF' : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (16 ^ 2) F := hF
  obtain ⟨G, hG, rfl⟩ := factor_through_scaling (r := 16) (by norm_num) hF'.1
  refine ⟨G, ⟨hG, fun l hl => ?_⟩, (scalar_16_nat_real_cast G).symm⟩
  obtain ⟨b, hb, rfl⟩ := (quotient_map_eq_zero_iff_x X).1 hl
  have e := hF'.2 b hb
  rw [operator_integer_scaling_identity] at e
  have e' := cancel_scaling_injection (by norm_num) e
  rwa [eval_smul_nat, Nat.cast_smul_eq_nsmul] at e'

end has_finite_rank_span_condition

theorem main_result_74 : has_finite_rank_span_condition := by
  intro g k Γ X
  classical
  let Y := has_finite_rank_span_condition.exp_linear_map X
  let e := Fintype.equivFin (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k))
  let flat_val_fn : Fin (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k))) → V (Fin g) → ℂ := fun i => Y.sigma_eval_def (e.symm i)
  have sub : Set.range Y.sigma_eval_def ⊆ Set.range flat_val_fn := by
    rintro _ ⟨b, rfl⟩
    exact ⟨e b, by simp [flat_val_fn]⟩
  have sys : Y.theta_span_condition_theta_galois_modular flat_val_fn := ⟨fun i => abelian_variety_data.satisfies_predicate (X := Y) _,
    fun σ i => (abelian_variety_data.satisfies_predicate (X := Y) _).self_conjugation_property σ, fun b => Submodule.subset_span (sub ⟨b, rfl⟩)⟩
  obtain ⟨f, Λ, M⟩ := sys.period_matrix_implies_approximation
  refine ⟨_, fun i a => flat_val_fn i (16 • a), f, Λ, le_antisymm ?_ fun F hF => ?_, M.embeds,
    fun a => (M.mem_iff a).trans (has_finite_rank_span_condition.quotient_map_eq_zero_iff_x X), fun a => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact has_finite_rank_span_condition.scaled_function_modular_property X (abelian_variety_data.satisfies_predicate (X := Y) _)
  · obtain ⟨G, hG, rfl⟩ := has_finite_rank_span_condition.decompose_modular_form X hF
    have m := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun x : V (Fin g) => 16 • x)
      (Submodule.span_mono sub (span_membership_from_condition_matrix_quadratic_forms_2 _ _ _ _ Y G hG))
    rwa [Submodule.map_span, ← Set.range_comp] at m
  · obtain ⟨c, c₀, hc⟩ := M.value a
    exact ⟨c⁻¹, inv_ne_zero c₀, by rw [show f (affine_transform X.Ω a) = _ from hc, inv_smul_smul₀ c₀]⟩

end matrix_quadratic_forms_2.height_approximation_main
